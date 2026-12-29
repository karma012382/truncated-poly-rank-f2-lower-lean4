#!/usr/bin/env python3
"""Exact-integer verifier for the package (integers only, no floating-point arithmetic).

usage: python3 verify.py [--out DIR] [--force-fail]
       python3 verify.py --n12      (only prints the size of the tight CNF for n = 12)

Layers
  W  The rows w9, w10, w11 are read from TruncPolyF2Lower/Witness.lean. For each, all 2^n - 1 nonzero
     F2-combinations of the n rows are formed; the weight on the N coordinates must be at least the level
     (index of the highest row used). Per-level minimum weights are printed. As a sensitivity count,
     every single-bit change of every entry is tried and the number of changes the rule refuses is printed.
  B  Binary shift identity wt(g+v) + wt(v) = wt(g) + 2 wt_{outside supp g}(v) for all pairs of binary
     words of length 0..9.
  F  FG(n) by the recursion of TruncPolyF2Lower/Base.lean equals sum_{j<n} ceil((n-j)/2^j), n = 1..32;
     FG(9..12) = 21, 24, 27, 31.
  C  The tight CNFs for n = 9, 10, 11 are rebuilt from the definitions in TruncPolyF2Lower/{Layout,Gate,
     Counter,CNF}.lean and written in the numbering of tools/DumpCNF.lean (free inputs first, other variables at
     first use, repeated XOR clauses once). Their SHA-256 (DIMACS and .map) must equal data/CNF_LRAT_SHA256.txt;
     counts of variables, clauses, omitted repeats and effective masks are compared with the recorded values.
  --force-fail injects one fault per layer (a bit of w11, the complement in B, floor instead of ceil in F,
     one literal sign in the n = 9 CNF). Every layer must refuse: exit 1. Exit 2 if a fault went unnoticed.
  --out DIR writes the rebuilt .cnf and .map files to DIR.
Exit code 0 iff BAD = 0 (normal run).
"""
import hashlib, re, sys, time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
FORCE = '--force-fail' in sys.argv
OUT = Path(sys.argv[sys.argv.index('--out') + 1]) if '--out' in sys.argv else None
BAD = []


def bad(layer, msg):
    BAD.append((layer, msg))
    print('BAD', layer, msg, flush=True)


def ms_since(t):
    return (time.monotonic_ns() - t) // 10 ** 6


def ceil(m, s):                       # (m + 2^s - 1) / 2^s with natural-number division
    return (m + (1 << s) - 1) >> s


def budget(n, s):
    return 0 if n == 0 else ceil(n, s) + budget(n - 1, s + 1)


def FG(n):
    return budget(n, 0)


def popcount(x):
    return bin(x).count('1')


def recorded_hashes():
    d = {}
    for line in (ROOT / 'data' / 'CNF_LRAT_SHA256.txt').read_text(encoding='ascii').splitlines():
        if line.strip():
            h, name = line.split(None, 1)
            d[name.strip().lstrip('*')] = h.lower()
    return d


# ------------------------------------------------------------------ W
def parse_witnesses():
    text = (ROOT / 'TruncPolyF2Lower' / 'Witness.lean').read_text(encoding='utf-8')
    w = {}
    for name in ('w9', 'w10', 'w11'):
        m = re.search(r'^def ' + name + r' := \[([0-9,]+)\]', text, re.M)
        w[name] = [int(t) for t in m.group(1).split(',')]
    coords = {wn: int(N) for N, wn in re.findall(r'coords (\d+),expand (w\d+)', text)}
    return w, coords


def check_flag(rows, N):
    """rows[0] is the row of level n (head of the Lean list); bit c of a row is coordinate c."""
    n = len(rows)
    mask = (1 << N) - 1
    lvl = {n - k: rows[k] & mask for k in range(n)}
    mins, okv = {}, True
    for sub in range(1, 1 << n):
        v = 0
        for i in range(1, n + 1):
            if sub >> (i - 1) & 1:
                v ^= lvl[i]
        level = sub.bit_length()
        wgt = popcount(v)
        if wgt < mins.get(level, wgt + 1):
            mins[level] = wgt
        if wgt < level:
            okv = False
    return okv, [mins[i] for i in range(1, n + 1)]


def layer_W():
    t = time.monotonic_ns()
    w, coords = parse_witnesses()
    expect = {'w9': [1, 4, 4, 4, 5, 6, 7, 8, 9], 'w10': [4, 2, 4, 4, 7, 11, 7, 8, 9, 10],
              'w11': [4, 2, 8, 8, 8, 8, 8, 8, 9, 10, 11]}
    for name, n, N in (('w9', 9, 22), ('w10', 10, 25), ('w11', 11, 28)):
        rows = list(w[name])
        if FORCE and name == 'w11':
            rows[0] ^= 1
        if coords.get(name) != N or len(rows) != n:
            bad('W', f'{name}: shape {len(rows)} x {coords.get(name)}')
        if any(x >> N for x in rows):
            bad('W', f'{name}: entries beyond coordinate {N}')
        okv, mins = check_flag(rows, N)
        if not okv:
            bad('W', f'{name}: a combination has weight below its level (minima {mins})')
        elif mins != expect[name]:
            bad('W', f'{name}: level minima {mins} differ from {expect[name]}')
        det = 0
        for k in range(n):
            for c in range(N):
                r2 = list(rows)
                r2[k] ^= 1 << c
                det += not check_flag(r2, N)[0]
        print(f'W {name}: {n} rows x {N} coordinates, {(1 << n) - 1} nonzero combinations, ok={okv}, '
              f'level minima {mins}, single-bit changes refused {det}/{n * N}', flush=True)
    print(f'W done ({ms_since(t)} ms)')


# ------------------------------------------------------------------ B, F
def layer_B():
    t, total = time.monotonic_ns(), 0
    for L in range(10):
        full = (1 << L) - 1
        for g in range(1 << L):
            comp = full if FORCE else full & ~g
            for v in range(1 << L):
                total += 1
                if popcount(g ^ v) + popcount(v) != popcount(g) + 2 * popcount(v & comp):
                    bad('B', f'identity fails at length {L}, g={g}, v={v}')
                    return
    print(f'B shift identity: {total} pairs, lengths 0..9 ({ms_since(t)} ms)')


def layer_F():
    tab = {}
    for n in range(1, 33):
        closed = sum((n - j) // (1 << j) if FORCE else -(-(n - j) // (1 << j)) for j in range(n))
        tab[n] = FG(n)
        if tab[n] != closed:
            bad('F', f'FG({n}) = {tab[n]} but the closed sum gives {closed}')
            return
    if [tab[n] for n in (9, 10, 11, 12)] != [21, 24, 27, 31]:
        bad('F', 'FG(9..12) differ from 21, 24, 27, 31')
    print('F FG(1..16) =', [tab[n] for n in range(1, 17)])


# ------------------------------------------------------------------ C
class Emit:
    """Python mirror of emitTightCNF. Var keys: ('w', inputs) wire, ('p', pairs) comparator,
    ('c', mask, seen id, j) counter (seen lists hash-consed). Literal = (negative, key)."""

    def __init__(self, n, flip=False):
        self.n, self.flip, self.cons = n, flip, {}

    def seen_cons(self, sig, rest):
        k = (sig, rest)
        if k not in self.cons:
            self.cons[k] = len(self.cons) + 1
        return self.cons[k]

    @staticmethod
    def cells(p, k):
        return [(p, j) for j in range(k - 1, -1, -1)]

    def slots(self, n, s):
        out = []
        while n > 0:
            out += self.cells(n, ceil(n, s))
            n, s = n - 1, s + 1
        return out

    @staticmethod
    def cell(i, a):
        if i < a[0]:
            return (False, ((a, i),))
        return (i == a[0], ())

    @staticmethod
    def pairs(a, b, i):
        return [((a, t), (b, t)) for t in range(i, 0, -1)]

    @staticmethod
    def compare_cols(ps):
        out, prev = [], ()
        for (x, y) in ps:
            a, b = ('w', (x,)), ('w', (y,))
            q = (False, ('p', ((x, y),) + prev))
            g = [] if not prev else [(True, ('p', prev))]
            out.append(g + [(True, a), (False, b)])
            out.append(g + [(True, a), (True, b), q])
            out.append(g + [(False, a), (False, b), q])
            prev = ((x, y),) + prev
        return out

    def comparators(self, n, s):
        out = []
        while n > 0:
            sl = self.cells(n, ceil(n, s))
            for k in range(len(sl) - 1):
                out += self.compare_cols(self.pairs(sl[k], sl[k + 1], n - 1))
            n, s = n - 1, s + 1
        return out

    @staticmethod
    def masks(n):
        ms = [()]
        for t in range(1, n + 1):
            ms = ms + [(t,) + m for m in ms]
        return ms

    def form(self, a, m):
        b, xs = False, ()
        for i in reversed(m):
            u = self.cell(i, a)
            b, xs = (u[0] != b), u[1] + xs
        return (b, xs)

    @staticmethod
    def gates(xs):
        out = []
        for k in range(len(xs) - 2, -1, -1):
            z, t, u = ('w', xs[k:]), ('w', xs[k + 1:]), ('w', (xs[k],))
            out += [[(True, z), (False, t), (False, u)], [(True, z), (True, t), (True, u)],
                    [(False, z), (True, t), (False, u)], [(False, z), (False, t), (True, u)]]
        return out

    @staticmethod
    def reduce_fixed(l, k):
        keep = []
        for (b, xs) in l:
            if not xs:
                k = max(0, k - (1 if b else 0))
            else:
                keep.append((b, xs))
        return keep, k

    def counter(self, m, k, xs):
        out, seen, slen = [], 0, 0

        def prev_lit(sid, ln, kk):
            return [(False, ('c', m, sid, kk))] if kk <= ln else []

        for x in xs:
            K = min(k, slen + 1)
            xid = self.seen_cons(x, seen)
            sig = (x[0], ('w', x[1]))
            for j in range(K):
                head = (True, ('c', m, xid, j + 1))
                same = prev_lit(seen, slen, j + 1)
                out.append([head] + same + [sig])
                if j > 0:
                    out.append([head] + same + [(False, ('c', m, seen, j))])
            seen, slen = xid, slen + 1
        out.append(prev_lit(seen, slen, k))
        return out

    def emit(self):
        n = self.n
        sl = self.slots(n, 0)
        f = self.comparators(n, 0)
        eff = 0
        for m in self.masks(n):
            l = [self.form(a, m) for a in sl]
            for x in l:
                f += self.gates(x[1])
            p, kk = self.reduce_fixed(l, m[0] if m else 0)
            if kk > 0:
                f += self.counter(m, kk, p)
                eff += 1 if m else 0
        if self.flip:
            c = f[len(f) // 2]
            f[len(f) // 2] = [(not c[0][0], c[0][1])] + c[1:]
        return sl, f, eff


def serialize(n, flip=False):
    sl, f, eff = Emit(n, flip).emit()
    ids = {}
    for a in sl:
        for i in range(1, a[0]):
            ids[('w', ((a, i),))] = len(ids) + 1
    used, dup, lines, empty = set(), 0, [], 0
    for cl in f:
        if cl and cl[0][1][0] == 'w' and len(cl[0][1][1]) >= 2:
            key = tuple(cl)
            if key in used:
                dup += 1
                continue
            used.add(key)
        parts = []
        for (neg, v) in cl:
            if v not in ids:
                ids[v] = len(ids) + 1
            parts.append(('-' if neg else '') + str(ids[v]))
        empty += not cl
        lines.append(' '.join(parts + ['0']))
    cnf = f'p cnf {len(ids)} {len(lines)}\n' + ''.join(s + '\n' for s in lines)
    mp = ''.join(' '.join(str(ids[('w', ((a, i),))]) if i < a[0] else ('T' if i == a[0] else 'F') for a in sl)
                 + '\n' for i in range(1, n + 1))
    return cnf.encode('ascii'), mp.encode('ascii'), (len(ids), len(lines), dup, eff, empty)


def layer_C():
    rec = recorded_hashes()
    expect = {9: (59782, 115954, 79836, 509, 0), 10: (157229, 305992, 221592, 1021, 0),
              11: (399704, 779293, 584820, 2045, 0)}
    for n in (9, 10, 11):
        t = time.monotonic_ns()
        cnf, mp, st = serialize(n, flip=(FORCE and n == 9))
        name = f'f{n}_{FG(n)}_tight'
        h, hm = hashlib.sha256(cnf).hexdigest(), hashlib.sha256(mp).hexdigest()
        if OUT:
            OUT.mkdir(parents=True, exist_ok=True)
            (OUT / (name + '.cnf')).write_bytes(cnf)
            (OUT / (name + '.map')).write_bytes(mp)
        eq, eqm = h == rec.get(name + '.cnf'), hm == rec.get(name + '.map')
        print(f'C {name}.cnf: vars={st[0]} clauses={st[1]} omitted repeats={st[2]} effective masks={st[3]} '
              f'sha256={h} recorded={eq} map recorded={eqm} ({ms_since(t)} ms)', flush=True)
        if not eq:
            bad('C', f'{name}.cnf hash differs from data/CNF_LRAT_SHA256.txt')
        if not eqm:
            bad('C', f'{name}.map hash differs from data/CNF_LRAT_SHA256.txt')
        if st != expect[n]:
            bad('C', f'{name}: counts {st} differ from {expect[n]}')


def sizes12():
    t = time.monotonic_ns()
    cnf, mp, st = serialize(12)
    print(f'C f12_{FG(12)}_tight.cnf (not distributed): vars={st[0]} clauses={st[1]} omitted repeats={st[2]} '
          f'effective masks={st[3]} bytes={len(cnf)} ({ms_since(t)} ms)')


def main():
    try:
        sys.stdout.reconfigure(errors='backslashreplace')
    except AttributeError:
        pass
    t = time.monotonic_ns()
    if '--n12' in sys.argv:
        sizes12()
        return
    for layer in (layer_F, layer_B, layer_W, layer_C):
        layer()
    layers = sorted({l for l, _ in BAD})
    if FORCE:
        missed = [l for l in 'BCFW' if l not in layers]
        print(f'FORCE_FAIL faults injected in B, C, F, W; refused by {layers}; missed {missed}')
        print(f'FloatOps=0 BAD={len(BAD)} EXIT={2 if missed else 1} ({ms_since(t)} ms)')
        sys.exit(2 if missed else 1)
    print(f'FloatOps=0 BAD={len(BAD)} EXIT={1 if BAD else 0} ({ms_since(t)} ms)')
    sys.exit(1 if BAD else 0)


if __name__ == '__main__':
    main()
