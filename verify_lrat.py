#!/usr/bin/env python3
"""Check the three LRAT refutations with the CakeML-verified checker cake_lpr.

usage: python3 verify_lrat.py --lrat-dir DIR [--cake-lpr CMD] [--only NAME] [--wsl [--wsl-distro D]] [--force-fail]

  --lrat-dir DIR   folder with f9_21_tight.{cnf,lrat,map}, f10_24_tight.*, f11_27_tight.* (the unpacked
                   archive truncated-poly-rank-f2-lower-lrat-v1.0.0.tar.xz)
  --cake-lpr CMD   checker command (default: cake_lpr on PATH); may contain arguments, e.g. "nice -n 10 cake_lpr"
  --only NAME      check one instance only (f9_21, f10_24 or f11_27)
  --wsl            Windows: run the checker inside WSL (paths are translated to /mnt/<drive>/...)
  --force-fail     negative control: copies f9_21_tight.{cnf,lrat} to a temporary folder, changes one byte of
                   the LRAT file (the sign of the first literal of the first derived clause) and requires that both
                   the hash check and cake_lpr refuse it: exit 1 (exit 2 if the changed proof is accepted).
For each instance the SHA-256 of the .cnf, .lrat and .map files must equal data/CNF_LRAT_SHA256.txt and the
output of cake_lpr must contain the line "s VERIFIED UNSAT". The verdict is read from the output only: cake_lpr
also exits with code 0 when it rejects a proof.
Exit code 0 iff every selected instance passes.
"""
import hashlib, os, shlex, shutil, subprocess, sys, tempfile, time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
NAMES = ['f9_21', 'f10_24', 'f11_27']


def arg(name, default=None):
    a = sys.argv
    return a[a.index(name) + 1] if name in a else default


def sha256(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for b in iter(lambda: f.read(1 << 22), b''):
            h.update(b)
    return h.hexdigest()


def recorded():
    d = {}
    for line in (ROOT / 'data' / 'CNF_LRAT_SHA256.txt').read_text(encoding='ascii').splitlines():
        if line.strip():
            h, name = line.split(None, 1)
            d[name.strip().lstrip('*')] = h.lower()
    return d


def wsl_path(p):
    p = Path(p).resolve()
    drive = p.drive.rstrip(':').lower()
    return '/mnt/' + drive + '/' + '/'.join(p.parts[1:])


def cake(cnf, lrat):
    cmd = shlex.split(arg('--cake-lpr', 'cake_lpr'))
    if '--wsl' in sys.argv:
        pre = ['wsl.exe'] + (['-d', arg('--wsl-distro')] if arg('--wsl-distro') else []) + ['--']
        cmd = pre + cmd + [wsl_path(cnf), wsl_path(lrat)]
    else:
        cmd = cmd + [str(cnf), str(lrat)]
    t = time.monotonic_ns()
    env = {**os.environ, 'MSYS_NO_PATHCONV': '1'}
    p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=env)
    out = p.stdout.decode('utf-8', 'replace')
    verified = any(line.strip() == 's VERIFIED UNSAT' for line in out.splitlines())
    return verified, p.returncode, out.strip().splitlines()[-1:] or [''], (time.monotonic_ns() - t) // 10 ** 6


def force_fail(d, rec):
    with tempfile.TemporaryDirectory(prefix='lrat_force_') as td:
        td = Path(td)
        shutil.copyfile(d / 'f9_21_tight.cnf', td / 'f9_21_tight.cnf')
        data = bytearray((d / 'f9_21_tight.lrat').read_bytes())
        line_end = data.index(b'\n')
        first = data[:line_end].split(b' ')
        k = next(i for i, tok in enumerate(first[1:], 1) if tok.startswith(b'-'))
        pos = sum(len(t) + 1 for t in first[:k])
        assert data[pos:pos + 1] == b'-'
        data[pos:pos + 1] = b' '
        (td / 'f9_21_tight.lrat').write_bytes(bytes(data))
        hash_refused = sha256(td / 'f9_21_tight.lrat') != rec['f9_21_tight.lrat']
        verified, rc, last, ms = cake(td / 'f9_21_tight.cnf', td / 'f9_21_tight.lrat')
        print(f'FORCE f9_21: one byte changed at offset {pos}; hash refused={hash_refused}; '
              f'cake_lpr rc={rc} verified={verified} last line={last[0]!r} ({ms} ms)')
        ok = hash_refused and not verified
        print('FORCE_FAIL changed proof refused by both layers' if ok else 'FORCE_FAIL changed proof ACCEPTED')
        print(f'EXIT={1 if ok else 2}')
        sys.exit(1 if ok else 2)


def main():
    try:
        sys.stdout.reconfigure(errors='backslashreplace')
    except AttributeError:
        pass
    if not arg('--lrat-dir'):
        sys.exit(__doc__)
    d = Path(arg('--lrat-dir')).resolve()
    rec = recorded()
    if '--force-fail' in sys.argv:
        force_fail(d, rec)
    names = [arg('--only')] if arg('--only') else NAMES
    good = 0
    for nm in names:
        hashes_ok = all(sha256(d / f'{nm}_tight.{e}') == rec[f'{nm}_tight.{e}'] for e in ('cnf', 'lrat', 'map'))
        verified, rc, last, ms = cake(d / f'{nm}_tight.cnf', d / f'{nm}_tight.lrat')
        print(f'{nm}_tight: hashes {"OK" if hashes_ok else "MISMATCH"}; cake_lpr rc={rc}, '
              f'last line {last[0]!r}; VERIFIED UNSAT={verified} ({ms} ms)', flush=True)
        good += hashes_ok and verified
    print(f'{good}/{len(names)} VERIFIED UNSAT EXIT={0 if good == len(names) else 1}')
    sys.exit(0 if good == len(names) else 1)


if __name__ == '__main__':
    main()
