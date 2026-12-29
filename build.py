#!/usr/bin/env python3
"""Build the 21 Lean 4.37.1 modules of TruncPolyF2Lower and check their axioms.

usage:  python3 build.py [--out DIR] [--lean PATH] [--no-axioms]

  --out DIR    folder for the .olean files (default: build). The source tree is not written.
  --lean PATH  Lean executable (default: $LEAN, else `lean` on PATH; with elan, the file
               lean-toolchain selects leanprover/lean4:v4.37.1).
Steps
  1. source scan: code outside comments and strings contains none of sorry, axiom, native_decide,
     extern, implemented_by, opaque, unsafe, partial, skipKernelTC, Mathlib; imports stay inside the
     package (the modules depend on Init only);
  2. compile the modules in import order with -DwarningAsError=true;
  3. tools/AxScan.lean: axiom scan of every declaration of the package (exit 0 required);
  4. `#print axioms` for every declaration with a printable name; each must report no axioms.
Exit code 0 iff every step passes.
"""
import json, os, re, shutil, subprocess, sys, time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
MODULES = [
    'TruncPolyF2Lower.Support.NatArith', 'TruncPolyF2Lower.Support.Choose',
    'TruncPolyF2Lower.Support.IntArith', 'TruncPolyF2Lower.Support.FinSum',
    'TruncPolyF2Lower.Support.ChainBasic', 'TruncPolyF2Lower.Support.ChainRows',
    'TruncPolyF2Lower.Support.ChainCount', 'TruncPolyF2Lower.Support.KitDefs',
    'TruncPolyF2Lower.Support.Kit', 'TruncPolyF2Lower.Base', 'TruncPolyF2Lower.Blocks',
    'TruncPolyF2Lower.Count', 'TruncPolyF2Lower.Gate', 'TruncPolyF2Lower.Rank', 'TruncPolyF2Lower.Witness',
    'TruncPolyF2Lower.Counter', 'TruncPolyF2Lower.Layout', 'TruncPolyF2Lower.CNF', 'TruncPolyF2Lower.Main',
    'TruncPolyF2Lower.End', 'TruncPolyF2Lower.PublicAPI',
]
FORBIDDEN = ['sorry', 'axiom', 'native_decide', 'extern', 'implemented_by', 'opaque', 'unsafe', 'partial',
             'skipKernelTC', 'Mathlib']


def code_only(src):
    """Lean source without comments (nested block comments, line comments) and string literals."""
    out, i, n = [], 0, len(src)
    while i < n:
        if src.startswith('/-', i):
            depth, j = 0, i
            while j < n:
                if src.startswith('/-', j):
                    depth += 1; j += 2
                elif src.startswith('-/', j):
                    depth -= 1; j += 2
                    if depth == 0:
                        break
                else:
                    j += 1
            out.append(' '); i = j
        elif src.startswith('--', i):
            j = src.find('\n', i); i = n if j < 0 else j
        elif src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == '\\' else 1
            out.append('""'); i = j + 1
        else:
            out.append(src[i]); i += 1
    return ''.join(out)


def path_of(mod):
    return Path(*mod.split('.')).with_suffix('.lean')


def scan_sources():
    bad = []
    for mod in MODULES:
        code = code_only((ROOT / path_of(mod)).read_text(encoding='utf-8'))
        for w in FORBIDDEN:
            if re.search(r'(?<![\w.])' + re.escape(w) + r'(?![\w])', code):
                bad.append(f'{mod}: forbidden token {w}')
        for imp in re.findall(r'^import\s+(\S+)', code, re.M):
            if imp not in MODULES:
                bad.append(f'{mod}: import {imp} outside the package')
            elif MODULES.index(imp) >= MODULES.index(mod):
                bad.append(f'{mod}: import {imp} out of order')
    return bad


def run(cmd, env, cwd):
    t = time.monotonic_ns()
    p = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return p.returncode, p.stdout.decode('utf-8', 'replace'), (time.monotonic_ns() - t) // 10 ** 6


def main():
    try:
        sys.stdout.reconfigure(errors='backslashreplace')
    except AttributeError:
        pass
    args = sys.argv[1:]
    out = Path(args[args.index('--out') + 1] if '--out' in args else 'build').resolve()
    lean = args[args.index('--lean') + 1] if '--lean' in args else os.environ.get('LEAN') or shutil.which('lean')
    if not lean:
        sys.exit('lean not found: pass --lean PATH or set LEAN')
    env = {**os.environ, 'LEAN_PATH': str(out)}
    summary = {'lean': Path(lean).name, 'modules': {}}
    ok = True

    bad = scan_sources()
    for b in bad:
        print('SCAN_BAD', b)
    print(f'[1] source scan: {len(MODULES)} modules, findings={len(bad)}')
    ok &= not bad
    rc, ver, _ = run([lean, '--version'], env, ROOT)
    print('    ' + ver.strip())
    ok &= rc == 0 and 'version 4.37.1' in ver

    out.mkdir(parents=True, exist_ok=True)
    for k, mod in enumerate(MODULES, 1):
        src = path_of(mod)
        dst = out / src.with_suffix('.olean')
        dst.parent.mkdir(parents=True, exist_ok=True)
        rc, msg, ms = run([lean, '-DwarningAsError=true', '-DmaxErrors=0', '-o', str(dst), str(src)], env, ROOT)
        summary['modules'][mod] = {'rc': rc, 'ms': ms}
        print(f'[2] {k:2d}/{len(MODULES)} {mod} rc={rc} {ms} ms')
        if rc != 0:
            print(msg)
            ok = False
            break
    if ok and '--no-axioms' not in args:
        rc, msg, ms = run([lean, '--run', str(ROOT / 'tools' / 'AxScan.lean'), MODULES[-1],
                           str(out / 'axscan.json')], env, ROOT)
        last = msg.strip().splitlines()[-1] if msg.strip() else ''
        print(f'[3] AxScan rc={rc} {ms} ms: {last}')
        ok &= rc == 0 and last.startswith('AXSCAN_OK')
        names = [l for l in (out / 'axscan.json.names.txt').read_text(encoding='utf-8').splitlines() if l]
        (out / 'PrintAxioms.lean').write_text(
            f'import {MODULES[-1]}\n' + ''.join(f'#print axioms {nm}\n' for nm in names), encoding='utf-8')
        rc, msg, ms = run([lean, '-DmaxErrors=0', 'PrintAxioms.lean'], env, out)
        clean = len(re.findall(r"does not depend on any axioms", msg))
        dirty = len(re.findall(r"depends on axioms", msg))
        errors = len(re.findall(r"error", msg))
        print(f'[4] #print axioms: {len(names)} declarations, no axioms {clean}, with axioms {dirty}, '
              f'errors {errors} ({ms} ms)')
        ok &= rc == 0 and clean == len(names) and dirty == 0 and errors == 0
        summary['axscan'] = json.loads((out / 'axscan.json').read_text(encoding='utf-8'))
        summary['print_axioms'] = {'names': len(names), 'no_axioms': clean, 'with_axioms': dirty}
    summary['ok'] = bool(ok)
    (out / 'build_summary.json').write_text(json.dumps(summary, indent=1) + '\n', encoding='utf-8')
    print('BUILD_OK' if ok else 'BUILD_FAIL', f'modules={len(MODULES)}')
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
