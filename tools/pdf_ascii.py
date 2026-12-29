#!/usr/bin/env python3
"""Check that the commands printed in MANUSCRIPT.pdf survive text extraction as plain ASCII.

usage: python3 tools/pdf_ascii.py [MANUSCRIPT.pdf] [--force-fail]

Runs `pdftotext -enc UTF-8` (poppler or xpdf) and requires
  * every command line and option of the reproduction section, with two ASCII hyphens in each `--option`;
  * no en dash, em dash or minus sign directly in front of an option name;
  * no non-ASCII character inside the extracted command lines.
--force-fail replaces one `--force-fail` of the extracted text by an en dash form: the check must refuse it (exit 1).
Exit code 0 iff all checks pass.
"""
import re, subprocess, sys
from pathlib import Path

REQUIRED = [
    'sha256sum -c SHA256SUMS.txt',
    'python3 verify.py',
    'python3 verify.py --force-fail',
    'python3 build.py',
    'bash check.sh',
    'LEAN_PATH=build lean --run tools/DumpCNF.lean out',
    'python3 verify_lrat.py --lrat-dir LRAT_DIR',
    'python3 verify_lrat.py --lrat-dir LRAT_DIR --force-fail',
    'python3 tools/pdf_ascii.py MANUSCRIPT.pdf',
    'leanchecker --fresh',
    'leanchecker --from-export',
    'verify.py --n12',
    's VERIFIED UNSAT',
]
OPTIONS = ['force-fail', 'lrat-dir', 'fresh', 'from-export', 'run', 'n12']


def check(text):
    bad = []
    flat = ' '.join(text.split())
    for r in REQUIRED:
        if r not in flat:
            bad.append(f'missing ASCII text: {r!r}')
    for m in re.finditer('[\u2010-\u2015\u2212]-?(' + '|'.join(OPTIONS) + r')\b', text):
        bad.append(f'dash or minus sign before an option: {m.group(0)!r}')
    for line in text.splitlines():
        if re.match(r'\s*(python3|bash|sha256sum|LEAN_PATH=)', line) and any(ord(ch) > 126 for ch in line):
            bad.append(f'non-ASCII character in a command line: {line.strip()!r}')
    return bad


def main():
    try:
        sys.stdout.reconfigure(errors='backslashreplace')
    except AttributeError:
        pass
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    pdf = Path(args[0] if args else Path(__file__).resolve().parents[1] / 'MANUSCRIPT.pdf')
    out = subprocess.run(['pdftotext', '-enc', 'UTF-8', str(pdf), '-'], stdout=subprocess.PIPE, check=True)
    text = out.stdout.decode('utf-8')
    if '--force-fail' in sys.argv:
        text = text.replace('--force-fail', '\u2013force-fail', 1)
    bad = check(text)
    for b in bad:
        print('BAD', b)
    print(f'pdf_ascii: {len(REQUIRED)} required strings, findings={len(bad)} EXIT={1 if bad else 0}')
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
