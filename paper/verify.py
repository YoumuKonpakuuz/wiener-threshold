#!/usr/bin/env python3
"""Integrity + reproducibility driver for the compact note (Python 3.10+)."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
CASES={
    'certificate':[('check_certificates.py','certificate_checks.log')],
    'regression':[('check_compact.py','compact_checks.log'),
                  ('check_interval.py','interval_checks.log'),
                  ('check_review.py','review_checks.log')],
}


def verify_hashes():
    lines=(ROOT/'SHA256SUMS.txt').read_text(encoding='utf-8').splitlines()
    seen=set()
    for line in lines:
        digest,filename=line.split('  ',1)
        path=ROOT/filename
        if Path(filename).name!=filename or filename in seen:
            raise SystemExit(f'Invalid integrity manifest entry: {filename}')
        seen.add(filename)
        if hashlib.sha256(path.read_bytes()).hexdigest()!=digest:
            raise SystemExit(f'Integrity mismatch: {filename}')
    required={'manuscript.pdf','manuscript.tex','SUPPLEMENT.md','verify.py',
              'check_compact.py','check_interval.py','check_review.py','check_certificates.py',
              'certificate_checks.log','compact_checks.log','interval_checks.log','review_checks.log',
              'README.md','FORMALIZATION_ACCEPTANCE.md','SOURCE_DIFF.patch','V6_BASE_SHA256SUMS.txt','build_paper.py'}
    if not required.issubset(seen):
        raise SystemExit('Incomplete integrity manifest: '+str(sorted(required-seen)))
    print(f'INTEGRITY: {len(seen)} files match SHA-256',flush=True)


def normalise(s):
    # Only timing and platform line endings/line-end whitespace may differ.
    s=re.sub(r'; elapsed [0-9]+(?:\.[0-9]+)?s(?=\s*$)', '', s)
    return '\n'.join(line.rstrip() for line in s.splitlines()).strip()


def run(script,log):
    p=subprocess.run([sys.executable,'-B',script],cwd=ROOT,
                     stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,encoding='utf-8')
    if p.returncode or p.stderr:
        print(p.stdout);print(p.stderr,file=sys.stderr)
        raise SystemExit(f'{script} failed (exit {p.returncode}) or emitted stderr')
    if normalise(p.stdout)!=normalise((ROOT/log).read_text(encoding='utf-8')):
        print(p.stdout)
        raise SystemExit(f'{script}: output differs from {log}')
    print(f'PASS {script}: archived output matches',flush=True)


if __name__=='__main__':
    if not __debug__ or sys.version_info<(3,10):
        raise SystemExit('Use Python 3.10+ with assertions enabled (do not use -O).')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mode',choices=['certificate','regression','all'],default='all')
    args=parser.parse_args()
    verify_hashes()
    for mode in CASES if args.mode=='all' else (args.mode,):
        for script,log in CASES[mode]: run(script,log)
    print(f'PASS mode={args.mode}; this does not certify the unbounded proof or Lean status.')
