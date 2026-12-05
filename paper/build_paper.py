#!/usr/bin/env python3
"""Rebuild in a separate directory; do not replace the archived PDF."""
from pathlib import Path
import argparse
import shutil
import subprocess

ROOT=Path(__file__).resolve().parent
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--out',default='build',help='Directory for the new PDF and TeX logs')
a=p.parse_args()
out=Path(a.out).resolve()
if out==ROOT:
    raise SystemExit('Choose a separate output directory.')
if not shutil.which('lualatex'):
    raise SystemExit('LuaLaTeX is required (TeX Live with Latin Modern Math and packages listed in SUPPLEMENT.md).')
out.mkdir(parents=True,exist_ok=True)
shutil.copyfile(ROOT/'manuscript.tex',out/'manuscript.tex')
# Avoid stale auxiliary files after a failed or unrelated prior build.
for name in ('manuscript.aux','manuscript.out','manuscript.pdf','manuscript.log'):
    (out/name).unlink(missing_ok=True)
for _ in range(2):
    subprocess.run(['lualatex','-interaction=nonstopmode','-halt-on-error','-file-line-error','manuscript.tex'],cwd=out,check=True)
log=(out/'manuscript.log').read_text(encoding='utf-8',errors='replace')
for marker in ('Overfull \\hbox','Overfull \\vbox','Missing character:','undefined references','undefined citations','LaTeX Font Warning:'):
    if marker in log:
        raise SystemExit(f'Inspect {out/"manuscript.log"}: {marker}')
if shutil.which('pdfinfo'):
    info=subprocess.check_output(['pdfinfo',str(out/'manuscript.pdf')],text=True)
    pages=next((line.split(':',1)[1].strip() for line in info.splitlines() if line.startswith('Pages:')),None)
    if pages!='6':
        raise SystemExit(f'Expected six pages with reference toolchain; found {pages}. Inspect the build.')
print('Rebuilt:',out/'manuscript.pdf')
