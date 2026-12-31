"""Local reproduction for one paper. See README.md. No network unless --cache is selected."""
from pathlib import Path
import argparse, hashlib, json, os, re, shutil, subprocess, sys, tempfile
from importlib.metadata import version
ROOT = Path(__file__).resolve().parent
FORMAL = ROOT / 'Formal'
PAPER = ROOT / 'Paper'
ENV = {k:v for k,v in os.environ.items() if k not in
       ('TEXINPUTS','TEXMFOUTPUT','LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','PYTHONPATH','PYTHONHOME','PYTHONOPTIMIZE')}
ENV.update(PYTHONUTF8='1', PYTHONDONTWRITEBYTECODE='1', SOURCE_DATE_EPOCH='1798588800', FORCE_SOURCE_DATE='1', TZ='UTC')
PY = [sys.executable,'-B','-I','-X','utf8']

def run(cmd, cwd=ROOT):
    subprocess.run(cmd,cwd=cwd,env=ENV,check=True)

def check():
    seen=set()
    for row in (ROOT/'SHA256SUMS.txt').read_text('utf-8').splitlines():
        h,f=row.split('  ',1)
        p=(ROOT/f).resolve()
        if not p.is_relative_to(ROOT) or f in seen or hashlib.sha256(p.read_bytes()).hexdigest()!=h:
            raise ValueError('Bad checksum or path '+f)
        seen.add(f)
    if not {'Paper/Manuscript.tex','Paper/Manuscript.pdf','Formal/SHA256SUMS.txt','reproduce.py'}<=seen:
        raise ValueError('Incomplete manifest')
    run(PY + ['replay.py','--integrity-only'], FORMAL)

def paper(strict):
    with tempfile.TemporaryDirectory() as d:
        stage=Path(d)
        for p in PAPER.iterdir():
            if p.name!='Manuscript.pdf' and p.is_file():
                shutil.copy2(p,stage/p.name)
        for _ in range(3):
            run(['pdflatex','-halt-on-error','-no-shell-escape','-interaction=nonstopmode','-file-line-error','Manuscript.tex'],stage)
        log=(stage/'Manuscript.log').read_text(encoding='utf-8',errors='replace')
        if re.search(r'Overfull \\[hv]box|Missing character|undefined (citations|references)|multiply defined|Label\(s\) may have changed|Rerun to get|Please rerun|(?:Citation|Reference) .*? undefined',log,re.I):
            raise ValueError('Check the TeX log')
        dest=ROOT/'build'/'Manuscript.pdf'
        dest.parent.mkdir(exist_ok=True)
        shutil.copy2(stage/'Manuscript.pdf',dest)
        ok=dest.read_bytes()==(PAPER/'Manuscript.pdf').read_bytes()
        print('PDF rebuilt in build/. Byte match:',ok)
        if strict and not ok: raise ValueError('PDF bytes depend on the local TeX installation')

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    only=ap.add_mutually_exclusive_group()
    for flag in ['integrity-only','python-only','paper-only','lean-only']:
        only.add_argument('--'+flag,action='store_true')
    cache=ap.add_mutually_exclusive_group()
    cache.add_argument('--packages',type=Path)
    cache.add_argument('--cache',action='store_true')
    ap.add_argument('--strict-pdf',action='store_true')
    a=ap.parse_args()
    check()
    if a.integrity_only: return
    if not __debug__: raise SystemExit('Do not disable assertions')
    if not (a.paper_only or a.python_only):
        if not (a.cache or a.packages): ap.error('Select --packages PATH, --cache or a non-Lean mode')
        run(PY+['replay.py','--lean-only']+(['--cache'] if a.cache else ['--packages',str(a.packages.resolve())]),FORMAL)
    if not (a.paper_only or a.lean_only):
        for line in (FORMAL/'requirements.txt').read_text().splitlines():
            name,expected=line.split('==')
            if version(name)!=expected: raise ValueError('Install '+line)
        run(PY+['replay.py','--experiments-only'], FORMAL)
        if (ROOT/'Checks/check_returns.py').is_file():
            run(PY+['Checks/check_returns.py'])
    if not (a.python_only or a.lean_only): paper(a.strict_pdf)
    check()
if __name__=='__main__':
    main()