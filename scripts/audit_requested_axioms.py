#!/usr/bin/env python3
"""Rerun all explicit #print axioms requests in a single fresh Lean process.
This checks the selected declarations, not completeness of the mathematics.
"""
import json, re, shutil, subprocess, tempfile, sys
from pathlib import Path
root = Path(__file__).resolve().parents[1]
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
request = re.compile(r'^\s*#print\s+axioms\s+([\w.\u0080-\uffff]+)\s*$', re.M)
paths = [root/'OpenAI086Whole.lean', root/'OpenAI086.lean', *sorted((root/'OpenAI086').rglob('*.lean'))]
# Most requests use fully qualified names. Keep other requests in a separate
# diagnostic list: it is unsafe to guess their namespace.
names = set(); unqualified = []
for p in paths:
    for n in request.findall(p.read_text()):
        if n.startswith('OpenAI086.'):
            names.add(n)
        else:
            unqualified.append({'file':str(p.relative_to(root)), 'name':n})
report = {'requested':len(names),'unqualified':unqualified,'verified':False, 'executed':False, 'unexpected':{},'missing':[]}
out = root/'.verification'; out.mkdir(exist_ok=True)
def finish(code):
    (out/'requested_axioms.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2)); sys.exit(code)
if not shutil.which('lake') or not shutil.which('lean'):
    report['blocker']='Lean/Lake not installed'; finish(2)
with tempfile.TemporaryDirectory() as tmp:
    p = Path(tmp)/'Audit.lean'
    p.write_text('import OpenAI086\n'+''.join('#print axioms '+n+'\n' for n in sorted(names)))
    run = subprocess.run(['lake','env','lean',str(p)],cwd=root,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    log=run.stdout; (out/'requested_axioms.log').write_text(log)
report['executed']=True
report['lean_exit_code']=run.returncode
for n in sorted(names):
    m=re.search(r"(?:'|\b)"+re.escape(n)+r"(?:'|\b)\s+depends on axioms:\s*\[([^\]]*)\]",log)
    if m:
        axioms={x.strip() for x in m.group(1).split(',') if x.strip()}
        extra=axioms-allowed
        if extra: report['unexpected'][n]=sorted(extra)
    elif not re.search(r"(?:'|\b)"+re.escape(n)+r"(?:'|\b)\s+(?:does not depend on any axioms|has no axioms)",log):
        report['missing'].append(n)
report['verified']=not (run.returncode or report['unexpected'] or report['missing'] or unqualified or not names)
finish(0 if report['verified'] else 3)
