#!/usr/bin/env python3
"""Fail-closed per-item proof gate. Exact encoding review is distinct from kernel type checking."""
import argparse, hashlib, json, os, re, shutil, subprocess, sys, tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'.verification/v23824'; OUT.mkdir(parents=True,exist_ok=True)
ALLOWED={'propext','Classical.choice','Quot.sound'}
# These are candidate targets, not claims that the manuscript comparison is complete.
TARGETS={
 '3.2':('V23830Lemma32Goal','v23830_lemma32_candidate','all three masked private-coordinate conclusions on normalized cells; ambient dimension unrestricted; semantic review pending'),
 '9.1':('V116SparseMassGoal','v208_sparse_mass_candidate','existing sparse mass candidate; semantic correspondence pending'),
 '2.1':('V23829Lemma21Goal','v23829_lemma21_candidate','vector-valued local absolute estimate; semantic review pending'),
 '2.4':('V23829Lemma24Goal','v23829_lemma24_candidate','two outer reductions, not a proof of their premises'),
 '3.3':('V23829Lemma33Goal','v23829_lemma33_candidate','both nested projection estimates and empty product'),
 '3.1':('V228Lemma31Goal','v228_lemma31_candidate','finite attempt-generation encoding; both conclusions'),
 '4.8':('V23824Lemma48Goal','v23824_lemma48_candidate','normalized circle and interval; quantitative continuity'),
 '4.7':('V23824CoordinateInverseGoal',None,'open coordinate inverse goal; Malcev metric and equivalence remain open'),
 '8.6':('V23829Lemma86RealCorrectedGoal','v23829_lemma86_real_candidate','real cap and corrected endpoint inclusion; original printed statement not certified'),
 '8.5':('V23827Lemma85RealGoal','v23827_lemma85_real_candidate','arbitrary terminal labels and logarithmic harmonic bound; real cap via floor'),
 '1.1':('V41FullMainGoal','Theorem1_1_Proved','main gate; declaration currently absent'),
}
# No item is automatically awarded exact faithfulness by syntactic type checking.
# A separate reviewed source-to-PDF equivalence record must precede promotion.
def parse_axioms(log,name):
    m=re.search(r"'"+re.escape(name)+r"'\s+depends on axioms:\s*\[([^\]]*)\]",log)
    if m: return {x.strip() for x in m.group(1).split(',') if x.strip()}
    if re.search(r"'"+re.escape(name)+r"'\s+(?:does not depend on any axioms|has no axioms)",log): return set()
    return None

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--inventory-only',action='store_true')
    p.add_argument('--require-all',action='store_true')
    p.add_argument('--pdf',type=Path,help='Optional original PDF, checked against the recorded hash')
    a=p.parse_args()
    if a.pdf:
        assert hashlib.sha256(a.pdf.read_bytes()).hexdigest()=='24b584066ae76b2f28dc03d32a2b0a2cdc3b4f92e0e82f4a3d133f28ccc5a936','Manuscript hash mismatch'
    subprocess.run([sys.executable,'scripts/audit_v228_targets.py'],cwd=ROOT,check=True)
    inventory=json.loads((ROOT/'.verification/v228/target_inventory.json').read_text())
    rows=[]
    for old in inventory['items']:
        item=old['item']; target,proof,note=TARGETS.get(item,(None,None,'No independent exact-statement gate registered yet.'))
        rows.append(dict(item=item,target=target,proof=proof,note=note,kernel_candidate_passed=False,exact_statement_certified=False,status='unregistered' if target is None else 'not_run'))
    report=dict(items=rows,full_build_passed=False,exact_statement_certified=0,kernel_candidate_passed=0,external_inverse_formalized=False,paper_certified=False)
    def finish(code):
        report['kernel_candidate_passed']=sum(x['kernel_candidate_passed'] for x in rows)
        (OUT/'certification.json').write_text(json.dumps(report,indent=2)+'\n')
        print(json.dumps({k:v for k,v in report.items() if k!='items'},indent=2))
        return code
    if a.inventory_only:
        report['blocker']='Inventory only: no kernel execution'; return finish(3 if a.require_all else 0)
    os.environ['PATH']=str(Path.home()/'.elan/bin')+os.pathsep+os.environ.get('PATH','')
    if not shutil.which('lean') or not shutil.which('lake'):
        report['blocker']='Lean/Lake unavailable'; return finish(2)
    with (OUT/'build.log').open('w') as log:
        build=subprocess.run(['bash','verify.sh','build'],cwd=ROOT,stdout=log,stderr=subprocess.STDOUT)
    report['full_build_passed']=build.returncode==0
    if build.returncode:
        report['blocker']='Pinned full build failed; inspect build.log'; return finish(build.returncode)
    with tempfile.TemporaryDirectory() as d:
        for row in rows:
            if not row['target']: continue
            if not row['proof']:
                row['status']='open_proof'; continue
            item=row['item'].replace('.','_'); name='v23824Gate_'+item
            path=Path(d)/(name+'.lean')
            path.write_text(f"import OpenAI086\ntheorem {name} : OpenAI086.{row['target']} := OpenAI086.{row['proof']}\n#print axioms {name}\n")
            result=subprocess.run(['lake','env','lean',str(path)],cwd=ROOT,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            (OUT/(name+'.log')).write_text(result.stdout)
            ax=parse_axioms(result.stdout,name)
            row['axiom_audit']=None if ax is None else sorted(ax)
            row['kernel_candidate_passed']=result.returncode==0 and ax is not None and ax<=ALLOWED
            row['status']='candidate_kernel_passed' if row['kernel_candidate_passed'] else 'candidate_gate_failed'
    # A build and a type check never establish the semantic match to the PDF.
    if a.require_all: return finish(3)
    return finish(0 if all(x['kernel_candidate_passed'] for x in rows if x['proof']) else 3)
if __name__=='__main__': sys.exit(main())
