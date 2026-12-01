#!/usr/bin/env python3
"""Rerun all explicit #print axioms requests in a single fresh Lean process.
This checks the selected declarations, not completeness of the mathematics.
"""
import argparse, json, re, shutil, subprocess, tempfile, sys
from pathlib import Path
root = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--sections23', action='store_true', help='V234 focused Section 2–3 candidate audit')
args = parser.parse_args()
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
if args.sections23:
    selected = {
        'v229_lemma21_vector', 'v229_CN_regularized_spec', 'v229_uniform_local_iff',
        'v229_normalized_implies_uniform', 'v229_uniform_implies_main',
        'v228_lemma31_candidate', 'Native.paper_cell_lemma32',
        'v230_masked_synthesis', 'v230_masked_memLp', 'v230_masked_projection_bound',
        'v230_masked_refit_unique', 'v230_masked_scalar_moment', 'v230_lemma33',
        'v212_subtree_birth_compression', 'v231_compression_constant_mono',
        'v231_integrated_birth_compression', 'v233_atomic_birth_compression',
        'v233_polar_birth_compression', 'v2331_partition_birth_compression',
        'v2331_atomic_row_limit', 'v2331_positive_measure_birth_compression', 'v232_sup_height_bins',
        'v232_vector_tail_characterization', 'v232_scalar_interval_cover'
    }
    names = {'OpenAI086.' + n for n in selected}
    unqualified = []
    prefix = 'v234_sections23'
else:
    prefix = 'requested_axioms'
report = {'scope': prefix, 'paper_certified':False, 'requested':len(names),'unqualified':unqualified,'verified':False, 'executed':False, 'unexpected':{},'missing':[]}
out = root/'.verification'; out.mkdir(exist_ok=True)
def finish(code):
    (out/(prefix+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2)); sys.exit(code)
if not shutil.which('lake') or not shutil.which('lean'):
    report['blocker']='Lean/Lake not installed'; finish(2)
with tempfile.TemporaryDirectory() as tmp:
    p = Path(tmp)/'Audit.lean'
    checks = ''
    if args.sections23:
        checks = """
namespace V234Audit
open OpenAI086
example (c0 C0 : ℝ) (hc : 0 < c0) : V228Lemma21VectorGoal c0 C0 :=
  v229_lemma21_vector c0 C0 hc
example : V228Lemma31Goal := v228_lemma31_candidate
example (c0 C0 : ℝ) (hc : 0 < c0)
    (h : V41NormalizedAbsorptionGoal c0 C0) : V229UniformLocalEstimate c0 C0 :=
  v229_normalized_implies_uniform c0 C0 hc h
example (h : V229UniformLocalEstimate (1/6) OpenAI086.Native.v106RegularConstant) :
    V41FullMainGoal := v229_uniform_implies_main h
end V234Audit
"""
    p.write_text('import OpenAI086\n'+checks+''.join('#print axioms '+n+'\n' for n in sorted(names)))
    run = subprocess.run(['lake','env','lean',str(p)],cwd=root,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    log=run.stdout; (out/(prefix+'.log')).write_text(log)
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
