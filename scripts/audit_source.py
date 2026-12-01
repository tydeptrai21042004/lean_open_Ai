#!/usr/bin/env python3
"""Static source audit only; never grants proof certification."""
from pathlib import Path
import json, re, sys
root=Path(__file__).resolve().parents[1]
files=sorted(root.glob('OpenAI086/**/*.lean'))+[root/'OpenAI086.lean',root/'OpenAI086Whole.lean']
mods={'.'.join(p.relative_to(root).with_suffix('').parts):p for p in files}
# Strip nested Lean comments and strings for conservative token checks.
def strip(s):
    out=[];i=0;depth=0;string=False
    while i<len(s):
        c=s[i]; pair=s[i:i+2]
        if depth:
            if pair=='/-': depth+=1;i+=2;continue
            if pair=='-/': depth-=1;i+=2;continue
            out.append('\n' if c=='\n' else ' ');i+=1;continue
        if string:
            if c=='\\': i+=2;continue
            if c=='"': string=False
            out.append('\n' if c=='\n' else ' ');i+=1;continue
        if pair=='/-': depth=1;i+=2;continue
        if pair=='--':
            j=s.find('\n',i);i=len(s) if j<0 else j;continue
        if c=='"':string=True;out.append(' ');i+=1;continue
        out.append(c);i+=1
    return ''.join(out)
missing=[]; flags=[]; graph={}; decls=0
for m,p in mods.items():
    s=strip(p.read_text()); deps=[]
    for x in re.findall(r'^\s*(?:public\s+|private\s+)?import\s+([^\n]+)',s,re.M):
        for dep in x.split():
            if dep.startswith('OpenAI086'):
                if dep not in mods: missing.append((m,dep))
                else: deps.append(dep)
    graph[m]=deps
    decls+=len(re.findall(r'\b(?:theorem|lemma)\s+[\w\u0080-\uffff]',s))
    for n,line in enumerate(s.splitlines(),1):
        if re.search(r'(?<![\w.])(?:sorry|admit|sorryAx|axiom|unsafe)(?![\w])',line):flags.append((m,n,line.strip()))
vis=set(); active=set(); cycles=[]
def visit(m):
    if m in active:cycles.append(m);return
    if m in vis:return
    vis.add(m);active.add(m)
    for d in graph[m]:visit(d)
    active.remove(m)
visit('OpenAI086Whole')
cat=(root/'OpenAI086/PaperTargets/Catalog.lean').read_text().split('def mappedLeanFile',1)[1]
entries=re.findall(r'\|\s*\.result_(\d+_\d+)\s*=>\s*"([^"\n]+\.lean)"',cat)
bad=[(i,p) for i,p in entries if not (root/p).is_file()]
report={'lean_modules':len(mods),'theorem_lemma_tokens':decls,'catalog_items':len(entries),'catalog_missing_paths':bad,'missing_imports':missing,'unreachable_modules':sorted(set(mods)-vis),'cycles':cycles,'flagged_tokens':flags,'main_gate_declaration_present':any(re.search(r'\btheorem\s+Theorem1_1_Proved\b',strip(p.read_text())) for p in files),'kernel_verified':False,'paper_certified':False}
print(json.dumps(report,indent=2,ensure_ascii=False))
if missing or bad or cycles or flags or len(entries)!=59 or len(set(i for i,p in entries))!=59 or set(mods)-vis:sys.exit(1)
