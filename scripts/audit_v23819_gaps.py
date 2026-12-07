#!/usr/bin/env python3
"""Check review coverage and evidence links, never certify mathematical proofs."""
import json, re, subprocess, sys
from pathlib import Path
ROOT = Path(__file__).resolve().parents[1]
subprocess.run([sys.executable, str(ROOT/'scripts/audit_v228_targets.py')], cwd=ROOT, check=True)
prior = json.loads((ROOT/'.verification/v228/target_inventory.json').read_text())
review = json.loads((ROOT/'V23819_GAP_REVIEW.json').read_text())
old = {x['item'] for x in prior['items'] if x['classification'] not in ('finite_proxy_catalog', 'source_mapping_unreviewed')}
new = set()
for row in review['items']:
    item = row['item']
    assert item not in new and item not in old, item
    new.add(item)
    src = (ROOT/row['component_source']).read_text()
    assert re.search(r'^\s*(?:(?:noncomputable|private|protected)\s+)*(?:theorem|lemma)\s+'+re.escape(row['component_declaration'])+r'\b', src, re.M), item
    assert row['remaining_obligation'] and row['manuscript_page'] > 0, item
    assert not row['exact_statement_certified'] and not row['kernel_certified'], item
assert len(old) == 21 and len(new) == 38
assert old | new == {x['item'] for x in prior['items']}
result = {'mapped_items': 59, 'prior_classifications': len(old), 'new_statement_gap_reviews': len(new), 'total_inventory_reviewed': len(old|new), 'unreviewed_inventory_items': 0, 'exact_statement_certified': 0, 'kernel_certified': 0, 'paper_certified': False}
print(json.dumps(result, indent=2))
(ROOT/'.verification/v228/v23819_review_summary.json').write_text(json.dumps(result, indent=2)+'\n')
