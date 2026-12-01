#!/usr/bin/env python3
"""V228 inventory: static existence, never statement equivalence or proof certification."""
from pathlib import Path
import json
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
CATALOG = ROOT / 'OpenAI086/PaperTargets/Catalog.lean'
# The list contains only individually reviewed target candidates and proof links.
# Unreviewed items are NOT called missing proofs: they may have other partial
# developments elsewhere. A source path is never an exact-statement certificate.
REVIEWED = {
    '1_1': ('analytic_target_candidate', ['V41FullMainGoal'], []),
    '2_1': ('proof_candidate_linked_to_target', ['V228Lemma21VectorGoal'], ['v229_lemma21_vector']),
    '2_2': ('equivalent_analytic_targets_candidate', ['V41UniformLocalGoal', 'V229UniformLocalEstimate'], ['v229_uniform_local_iff', 'v229_CN_regularized_spec']),
    '2_3': ('conditional_absorption_and_terminal_regrouping_candidates', ['V41NormalizedAbsorptionGoal', 'V219ExpansionInput'], ['v219_normalized_of_expansion', 'v232_remainder_integrable', 'v232_terminal_integral_five', 'v232_terminal_cost_bound', 'v232_terminal_cost_tendsto', 'v225_actual_cutoff']),
    '2_4': ('reduction_candidate', ['V41UniformLocalGoal', 'V41NormalizedAbsorptionGoal', 'V41FullMainGoal'], ['v1081_full_main_of_uniform', 'v1081_full_main_of_normalized', 'v229_normalized_implies_uniform', 'v229_uniform_implies_main']),
    '3_1': ('proof_candidate_linked_to_target', ['V228Lemma31Goal'], ['v228_lemma31_candidate']),
    '3_2': ('active_mask_analytic_proof_candidates', [], ['v56_lemma32', 'paper_cell_lemma32', 'v230_masked_synthesis', 'v230_masked_projection_bound', 'v230_masked_refit_unique', 'v230_masked_scalar_moment']),
    '3_3': ('joint_analytic_proof_candidate', ['V43Lemma33Goal'], ['v230_lemma33', 'v22_submodule_prefix', 'v22_submodule_variation']),
    '3_4': ('birth_local_and_weighted_compression_candidates', [], ['v212_subtree_birth_compression', 'v231_compression_constant_mono', 'v231_integrated_birth_compression']),
    '3_5': ('paper_height_scalar_sup_vector_candidates', ['V41ScalarHeightGoal'], ['v114_scalar_height_bins', 'v232_scalar_interval_cover', 'v232_sup_height_bins', 'v36_sup_tail_characterization', 'v114_vector_bins', 'v114_vector_scales', 'v114_vector_tail', 'v232_vector_tail_characterization']),
    '4_1': ('concrete_definition_candidate', ['V228Chart', 'V228Chart.complexity', 'V228Chart.eval', 'V228Chart.bounded'], ['v228_chart_bound']),
    '4_7': ('abstract_external_interface_only', ['V200UniformLSSInput'], []),
    '8_5': ('finite_manuscript_target_candidate', ['V228Lemma85Goal', 'V228HarmonicGoal'], []),
    '8_6': ('corrected_finite_target_candidate', ['V228Lemma86CorrectedGoal'], ['v227_pre_primary_subset_current_radii']),
    '9_1': ('proof_candidate_linked_to_target', ['V116SparseMassGoal'], ['v208_sparse_mass_candidate']),
}

def main():
    catalog = CATALOG.read_text().split('def mappedLeanFile', 1)[1]
    entries = re.findall(r'\|\s*\.result_(\d+_\d+)\s*=>\s*"([^"\n]+\.lean)"', catalog)
    if len(entries) != 59 or len({k for k, _ in entries}) != 59:
        raise SystemExit('Unexpected catalog; expected exactly 59 unique numbered items.')
    sources = '\n'.join(p.read_text() for p in (ROOT / 'OpenAI086').rglob('*.lean'))
    decls = set(re.findall(r'^\s*(?:(?:noncomputable|private|protected)\s+)*(?:def|theorem|lemma|structure|abbrev)\s+([\w.]+)', sources, re.M))
    errors = []
    rows = []
    for k, mapped in entries:
        kind, targets, proofs = REVIEWED.get(k, ('finite_proxy_catalog' if '/PaperTargets/Section' in mapped else 'source_mapping_unreviewed', [], []))
        for name in targets + proofs:
            if name not in decls:
                errors.append(f'{k}: {name}: declaration not found')
        rows.append({'item': k.replace('_','.'), 'legacy_source': mapped, 'classification': kind, 'target_candidates': targets, 'proof_candidates': proofs, 'faithfulness_certified': False, 'kernel_certified': False})
    report = {'numbered_items': len(rows), 'individually_classified': len(REVIEWED), 'certified_items': 0,
              'unreviewed_items': len(rows)-len(REVIEWED), 'errors': errors, 'items': rows,
              'note': 'Static inventory only; zero certified by this audit does not assert that no theorem could compile.'}
    out = ROOT / '.verification' / 'v228'; out.mkdir(parents=True, exist_ok=True)
    (out / 'target_inventory.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k!='items'}, indent=2))
    return 1 if errors else 0

if __name__ == '__main__':
    sys.exit(main())
