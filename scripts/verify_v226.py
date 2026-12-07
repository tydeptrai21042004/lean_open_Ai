#!/usr/bin/env python3
"""V226 baseline gate. No mathematical certification is inferred from static tests."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / '.verification' / 'v226'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bootstrap', action='store_true',
                        help='Install Elan if absent, then install the pinned toolchain')
    parser.add_argument('--require-main', action='store_true',
                        help='After baseline build, require the unconditional main theorem gate')
    parser.add_argument('--build-only', action='store_true',
                        help='Prioritize actual Lean build and requested axiom audit; skip model regressions. Does not certify baseline or paper.')
    args = parser.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env['PATH'] = str(Path.home() / '.elan' / 'bin') + os.pathsep + env.get('PATH', '')
    report = {'stages': {}, 'baseline_verified': False, 'paper_certified': False,
              'main_theorem_verified': False, 'build_only': args.build_only, 'kernel_build_passed': False}

    def save():
        (OUT / 'report.json').write_text(json.dumps(report, indent=2) + '\n')

    def stage(name, command):
        log = OUT / (name + '.log')
        print(f'\n=== {name} ===', flush=True)
        with log.open('w') as stream:
            try:
                with subprocess.Popen(command, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                                      stderr=subprocess.STDOUT, text=True, errors='replace') as proc:
                    for line in proc.stdout:
                        stream.write(line)
                        print(line, end='', flush=True)
                    code = proc.wait()
            except OSError as exc:
                stream.write(str(exc) + '\n')
                print(exc, file=sys.stderr)
                code = 127
        report['stages'][name] = {'exit_code': code, 'log': str(log.relative_to(ROOT))}
        save()
        return code

    def stop(code, action):
        report['next_action'] = action
        save()
        print(json.dumps(report, indent=2), flush=True)
        return code

    def has(name):
        return shutil.which(name, path=env['PATH']) is not None

    # Remove stale logs so an interrupted/repeated run cannot be confused with a pass.
    for old in OUT.glob('*.log'):
        old.unlink()
    save()
    for name, cmd in [('source_audit', [sys.executable, 'scripts/audit_source.py']),
                      ('v225_models', [sys.executable, 'scripts/test_v225_models.py']),
                      ('v227_models', [sys.executable, 'scripts/test_v227_models.py']),
                      ('v228_targets', [sys.executable, 'scripts/audit_v228_targets.py']),
                      ('v232_terminal', [sys.executable, 'scripts/test_v232_terminal.py']),
                      ('v233_atomic', [sys.executable, 'scripts/test_v233_atomic.py']),
                      ('v235_models', [sys.executable, 'scripts/test_v235_models.py']),
                      ('v236_models', [sys.executable, 'scripts/test_v236_models.py']),
                      ('v2361_models', [sys.executable, 'scripts/test_v2361_models.py']),
                      ('v2364_models', [sys.executable, 'scripts/test_v2364_models.py']),
                      ('v2367_models', [sys.executable, 'scripts/test_v2367_models.py']),
                      ('v23681_models', [sys.executable, 'scripts/test_v23681_models.py']),
                      ('v2369_models', [sys.executable, 'scripts/test_v2369_models.py']),
                      ('v23610_models', [sys.executable, 'scripts/test_v23610_models.py']),
                      ('v23612_models', [sys.executable, 'scripts/test_v23612_models.py']),
                      ('v23614_models', [sys.executable, 'scripts/test_v23614_models.py']),
                      ('v23616_models', [sys.executable, 'scripts/test_v23616_models.py']),
                      ('v23619_models', [sys.executable, 'scripts/test_v23619_models.py']),
                      ('v23620_models', [sys.executable, 'scripts/test_v23620_models.py']),
                      ('v23834_models', [sys.executable, 'scripts/test_v23834_models.py']),
                      ('v23857_models', [sys.executable, 'scripts/test_v23857_models.py']),
                      ('v23889_models', [sys.executable, 'scripts/test_v23889_models.py']),
                      ('v2381011_models', [sys.executable, 'scripts/test_v2381011_models.py']),
                      ('v2381314_models', [sys.executable, 'scripts/test_v2381314_models.py']),
                      ('v2381516_models', [sys.executable, 'scripts/test_v2381516_models.py']),
                      ('v23817_models', [sys.executable, 'scripts/test_v23817_models.py']),
                      ('v23818_models', [sys.executable, 'scripts/test_v23818_models.py']),
                      ('v23819_gaps', [sys.executable, 'scripts/audit_v23819_gaps.py']),
                      ('v23820_models', [sys.executable, 'scripts/test_v23820_models.py']),
                      ('v23821_models', [sys.executable, 'scripts/test_v23821_models.py']),
                      ('v23822_models', [sys.executable, 'scripts/test_v23822_models.py']),
                      ('v23823_models', [sys.executable, 'scripts/test_v23823_models.py']),
                      ('v23824_models', [sys.executable, 'scripts/test_v23824_models.py']),
                      ('v23825_models', [sys.executable, 'scripts/test_v23825_models.py']),
                      ('v23826_models', [sys.executable, 'scripts/test_v23826_models.py']),
                      ('v23827_models', [sys.executable, 'scripts/test_v23827_models.py']),
                      ('v23828_models', [sys.executable, 'scripts/test_v23828_models.py']),
                      ('v23829_models', [sys.executable, 'scripts/test_v23829_models.py']),
                      ('v23830_models', [sys.executable, 'scripts/test_v23830_models.py']),
                      ('v23831_models', [sys.executable, 'scripts/test_v23831_models.py']),
                      ('v23832_models', [sys.executable, 'scripts/test_v23832_models.py']),
                      ('v23833_models', [sys.executable, 'scripts/test_v23833_models.py']),
                      ('v23834_hull_models', [sys.executable, 'scripts/test_v23834_hull_models.py']),
                      ('v23835_stacks_models', [sys.executable, 'scripts/test_v23835_stacks_models.py']),
                      ('v23836_sign_models', [sys.executable, 'scripts/test_v23836_sign_models.py']),
                      ('v23837_moments_models', [sys.executable, 'scripts/test_v23837_moments_models.py']),
                      ('v23838_spatial_models', [sys.executable, 'scripts/test_v23838_spatial_models.py'])]:
        if args.build_only and name not in ('source_audit', 'v228_targets', 'v23819_gaps'):
            continue
        if stage(name, cmd):
            return stop(1, f'Repair {name} before compiling.')
    if args.bootstrap:
        if not has('elan') and not (has('lean') and has('lake')):
            installer = OUT / 'elan-init.sh'
            if stage('download_elan', ['curl', '--fail', '--location', '--retry', '2',
                       '--connect-timeout', '15', '--output', str(installer),
                       'https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh']):
                return stop(2, 'Enable network access to GitHub or provide a preinstalled pinned toolchain.')
            if stage('install_elan', ['sh', str(installer), '-y', '--default-toolchain', 'none']):
                return stop(2, 'Repair the Elan installation.')
        if has('elan'):
            pin = (ROOT / 'lean-toolchain').read_text().strip()
            if stage('install_toolchain', ['elan', 'toolchain', 'install', pin]):
                return stop(2, 'Install the exact pinned Lean toolchain; do not change the pin.')
    if not (has('lean') and has('lake')):
        return stop(2, 'Lean/Lake missing: run with --bootstrap in a network-enabled environment.')
    rc = stage('build', ['bash', 'verify.sh', 'build'])
    if rc:
        lines = (OUT / 'build.log').read_text(errors='replace').splitlines()
        # Keep the first compiler diagnostic with surrounding context, not a guess at its cause.
        match = next((i for i, line in enumerate(lines)
                      if re.search(r'(?:^|\s)error:\s|\.lean:\d+:\d+:\s*error', line, re.I)), None)
        if match is not None:
            report['first_reported_compiler_diagnostic'] = '\n'.join(lines[max(0, match-3):match+12])
        return stop(rc, 'Inspect build.log; repair the first reported failure and rerun. Do not advance V226.')
    report['kernel_build_passed'] = True
    save()
    rc = stage('requested_axioms', [sys.executable, 'scripts/audit_requested_axioms.py'])
    if rc:
        return stop(rc, 'Repair the requested-declaration axiom audit; do not advance V226.')
    report['baseline_verified'] = not args.build_only
    rc = stage('v234_sections23', [sys.executable, 'scripts/audit_requested_axioms.py', '--sections23'])
    if rc:
        return stop(rc, 'Inspect V234 candidate audit; no Section 2–3 certification is claimed.')
    report['sections23_candidate_audit_passed'] = True
    if args.require_main:
        rc = stage('main_gate', ['bash', 'verify.sh', 'verify'])
        if rc:
            return stop(rc, 'Main theorem gate failed. The source build does not certify the paper.')
        report['main_theorem_verified'] = True
        return stop(0, 'Main theorem gate passed. Full-paper statement-by-statement certification remains separate.')
    if args.build_only:
        return stop(0, 'Kernel build and requested-declaration audits passed; model regressions skipped and paper not certified.')
    return stop(0, 'Baseline and requested-declaration audit passed. Review the V227 errata obligations; the paper is not certified.')


if __name__ == '__main__':
    sys.exit(main())
