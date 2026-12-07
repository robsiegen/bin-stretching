#!/usr/bin/env python3
"""Build the library and verify its checked results and allowed axioms."""

import argparse
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
CHECKS = ('Audit', 'CausalCheck', 'SimplificationCheck', 'CertificateCheck')
ALLOWED_AXIOMS = {'Classical.choice', 'Quot.sound', 'propext'}


def inspect_axioms(output, expected_count):
    groups = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output)
    count = len(groups) + len(re.findall(r'does not depend on any axioms', output))
    axioms = {name.strip() for group in groups for name in group.split(',') if name.strip()}
    unexpected = axioms - ALLOWED_AXIOMS
    if unexpected:
        raise ValueError('Unexpected axioms: ' + ', '.join(sorted(unexpected)))
    if count != expected_count or count == 0:
        raise ValueError(f'Expected {expected_count} axiom reports, received {count}.')
    return count, axioms


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--skip-build', action='store_true',
                        help='Use after a successful build, for example in CI.')
    args = parser.parse_args()
    if not args.skip_build:
        subprocess.run(['lake', '--no-cache', 'build'], cwd=ROOT, check=True)
    all_axioms = set()
    for name in CHECKS:
        source = ROOT / (name + '.lean')
        expected = len(re.findall(r'^#print axioms\s', source.read_text(encoding='utf-8-sig'), re.M))
        print(f'Checking {name}.lean ...', flush=True)
        result = subprocess.run(['lake', '--no-cache', 'env', 'lean', source.name],
                                cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                encoding='utf-8', errors='replace')
        if result.returncode:
            print(result.stdout)
            raise RuntimeError(f'{name}.lean failed with exit code {result.returncode}.')
        count, axioms = inspect_axioms(result.stdout, expected)
        all_axioms.update(axioms)
        print(f'  Passed: {count} axiom reports.')
    print('All checks passed. Reported axioms: ' + ', '.join(sorted(all_axioms)))


if __name__ == '__main__':
    try:
        main()
    except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError) as error:
        print(f'Verification failed: {error}', file=sys.stderr)
        sys.exit(1)
