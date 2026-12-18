"""Check the distributed artifacts and, optionally, the Lean proof."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
LEAN = ROOT / 'lean'
TARGET = 'Conjectures.ArxivProblems.RainbowDiamond'


def require(condition, message):
    if not condition:
        raise SystemExit('FAIL: ' + message)


def check_files():
    names = set()
    for line in (ROOT / 'SHA256SUMS').read_text('utf-8').splitlines():
        sha, name = line.split('  ', 1)
        path = (ROOT / name).resolve()
        require(ROOT in path.parents and path.is_file() and name not in names, name)
        require(hashlib.sha256(path.read_bytes()).hexdigest() == sha, name)
        names.add(name)
    record = json.loads((ROOT / 'supplement/lean-manifest.json').read_text('utf-8'))
    proof = {p.relative_to(ROOT).as_posix() for p in (LEAN / 'Conjectures').rglob('*.lean')}
    rows = record['manifest']
    require(len(proof) == len(rows) == 17 and proof == {r['path'] for r in rows},
            'unexpected Lean module list')
    require(proof <= names, 'incomplete checksums')
    for row in rows:
        data = (ROOT / row['path']).read_bytes()
        require(len(data) == row['bytes'] and hashlib.sha256(data).hexdigest() == row['sha256'],
                'Lean manifest mismatch for ' + row['path'])
    print(f'PASS: {len(names)} files and 17 original Lean source digests', flush=True)


def check_counts():
    result = subprocess.run([sys.executable, '-I', '-B', 'supplement/verify.py'],
                            cwd=ROOT, stdout=subprocess.PIPE, text=True, check=True)
    print(result.stdout, end='', flush=True)
    expected = (ROOT / 'supplement/verification.txt').read_text('utf-8')
    require(result.stdout.splitlines() == expected.splitlines(), 'verification transcript differs')


def check_lean(fetch_cache):
    env = os.environ.copy()
    env.setdefault('LEAN_NUM_THREADS', '1')
    if fetch_cache:
        modules = sorted({m for f in (LEAN / 'Conjectures').rglob('*.lean')
                          for m in re.findall(r'^import (Mathlib[.\w]+)', f.read_text('utf-8'), re.M)})
        require(bool(modules), 'missing Mathlib imports')
        subprocess.run(['lake', 'exe', 'cache', 'get', *modules], cwd=LEAN, env=env, check=True)
    subprocess.run(['lake', 'build', TARGET], cwd=LEAN, env=env, check=True)
    call = ['lake', 'env', 'lean', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
            'Check.lean']
    result = subprocess.run(call, cwd=LEAN, env=env, check=True,
                            stdout=subprocess.PIPE, encoding='utf-8')
    print(result.stdout, end='')
    match = re.search(re.escape(TARGET) + r"'?\s+depends on axioms:\s*\[([^\]]+)\]",
                      result.stdout)
    require(match is not None, 'no axiom report for ' + TARGET)
    axioms = {x.strip() for x in match.group(1).split(',')}
    require(axioms == {'propext', 'Classical.choice', 'Quot.sound'}, 'unexpected axioms')
    print('PASS: Lean theorem and standard axioms')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', action='store_true', help='also run Lake and check theorem axioms')
    parser.add_argument('--fetch-cache', action='store_true',
                        help='fetch cached Mathlib imports before the Lean check')
    args = parser.parse_args()
    if args.fetch_cache and not args.lean:
        parser.error('--fetch-cache requires --lean')
    check_files()
    check_counts()
    if args.lean:
        check_lean(args.fetch_cache)
