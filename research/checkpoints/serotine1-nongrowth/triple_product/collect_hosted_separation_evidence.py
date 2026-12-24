#!/usr/bin/env python3
"""Copy actual separator-gate evidence only; never create replay keys or traces."""
import hashlib
import json
import os
from pathlib import Path
import shutil

root = Path('.')
packet = root / 'research/checkpoints/serotine1-nongrowth/triple_product'
manifest = json.loads((packet / 'separation_candidate_inputs.json').read_text())
out = Path(os.environ['RUNNER_TEMP']) / 'r1-direct196-evidence'
out.mkdir(parents=True, exist_ok=True)
paths = list(manifest['files'])
modules = (list(manifest['source_pins']) + list(manifest['accepted_source_pins']) +
           manifest['upstream_existing_dependencies'])
for m in modules:
    rel = m.replace('.', '/')
    paths.append('lean/' + rel + '.lean')
    paths.extend('lean/.lake/build/lib/lean/' + rel + suffix
                 for suffix in ['.olean', '.olean.hash', '.ilean', '.ilean.hash', '.trace'])
    paths.extend('lean/.lake/build/ir/' + rel + suffix for suffix in ['.c', '.c.hash'])
paths += ['lean/.lake/kernel-replay-ok.json', 'lean/lean-toolchain', 'lean/lakefile.lean', 'lean/lakefile.toml',
          'lean/lake-manifest.json', 'tools/verify.py', 'tools/lean_source.py',
          '.github/workflows/research-r1-direct196-verify.yml']
paths += [str(packet / n) for n in [
    'canonical_candidate.zip', 'canonical_candidate_inputs.json', 'canonical_candidate_review.json',
    'spacer_candidate.zip', 'spacer_candidate_inputs.json', 'hosted_spacer_preflight.py',
    'collect_hosted_spacer_evidence.py', 'controls_candidate.zip', 'controls_candidate_inputs.json',
    'hosted_controls_preflight.py', 'collect_hosted_controls_evidence.py',
    'post_growth_second_controls_source.json', 'POST_GROWTH_SECOND_CONTROLS.md',
    'separation_candidate.zip', 'separation_candidate_inputs.json', 'hosted_separation_preflight.py',
    'collect_hosted_separation_evidence.py', 'research-r1-direct196-separation.yml.txt',
    'drafts/TripleProductSixSeparation.lean.txt']]
paths += [str(packet.parent / 'review' / n) for n in [
    'triple_product_six_separation_review.json', 'triple_product_six_separation_review.md']]
for prior_run in ['ci51655356793', 'ci51656861380']:
    paths += [str(packet / 'integration' / prior_run / n) for n in [
        'official-report.json', 'official-verifier.log', 'artifact-bindings.json',
        'accepted-module-bindings.json', 'ACCEPTANCE.json', 'hosted_run.json']]
items, missing = {}, []
for name in sorted(set(paths)):
    src = root / name
    if not src.is_file():
        missing.append(name)
        continue
    dest = out / name
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(src, dest)
    items[name] = {'bytes': dest.stat().st_size,
                   'sha256': hashlib.sha256(dest.read_bytes()).hexdigest()}
for name in ['r1-direct196-verification.json', 'r1-direct196-verification.log']:
    src = Path(os.environ['RUNNER_TEMP']) / name
    if src.is_file():
        shutil.copyfile(src, out / name)
        items[name] = {'bytes': src.stat().st_size, 'sha256': hashlib.sha256(src.read_bytes()).hexdigest()}
    else:
        missing.append(name)
(out / 'artifact-bindings.json').write_text(json.dumps({
    'source_commit': os.environ['GITHUB_SHA'], 'run_id': os.environ['GITHUB_RUN_ID'],
    'run_attempt': os.environ['GITHUB_RUN_ATTEMPT'], 'files': items, 'missing': missing,
    'scope': 'Actual copies only; theorem acceptance requires the original verifier report.'}, indent=2) + '\n')
print(json.dumps({'copied': len(items), 'missing': missing}))
