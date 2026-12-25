"""Check exact runtime/source/proof gates without creating a SAT instance."""
from pathlib import Path
import argparse, datetime, hashlib, importlib.metadata, importlib.util, json, platform, sys

DRIVER_SHA = 'a3b19afa5539a30a0423c612dec39643eff1726bb228d07820ade87e68b7fab0'
INPUT_SHA = '2e1c52854d1b51219c3d731efc3bc835ac20eecef5ef797794ba0848ef1b47c8'
CACHE_SHA = 'e6534f4f8e7cbb8b4a21f02caabc968f85820f052dddcacfb4823a6671219aaf'
def sha(data): return hashlib.sha256(data).hexdigest()
def require(ok, message):
    if not ok: raise ValueError(message)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', required=True, type=Path)
    parser.add_argument('--receipt', type=Path)
    args = parser.parse_args()
    package = Path(__file__).resolve().parent
    manifest_raw = (package / 'manifest.json').read_bytes()
    manifest = json.loads(manifest_raw)
    root = args.root.resolve()
    require(str(root) == manifest['required_workspace_root'] == '/workspace/scratch/41adaf5a294f',
            'Absolute proof-receipt paths were not restored')
    require(sys.version_info[:2] == (3, 12) and platform.machine() == 'x86_64',
            'Wrong pinned wheel interpreter or architecture')
    for row in manifest['files']:
        raw = (root / row['path']).read_bytes()
        require(len(raw) == row['bytes'] and sha(raw) == row['sha256'], 'Restored source/evidence differs')
    runtime = root / 'dfa196_search/runtime'
    sys.path.insert(0, str(runtime))
    require(importlib.metadata.version('python-sat') == '1.8.dev24', 'Wrong SAT package version')
    for row in manifest['runtime_file_pins']:
        raw = (runtime / row['path']).read_bytes()
        require(len(raw) == row['bytes'] and sha(raw) == row['sha256'], 'Installed runtime bytes differ')
    driver_path = root / 'dfa196_search/run_warm_ice_monitor_continuation.py'
    require(sha(driver_path.read_bytes()) == DRIVER_SHA == manifest['driver_sha256'], 'Driver changed')
    sys.path.insert(0, str(driver_path.parent))
    spec = importlib.util.spec_from_file_location('p196_actions_pinned_driver', driver_path)
    driver = importlib.util.module_from_spec(spec); spec.loader.exec_module(driver)
    sources = driver.source_manifest()
    proof = driver.prefix_exclusion.check_core_gate(root)
    require(sha((root / 'native_artifact_recovery/continuation/actual196_after_actions4589_short19_samples.json').read_bytes()) == INPUT_SHA,
            'Continuation input differs')
    require(sha((root / 'native_artifact_recovery/continuation/actual196_after_actions4589_probe_cache.json').read_bytes()) == CACHE_SHA,
            'Bounded-probe cache differs')
    require(not any(name.startswith(('pysat', 'pysolvers', 'z3')) for name in sys.modules),
            'Preflight imported a solver module')
    receipt = dict(status='PASS_EXACT_PORTABILITY_PREFLIGHT',
        created_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
        manifest_sha256=sha(manifest_raw), python=sys.version, platform=platform.platform(),
        driver_sha256=DRIVER_SHA, sources=sources, reused_conditional_lemma_gate=proof,
        input_sha256=INPUT_SHA, cache_sha256=CACHE_SHA, retained_native_refinements=4935,
        native_state_restored=False, solver_started=False, lean_started=False,
        scope='Existing proof/source identity only; no new Lean replay or P196 result.')
    output = args.receipt or root / 'actions_preflight.json'
    with output.open('x') as handle:
        json.dump(receipt, handle, indent=2); handle.write('\n')
    print(json.dumps(dict(status=receipt['status'], receipt=str(output)), indent=2))

if __name__ == '__main__': main()
