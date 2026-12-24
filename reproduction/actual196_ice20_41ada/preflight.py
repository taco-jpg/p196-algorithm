"""Check exact runtime/source/proof gates without creating a SAT instance."""
from pathlib import Path
import argparse, datetime, hashlib, importlib.metadata, importlib.util, json, platform, sys

DRIVER_SHA = '6a3f0a65518b8242c6c7776c90cb5b590385d9ec66927bded842183b7b38e2b4'
INPUT_SHA = '1fc40e14e155dc7d30a359f3418862c882d5b8c8c1bbc33e1a696509e0413fcb'
CACHE_SHA = '7e01946f23d57e23f6265bfb97da3e6196820d4b00507368b420868cb1dff0c2'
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
    driver_path = root / 'dfa196_search/run_warm_ice_monitor_buffered.py'
    require(sha(driver_path.read_bytes()) == DRIVER_SHA == manifest['driver_sha256'], 'Driver changed')
    sys.path.insert(0, str(driver_path.parent))
    spec = importlib.util.spec_from_file_location('p196_actions_pinned_driver', driver_path)
    driver = importlib.util.module_from_spec(spec); spec.loader.exec_module(driver)
    sources = driver.source_manifest()
    proof = driver.prefix_exclusion.check_core_gate(root)
    require(sha((root / 'defect_research/actual196_after_cached3_samples.json').read_bytes()) == INPUT_SHA,
            'Continuation input differs')
    require(sha((root / 'defect_research/unknown120_probe_cache.json').read_bytes()) == CACHE_SHA,
            'Bounded-probe cache differs')
    require(not any(name.startswith(('pysat', 'pysolvers', 'z3')) for name in sys.modules),
            'Preflight imported a solver module')
    receipt = dict(status='PASS_EXACT_PORTABILITY_PREFLIGHT',
        created_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
        manifest_sha256=sha(manifest_raw), python=sys.version, platform=platform.platform(),
        driver_sha256=DRIVER_SHA, sources=sources, reused_conditional_lemma_gate=proof,
        input_sha256=INPUT_SHA, cache_sha256=CACHE_SHA, retained_native_refinements=346,
        native_state_restored=False, solver_started=False, lean_started=False,
        scope='Existing proof/source identity only; no new Lean replay or P196 result.')
    output = args.receipt or root / 'actions_preflight.json'
    with output.open('x') as handle:
        json.dump(receipt, handle, indent=2); handle.write('\n')
    print(json.dumps(dict(status=receipt['status'], receipt=str(output)), indent=2))

if __name__ == '__main__': main()
