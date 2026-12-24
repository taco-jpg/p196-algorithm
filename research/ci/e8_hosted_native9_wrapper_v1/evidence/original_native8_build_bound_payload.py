#!/usr/bin/env python3
"""Build a source-bound native8 publication payload from closed actual inputs."""
from pathlib import Path, PurePosixPath
import argparse, difflib, hashlib, json, re, shutil

ROOT = Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native')
WORK = ROOT / 'tooling/native8_publication_payload'
OLD = 'research/ci/e8_hosted_native7_wrapper_v1'
NEW = 'research/ci/e8_hosted_native8_wrapper_v1'
BASE_PLAN = 'e501e9c2e6fd3254ad67f4f535a2ca79d728c56c20da50cd8c118eca7dc2e1e5'
BASE_WORKFLOW = '0fc3306e4a733f81cdd6081b6c30d00a602f100160a4f7723361537f32f62159'
BASE_BUILDER = '610ecf2b276f068eaa74fcfe195ff44a906bea3d2098b02db57ef192295d4d84'
WRAPPER = '02b35588bd7552863663fe453be3188f9709e7e8d537fe63b2d6feec970772ef'
DELTA_HELPER = 'dd5e2dd17d8c143638f5835a2f5cf7b3b495991baa64918123296fd43cac3e03'
PARTS_HELPER = '17da400b5d573973b08b7256e81cc0333e278349555f21af288c84ba6367512d'
DELTA_SHA = '32586304c6cfec82112649fa429dfd9a5c2bfd97a35468d38682bfdd05219257'
DELTA_BYTES = 19444978
PACK_RECEIPT = 'de830861a16a5561899ef4b00d399f865182db3e6e5ac439702d8f5ad0a5d957'
DELTA_MANIFEST = '8f591234faa294e0dc2657ac6368ddb63cb7b2ef2f23deae623bfed790d6fc45'
PARTS_MANIFEST = 'a098cae9b9c5614947b6c05fb989956c718b3d7c3add0c64277ff61575fca6a8'

def sha(p):
    h = hashlib.sha256()
    with Path(p).open('rb') as f:
        for block in iter(lambda: f.read(1048576), b''):
            h.update(block)
    return h.hexdigest()

def relative(name):
    p = PurePosixPath(name)
    assert isinstance(name, str) and str(p) == name and name
    assert not p.is_absolute() and not any(x in ('', '.', '..') for x in p.parts)
    return name

def pinned(binding):
    p = Path(binding['path']).absolute()
    assert p == p.resolve() and p.is_file() and not p.is_symlink()
    assert type(binding['bytes']) is int and binding['bytes'] >= 0
    assert p.stat().st_size == binding['bytes'] and sha(p) == binding['sha256']
    return p

def writej(p, d):
    p.parent.mkdir(parents=True, exist_ok=True)
    assert not p.exists()
    p.write_text(json.dumps(d, indent=2, sort_keys=True) + '\n')

def copy(src, dest):
    assert src.is_file() and not src.is_symlink() and not dest.exists()
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(src, dest)
    assert src.stat().st_size == dest.stat().st_size and sha(src) == sha(dest)

def replace_exact(text, old, new, count=1):
    assert text.count(old) == count, old
    return text.replace(old, new)

def main():
    if not __debug__:
        raise RuntimeError('Python optimization is unsupported; assertions must remain enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bindings', required=True)
    parser.add_argument('--bindings-sha256', required=True)
    args = parser.parse_args()
    bp = Path(args.bindings).absolute()
    assert bp == bp.resolve() and bp.is_file() and not bp.is_symlink()
    assert sha(bp) == args.bindings_sha256
    spec = json.loads(bp.read_text())
    assert spec['schema'] == 'e8-native8-publication-bindings-v1'
    assert spec['binding_status'] == 'ACTUAL_INPUTS_FROZEN'
    assert sha(Path(__file__)) == spec['builder_sha256']
    base = Path(spec['baseline_root']).absolute()
    assert base == base.resolve() and base.is_dir() and not base.is_symlink()
    original_plan = base / OLD / 'wrapper_plan.json'
    original_workflow = base / '.github/workflows/research-e8-hosted-native7.yml'
    original_builder = base / OLD / 'evidence/build_bound_payload.py'
    assert sha(original_plan) == BASE_PLAN and sha(original_workflow) == BASE_WORKFLOW
    assert sha(original_builder) == BASE_BUILDER
    files = {relative(k): pinned(v) for k, v in spec['files'].items()}
    required = {
        'hosted_native_wrapper.py', 'intake_delta_content_transport.py',
        'reassemble_delta_parts.py', 'assets/native8_source.bundle',
        'assets/freeze_receipt.json', 'assets/changed_paths.json',
        'assets/intake282_delta_manifest.json', 'assets/delta_pack_receipt.json',
        'assets/intake282_delta_parts/PARTS.json'}
    assert required <= set(files)
    assert sha(files['hosted_native_wrapper.py']) == WRAPPER
    assert sha(files['intake_delta_content_transport.py']) == DELTA_HELPER
    assert sha(files['reassemble_delta_parts.py']) == PARTS_HELPER
    freeze = json.loads(files['assets/freeze_receipt.json'].read_text())
    assert freeze['status'] == 'SOURCE_FROZEN_PROOF_GATE_NOT_RUN'
    assert freeze['planned_run_label'] == 'e8-native-0008'
    assert freeze['reused_pairs'] == 282 and freeze['new_targets'] == 34
    plan_path = relative(freeze['source_plan_path'])
    assert plan_path == 'research/ci/e8_prefix_certificate_recovery/native8_source_pins.json'
    source_plan = ROOT / 'repo' / plan_path
    assert source_plan.is_file() and not source_plan.is_symlink()
    assert sha(source_plan) == freeze['source_plan_sha256']
    assert source_plan.stat().st_size == freeze['source_plan_bytes']
    pp = json.loads(source_plan.read_text())
    order = pp['target_order']
    assert len(order) == 34 and len(set(order)) == 34 and set(order) == set(pp['modules'])
    assert pp['native_input']['pairs'] == 282
    # D2 records preserve their original ABI: their interval is in the exact
    # module name, not a newly invented range field.
    d2_ranges = []
    for m in order[:32]:
        match = re.fullmatch(r'P196\.NeutralNineCap\.DepthTwoProduction\.Source([0-9]{6})Count([0-9]{6})', m)
        assert match and pp['modules'][m]['module'] == m
        start, count = map(int, match.groups())
        assert count > 0 and start + count <= 219488
        d2_ranges.append((start, count))
    assert sum(count for _, count in d2_ranges) == 8000
    assert all(a + n <= b for (a,n),(b,_) in zip(d2_ranges, d2_ranges[1:]))
    ranges = [pp['modules'][m]['range'] for m in order[32:]]
    assert all(x['kind'] == 'source' for x in ranges)
    assert [(x['depth'], x['start'], x['count']) for x in ranges] == [(3,64,256),(3,78708,256)]
    endpoint_counts = [len(pp['modules'][m]['endpoints']) for m in order]
    assert endpoint_counts == [1] * 34
    bundle = files['assets/native8_source.bundle']
    assert sha(bundle) == freeze['bundle_sha256'] and bundle.stat().st_size == freeze['bundle_bytes']
    assert freeze['bundle_base_commit'] == 'd788998ed6ac44d7ec5c3549ab48990e47ec417d'
    assert sha(files['assets/delta_pack_receipt.json']) == PACK_RECEIPT
    pack = json.loads(files['assets/delta_pack_receipt.json'].read_text())
    assert pack['status'] == 'EXACT_DELTA_CONTENT_TRANSPORT_PACK_PASS'
    assert pack['producer_sha256'] == DELTA_HELPER
    assert pack['accepted_input'] == pp['native_input']
    assert pack['proof_or_intake_invocations'] == 0
    assert pack['original_source_unchanged'] is True
    assert pack['original_receipts_rewritten'] is False and pack['base_archive_modified'] is False
    assert pack['delta_archive_bytes'] == DELTA_BYTES and pack['delta_archive_sha256'] == DELTA_SHA
    assert pack['delta_manifest_sha256'] == DELTA_MANIFEST
    assert sha(files['assets/intake282_delta_manifest.json']) == DELTA_MANIFEST
    assert files['assets/intake282_delta_manifest.json'].stat().st_size == pack['delta_manifest_bytes']
    parts_file = files['assets/intake282_delta_parts/PARTS.json']
    assert sha(parts_file) == PARTS_MANIFEST
    parts = json.loads(parts_file.read_text())
    assert parts['schema'] == 'e8-intake282-delta-opaque-parts-v1'
    assert parts['archive_bytes'] == DELTA_BYTES and parts['archive_sha256'] == DELTA_SHA
    assert parts['chunk_bytes'] == 4194304 and len(parts['parts']) == 5
    for i, b in enumerate(parts['parts']):
        assert b['index'] == i and b['path'] == f'part-{i:03d}.bin'
        assert b['bytes'] == min(4194304, DELTA_BYTES-i*4194304)
        part = files['assets/intake282_delta_parts/' + b['path']]
        assert part.stat().st_size == b['bytes'] and sha(part) == b['sha256']

    out = Path(spec['publication_root']).absolute()
    assert out == out.resolve() and out.is_relative_to(WORK) and out != WORK
    assert not out.exists()
    report_path = out.with_name(out.name + '.BOUND_PAYLOAD.json')
    assert not report_path.exists()
    reserved = {'wrapper_plan.json', 'README.md',
        'evidence/original_native7_wrapper_plan.json',
        'evidence/original_native7_workflow.yml',
        'evidence/original_native7_build_bound_payload.py',
        'evidence/build_bound_payload.py', 'evidence/bound_input.json',
        'evidence/workflow_delta.diff'}
    assert not (set(files) & reserved)
    for p in [*files.values(), original_plan, original_workflow, original_builder, bp, Path(__file__).resolve()]:
        assert not p.resolve().is_relative_to(out)
    out.mkdir(parents=True, exist_ok=False)
    prefix = out / NEW
    prefix.mkdir(parents=True)
    for dest, src in files.items():
        copy(src, prefix / dest)
    for src, dest in [
        (original_plan, 'evidence/original_native7_wrapper_plan.json'),
        (original_workflow, 'evidence/original_native7_workflow.yml'),
        (original_builder, 'evidence/original_native7_build_bound_payload.py'),
        (Path(__file__).resolve(), 'evidence/build_bound_payload.py'),
        (bp, 'evidence/bound_input.json')]:
        copy(src, prefix / dest)

    baseline = json.loads(original_plan.read_text())
    plan = json.loads(original_plan.read_text())
    assert baseline['schema'] == 'e8-hosted-native7-wrapper-plan-v1'
    assert baseline['binding_status'] == 'FROZEN_READY'
    plan['schema'] = 'e8-hosted-native8-wrapper-plan-v1'
    plan['branch'] = 'research/e8-hosted-native8'
    plan['workflow_path'] = '.github/workflows/research-e8-hosted-native8.yml'
    plan['accepted_input'] = pp['native_input']
    helpers = plan['helpers']
    # Existing helper paths are already full repository-relative paths.
    # Preserve the original prefix6 base helpers; update only these two.
    def new_binding(rel):
        p = prefix / rel
        return {'path':NEW + '/' + rel, 'bytes':p.stat().st_size, 'sha256':sha(p)}
    helpers['content_transport'] = new_binding('intake_delta_content_transport.py')
    helpers['delta_parts_reconstruction'] = new_binding('reassemble_delta_parts.py')
    for key in baseline['helpers']:
        if key not in ('content_transport', 'delta_parts_reconstruction'):
            assert helpers[key] == baseline['helpers'][key]
            relative(helpers[key]['path'])
    plan['wrapper'] = new_binding('hosted_native_wrapper.py')
    t = plan['intake_transport']
    assert pack['base_archive']['bytes'] == t['archive']['bytes']
    assert pack['base_archive']['sha256'] == t['archive']['sha256']
    assert pack['base_archive']['manifest_sha256'] == t['manifest_sha256']
    for key in ('archive', 'parts_manifest', 'inventory', 'manifest_sha256',
                'base_inventory_counts_preserved_as_history'):
        assert t[key] == baseline['intake_transport'][key]
    t['delta_archive'] = {'path':NEW+'/assets/intake282_delta_content.zip',
        'bytes':pack['delta_archive_bytes'], 'sha256':pack['delta_archive_sha256']}
    t['delta_manifest_sha256'] = pack['delta_manifest_sha256']
    t['delta_parts_manifest'] = new_binding('assets/intake282_delta_parts/PARTS.json')
    for target, source in [
        ('restored_directories','directories'), ('restored_files','files'),
        ('restored_file_bytes','restored_file_bytes'), ('unique_objects','unique_objects'),
        ('delta_content_bytes','delta_content_bytes'), ('delta_objects','delta_objects'),
        ('reused_base_objects','reused_base_objects')]:
        assert type(pack[source]) is int and pack[source] >= 0
        t[target] = pack[source]
    proof = plan['proof']
    proof.update(accepted_input_pairs=282, endpoint_count=sum(endpoint_counts),
        endpoint_counts=endpoint_counts, plan_bytes=freeze['source_plan_bytes'],
        plan_path=plan_path, plan_sha256=freeze['source_plan_sha256'],
        source_commit=freeze['source_commit'], source_tree=freeze['source_tree'],
        target_count=34, target_order=order)
    proof['source_bundle'] = new_binding('assets/native8_source.bundle')
    changed_proof = {'accepted_input_pairs','endpoint_count','endpoint_counts',
        'plan_bytes','plan_path','plan_sha256','source_commit','source_tree',
        'target_count','target_order','source_bundle'}
    for key in baseline['proof']:
        if key not in changed_proof:
            assert proof[key] == baseline['proof'][key]
    assert plan['runtime_artifact'] == baseline['runtime_artifact']
    assert plan['limits'] == baseline['limits']
    plan['scope']['delta_archive_preserves_actual_recovered_receipt'] = True
    plan['scope']['historical_lost_receipt_reconstructed'] = False
    plan['scope']['P196_verdict'] = 'UNDECIDED'
    writej(prefix / 'wrapper_plan.json', plan)
    plan_sha = sha(prefix / 'wrapper_plan.json')

    workflow = original_workflow.read_text()
    replacements = [
        ('native7', 'native8', 26),
        ('intake249', 'intake282', 2),
        ('accepted249', 'accepted282', 2),
        ('original249', 'original282', 3),
        ('Thirty-three', 'Thirty-four', 1),
        (BASE_PLAN, plan_sha, 1),
        (baseline['intake_transport']['delta_parts_manifest']['sha256'],
            PARTS_MANIFEST, 1)]
    for old, new, count in replacements:
        workflow = replace_exact(workflow, old, new, count)
    inverse = workflow
    for old, new, count in reversed(replacements):
        inverse = replace_exact(inverse, new, old, count)
    assert inverse == original_workflow.read_text()
    workflow_path = out / plan['workflow_path']
    workflow_path.parent.mkdir(parents=True, exist_ok=True)
    assert not workflow_path.exists()
    workflow_path.write_text(workflow)
    diff = ''.join(difflib.unified_diff(
        original_workflow.read_text().splitlines(keepends=True),
        workflow.splitlines(keepends=True),
        fromfile='.github/workflows/research-e8-hosted-native7.yml',
        tofile=plan['workflow_path']))
    (prefix / 'evidence/workflow_delta.diff').write_text(diff)
    (prefix / 'README.md').write_text(
        '# E8 native8 exact continuation payload\n\n'
        'Status: SOURCE_FROZEN_PROOF_GATE_NOT_RUN. This payload binds the actual '
        '282-pair metadata intake, its closed source freeze 和 34 new targets: '
        '32 depth-two source leaves covering 8000 indices 和 two depth-three '
        'source leaves covering 512 indices. The new targets have no acceptance '
        'claim before the actual gate.\n\n'
        'The original 243-pair base archive 和 its prefix6 helpers remain exact. '
        'Five opaque parts reconstruct the actual 19,444,978-byte delta ZIP, '
        'whose whole SHA256 is 32586304c6cfec82112649fa429dfd9a5c2bfd97a35468d38682bfdd05219257. '
        'The unchanged delta transporter must restore the full accepted282 tree; '
        'the original b00 intake checks remain mandatory before the unchanged '
        'b9fc strict build, same-object replay 和 axiom audit.\n\n'
        'Original runtime pins, branch/first-attempt controls, limits, failure '
        'retention 和 artifact uploads are preserved. The builder creates only '
        'this fresh publication tree; it invokes no helper, intake, compiler, '
        'checker, proof, predicate, graph query, Git mutation or workflow. '
        'P196 remains undecided.\n')
    inventory = []
    for path in sorted(out.rglob('*')):
        if path.is_file():
            assert not path.is_symlink()
            inventory.append({'path':str(path.relative_to(out)),
                'bytes':path.stat().st_size, 'sha256':sha(path)})
    # Recheck closed input bytes after copying and rendering.
    for dest, binding in spec['files'].items():
        src = pinned(binding)
        assert sha(prefix / dest) == sha(src)
    assert sha(source_plan) == freeze['source_plan_sha256']
    assert sha(original_plan) == BASE_PLAN and sha(original_workflow) == BASE_WORKFLOW
    assert sha(original_builder) == BASE_BUILDER and sha(bp) == args.bindings_sha256
    writej(report_path, {
        'schema':'e8-native8-bound-publication-payload-v1',
        'status':'SOURCE_PAYLOAD_BOUND_NO_PROOF_EXECUTION',
        'builder_sha256':sha(Path(__file__)),
        'bindings_sha256':args.bindings_sha256,
        'baseline_plan_sha256':BASE_PLAN, 'baseline_workflow_sha256':BASE_WORKFLOW,
        'baseline_builder_sha256':BASE_BUILDER,
        'publication_root':str(out), 'source_commit':freeze['source_commit'],
        'source_tree':freeze['source_tree'],
        'source_plan_sha256':freeze['source_plan_sha256'],
        'accepted_input':pp['native_input'], 'target_count':34,
        'depth_two_source_indices':8000, 'depth_three_source_indices':512,
        'wrapper_plan_sha256':plan_sha, 'workflow_sha256':sha(workflow_path),
        'workflow_inverse_exact':True,
        'workflow_replacements':[{'old':a,'new':b,'count':n} for a,b,n in replacements],
        'base_transport_fields_unchanged':True,
        'delta_archive_sha256':DELTA_SHA, 'delta_archive_bytes':DELTA_BYTES,
        'delta_manifest_sha256':DELTA_MANIFEST, 'delta_parts_manifest_sha256':PARTS_MANIFEST,
        'delta_parts':5, 'publication_files':inventory,
        'input_or_source_mutations':0, 'helper_invocations':0, 'intake_invocations':0,
        'Lean_or_checker_invocations':0, 'proof_or_predicate_evaluations':0,
        'graph_queries':0, 'Git_or_API_mutations':0, 'workflow_activations':0})
    print(json.dumps({'status':'SOURCE_PAYLOAD_BOUND_NO_PROOF_EXECUTION',
        'report':str(report_path), 'report_sha256':sha(report_path),
        'wrapper_plan_sha256':plan_sha, 'workflow_sha256':sha(workflow_path),
        'files':len(inventory)}, sort_keys=True))

if __name__ == '__main__':
    main()
