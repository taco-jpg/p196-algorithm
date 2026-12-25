#!/usr/bin/env python3
"""Build a source-bound native10 publication payload from closed actual inputs."""
from pathlib import Path, PurePosixPath
import argparse, difflib, hashlib, json, re, shutil

ROOT = Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native')
WORK = ROOT / 'tooling/native10_publication_payload'
OLD = 'research/ci/e8_hosted_native9_wrapper_v1'
NEW = 'research/ci/e8_hosted_native10_wrapper_v1'
BASE_PLAN = 'f1e9cab9aca035a0861e67f520bbe3be38f31702f4680528a174776eb1551c8a'
BASE_WORKFLOW = '980f8d4d4ab49ad59761d052c49e57fad47bcfcd940904586520ee09b349b7d3'
BASE_BUILDER = '003d30216ffe3d653885f29c89acb54eeeb300aea918068326338027c2697431'
WRAPPER = '5386a08c54b46d5277356ed8945d4f3c54c1358276a672fde5918c104dd6a380'
DELTA_HELPER = 'dd5e2dd17d8c143638f5835a2f5cf7b3b495991baa64918123296fd43cac3e03'
ORIGINAL_PARTS_HELPER = 'df72fb14888515d899234e757dcb1a96dd87b1e7fa0b4c616b9c34db22ffa2b6'
ASSEMBLER = '87ff37c8fd347728da9c5e016d2a528da7051775412d57c6e14351e577db1be0'
D2_PREPARER = 'fe805f9022cb85ab146b8ab37238440f2dc170a3acb36e407631d789935179a0'
D3_MANIFEST = '5b10fd1917153839f9f44d686a7995fc670e9247663dd39814066dfe1812be9c'
COVERAGE_SOURCE = '92482b223e12e1b31eb2c39e8081f87a7d4ad8cb09b8813100a551ecef41e826'
D4_SOURCES = [
    ('P196.NeutralNineCap.RankDataRecovered.Depth4', 'f29801e379f6037f3637261ce46ace0055018fdd730252d5dbf0e2e954912c1a', 2360740),
    ('P196.NeutralNineCap.RetainedTreeRecovered.Depth4', '090b257aee4ee528767279f6f1441d9721ad6e321d8979563c993517e47ac57f', 750760),
    ('P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4', '100d226a5b260c9a29a746599762c9a55bbc9ca92c0a7c7218a98cd8678e62b7', 2808)]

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
    assert spec['schema'] == 'e8-native10-publication-bindings-v1'
    assert spec['binding_status'] == 'ACTUAL_INPUTS_FROZEN'
    transport = spec['closed_transport']
    assert set(transport) == {'parts_helper_sha256', 'delta_archive_sha256',
        'delta_archive_bytes', 'pack_receipt_sha256', 'delta_manifest_sha256',
        'parts_manifest_sha256', 'parts_count'}
    for key in ('parts_helper_sha256', 'delta_archive_sha256', 'pack_receipt_sha256',
                'delta_manifest_sha256', 'parts_manifest_sha256'):
        assert isinstance(transport[key], str) and re.fullmatch('[0-9a-f]{64}', transport[key])
    for key in ('delta_archive_bytes', 'parts_count'):
        assert type(transport[key]) is int and transport[key] > 0
    PARTS_HELPER = transport['parts_helper_sha256']
    DELTA_SHA, DELTA_BYTES = transport['delta_archive_sha256'], transport['delta_archive_bytes']
    PACK_RECEIPT, DELTA_MANIFEST = transport['pack_receipt_sha256'], transport['delta_manifest_sha256']
    PARTS_MANIFEST = transport['parts_manifest_sha256']
    part_count = (DELTA_BYTES + 4194303) // 4194304
    assert transport['parts_count'] == part_count
    assert sha(Path(__file__)) == spec['builder_sha256']
    base = Path(spec['baseline_root']).absolute()
    assert base == base.resolve() and base.is_dir() and not base.is_symlink()
    original_plan = base / OLD / 'wrapper_plan.json'
    original_workflow = base / '.github/workflows/research-e8-hosted-native9.yml'
    original_builder = base / OLD / 'evidence/build_bound_payload.py'
    assert sha(original_plan) == BASE_PLAN and sha(original_workflow) == BASE_WORKFLOW
    assert sha(original_builder) == BASE_BUILDER
    files = {relative(k): pinned(v) for k, v in spec['files'].items()}
    required = {
        'hosted_native_wrapper.py', 'intake_delta_content_transport.py',
        'reassemble_delta_parts.py', 'assets/native10_source.bundle',
        'assets/freeze_receipt.json', 'assets/changed_paths.json',
        'assets/intake516_delta_manifest.json', 'assets/delta_pack_receipt.json',
        'assets/intake516_delta_parts/PARTS.json', 'assets/native10_source_pins.json',
        'assets/d2_passed_manifest.json', 'assets/d2_assembly_manifest.json',
        'assets/d3_source_manifest.json', 'evidence/d2_manifest_build_receipt.json',
        'evidence/depth3_coverage_source_packet.json', 'evidence/depth4_scope.json'}
    assert required <= set(files)
    assert sha(files['hosted_native_wrapper.py']) == WRAPPER
    assert sha(files['intake_delta_content_transport.py']) == DELTA_HELPER
    assert sha(files['reassemble_delta_parts.py']) == PARTS_HELPER
    freeze = json.loads(files['assets/freeze_receipt.json'].read_text())
    assert freeze['status'] == 'SOURCE_FROZEN_PROOF_GATE_NOT_RUN'
    assert freeze['planned_run_label'] == 'e8-native-0010'
    assert freeze['reused_pairs'] == 516 and freeze['new_targets'] == 102
    plan_path = relative(freeze['source_plan_path'])
    assert plan_path == 'research/ci/e8_prefix_certificate_recovery/native10_source_pins.json'
    source_plan = ROOT / 'repo' / plan_path
    assert source_plan.is_file() and not source_plan.is_symlink()
    assert sha(source_plan) == freeze['source_plan_sha256']
    assert source_plan.stat().st_size == freeze['source_plan_bytes']
    pp = json.loads(source_plan.read_text())
    order = pp['target_order']
    assert len(order) == 102 and len(set(order)) == 102 and set(order) == set(pp['modules'])
    assert pp['native_input']['pairs'] == 516
    assert sha(files['assets/native10_source_pins.json']) == freeze['source_plan_sha256']
    assert files['assets/native10_source_pins.json'].stat().st_size == freeze['source_plan_bytes']
    # Bind the actual original277-leaf assembly output; do not render or evaluate it.
    passed_file, assembly_file = files['assets/d2_passed_manifest.json'], files['assets/d2_assembly_manifest.json']
    passed, assembly = json.loads(passed_file.read_text()), json.loads(assembly_file.read_text())
    built = json.loads(files['evidence/d2_manifest_build_receipt.json'].read_text())
    assert built['schema'] == 'e8-complete-d2-passed-manifest-preparation-v1'
    assert built['status'] == 'ACTUAL277_ACCEPTED_LEAVES_BOUND_ASSEMBLER_NOT_RUN'
    assert built['producer_sha256'] == D2_PREPARER and built['assembler_sha256'] == ASSEMBLER
    assert built['manifest_sha256'] == sha(passed_file) and built['manifest_bytes'] == passed_file.stat().st_size
    assert built['leaf_count'] == 277 and built['common_intake_pairs'] == 516
    assert passed['schema'] == 'e8-validrange-passed-leaves-v1'
    assert passed['profile'] == 'depth2_source' and passed['total'] == 219488 and passed['parameter'] is None
    assert passed['namespace'] == 'NeutralNineCap.RangeAssemblies.DepthTwoSource'
    assert passed['predicate'] == 'NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck'
    contract = pp['native_input']; accepted = passed['accepted']
    assert accepted['pairs'] == 516
    for left, right in [('source_plan_sha256','source_plan_sha256'),('receipt_sha256','intake_receipt_sha256'),('modules_sha256','modules_sha256')]:
        assert accepted[left] == contract[right]
    assert assembly['schema'] == 'e8-validrange-grouped-assembly-source-v1'
    assert assembly['status'] == 'SOURCE_READY_NOT_COMPILED' and assembly['generator_sha256'] == ASSEMBLER
    assert assembly['input_manifest_sha256'] == sha(passed_file)
    assert assembly['accepted_intake_helper_sha256'] == pp['intake_sha256']
    assert assembly['profile'] == 'depth2_source' and assembly['parameter'] is None
    assert assembly['predicate'] == passed['predicate'] and assembly['total'] == 219488
    assert assembly['leaf_count'] == 277 and assembly['join_count'] == 276
    assert assembly['max_certificate_imports_per_module'] == 16 and assembly['max_local_join_depth'] <= 4
    assert assembly['target_order'] == order[:21] and set(assembly['generated_modules']) == set(order[:21])
    assert order[20] == 'P196.NeutralNineCap.RangeAssemblies.DepthTwoSource'
    cursor = 0
    assert len(passed['leaves']) == 277
    for leaf in passed['leaves']:
        assert leaf['predicate'] == passed['predicate'] and leaf['parameter'] is None
        assert type(leaf['start']) is int and type(leaf['count']) is int and leaf['start'] == cursor and leaf['count'] > 0
        cursor += leaf['count']
    assert cursor == 219488
    for module in order[:21]:
        a, item = assembly['generated_modules'][module], pp['modules'][module]
        assert a['module'] == module and a['source']['path'] == module.replace('.', '/')+'.lean'
        assert (item['sha256'],item['bytes']) == (a['source']['sha256'],a['source']['bytes'])
        assert item['imports'] == a['imports'] and item['endpoints'] == a['endpoints']
    coverage = json.loads(files['evidence/depth3_coverage_source_packet.json'].read_text())
    assert order[21] == coverage['module'] == 'P196.NeutralNineCap.DepthThreeCoverage'
    item = pp['modules'][order[21]]
    assert item['sha256'] == coverage['source']['sha256'] == COVERAGE_SOURCE and item['bytes'] == 2095
    assert item['imports'] == coverage['imports'] and item['endpoints'] == coverage['endpoints']
    assert item['endpoints'] == ['NeutralNineCap.DepthThreeCoverage.periodic_walk_covered']
    # All77 already emitted D3 composites are exact original5b10 metadata, not new output.
    d3_file = files['assets/d3_source_manifest.json']; assert sha(d3_file) == D3_MANIFEST
    d3 = json.loads(d3_file.read_text()); blocks = d3['new_blocks']
    assert len(blocks) == 77 and [x['module'] for x in blocks] == order[22:99]
    assert d3['new_gap'] == [320,78708] and d3['new_indices'] == 78388 and d3['domain'] == 78964
    for b in blocks:
        item = pp['modules'][b['module']]
        assert (item['sha256'],item['bytes'],item['imports'],item['endpoints']) == (b['source_sha256'],b['bytes'],b['imports'],[b['theorem']])
        assert b['parameter'] == 'NeutralNineCap.EightBulkDepthChainProduction.D2Inverse'
        assert item['range'] == {'kind':'source','depth':3,'start':b['start'],'count':b['count'],'parameter':b['parameter']}
        assert item['private_intervals'] == b['private_intervals']
    scope4 = json.loads(files['evidence/depth4_scope.json'].read_text())
    assert scope4['target_order'] == order[99:]
    for (module,digest,size), b in zip(D4_SOURCES,scope4['modules']):
        assert module == b['module'] and b['sha256'] == digest and b['bytes'] == size
        item = pp['modules'][module]
        for key in ('sha256','bytes','imports','endpoints','classification','definition_only','new_mathematical_credit'):
            assert item[key] == b[key]
    assert len(scope4['modules']) == 3
    for index,module in enumerate(order):
        item = pp['modules'][module]; assert item['module'] == module
        path = relative(item['path']); assert path == 'research/checkpoints/e8-prefix-certificate-recovery/sources/'+module.replace('.','/')+'.lean'
        p = ROOT/'repo'/path
        assert p == p.resolve() and p.is_file() and not p.is_symlink()
        assert p.stat().st_size == item['bytes'] and sha(p) == item['sha256']
        if index != 99:
            assert item['classification'] == 'NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE'
            assert item.get('definition_only',False) is False and item['new_mathematical_credit'] is True
    data4 = pp['modules'][order[99]]
    assert data4['classification'] == 'EXACT_RECOVERED_LITERAL_DATA_DEFINITIONS_PENDING_KERNEL'
    assert data4['definition_only'] is True and data4['new_mathematical_credit'] is False
    assert data4['literal_evidence'] == scope4['modules'][0]['literal_evidence']
    endpoint_counts = [len(pp['modules'][m]['endpoints']) for m in order]
    assert endpoint_counts == [1]*20 + [2,1] + [1]*77 + [0,5,2] and sum(endpoint_counts) == 107
    bundle = files['assets/native10_source.bundle']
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
    assert sha(files['assets/intake516_delta_manifest.json']) == DELTA_MANIFEST
    assert files['assets/intake516_delta_manifest.json'].stat().st_size == pack['delta_manifest_bytes']
    parts_file = files['assets/intake516_delta_parts/PARTS.json']
    assert sha(parts_file) == PARTS_MANIFEST
    parts = json.loads(parts_file.read_text())
    assert parts['schema'] == 'e8-intake516-delta-opaque-parts-v1'
    assert parts['archive_bytes'] == DELTA_BYTES and parts['archive_sha256'] == DELTA_SHA
    assert parts['chunk_bytes'] == 4194304 and len(parts['parts']) == part_count
    whole = hashlib.sha256(); total_bytes = 0
    for i, b in enumerate(parts['parts']):
        assert b['index'] == i and b['path'] == f'part-{i:03d}.bin'
        assert b['bytes'] == min(4194304, DELTA_BYTES-i*4194304)
        part = files['assets/intake516_delta_parts/' + b['path']]
        assert part.stat().st_size == b['bytes']
        piece = hashlib.sha256(); count = 0
        with part.open('rb') as stream:
            for block in iter(lambda: stream.read(1048576), b''):
                piece.update(block); whole.update(block); count += len(block)
        assert count == b['bytes'] and piece.hexdigest() == b['sha256']; total_bytes += count
    assert total_bytes == DELTA_BYTES and whole.hexdigest() == DELTA_SHA
    original_parts = base/OLD/'reassemble_delta_parts.py'
    assert sha(original_parts) == ORIGINAL_PARTS_HELPER
    parts_source = original_parts.read_text()
    for before, after in [
        ("ZIP_SHA='23e6005bc002284129513fe2c5469d7be254682d87f4249ba8ce5986bbb9b710'", "ZIP_SHA='"+DELTA_SHA+"'"),
        ('ZIP_BYTES=26377287', 'ZIP_BYTES='+str(DELTA_BYTES)),
        ('e8-intake316-delta-opaque-parts-v1', 'e8-intake516-delta-opaque-parts-v1'),
        ("len(m['parts'])==7", "len(m['parts'])=="+str(part_count))]:
        parts_source = replace_exact(parts_source,before,after)
    assert files['reassemble_delta_parts.py'].read_text() == parts_source

    out = Path(spec['publication_root']).absolute()
    assert out == out.resolve() and out.is_relative_to(WORK) and out != WORK
    assert not out.exists()
    report_path = out.with_name(out.name + '.BOUND_PAYLOAD.json')
    assert not report_path.exists()
    reserved = {'wrapper_plan.json', 'README.md',
        'evidence/original_native9_wrapper_plan.json',
        'evidence/original_native9_workflow.yml',
        'evidence/original_native9_build_bound_payload.py',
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
        (original_plan, 'evidence/original_native9_wrapper_plan.json'),
        (original_workflow, 'evidence/original_native9_workflow.yml'),
        (original_builder, 'evidence/original_native9_build_bound_payload.py'),
        (Path(__file__).resolve(), 'evidence/build_bound_payload.py'),
        (bp, 'evidence/bound_input.json')]:
        copy(src, prefix / dest)

    baseline = json.loads(original_plan.read_text())
    plan = json.loads(original_plan.read_text())
    assert baseline['schema'] == 'e8-hosted-native9-wrapper-plan-v1'
    assert baseline['binding_status'] == 'FROZEN_READY'
    plan['schema'] = 'e8-hosted-native10-wrapper-plan-v1'
    plan['branch'] = 'research/e8-hosted-native10'
    plan['workflow_path'] = '.github/workflows/research-e8-hosted-native10.yml'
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
    t['delta_archive'] = {'path':NEW+'/assets/intake516_delta_content.zip',
        'bytes':pack['delta_archive_bytes'], 'sha256':pack['delta_archive_sha256']}
    t['delta_manifest_sha256'] = pack['delta_manifest_sha256']
    t['delta_parts_manifest'] = new_binding('assets/intake516_delta_parts/PARTS.json')
    for target, source in [
        ('restored_directories','directories'), ('restored_files','files'),
        ('restored_file_bytes','restored_file_bytes'), ('unique_objects','unique_objects'),
        ('delta_content_bytes','delta_content_bytes'), ('delta_objects','delta_objects'),
        ('reused_base_objects','reused_base_objects')]:
        assert type(pack[source]) is int and pack[source] >= 0
        t[target] = pack[source]
    proof = plan['proof']
    proof.update(accepted_input_pairs=516, endpoint_count=sum(endpoint_counts),
        endpoint_counts=endpoint_counts, plan_bytes=freeze['source_plan_bytes'],
        plan_path=plan_path, plan_sha256=freeze['source_plan_sha256'],
        source_commit=freeze['source_commit'], source_tree=freeze['source_tree'],
        target_count=102, target_order=order)
    proof['source_bundle'] = new_binding('assets/native10_source.bundle')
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
        ('native9', 'native10', 26),
        ('intake316', 'intake516', 2),
        ('accepted316', 'accepted516', 2),
        ('original316', 'original516', 3),
        ('Two hundred', 'One hundred two', 1),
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
        fromfile='.github/workflows/research-e8-hosted-native9.yml',
        tofile=plan['workflow_path']))
    (prefix / 'evidence/workflow_delta.diff').write_text(diff)
    (prefix / 'README.md').write_text(
        '# E8 native10 exact certificate continuation payload\n\n'
        'Status: SOURCE_FROZEN_PROOF_GATE_NOT_RUN. Actual516 accepted inputs are '
        'bound to102 pending targets/107 printed endpoints:21 D2 grouped assemblies, '
        'one DepthThreeCoverage consumer,77 exact emitted D3 composites, then '
        'original Data4, Tree4 和 new ProductionDepth4. Data4 is definition-only '
        'with zero mathematical endpoints; its strict/import audit is preserved.\n\n'
        'All future input pins were required from closed actual metadata before '
        'this payload was emitted. The original243 base archive 和 prefix6 helpers '
        'remain byte-identical. '+str(part_count)+' opaque parts reconstruct the '
        'exact '+str(DELTA_BYTES)+'-byte delta ZIP, SHA256 '+DELTA_SHA+'. '
        'Original b00 validation of the restored516 tree remains mandatory before '
        'unchanged b9fc strict build, same-object replay 和 endpoint audit.\n\n'
        'Runtime pins, branch/first-attempt guards, limits, failure retention 和 '
        'artifact uploads are unchanged. No parent input is compiled or replayed. '
        'This builder invokes no helper, intake, Lean, checker, predicate, graph '
        'query, Git mutation or workflow. Pending targets require actual individual '
        'receipts before acceptance. HeadRigid7 is not claimed; P196 is undecided.\n')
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
        'schema':'e8-native10-bound-publication-payload-v1',
        'status':'SOURCE_PAYLOAD_BOUND_NO_PROOF_EXECUTION',
        'builder_sha256':sha(Path(__file__)),
        'bindings_sha256':args.bindings_sha256,
        'baseline_plan_sha256':BASE_PLAN, 'baseline_workflow_sha256':BASE_WORKFLOW,
        'baseline_builder_sha256':BASE_BUILDER,
        'publication_root':str(out), 'source_commit':freeze['source_commit'],
        'source_tree':freeze['source_tree'],
        'source_plan_sha256':freeze['source_plan_sha256'],
        'accepted_input':pp['native_input'], 'target_count':102, 'endpoint_count':107,
        'depth_two_grouped_assembly_modules':21, 'depth_three_coverage_modules':1,
        'depth_three_source_modules':77, 'depth_three_source_indices':78388,
        'depth_four_modules':3, 'depth_four_literal_definition_modules':1,
        'wrapper_plan_sha256':plan_sha, 'workflow_sha256':sha(workflow_path),
        'workflow_inverse_exact':True,
        'workflow_replacements':[{'old':a,'new':b,'count':n} for a,b,n in replacements],
        'base_transport_fields_unchanged':True,
        'delta_archive_sha256':DELTA_SHA, 'delta_archive_bytes':DELTA_BYTES,
        'delta_manifest_sha256':DELTA_MANIFEST, 'delta_parts_manifest_sha256':PARTS_MANIFEST,
        'delta_parts':part_count, 'closed_transport':transport, 'publication_files':inventory,
        'input_or_source_mutations':0, 'helper_invocations':0, 'intake_invocations':0,
        'Lean_or_checker_invocations':0, 'proof_or_predicate_evaluations':0,
        'graph_queries':0, 'Git_or_API_mutations':0, 'workflow_activations':0})
    print(json.dumps({'status':'SOURCE_PAYLOAD_BOUND_NO_PROOF_EXECUTION',
        'report':str(report_path), 'report_sha256':sha(report_path),
        'wrapper_plan_sha256':plan_sha, 'workflow_sha256':sha(workflow_path),
        'files':len(inventory)}, sort_keys=True))

if __name__ == '__main__':
    main()
