from pathlib import Path
import copy, difflib, hashlib, json, shutil

ROOT = Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native')
WORK = ROOT / 'tooling/native7_publication_payload'
PUB = Path('/workspace/library-files/.scratch-e8-public-catalog-18c1')
OLD = 'research/ci/e8_hosted_native6_wrapper_v1'
NEW = 'research/ci/e8_hosted_native7_wrapper_v1'
PLAN_SHA = '213e10f52c29a9035778366bec8ca7cd2816ae711d5a77f8bfd1dd7697a66583'

def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def writej(p, d):
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(json.dumps(d, indent=2, sort_keys=True) + '\n')

def copy(src, dest):
    assert src.is_file() and not src.is_symlink()
    assert not dest.exists()
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(src, dest)
    assert src.read_bytes() == dest.read_bytes()

def main():
    freeze_dir = ROOT / 'source-freezes/e8-native-0007'
    freeze = json.loads((freeze_dir / 'freeze_receipt.json').read_text())
    assert freeze['status'] == 'SOURCE_FROZEN_PROOF_GATE_NOT_RUN'
    assert freeze['source_plan_sha256'] == PLAN_SHA
    pp = json.loads((ROOT / 'repo' / freeze['source_plan_path']).read_text())
    assert pp['native_input']['pairs'] == 249 and len(pp['target_order']) == 33
    assert sha(ROOT / 'repo' / freeze['source_plan_path']) == PLAN_SHA
    out = WORK / 'publication'
    out.mkdir(exist_ok=False)
    prefix = out / NEW
    prefix.mkdir(parents=True)
    files = {
        'hosted_native_wrapper.py': ROOT / 'tooling/native7_hosted_wrapper_v1/hosted_native_wrapper.py',
        'intake_delta_content_transport.py': ROOT / 'tooling/native7_hosted_wrapper_v1/intake_delta_content_transport.py',
        'reassemble_delta_parts.py': ROOT / 'tooling/e8_hosted_native7_wrapper_v1/reassemble_delta_parts.py',
        'assets/native7_source.bundle': Path(freeze['bundle_path']),
        'assets/freeze_receipt.json': freeze_dir / 'freeze_receipt.json',
        'assets/changed_paths.json': freeze_dir / 'changed_paths.json',
        'assets/intake249_delta_manifest.json': ROOT / 'generated/native7_intake249_delta/MANIFEST.json',
        'assets/delta_pack_receipt.json': ROOT / 'generated/native7_intake249_delta/PACK_RECEIPT.json',
        'evidence/original_native6_wrapper_plan.json': WORK / 'original_wrapper_plan.json',
        'evidence/original_native6_workflow.yml': WORK / 'original_workflow.yml',
        'evidence/DELTA_PARTS_CREATION.json': ROOT / 'tooling/e8_hosted_native7_wrapper_v1/DELTA_PARTS_CREATION.json',
        'evidence/delta_parts_helper.diff': ROOT / 'tooling/e8_hosted_native7_wrapper_v1/delta_parts_helper.diff',
        'evidence/wrapper_delta.diff': ROOT / 'tooling/native7_hosted_wrapper_v1/native6_to_native7.diff',
        'evidence/wrapper_reconciliation.json': ROOT / 'tooling/native7_hosted_wrapper_v1/RECONCILIATION.json',
        'evidence/wrapper_contract.json': ROOT / 'tooling/native7_hosted_wrapper_v1/CONTRACT.json',
        'evidence/publication_rate_limit.json': ROOT / 'tooling/native7_hosted_wrapper_v1/BLOB_PUBLICATION_403.json',
        'reviews/wrapper_source_review.frontier_audit.json': ROOT / 'tooling/native7_hosted_wrapper_review_v1/source_review.frontier_audit.json',
        'reviews/delta_parts_review.periodic_gluing.json': ROOT / 'tooling/native7_delta_parts_review_v1/source_review.periodic_gluing.json',
    }
    for dest, src in files.items():
        copy(src, prefix / dest)
    trees = [
        (ROOT / 'tooling/e8_hosted_native7_wrapper_v1/assets/intake249_delta_parts', 'assets/intake249_delta_parts'),
        (ROOT / 'tooling/native7_source_staging_v1/metadata_correction_v1', 'evidence/source_plan_metadata_correction'),
        (ROOT / 'validation/native7-source', 'evidence/validation/native7-source'),
        (ROOT / 'validation/native7-source-metadata-final', 'evidence/validation/native7-source-metadata-final'),
    ]
    for src, dest in trees:
        for p in sorted(src.rglob('*')):
            if p.is_file():
                copy(p, prefix / dest / p.relative_to(src))
    for name in ['pack.stdout', 'pack.stderr', 'pack_execution_started.json', 'pack_execution.json']:
        copy(ROOT / 'tooling/e8_hosted_native7_wrapper_v1' / name, prefix / 'evidence/delta_pack' / name)

    plan = json.loads((WORK / 'original_wrapper_plan.json').read_text())
    plan['schema'] = 'e8-hosted-native7-wrapper-plan-v1'
    plan['branch'] = 'research/e8-hosted-native7'
    plan['workflow_path'] = '.github/workflows/research-e8-hosted-native7.yml'
    plan['accepted_input'] = pp['native_input']
    helpers = plan['helpers']
    helpers['base_content_transport'] = helpers.pop('content_transport')
    for b in helpers.values(): b['path'] = OLD + '/' + b['path']
    def new_binding(rel):
        p = prefix / rel
        return {'path':NEW + '/' + rel, 'bytes':p.stat().st_size, 'sha256':sha(p)}
    helpers['content_transport'] = new_binding('intake_delta_content_transport.py')
    helpers['delta_parts_reconstruction'] = new_binding('reassemble_delta_parts.py')
    plan['wrapper'] = new_binding('hosted_native_wrapper.py')
    t = plan['intake_transport']
    t['archive']['path'] = OLD + '/assets/intake243_content.zip'
    t['parts_manifest']['path'] = OLD + '/assets/intake243_parts/PARTS.json'
    t['inventory']['path'] = OLD + '/evidence/intake243_inventory.json'
    t['delta_archive'] = {'path':NEW+'/assets/intake249_delta_content.zip','bytes':12866505,
        'sha256':'c38aa4552e84d2f269b686e6643c53a6c7db9bb244f717345bf121ecf80a3f40'}
    t['delta_manifest_sha256'] = 'b025107bd9a3b7608d93dc0efdbfc7cf4516b700fba8e5eb1e1ed8f4354c12f5'
    t['delta_parts_manifest'] = new_binding('assets/intake249_delta_parts/PARTS.json')
    t['base_inventory_counts_preserved_as_history'] = {k:t.pop(k) for k in [
        'restored_directories','restored_file_bytes','restored_files','unique_content_bytes','unique_objects']}
    pack = json.loads((prefix / 'assets/delta_pack_receipt.json').read_text())
    assert pack['accepted_input'] == plan['accepted_input']
    t['restored_directories'] = pack['directories']
    t['restored_files'] = pack['files']
    t['restored_file_bytes'] = pack['restored_file_bytes']
    t['unique_objects'] = pack['unique_objects']
    t['delta_content_bytes'] = pack['delta_content_bytes']
    t['delta_objects'] = pack['delta_objects']
    t['reused_base_objects'] = pack['reused_base_objects']
    proof = plan['proof']
    proof.update(accepted_input_pairs=249, endpoint_count=33, endpoint_counts=[1]*33,
        plan_bytes=freeze['source_plan_bytes'], plan_path=freeze['source_plan_path'], plan_sha256=PLAN_SHA,
        source_commit=freeze['source_commit'], source_tree=freeze['source_tree'],
        target_count=33, target_order=pp['target_order'])
    proof['source_bundle'] = new_binding('assets/native7_source.bundle')
    plan['scope']['delta_archive_preserves_actual_recovered_receipt'] = True
    plan['scope']['historical_lost_receipt_reconstructed'] = False
    plan['scope']['P196_verdict'] = 'UNDECIDED'
    writej(prefix / 'wrapper_plan.json', plan)
    plan_sha = sha(prefix / 'wrapper_plan.json')

    old_workflow = (WORK / 'original_workflow.yml').read_text()
    workflow = old_workflow.replace('e8-hosted-native6', 'e8-hosted-native7').replace('e8_hosted_native6_wrapper_v1', 'e8_hosted_native7_wrapper_v1')
    workflow = workflow.replace('name: E8 hosted native6 exact continuation', 'name: E8 hosted native7 exact continuation')
    workflow = workflow.replace('43de401008c0451df513123c317a0748cda9983dca91b1cfcdbc617f167defdc', plan_sha)
    workflow = workflow.replace("controls=pathlib.Path(os.environ['GITHUB_WORKSPACE'])/os.environ['CONTROL_REL']", "controls=pathlib.Path(os.environ['GITHUB_WORKSPACE'])")
    workflow = workflow.replace("plan_path=controls/'wrapper_plan.json'", "plan_path=controls/os.environ['CONTROL_REL']/'wrapper_plan.json'")
    workflow = workflow.replace('--controls "$GITHUB_WORKSPACE/$CONTROL_REL"', '--controls "$GITHUB_WORKSPACE"')
    workflow = workflow.replace('Reconstruct exact intake ZIP from opaque repository parts', 'Reconstruct exact base and delta ZIPs from opaque repository parts')
    old_call = 'timeout --signal=TERM --kill-after=10s 90s python3 "$CONTROL_REL/reassemble_intake_parts.py" --manifest "$GITHUB_WORKSPACE/$CONTROL_REL/assets/intake243_parts/PARTS.json" --manifest-sha256 "6339a5832ef8eca343800c57ed0ee634876e08ed010c262e3d1f84de7b263a22" --output "$GITHUB_WORKSPACE/$CONTROL_REL/assets/intake243_content.zip" --receipt "$RUNNER_TEMP/e8-hosted-native7/evidence/intake_parts_reconstruction.json"'
    base_call = old_call.replace('$CONTROL_REL', OLD)
    delta_call = 'timeout --signal=TERM --kill-after=10s 90s python3 "$CONTROL_REL/reassemble_delta_parts.py" --manifest "$GITHUB_WORKSPACE/$CONTROL_REL/assets/intake249_delta_parts/PARTS.json" --manifest-sha256 "35b2b1bbf5abb61a98d100cb37cfaa6866529b104ec4ce05df763ab67c4d9056" --output "$GITHUB_WORKSPACE/$CONTROL_REL/assets/intake249_delta_content.zip" --receipt "$RUNNER_TEMP/e8-hosted-native7/evidence/intake_delta_parts_reconstruction.json"'
    assert workflow.count(old_call) == 1
    workflow = workflow.replace(old_call, base_call + '\n          ' + delta_call)
    workflow = workflow.replace('original243 ancestry','original249 ancestry').replace('Seven fresh targets','Thirty-three fresh targets')
    workflow = workflow.replace('/accepted243/', '/accepted249/').replace('original243_recompiled','original249_recompiled').replace('original243_replayed','original249_replayed')
    wf = out / plan['workflow_path']; wf.parent.mkdir(parents=True,exist_ok=True); wf.write_text(workflow)
    (prefix / 'evidence/workflow_delta.diff').write_text(''.join(difflib.unified_diff(old_workflow.splitlines(True),workflow.splitlines(True),fromfile='native6',tofile='native7')))
    readme = '''# Native7 exact continuation

This frozen candidate has 249 previously accepted source/object pairs 和 33 pending targets. The first32 targets cover7872 additional original D2 source indices. The last target repairs the actual D3[0,64) free-proof-parameter elaboration failure, preserving its public statement 和 explicit D2Inverse premise. No new target is accepted before the actual strict compile, SAME-object official replay 和 imported axiom audit.

The exact243 transport is reused from the native6 publication. Four opaque delta parts restore the actual recovered249 intake bytes, including receipt ca8b1e48. The historical pre-reset38562 receipt remains lost. Neither receipt is synthesized or normalized. Both ZIPs must match their frozen whole-byte hashes before restoration. The original b00 validator then checks all249 pairs.

The native b9fc gate, b00 intake, 3207 utility, original runtime, resource limits 和 first-attempt guards are unchanged. The hosted wrapper executes only the33 new targets. The complete original success or failure evidence is retained. All six accepted native6 targets are reused inputs.

P196 remains UNDECIDED. No complete D2 source range, HeadRigid7, returning cap, First228, or original196 conclusion is claimed. Publication maintenance is metadata validation; it confers no theorem acceptance.
'''
    (prefix / 'README.md').write_text(readme)
    report={'status':'FROZEN_PAYLOAD_PREPARED_NOT_PUBLISHED_OR_EXECUTED','source_commit':freeze['source_commit'],
        'source_tree':freeze['source_tree'],'source_plan_sha256':PLAN_SHA,
        'wrapper_plan_sha256':plan_sha,'wrapper_plan_bytes':(prefix/'wrapper_plan.json').stat().st_size,
        'workflow_sha256':sha(wf),'workflow_bytes':wf.stat().st_size,'publication_root':str(out),
        'accepted_pairs':249,'targets':33,'endpoint_count':33,'proof_actions':0}
    writej(WORK/'BOUND_PAYLOAD.json',report)
    print(json.dumps(report,indent=2))

if __name__ == '__main__': main()
