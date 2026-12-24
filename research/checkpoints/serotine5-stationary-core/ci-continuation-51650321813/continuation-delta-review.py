"""Narrow metadata/control delta review; no proof or repeated input-byte audit."""
from pathlib import Path
import argparse, copy, hashlib, json, re

ROOT = Path('/workspace/scratch/76779bbf1a69')
CONTROL = 'research/ci/serotine5_rank_certificate'
CORE = 'P196.UniformSixRelaxationProbe.StationaryTripleRankCore'
CORE_SHA = 'f228f620cfc5f4bbd93e1610533adf961e9368e4fbde3c9ac864f2fcb70d40d4'
CORE_BLOB = '129897e83b22446c54efac1004126cdcf9788bed'
BASE = 'b276a9ea471cfae85b3a6e66a95caa18d04d6596'
OLD_PINS = '9c307c90f3f7570f061b6c8caf1457aed0a4c71a9a120a06ca87799bdbbc1b9e'
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def read(p): return json.loads(Path(p).read_text())

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--packet',required=True); ap.add_argument('--tree'); ap.add_argument('--out',required=True)
    a=ap.parse_args(); packet=Path(a.packet); previous=ROOT/'ci_prepared/packet'
    baseline_path=ROOT/'ci_runs/run51650321813/continuation_intake/continuation.proposed.json'
    raw=baseline_path.read_bytes()
    assert sha(raw)=='60d4d31506b2cc4ee59ef6c9e738ef1fc5a0dfa9bc2a856282aea21c69d0b23f'
    old=json.loads(raw); pins_path=packet/CONTROL/'source_pins.json'; new_raw=pins_path.read_bytes(); new=json.loads(new_raw)
    assert new['accepted_modules']==old['accepted_modules'] and len(new['accepted_modules'])==56
    assert new['target_order']==old['target_order'] and len(new['target_order'])==200
    assert new['target_order'][0]==CORE and CORE not in new['accepted_modules']
    assert not set(new['accepted_modules'])&set(new['targets'])
    expected=copy.deepcopy(old['targets']); expected[CORE].update(source_sha256=CORE_SHA,source_git_blob=CORE_BLOB)
    assert new['targets']==expected
    expected_inputs=copy.deepcopy(old['input_files'])
    core_path=new['targets'][CORE]['source_file']
    expected_inputs[core_path]={'bytes':1567,'sha256':CORE_SHA,'git_blob':CORE_BLOB}
    assert new['input_files']==expected_inputs
    security=['schema','branch','control_path','utility_path','utility_sha256','runtime','limits','scope',
              'gate_wall_budget_seconds','controller_sha256','controller_path','provenance_template_commit','provenance_workflow_blob']
    assert all(new[k]==old[k] for k in security)
    assert new['base_commit']==BASE
    assert new['status']=='PREPARED_NOT_EXECUTED'
    actual_core=(packet/core_path).read_bytes()
    assert len(actual_core)==1567 and sha(actual_core)==CORE_SHA and blob(actual_core)==CORE_BLOB
    controller=(packet/CONTROL/'controller.py').read_bytes(); utility=(packet/CONTROL/'gate_utility.py').read_bytes()
    assert controller==(previous/CONTROL/'controller.py').read_bytes() and sha(controller)==new['controller_sha256']
    assert utility==(previous/CONTROL/'gate_utility.py').read_bytes() and sha(utility)==new['utility_sha256']
    workflow_path='.github/workflows/research-serotine5-rank-certificate.yml'
    before=(previous/workflow_path).read_text(); after=(packet/workflow_path).read_text()
    assert sha(before.encode())=='79eb13706943679e5729539ef141ecc722c61c7247092b652670c5ab3492d351'
    assert before.count('PINS_SHA256: '+OLD_PINS)==1
    assert after==before.replace('PINS_SHA256: '+OLD_PINS,'PINS_SHA256: '+sha(new_raw),1)
    tree_checked=False
    if a.tree:
        tree=read(a.tree); entries=tree['tree'] if isinstance(tree,dict) else tree
        by_path={row['path']:row for row in entries}; assert len(by_path)==len(entries)
        for path,pin in new['input_files'].items():
            assert by_path[path]['sha']==pin['git_blob'] and by_path[path]['type']=='blob' and by_path[path]['mode']=='100644'
        for path,data in [(CONTROL+'/controller.py',controller),(CONTROL+'/source_pins.json',new_raw),(workflow_path,after.encode())]:
            assert by_path[path]['sha']==blob(data) and by_path[path]['type']=='blob' and by_path[path]['mode']=='100644'
        tree_checked=True
    compared=set(security)|{'accepted_modules','targets','target_order','input_files','base_commit','status'}
    other_changes={k:{'before':old.get(k),'after':new.get(k)} for k in set(old)|set(new)
                   if k not in compared and old.get(k)!=new.get(k)}
    report={'schema':'p196-continuation-delta-review-v1','status':'DELTA_BINDINGS_PASS_PENDING_METADATA_REVIEW' if other_changes else 'DELTA_BINDINGS_PASS',
        'baseline_intake_proposal_blob':'303e84e5bb74a3ea4da32e315ad780db64491316',
        'pins_sha256':sha(new_raw),'pins_git_blob':blob(new_raw),'controller_sha256':sha(controller),
        'utility_sha256':sha(utility),'workflow_sha256':sha(after.encode()),'parent_commit':BASE,
        'accepted_pairs_unchanged':56,'remaining_order_unchanged':200,'sole_changed_source':CORE,
        'replacement_source_blob':CORE_BLOB,'replacement_source_review':'ec60bd0a',
        'failed_core_still_pending':True,'controls_unchanged_except_workflow_pins_binding':True,
        'proof_policy_unchanged':True,'input_blob_mapping_delta_checked_without_broad_byte_reaudit':True,
        'publication_tree_mapping_checked':tree_checked,'other_plan_metadata_changes':other_changes,
        'compiler_invocations':0,'checker_invocations':0,'actual_intakes_repeated':0,'reference_updates':0}
    out=Path(a.out); assert not out.exists(); out.parent.mkdir(parents=True,exist_ok=True)
    out.write_text(json.dumps(report,indent=2)+'\n'); print(json.dumps(report))

if __name__=='__main__': main()
