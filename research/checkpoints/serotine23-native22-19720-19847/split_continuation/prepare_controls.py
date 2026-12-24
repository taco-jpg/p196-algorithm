#!/usr/bin/env python3
"""Create source-only hosted restoration controls from the actually successful restore."""
from pathlib import Path
import difflib, hashlib, json
ROOT=Path(__file__).resolve().parent
CONTROL=ROOT/'hosted_preparation'
OLD=ROOT.parent/'complete_interface/hosted_preparation'
def replace(text,old,new):
    assert text.count(old)==1,(old[:160],text.count(old))
    return text.replace(old,new)
def main():
    original=(OLD/'common.py').read_text()
    pre=original[:original.index("MODULE = ")]
    pre+="SPLIT = BASE / 'split_continuation'\nPREFIX = 'P196.FoldedDFAMonitor.Native22Refutation.'\nLOCAL = PREFIX + 'SavedRupGroup19735_19847'\nLOCAL_SHA = '3e3bfce6faf2fc9c39a1545c698a00c5a3d32844e8a9e4c6b19f46c325619346'\nREPOSITORY = 'taco-jpg/p196-algorithm'\n"
    functions=original[original.index('if not __debug__:'):original.index('def verify_controls():')]
    verify='''def verify_controls():
    manifest=read_json(CONTROL/'controls_manifest.json')
    for name,pin in manifest['files'].items():checked({'path':str(CONTROL/safe_rel(name)),**pin})
    plan=read_json(CONTROL/'plan.json')
    assert plan['schema']=='p196-root23-five-component-hosted-continuation-v1'
    assert plan['repository']==REPOSITORY
    assert plan['native_targets']==[r['module'] for r in plan['modules']]
    assert len(plan['modules'])==5 and LOCAL not in plan['native_targets']
    assert [r['endpoint_count'] for r in plan['modules']]==[1086,258,896,876,6]
    assert sum(r['endpoint_count'] for r in plan['modules'])==3122
    assert len({e for r in plan['modules'] for e in r['endpoints']})==3122
    assert plan['prior_group']['source_sha256']==LOCAL_SHA
    assert plan['prior_group']['object_sha256']=='ec7bbece892b21b358d4749ecb4fa2e500d5f77dc6ef86be3349a2de75c9e151'
    assert plan['limits']['address_space_bytes']==3*1024**3
    assert plan['limits']['stage_seconds']==1200 and plan['limits']['overall_controller_wall_seconds']==7350
    return plan
'''
    (CONTROL/'common.py').write_text(pre+functions+verify)
    original=(OLD/'restore_inputs.py').read_text();text=original
    text=replace(text,"assert activation['native_targets']==[LOCAL,MODULE] and activation['sole_route'] is True\n assert activation['source_sha256']==SOURCE_SHA and activation['group_source_sha256']==LOCAL_SHA", "assert activation['native_targets']==plan['native_targets'] and activation['sole_route'] is True\n assert activation['prior_group_never_reexecuted'] is True and LOCAL not in plan['native_targets']")
    text=replace(text,"assert not COMPLETE.exists() and not (BASE/'grouped').exists(),'Fresh isolated original-path tree required'", "assert not COMPLETE.exists() and not (BASE/'grouped').exists() and not SPLIT.exists(),'Fresh isolated original-path tree required'")
    text=text.replace("COMPLETE/'hosted_preparation'", "SPLIT/'hosted_preparation'")
    text=text.replace("COMPLETE/'hosted_preparation/controls_manifest.json'", "SPLIT/'hosted_preparation/controls_manifest.json'")
    start=text.index(" for rel,target in [('controllers/grouped_controller_hosted.py.txt'")
    end=text.index(' for row in inventory[\'required_files\']:checked(row)',start)
    text=text[:start]+" install_split_inputs(plan,artifacts,inputs,evidence,args.results)\n"+text[end:]
    text=replace(text,"'accepted_import_pairs':50,'new_targets':[LOCAL,MODULE]", "'accepted_import_pairs':51,'new_targets':plan['native_targets'],'reused_group_module':LOCAL")
    text=replace(text,"{'status':'ALL_INPUTS_HASH_VERIFIED','accepted_imports':50,'new_target_native_calls':0}", "{'status':'ALL_INPUTS_HASH_VERIFIED','accepted_imports':51,'new_target_native_calls':0}")
    text=replace(text,'def main():\n', (CONTROL/'restore_split_fragment.py.txt').read_text()+'\n\ndef main():\n')
    (CONTROL/'restore_inputs.py').write_text(text)
    (CONTROL/'restore_inputs_delta.patch.txt').write_text(''.join(difflib.unified_diff(original.splitlines(True),text.splitlines(True),fromfile='actual_successful_restore/restore_inputs.py',tofile='split_continuation/restore_inputs.py')))
    workflow=(OLD/'workflow.yml.disabled').read_text()
    workflow=workflow.replace('Serotine23 exact hosted113 then CompleteInterface','Serotine23 five pending interfaces; reuse accepted113')
    workflow=workflow.replace('research/checkpoints/serotine23-native22-19720-19847/hosted_preparation','research/checkpoints/serotine23-native22-19720-19847/split_continuation/hosted_preparation')
    workflow=workflow.replace('/rup19720_19847/complete_interface/hosted_preparation/run_pipeline.py','/rup19720_19847/split_continuation/hosted_preparation/run_pipeline.py')
    workflow=workflow.replace('Retain actual group acceptance and all later evidence','Retain each accepted component and all failure evidence')
    (CONTROL/'workflow.yml.disabled').write_text(workflow)
    print(json.dumps({'status':'SOURCE_ONLY_CONTROLS_WRITTEN','native_invocations':0,'common_sha256':hashlib.sha256((CONTROL/'common.py').read_bytes()).hexdigest(),'restore_sha256':hashlib.sha256((CONTROL/'restore_inputs.py').read_bytes()).hexdigest()}))
if __name__=='__main__':main()
