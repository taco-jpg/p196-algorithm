"""Prepare the distinct23 construction by checking its exact state-bound delta.
No SAT query, toy solve, trajectory probe, or Lean replay is performed.
"""
import argparse, ast, datetime, hashlib, importlib.util, json, os, sys
from pathlib import Path

PARENT_MANIFEST='38037b235108440cb27a07f6e4f8a975753acec2190571199b2a852838188ca1'
PARENT_PREPARATION='73e00d1df60dfe093d332b60ac66bc33a2e3e04c5d1f2056acc5914592d46541'
PARENT_REVIEW='52e1556e9d227ab38fd5a020b348a9fb052eda56d0c84a25c08d80177feca2ba'
CAPTURE='a04de27d55cb72e1c87575107af25051fa6db24074f6aa12a382bb384005f3ea'
def sha(raw):return hashlib.sha256(raw).hexdigest()
def need(ok,message):
    if not ok:raise ValueError(message)
def bound(path,digest):
    raw=path.read_bytes();need(sha(raw)==digest,'Bound bytes differ: '+str(path));return raw

def verify_packet(package):
    manifest_raw=(package/'manifest.json').read_bytes();m=json.loads(manifest_raw)
    need(m['states']==23 and m['full_closure_clauses']==18700680 and m['four_case_constraints'] is False,
         'Wrong new construction scope')
    need(m['prepare_source_sha256']==sha(Path(__file__).read_bytes()),'Preparation source differs')
    parent=package.parent/'actual196_direct22_41ada'
    old_manifest=json.loads(bound(parent/'manifest.json',PARENT_MANIFEST))
    old={}
    for row in old_manifest['files']:
        raw=bound(parent/'source'/row['path'],row['sha256'])
        need(len(raw)==row['bytes'],'Parent source length differs');old[row['path']]=raw.decode()
    gate=json.loads(bound(parent/'preparation_pass.json',PARENT_PREPARATION))
    review=json.loads(bound(parent/'source_review.json',PARENT_REVIEW))
    need(gate['status']=='PASS_DIRECT22_PREPARATION' and gate['source_sha256']==old_manifest['files']
         and gate['manifest_sha256']==PARENT_MANIFEST and gate['p196_native_queries']==0,
         'Existing preparation does not bind the exact parent sources')
    need(review['status']=='PASS_DIRECT22_CONSTRUCTION_SOURCE_REVIEW'
         and review['source_sha256']=={row['path']:row['sha256'] for row in old_manifest['files']},
         'Independent parent source review differs')
    controls={r['name']:r for r in gate['native_logging_controls']}
    need(set(controls)=={'sat','unsat'} and controls['unsat']['satisfiable'] is False
         and controls['unsat']['empty_clause_recorded'] is True and controls['unsat']['proof']['bytes']>0
         and controls['sat']['satisfiable'] is True and controls['sat']['model_saved_before_close'] is True,
         'Existing unchanged capture controls are incomplete')
    new={}
    expected_paths={'dfa196_search/native_proof_capture.py','dfa196_search/direct23_binding.json',
        'dfa196_search/prefix_exclusion_direct23.py','dfa196_search/direct23_records.py',
        'dfa196_search/run_actual196_direct23.py'}
    need({r['path'] for r in m['files']}==expected_paths and len(m['files'])==5,'Unexpected overlay')
    for row in m['files']:
        relative=Path(row['path'])
        need(not relative.is_absolute() and '..' not in relative.parts,'Unsafe source path')
        raw=bound(package/'source'/relative,row['sha256']);need(len(raw)==row['bytes'],'New source length differs')
        new[row['path']]=raw.decode()
        if relative.suffix=='.py':compile(raw,str(relative),'exec')
    need(new['dfa196_search/native_proof_capture.py']==old['dfa196_search/native_proof_capture.py']
         and sha(new['dfa196_search/native_proof_capture.py'].encode())==CAPTURE,
         'Already controlled proof capture changed')
    old_binding=json.loads(old['dfa196_search/direct22_binding.json'])
    new_binding=json.loads(new['dfa196_search/direct23_binding.json'])
    predecessor={'run':51587108787,'source_commit':'f5c48b41caecf677935b182f8e45da1ef10ac0e9',
        'outcome':'UNSAT_COMPUTED_UNFORMALIZED','repeated':False,'artifact':17768712357,
        'artifact_sha256':'7e70c4491fac54a0a904a6476df4da22c08edb98f28eb4946ca5102d5b7f752f',
        'independent_proof_check':'PENDING'}
    old_binding.update(states=23,predecessor_construction=predecessor)
    need(new_binding==old_binding,'Recovery input or scope changed beyond the state bound')
    prefix=old['dfa196_search/prefix_exclusion_direct22.py'].replace('direct22','direct23').replace(
        "BINDING['states']==22","BINDING['states']==23")
    need(new['dfa196_search/prefix_exclusion_direct23.py']==prefix,'Prefix adapter has an extra change')
    records=old['dfa196_search/direct22_records.py'].replace('direct22','direct23').replace(
        'Direct22','Direct23').replace('at22','at23').replace('16366945','18700680').replace(
        "cfg['states'] == 22","cfg['states'] == 23").replace(
        "closure.get('states') == 22","closure.get('states') == 23").replace(
        '75*22**2+12*22+1','75*23**2+12*23+1')
    need(new['dfa196_search/direct23_records.py']==records,'Record checker has an extra change')
    driver=old['dfa196_search/run_actual196_direct22.py'].replace('direct22','direct23').replace(
        'at22','at23').replace('16366945','18700680').replace('default=22','default=23').replace(
        'args.states == 22','args.states == 23')
    for a,b in [('prefix_exclusion_direct22.py','prefix_exclusion_direct23.py'),
                ('direct22_records.py','direct23_records.py'),('direct22_binding.json','direct23_binding.json')]:
        driver=driver.replace(sha(old['dfa196_search/'+a].encode()),sha(new['dfa196_search/'+b].encode()))
    need(new['dfa196_search/run_actual196_direct23.py']==driver,'Driver has an extra change')
    need(1+23**3*(458+872+205)+23**2*46==m['full_closure_clauses'],'Wrong original closure formula')
    need(75*23**2+12*23+1==m['global_safety_clauses'],'Wrong original safety formula')
    return m,new,manifest_raw

def materialize(package,root):
    m,new,manifest_raw=verify_packet(package)
    need(str(root)==m['required_workspace_root']=='/workspace/scratch/41adaf5a294f','Different workspace')
    for path,content in new.items():
        target=root/path;target.parent.mkdir(parents=True,exist_ok=True)
        with target.open('xb') as f:f.write(content.encode())
    sys.path.insert(0,str(root/'dfa196_search'));sys.path.insert(0,str(root/'dfa196_search/runtime'))
    import prefix_exclusion_direct23 as prefix
    prefix.check_binding()
    spec=importlib.util.spec_from_file_location('direct23_preparation_driver',root/'dfa196_search/run_actual196_direct23.py')
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    groups=module.source_manifest()
    need(len(groups)==24,'Unexpected source-map size')
    need(not any(n.startswith(('pysat','pysolvers','z3')) for n in sys.modules),'Preparation imported a solver')
    receipt=dict(status='PASS_DIRECT23_EXACT_STATE_DELTA_PREPARATION',
        utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),source_commit=os.environ.get('GITHUB_SHA'),
        manifest_sha256=sha(manifest_raw),prepare_source_sha256=sha(Path(__file__).read_bytes()),
        source_sha256=m['files'],states=23,parent_states=22,source_groups=len(groups),
        full_closure_clauses=m['full_closure_clauses'],global_safety_clauses=m['global_safety_clauses'],
        inherited_refinements=6805,inherited_inputs_unchanged=True,four_case_constraints=False,
        proof_capture_source_sha256=CAPTURE,reused_preparation_receipt_sha256=PARENT_PREPARATION,
        reused_controls_run=51585547781,controls_repeated=False,p196_native_queries=0,
        lean_started=False,p196_status='UNRESOLVED')
    return receipt

def main():
    need(__debug__,'Assertions must remain enabled')
    p=argparse.ArgumentParser();p.add_argument('--root',required=True,type=Path);a=p.parse_args()
    receipt=materialize(Path(__file__).resolve().parent,a.root)
    with (a.root/'direct23_preparation_receipt.json').open('x') as f:
        json.dump(receipt,f,indent=2);f.write('\n');f.flush();os.fsync(f.fileno())
    print(json.dumps(receipt,separators=(',',':')),flush=True)
if __name__=='__main__':main()
