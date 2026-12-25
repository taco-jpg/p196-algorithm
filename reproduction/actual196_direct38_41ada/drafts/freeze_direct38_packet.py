#!/usr/bin/env python3
"""Freeze the distinct38 packet after actual accepted proof evidence is present."""
from pathlib import Path
import ast,hashlib,json

HERE=Path(__file__).resolve().parent
PACKET=HERE/'packet'
REPRESENTATION='shared-native-incoming-profile-source-sets-before-output'
EXPECTED_CORE={
 'direct38_binding.json','prefix_exclusion_direct38.py','direct38_records.py',
 'run_actual196_direct38.py','incoming_profile_adapter.py','incoming_profile_gate.py',
 'source_union_gate.py','native_proof_capture.py'}

def need(ok,message):
    if not ok:raise ValueError(message)
def sha(raw):return hashlib.sha256(raw).hexdigest()
def encoded(value):return (json.dumps(value,indent=2)+'\n').encode()
def install(path,raw):
    path.parent.mkdir(parents=True,exist_ok=True)
    need(not path.exists() or path.read_bytes()==raw,'Existing different packet file: '+str(path))
    path.write_bytes(raw)

def main():
    pin_raw=(HERE/'incoming_profile_pin.json').read_bytes();pin=json.loads(pin_raw)
    need(pin.get('status')=='CANONICAL_PASS' and pin.get('module_count')==9 and
         pin.get('endpoint_count')==62,'Complete proof pin absent')
    inherited={pin['source_union_gate'][k]['path']:pin['source_union_gate'][k]
               for k in ('primary_report','semantic_audit')}
    raw_derivation=(PACKET/'source_derivation.json').read_bytes()
    derivation=json.loads(raw_derivation)
    need(derivation['inverse_recovery']=='EXACT' and derivation['states']==38 and
         derivation['native_queries']==0 and derivation['controls_repeated'] is False,
         'Exact constructor source derivation absent')
    source=PACKET/'source';files=[]
    for p in sorted(source.rglob('*')):
        if not p.is_file():continue
        relative=p.relative_to(source)
        need('__pycache__' not in relative.parts and not p.is_symlink(),'Unexpected generated source')
        need(relative.parts[0]=='dfa196_search','Unexpected source root')
        need((len(relative.parts)==2 and relative.name in EXPECTED_CORE) or
             relative.parts[:2]==('dfa196_search','incoming_profile_proof') or
             relative.as_posix() in inherited,
             'Undeclared overlay source: '+relative.as_posix())
        raw=p.read_bytes()
        if relative.as_posix() in inherited:
            expected=inherited[relative.as_posix()]
            need(len(raw)==expected['bytes'] and sha(raw)==expected['sha256'],
                 'Inherited proof evidence changed')
        if p.suffix=='.py':ast.parse(raw,filename=str(relative))
        if p.suffix=='.olean':need(len(raw)>=64 and raw[:5]==b'olean','Invalid retained object')
        files.append({'path':relative.as_posix(),'bytes':len(raw),'sha256':sha(raw)})
    present={p['path'] for p in files}
    need({'dfa196_search/'+n for n in EXPECTED_CORE}<=present,'Missing constructor source')
    binding=json.loads((source/'dfa196_search/direct38_binding.json').read_bytes())
    need(binding['incoming_profile_gate']==pin and binding['states']==38,
         'Binding differs from actual accepted proof pin')
    need(binding['source_union_gate']==pin['source_union_gate'],'Inherited proof pin changed')
    old_manifest=json.loads((HERE/'original/direct35_manifest.exact.json').read_bytes())
    for name,target in [('prepare_direct38.py','prepare.py'),('launch_direct38.py','launch.py')]:
        raw=(HERE/name).read_bytes();ast.parse(raw,filename=name);install(PACKET/target,raw)
    predecessor=(HERE/'original/direct35_terminal_readback.original.json').read_bytes()
    need(sha(predecessor)=='34a9c817645a1b76f0035efa26077407441ffb3594e82787e014eabfe8262d64',
         'Completed35 original-query intake changed')
    install(PACKET/'predecessor_readback.json',predecessor)
    for p in (HERE/'workflow_drafts').glob('*.yml'):
        install(PACKET/'workflow_drafts'/p.name,p.read_bytes())
    manifest={'schema':'p196-incoming-profile-direct38-v1',
      'status':'SOURCE_READY_FOR_RUNTIME_PREPARATION','states':38,'parent_states':35,
      'required_workspace_root':'/workspace/scratch/41adaf5a294f',
      'parent_source_commit':'83a9f09b44732669a4998fbc30ef1dad5b590277',
      'retained_completed_refinements':6805,'full_original_closure_condition':True,
      'closure_representation':REPRESENTATION,'closure_clauses':17883941,
      'global_safety_clauses':108757,'four_case_constraints':False,
      'native_proof_capture_changed':False,
      'lean_equivalence_status':'CANONICAL_PASS_9_SOURCE_62_ENDPOINTS',
      'inherited_semantic_audit':old_manifest['semantic_audit'],
      'constructor_queries':0,'controls_repeated':False,
      'resources_proposed':{'memory_mib':6144,'total_seconds':1800,
        'solve_seconds':1500,'storage_reserve_mib':512},
      'prepare_source_sha256':sha((PACKET/'prepare.py').read_bytes()),
      'source_derivation_sha256':sha(raw_derivation),
      'proof_pin_sha256':sha(pin_raw),
      'predecessor_readback_sha256':sha(predecessor),'files':files}
    raw=encoded(manifest);install(PACKET/'manifest.json',raw)
    receipt={'schema':'p196-direct38-packet-freeze-readback-v1',
      'status':'FROZEN_FOR_FINAL_INDEPENDENT_REVIEW','manifest_sha256':sha(raw),
      'source_files':len(files),'source_bytes':sum(x['bytes'] for x in files),
      'prepare_source_sha256':manifest['prepare_source_sha256'],
      'launch_source_sha256':sha((PACKET/'launch.py').read_bytes()),
      'proof_pin_sha256':sha(pin_raw),'constructor_queries':0,
      'proof_replays':0,'source_compiles':0,'p196_status':'UNRESOLVED'}
    install(HERE/'packet_freeze_readback.json',encoded(receipt))
    print(json.dumps(receipt))

if __name__=='__main__':main()
