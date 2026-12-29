import hashlib, json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
def text(name):
    return (ROOT/name).read_text(encoding='utf-8')
def read(name):
    return json.loads(text(name))
def pin(raw):
    b=raw.encode('utf-8')
    return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(), 'sha256':hashlib.sha256(b).hexdigest(), 'bytes':len(b)}
def serialize(obj):
    return json.dumps(obj,ensure_ascii=False,indent=2)+'\n'
def put(name,obj):
    raw=serialize(obj)
    (ROOT/name).write_text(raw,encoding='utf-8')
    return pin(raw)

receipts=read('publication-companions.json')
queue=read('publication-queue.json')
if isinstance(queue,dict): queue=queue['files']
artifacts={}
for row in queue:
    role=row['role']
    rec=receipts['objects'][role]
    raw=Path(row['path']).read_text(encoding='utf-8')
    assert pin(raw)==row['pin']==rec['pin']
    assert rec['status']=='PUBLISHED_EXACT_READBACK'
    artifacts[role]={'pin':row['pin'],'local_path':row['path'],'publication_status':rec['status']}
finalizer=read('publication-finalizer.json')
assert finalizer['pin']==pin(text('finalize.py'))
assert finalizer['status']=='PUBLISHED_EXACT_READBACK'
artifacts['finalize.py']={'pin':finalizer['pin'],'local_path':str(ROOT/'finalize.py'),'publication_status':finalizer['status']}

cfg=read('configuration.json')
audit=read('audit.json')
repro=read('reproduction.json')
contract=read('complete_contract.json')
closure=read('current_closure.json')
inputs=read('input-manifest.json')
scope=read('scope.json')
native=json.loads((ROOT.parent/'native-index.json').read_text())
native_raw=(ROOT.parent/'native-index.json').read_text()
assert receipts['native_index']==pin(native_raw)
assert audit['status']=='PASS' and audit['counts']['failed']==0
assert repro['status']=='PASS' and repro['counts']['failed']==0
assert len(repro['input_pins'])==34
assert len(repro['output_pins'])==9 and len(repro['returned_object_pins'])==4

index={
 'schema':'p196.GrowingWindows157.CompletePhysicalAuthorIndex.v1',
 'author':'/root/orbit_route',
 'status':'COMPLETE_AUTHOR_NATIVE9_METADATA689_REPRODUCTION81_PEER_AND_ADOPTION_PENDING',
 'module':cfg['module'],
 'author_companion_roles':len(artifacts),
 'artifacts':artifacts,
 'whole_generated_outputs':repro['output_pins'],
 'complete_returned_objects':repro['returned_object_pins'],
 'complete_input_roles':inputs['complete_roles'],
 'complete_native_physical_index':pin(native_raw),
 'native_evidence_scope':'The native index binds all exact source, plan, closure, driver, materialization, stage results/logs and once-only opaque object transport. Empty replay text is explicitly inline. The raw object identity is not claimed as a standalone fetched Git blob.',
 'current_source':contract['source'],
 'current_object':contract['object'],
 'native_gate':contract['complete_native_result'],
 'actual_parent_peer':cfg['input_pins']['actual_parent_peer'],
 'actual_parent_peer_intake':cfg['input_pins']['actual_parent_peer_intake'],
 'actual_parent_peer_index':cfg['input_pins']['actual_parent_peer_index'],
 'counts':{'author':audit['counts'],'standalone':repro['counts']},
 'current_independent_peer':None,
 'canonical_adoption':None,
 'candidate_findings':[],
 'candidate_source_changes_after_native':[],
 'closed_work_not_repeated':{'parent_reproductions':0,'parent_proofs':0,'accepted_rebuilds':0,'object_decodes':0,'object_reencodings':0},
 'recovery':'inputs.json is a local-only dictionary; every complete role has its own exact published locator above. Reconstruct raw inputs by role; the zero-byte replay log is inline, and the current encoded object remains opaque.'
}
index_pin=put('final-index.json',index)
required={
 'module':cfg['module'],
 'source':contract['source'],
 'object':contract['object'],
 'complete_API':artifacts['complete_API.json']['pin'],
 'complete_contract':artifacts['complete_contract.json']['pin'],
 'complete_current_closure':artifacts['current_closure.json']['pin'],
 'complete_history':artifacts['complete_history.json']['pin'],
 'complete_native_bindings':artifacts['native_bindings.json']['pin'],
 'native_gate':contract['complete_native_result'],
 'complete_public_endpoints':contract['complete_public_endpoints'],
 'complete_returned_record':contract['complete_returned_record'],
 'complete_original_first_hit_segment':contract['complete_original_first_hit_segment'],
 'complete_original_incoming_predecessor':contract['complete_original_incoming_predecessor'],
 'complete_previous_record':contract['complete_previous_record'],
 'required_preservation':'Retain the exact original FirstHitSegment, SAME canonical predecessor and full maps/widths, and BOTH incoming modes. Ordinary-window restrictions are necessary conditions only; source-nine and source18 alternatives remain. No global k=1 exclusion, actual196 proof, complete converse, or unconditional two-growing obstruction is claimed.',
 'actual_parent_reviewer':'/root/cap_analysis',
 'actual_parent_peer':cfg['input_pins']['actual_parent_peer'],
 'current_independent_peer':None,
 'canonical_adoption':None
}
intake={
 'schema':'p196.GrowingWindows157.CompleteAuthorIntake.v1',
 'author':'/root/orbit_route',
 'requested_independent_reviewer':cfg['requested_independent_reviewer'],
 'status':index['status'],
 'module':cfg['module'],
 'complete_index':index_pin,
 'source':contract['source'],
 'object':contract['object'],
 'complete_API':artifacts['complete_API.json']['pin'],
 'complete_contract':artifacts['complete_contract.json']['pin'],
 'complete_closure':artifacts['current_closure.json']['pin'],
 'complete_history':artifacts['complete_history.json']['pin'],
 'complete_delta':artifacts['complete_delta.json']['pin'],
 'complete_native_bindings':artifacts['native_bindings.json']['pin'],
 'scope':artifacts['scope.json']['pin'],
 'complete_audit':artifacts['audit.json']['pin'],
 'standalone_helpers':artifacts['helpers.json']['pin'],
 'whole_reproduction':artifacts['reproduction.json']['pin'],
 'complete_input_manifest':artifacts['input-manifest.json']['pin'],
 'complete_native_physical_index':pin(native_raw),
 'native_gate':contract['complete_native_result'],
 'counts':index['counts'],
 'mathematical_dispositions':contract['mathematical_dispositions'],
 'complete_required_descendant_contract':required,
 'scope_qualifications':{k:v for k,v in scope.items() if k!='dispositions'},
 'reproduce_entrypoint':"Execute helpers.complete_reproduction_source in a namespace without __name__='__main__'; call reproduce(raw_by_role, helpers, complete_expected_outputs). It returns the report, all nine complete output texts, and four complete current dictionaries. All 81 checks already passed once; parent/native/codec work is not invoked.",
 'local_complete_handoff':str(ROOT),
 'current_independent_peer':None,
 'canonical_adoption':None,
 'candidate_findings':[],
 'candidate_changes':[],
 'history':'No failed candidate native attempt or source repair in this module. Complete inherited history is retained. Source-only and pre-execution labels are preserved as creation history; current native result is bound separately.'
}
intake_pin=put('final-intake.json',intake)
for name in ['final-index.json','final-intake.json']:
    raw=text(name)
    print(json.dumps({'role':name,'path':str(ROOT/name),'pin':pin(raw),'characters':len(raw)}))
