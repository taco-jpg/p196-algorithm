from pathlib import Path
import copy, datetime, hashlib, json, re
from collections import deque

R=Path('/workspace/scratch/4b38b451f007')
O=R/'p196_fourteenth_filter_inventory_v2'
G=R/'nonfull_b_thirteenth_controls_bool_api_v3/gate'
sha=lambda b:hashlib.sha256(b).hexdigest()
def imports(s):
    out=[]
    for line in re.findall(r'(?m)^import[ \t]+([^\r\n]+)',s):
        out.extend(line.split('--',1)[0].split())
    assert all(re.fullmatch(r'[A-Za-z_][A-Za-z0-9_.]*',x) for x in out)
    return out

old_inventory=R/'p196_fourteenth_filter_inventory_v1/source_dependency_inventory.json'
old=json.loads(old_inventory.read_text())
pins=json.loads((G/'pins.json').read_text())
supplement=json.loads((R/'p196_original_sharp_guard/accepted_dependency_source_supplement.json').read_text())
candidate={}
specs=[]
for row in old['new_modules_dependency_first']:
    sp=Path(row['source_path']); expected=row['source_sha256']
    if row['module']=='P196Research13.BThirteenthComplementaryCenterSpec':
        sp=R/'p196_thirteenth_complementary_center/BThirteenthComplementaryCenterSpec.bool_api_repaired.lean.txt'
        expected='2f34cdf10b71a78acd0f44eb94452ea321b9a012e7bc52f012df95b903bad3c3'
    specs.append((row['module'],sp,Path(row['audit_path']),expected,row['audit_sha256']))
for folder,name,src,aud in [
 ('p196_original_sharp_guard','BOriginalSharpGuard','ebb885b909c66b846035c7683b7eb958f3c026860fcc189b5a53f4fa086ef1f5','a99beab2c4dfed6510adf7c6a5dbd331fce0fe81d245e40c3a478d6d907244d4'),
 ('p196_fourteenth_original_history','BOriginalTerminalWidthBounds','fe83e431c65e04efffcd5f9e99331b9da590150c559e9183086dcc300c05c6e2','70767bbeb7e07f1ce494e3ddee9dab27ffa969bc6cb11f78e0f74ece5186085b'),
 ('p196_fourteenth_original_history','BDeltaOneFourteenthHistory','c48c934f26d31bb3611a2f17ba0b2e04c1c0b64b250a9e927dfc7a7a954e5e56','a5487cfe9c570b47ce174b7490f72454a5230241f6d0af9104d5ed2cd2a26b4f'),
 ('p196_original_sharp_fourteenth','BOriginalFourteenthHistory','376cf898cb83f2b5817802adb4ccc190aef6a2cd03125f2e009882b43fefc0e4','c7fc2d75a61d1e12de78fea1bc9883b2e299dc0433d200be54acce42d3ce4508')]:
    specs.append(('P196Research13.'+name,R/folder/(name+'.lean.txt'),R/folder/(name+'.ImportedAudit.lean.txt'),src,aud))
for module,sp,ap,sh,ah in specs:
    b,a=sp.read_bytes(),ap.read_bytes();assert sha(b)==sh and sha(a)==ah,module
    s,t=b.decode(),a.decode();ns=re.search(r'(?m)^namespace ([A-Za-z0-9_.]+)',s).group(1)
    names=[n if n.startswith('P196Research13.') else ns+'.'+n for n in re.findall(r'(?m)^#print axioms (\S+)',s)]
    assert names==re.findall(r'(?m)^#print axioms (\S+)',t)
    examples=len(re.findall(r'(?m)^example\b',t));assert examples==len(names)
    candidate[module]={'module':module,'source_path':str(sp),'source_sha256':sh,'source_bytes':len(b),
      'audit_path':str(ap),'audit_sha256':ah,'audit_bytes':len(a),'audited_endpoints':names,
      'full_type_examples':examples,'imports':imports(s),'status':'SOURCE_REVIEWED_NATIVE_PENDING'}
assert len(candidate)==21

base={r['module']:copy.deepcopy(r) for r in pins['dependencies']}
for row in pins['original_job_provenance_only_dependencies']:
    assert row['module'] not in base
    base[row['module']]=copy.deepcopy(row)
assert len(base)==93
research={}
for row in pins['accepted_research_modules']:
    sp=G/row['source_file'];b=sp.read_bytes();assert sha(b)==row['source_sha256'],row['module']
    research[row['module']]={**copy.deepcopy(row),'imports':imports(b.decode()),'source_path':str(sp),
      'status':'EXISTING_ACCEPTED_ORIGINAL_RESEARCH_METADATA_REUSE'}
supp={}
for row in supplement['additional_existing_accepted_modules']:
    sp=Path(row['source_local_path']);b=sp.read_bytes();assert sha(b)==row['source_sha256'],row['module']
    assert imports(b.decode())==row['imports'],row['module']
    supp[row['module']]=copy.deepcopy(row)
assert len(supp)==9

pending={}
for row in pins['modules']:
    b=(G/row['source_file']).read_bytes();a=(G/row['audit_file']).read_bytes()
    assert sha(b)==row['source_sha256'] and sha(a)==row['audit_sha256']
    assert imports(b.decode())==row['imports']
    pending[row['module']]={**copy.deepcopy(row),'source_path':str(G/row['source_file']),
      'audit_path':str(G/row['audit_file']),'status':'AWAIT_GENUINE_NATIVE_ACCEPTANCE',
      'object_sha256':None,'acceptance_run':None,'acceptance_receipt':None}

accepted_signature={}
intake=R/'nonfull_b_thirteenth_bool_api_run51684967296'
tuple_file=intake/'accepted_tuples.json';accepted=json.loads(tuple_file.read_text())
ep=intake/'evidence';receipt_bytes=(ep/'receipt.json').read_bytes();prior_pins_bytes=(ep/'pins.json').read_bytes()
assert sha(receipt_bytes)==accepted['artifact_pin']['receipt_sha256']
assert sha(prior_pins_bytes)==accepted['artifact_pin']['pins_sha256']
receipt=json.loads(receipt_bytes);prior_pins=json.loads(prior_pins_bytes)
for row in accepted['modules']:
    module=row['module'];assert module=='P196Research13.BTwelfthResidueSignature'
    state=next(s for s in receipt['modules'] if s['module']==module)
    target=next(s for s in prior_pins['modules'] if s['module']==module)
    assert state['status']==row['module_status']=='COMPILE_REPLAY_IMPORTED_AUDIT_PASSED'
    assert state['same_object'] is True and all(state[k]==row['object_sha256'] for k in
      ['object_sha256_before_replay','object_sha256_after_replay','object_sha256_after_audit'])
    assert pending[module]['source_sha256']==row['source_sha256']==target['source_sha256']
    accepted_signature[module]={**copy.deepcopy(row),'imports':target['imports'],
      'artifact_pin':accepted['artifact_pin'],'original_acceptance_tuple_sha256':sha(tuple_file.read_bytes()),
      'status':'GENUINE_THREE_STAGE_ACCEPTED_FROM_FAILED_AGGREGATE_REUSE_ONLY'}
    del pending[module]

groups={'base93':base,'old_research':research,'phase_guard_width_supplement':supp,
        'genuine_current_signature':accepted_signature,'pending_current13':pending,'new_candidates':candidate}
allrows={};kind={}
for label,group in groups.items():
    for module,row in group.items():
        assert module not in allrows,('duplicate module',module)
        allrows[module]=row;kind[module]=label
vis=set();active=set();topo=[];external=set()
def visit(module):
    if module in vis:return
    if module not in allrows:
        assert not(module.startswith('P196') or module.startswith('DeltaOne')),('missing project import',module)
        external.add(module);return
    assert module not in active,('import cycle',module)
    active.add(module)
    for dependency in allrows[module]['imports']:visit(dependency)
    active.remove(module);vis.add(module);topo.append(module)
for module in candidate:visit(module)
selected={label:[allrows[m] for m in topo if kind[m]==label] for label in groups}
assert len(selected['base93'])==93
assert sum(r['full_type_examples'] for r in selected['new_candidates'])==43

def shortest_path(target):
    q=deque((root,[root]) for root in candidate);seen=set()
    while q:
        m,path=q.popleft()
        if m==target:return path
        if m in seen:continue
        seen.add(m)
        for d in allrows[m]['imports']:
            if d in allrows:q.append((d,path+[d]))
    raise AssertionError(target)
formerly_extra=[r['module'] for r in pins['original_job_provenance_only_dependencies']]
paths={m:shortest_path(m) for m in formerly_extra}
assert all(m in vis for m in formerly_extra)

r70path=R/'nonfull_b_sharp_time70_intake/original/gate/pins.json'
r70=json.loads(r70path.read_text());guard=r70['modules'][0]
guard_audit_path=r70path.parent/'frozen_packet'/guard['audit_file']
guard_audit=guard_audit_path.read_bytes();assert sha(guard_audit)==guard['audit_sha256']
report={'schema':'p196-r13-exact-following21-source-closure-v2','created_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'status':'SOURCE_CLOSURE_ONLY_FOLLOWING_GATE_UNFROZEN','current13_pin_path':str(G/'pins.json'),
 'current13_pin_sha256':sha((G/'pins.json').read_bytes()),'prior_inventory_sha256':sha(old_inventory.read_bytes()),
 'counts':{k:len(v) for k,v in selected.items()},'new_endpoints':43,'topological_module_order':topo,
 'selected_by_original_evidence_family':selected,'standard_runtime_imports':sorted(external),
 'former_provenance_only_rows_now_genuine_required_imports':paths,
 'following_provenance_configuration':{'original_job_provenance_only_dependencies':[],
   'original_job_provenance_compatibility':{},
   'reason':'Both formerly excluded rows are now actual imports through accepted exact-value/phase dependencies; restore each using its original accepted tuple. Do not retain the outside-current-closure exception.'},
 'r70_guard_scope':{'original_pins_path':str(r70path),'original_pins_sha256':sha(r70path.read_bytes()),
   'original_resource_limits':r70['resource_limits'],'audit_file':str(guard_audit_path),
   'audit_sha256':sha(guard_audit),'audit_actual_bytes':len(guard_audit),
   'original_target_has_audit_bytes':'audit_bytes' in guard,
   'original_target_has_typed_examples':'typed_examples' in guard,
   'reuse_adapter_requirement':'Separate original R70 stage/pin validator: keep original600s/stack limits; do not pass this older metadata format through the new current13 full_type_audit branch or compare its stages to current1200s limits.'},
 'no_accepted13_rows_guessed':True,'native_processes':0,'objects_copied':0,
 'old_dependency_proofs_recompiled_or_replayed':0,'new_mathematical_queries':0,'ref_or_workflow_changes':0}
O.mkdir(exist_ok=True)
(O/'source_dependency_inventory.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'counts':report['counts'],'new_endpoints':43,
 'required_former_extras':paths,'pending_current13':[r['module'] for r in selected['pending_current13']],
 'receipt_sha256':sha((O/'source_dependency_inventory.json').read_bytes())},indent=2))
