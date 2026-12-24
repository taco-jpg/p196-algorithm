"""Freeze the authorized seven-source packet from genuine prior evidence."""
from pathlib import Path
import copy, hashlib, json, re, shutil
ROOT=Path('/workspace/scratch/4b38b451f007')
OUT=ROOT/'nonfull_b_twelfth_growth_hosted_v1'
BASE=ROOT/'nonfull_b_eleventh_growth_run51670651123/evidence'
PHASE=ROOT/'nonfull_b_phase70_intake/original/gate'
REC=ROOT/'p196_twelfth_recovery'
BNINE=ROOT/'nonfull_b_bnine_reuse_intake'
def sha(b): return hashlib.sha256(b).hexdigest()
def read(p): return json.loads(p.read_text())
def save(p,v):
 p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(v,indent=2,sort_keys=True)+'\n')
def imports(s): return re.findall(r'^import\s+([^\s]+)',s,re.M)
def copyfile(src,dst):
 dst.parent.mkdir(parents=True,exist_ok=True)
 if src!=dst: shutil.copyfile(src,dst)
 return dst.read_bytes()
p=copy.deepcopy(read(BASE/'pins.json')); original=read(BASE/'receipt.json')
pp,pr=read(PHASE/'pins.json'),read(PHASE/'receipt.json')
bp,br=read(BNINE/'pins.json'),read(BNINE/'receipt.json')
assert original['status']=='ACTUAL196_DELTA_ONE_ELEVENTH_NONGROWTH_GATES_PASSED'
assert pr['status']=='R70_CLOCK_GATE_PASSED' and br['status']=='BNINE_CONTROL_CORRECTED_GATE_PASSED'
assert pp['runtime']==bp['runtime']==p['runtime']
deps={x['module']:x for x in p['dependencies']}
for d in pp['dependencies']+bp['dependencies']:
 assert d['module'] not in deps or deps[d['module']]==d
 deps[d['module']]=d
p['dependencies']=[deps[m] for m in sorted(deps)];p['dependency_count']=len(deps)
assert p['dependency_count']==93
for name in ['accepted_objects.py','runtime_reuse.py']: copyfile(BASE/'frozen_packet'/name,OUT/name)
for row in p['accepted_research_modules']: copyfile(BASE/'frozen_packet'/row['source_file'],OUT/row['source_file'])
new_sources=[
 ('BDeltaOneTwelfthProfiles',REC/'original_5000/BDeltaOneTwelfthProfiles.lean.txt','ac522ba5dad72b9c73c018695f2f203fa5844e88beff7473f072ac5c50caf6d4'),
 ('BDeltaOneTwelfthClock',REC/'original_5000/BDeltaOneTwelfthClock.lean.txt','6a16067a7169bd02bca0b7c606783192fe0fcab38cc64e3a2fdae121aba2d2c1'),
 ('BTwelfthGrowthPrefixDefs',REC/'original_5000/BTwelfthGrowthPrefixDefs.lean.txt','e28b157aa83583e3bdc907400d31183ce3e8bada1336ea457ed23147acb4d018'),
 ('BTwelfthOddCenterDefs',REC/'original_5000/BTwelfthOddCenterDefs.lean.txt','67cf69d61160dd61ad416d89a4808e5e5e76428e8410d9c7d0dc3c3b10e511ef'),
 ('BTwelfthTargetSplit',REC/'BTwelfthTargetSplit.lean.txt','6a7eebeca04bc2912fe57b12dbba4a6d1a3abb821b44869deb24138f70342ddd'),
 ('BDeltaOneWidthPhase',OUT/'sources/P196Research13/BDeltaOneWidthPhase.lean.txt','84085299d0b78b32cb91157b6abf07602301cc6e5e4160ba2dd884d501993f22'),
 ('BTwelfthGrowthControl',REC/'BTwelfthGrowthControl.lean.txt','5a73bfc5a58672e18f37f07a4b45a3c8a07149b6d4168e56e9c85c1a82c3db8d')]
targets=[]
for name,path,expected in new_sources:
 raw=path.read_bytes();assert expected is None or sha(raw)==expected
 module='P196Research13.'+name
 namespace='P196Research13.BTwelfthGrowthPrefix' if name in ['BTwelfthGrowthPrefixDefs','BTwelfthOddCenterDefs','BTwelfthTargetSplit'] else module
 sf='sources/'+module.replace('.','/')+'.lean.txt';copyfile(path,OUT/sf)
 ep=[namespace+'.'+x for x in re.findall(r'^theorem\s+([^\s:(]+)',raw.decode(),re.M)]
 af='audits/'+name+'.lean.txt';(OUT/af).parent.mkdir(parents=True,exist_ok=True)
 (OUT/af).write_text('import '+module+'\n'+''.join('#print axioms '+x+'\n' for x in ep))
 targets.append(dict(module=module,namespace=namespace,source_file=sf,source_bytes=len(raw),source_sha256=sha(raw),imports=imports(raw.decode()),compile_mode='fresh_compile',audit_file=af,audited_endpoints=ep,allowed_axioms=p['allowed_axioms']))
assert len(targets)==7 and sum(len(x['audited_endpoints']) for x in targets)==29
new_artifacts=[
 ('accepted_eleventh_history',BASE,original,read(BASE/'pins.json'),17803126344,51670651123,'1f3083c417f80f51af4e7e42e9e21f8a1a06ceaa1ff60eb0596255023c26c378'),
 ('accepted_nine_control',BNINE,br,bp,17798565726,51659490376,'40c07d740e49170d22ea965ed4ed63c177893e06c80ac3071723266e8e4784e8')]
for label,loc,receipt,pins,aid,rid,zsha in new_artifacts:
 p['accepted_research_artifacts'][label]=dict(aggregate_status=receipt['status'],artifact_id=aid,expected_conclusion='success',pins_sha256=sha((loc/'pins.json').read_bytes()),receipt_sha256=sha((loc/'receipt.json').read_bytes()),run_attempt=1,run_id=rid,runner_sha256=receipt['runner_sha256'],source_commit=receipt['workflow_commit'],zip_sha256=zsha)
 for target in pins['modules']:
  module=target['module'];state=next(x for x in receipt['modules'] if x['module']==module)
  assert state['status']=='COMPILE_REPLAY_IMPORTED_AUDIT_PASSED'
  sf='accepted_research_sources/'+module.replace('.','/')+'.lean.txt'
  src=loc/'frozen_packet'/target['source_file'] if label=='accepted_eleventh_history' else BNINE/'BNineClockControl.lean.txt'
  raw=copyfile(src,OUT/sf)
  obytes=(BASE/'candidate_objects'/Path(*module.split('.'))).with_suffix('.olean').stat().st_size if label=='accepted_eleventh_history' else 384712
  p['accepted_research_modules'].append(dict(module=module,source_file=sf,source_bytes=len(raw),source_sha256=sha(raw),imports=imports(raw.decode()),artifact_label=label,source_file_in_artifact='frozen_packet/'+target['source_file'],object_file_in_artifact='candidate_objects/'+module.replace('.','/')+'.olean',object_bytes=obytes,object_sha256=state['object_sha256_after_audit'],module_status=state['status'],audited_endpoints=target['audited_endpoints']))
assert len(p['accepted_research_modules'])==58
phase_rows=[]
def phase_row(target,kind,source_origin,object_origin,receipt_prefix,stage_prefix,state_group,audit_origin):
 module=target['module'];receipt=read(PHASE.parent/receipt_prefix/'receipt.json');pins=read(PHASE.parent/receipt_prefix/'pins.json')
 state=next(x for x in receipt[state_group] if x['module']==module)
 sf='accepted_phase_sources/'+module.replace('.','/')+'.lean.txt';raw=copyfile(PHASE.parent/source_origin,OUT/sf);obj=(PHASE.parent/object_origin).read_bytes()
 return dict(module=module,kind=kind,source_file=sf,source_file_in_artifact=source_origin,source_bytes=len(raw),source_sha256=sha(raw),imports=imports(raw.decode()),object_file_in_artifact=object_origin,object_bytes=len(obj),object_sha256=sha(obj),audited_endpoints=target['audited_endpoints'],module_status=state['status'],original_stage_prefix=stage_prefix,original_receipt_file=receipt_prefix+'/receipt.json',original_pins_file=receipt_prefix+'/pins.json',original_log_directory=receipt_prefix if kind=='component' else 'gate/logs',original_audit_file=audit_origin,original_receipt_sha256=sha((PHASE.parent/receipt_prefix/'receipt.json').read_bytes()),original_pins_sha256=sha((PHASE.parent/receipt_prefix/'pins.json').read_bytes()),original_aggregate_status=receipt['status'],original_source_commit=receipt['workflow_commit'],original_run_id=int(receipt['workflow_run']),original_module_list=state_group)
for kind,rows,states in [('clock',pp['modules'],pr['modules']),('legacy',pp['legacy_modules'],pr['legacy_modules'])]:
 for index,target in enumerate(rows):
  module=target['module'];state=next(x for x in states if x['module']==module);temporal=state['status']=='ORIGINAL_ACCEPTED_CARRIER_REUSED'
  phase_rows.append(phase_row(target,'temporal' if temporal else kind,'gate/frozen_packet/'+target['source_file'],'gate/'+('candidate_objects/' if kind=='clock' else 'legacy_objects/')+module.replace('.','/')+'.olean','gate',None if temporal else kind+'_'+str(index).zfill(2)+'_'+module,'modules' if kind=='clock' else 'legacy_modules','gate/frozen_packet/'+target['audit_file']))
for row in pp['accepted_R13']['components']:
 module=row['module'];prefix=('gate/component_provenance/accepted_R13_r13_647/'+row.get('evidence_prefix','')).rstrip('/')
 target=next(x for x in read(PHASE.parent/prefix/'pins.json')['modules'] if x['module']==module)
 phase_rows.append(phase_row(target,'component','gate/accepted_component_objects/'+module.replace('.','/')+'.lean','gate/accepted_component_objects/'+module.replace('.','/')+'.olean',prefix,'00_'+module,'modules',None))
assert len(phase_rows)==7
p.update(schema='p196-r13-twelfth-boundary-controls-v1',module_count=7,modules=targets,preparation_hold=True,workflow_file='serotine13-twelfth-boundary-controls.yml',prior_source_checkpoint='74aaeb0d3f0dbc51689908fec6da566b3bf83c6f',accepted_phase_modules=phase_rows,accepted_phase_artifact=dict(artifact_id=17800857807,run_id=51667924997,run_attempt=1,source_commit=pr['workflow_commit'],expected_conclusion='success',zip_sha256='1261ce1dc188936ecfc1f32ca251da10d74dd417496c2ac4be5e72662fb495c4',zip_bytes=6962650,receipt_sha256=sha((PHASE/'receipt.json').read_bytes()),pins_sha256=sha((PHASE/'pins.json').read_bytes()),runner_sha256=sha((PHASE/'frozen_packet/consumer_runner.py').read_bytes()),aggregate_status='R70_CLOCK_GATE_PASSED',carrier_commit='aa587f479eaa37896560f3961f302d8ce3a889aa'),accepted_phase_temporal_carrier=pp['accepted_temporal_carrier'])
p['scope']=dict(new_modules=7,new_public_endpoints=29,accepted_p196_modules=93,accepted_research_modules=58,accepted_phase_original_modules=7,accepted_native_stages_repeated=0,p196_proved_or_disproved=False,twelfth_exclusion_claimed=False,odd_center_exclusion_claimed=False,different_seed_control_not_actual196=True,optional_residue_signature_excluded=True,accepted_phase_attribution='R70 clock1, unchanged legacy3, original Temporal1, earlier R13 components2')
p['claims']={k:False for k in p['claims']};p['claims']['twelfth_branch_excluded']=False
p['source_checkpoints']=dict(eleventh_acceptance='74aaeb0d3f0dbc51689908fec6da566b3bf83c6f',accepted_phase_carrier='aa587f479eaa37896560f3961f302d8ce3a889aa',frozen_source_carrier='74d016bc82cc6ed3ab83adce107eb242dc5747b2')
all_rows=p['dependencies']+p['accepted_research_modules']+phase_rows+targets
graph={r['module']:(r['imports'] if 'imports' in r else imports((OUT/r['source_file']).read_text())) for r in all_rows};assert len(graph)==len(all_rows)
seen=set()
def visit(m):
 if m in ['Init','Std','Lean'] or m.startswith(('Init.','Std.','Lean.')): return
 assert m in graph,('missing import',m)
 if m in seen:return
 seen.add(m)
 for c in graph[m]:visit(c)
for t in targets:visit(t['module'])
unused=set(graph)-seen
assert unused=={'P196Research13.BDeltaOneEleventhClock','P196Research13.BDeltaOneTenthClock'}
for row in p['accepted_research_modules']:
 if row['module'] in unused:(OUT/row['source_file']).unlink()
p['accepted_research_modules']=[r for r in p['accepted_research_modules'] if r['module'] not in unused]
p['scope']['accepted_research_modules']=56
graph={m:xs for m,xs in graph.items() if m in seen}
assert len(p['accepted_research_modules'])==56
save(OUT/'source_closure.json',dict(total_modules=len(graph),new_targets=7,accepted_dependencies=len(graph)-7,source_imports=graph))
p['source_closure_derived']=True;p['dependency_acceptance_complete']=True;p.pop('prepared_files')
save(OUT/'pins.scaffold.json',p)
print(json.dumps(dict(status='SEVEN_SOURCE_AND_ACCEPTED_DEPENDENCY_BINDING_PREPARED',targets=7,endpoints=29,old_p196=93,original_research=56,original_phase_objects=7,closure=len(graph),native_processes=0)))
