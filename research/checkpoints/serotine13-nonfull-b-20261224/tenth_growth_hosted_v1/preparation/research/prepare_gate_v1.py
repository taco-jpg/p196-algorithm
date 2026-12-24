from pathlib import Path
import hashlib,json,re,shutil,difflib,ast
ROOT=Path('/workspace/scratch/4b38b451f007')
BASE=ROOT/'nonfull_b_tenth_fibre_run51664353056/evidence'
OUT=ROOT/'nonfull_b_tenth_growth_hosted_v1'
PREP=ROOT/'nonfull_b_tenth_growth_ci_v1'
assert not OUT.exists() and not PREP.exists()
OUT.mkdir();PREP.mkdir()
sha=lambda b:hashlib.sha256(b).hexdigest()
read=lambda p:Path(p).read_bytes()
p=json.loads(read(BASE/'pins.json')); report=json.loads(read(BASE/'receipt.json'))
assert report['status']=='FAILED' and report['workflow_commit']=='cc43c239cf8ebe4d8c3ced3bfa6d2dd93efb39f8'
for name in ['accepted_objects.py','accepted_research.py','runtime_reuse.py']:
 shutil.copyfile(BASE/'frozen_packet'/name,OUT/name)
runner=(BASE/'frozen_packet/runner.py').read_text()
changes=[
 ('Verify four new tenth-history and exact-fibre modules using48 accepted research objects.', 'Verify the four-column tenth-growth obstruction and actual196 consumer using48 accepted research objects.'),
 ("    'BDeltaOneTenthProfiles', 'BDeltaOneTenthClock', 'BTenthFibreCore', 'BTenthFibreActual']]", "    'BTenthGrowthPrefixDefs', 'BTenthGrowthPrefixActual', 'BDeltaOneTenthNongrowth']]"),
 ('NAMESPACES = {module: module for module in MODULES}', "NAMESPACES = {module: ('P196Research13.BTenthGrowthPrefix' if module.endswith(('BTenthGrowthPrefixDefs', 'BTenthGrowthPrefixActual')) else module) for module in MODULES}"),
 ('p196-r13-tenth-history-and-fibre-v1','p196-r13-tenth-growth-obstruction-v1'),
 ('fixed four-module tenth-history and fibre schema','fixed three-module tenth-growth obstruction schema'),
 ("self.p['module_count'] == 4","self.p['module_count'] == 3"),
 ('exact four new modules in dependency order','exact three new modules in dependency order'),
 ('serotine13-tenth-fibre-independent.yml','serotine13-tenth-growth-obstruction.yml'),
 ('only four new mathematical targets','only three new mathematical targets'),
 ("len(audited) == 21, 'exact21 public endpoints across four new modules'","len(audited) == 6, 'exact six public endpoints across three new modules'"),
 ("'accepted_ninth_history': 3, 'accepted_bnine_control': 1}","'accepted_ninth_history': 3, 'accepted_tenth_profiles': 1}"),
 ('exact accepted39, prefix4, Earlier1, ninth3, and BNine1 subresults','exact accepted39, prefix4, Earlier1, ninth3, and TenthProfiles1 subresults'),
 ('candidate_module_count=4, audited_declaration_count=21','candidate_module_count=3, audited_declaration_count=6'),
 ('exact complete closure: four new,91 accepted P196,48 accepted research','exact complete closure: three new,91 accepted P196,48 accepted research'),
 ("self.report['proof_module_compilations'] == 4","self.report['proof_module_compilations'] == 3"),
 ("self.report['mathematical_module_replays'] == 4","self.report['mathematical_module_replays'] == 3"),
 ("self.report['imported_audit_compilations'] == 4","self.report['imported_audit_compilations'] == 3"),
 ("self.report['native_processes_started'] == 12, 'all12 new native stages completed'","self.report['native_processes_started'] == 9, 'all nine new native stages completed'"),
 ("status='TENTH_HISTORY_AND_FIBRE_GATES_PASSED'","status='ACTUAL196_DELTA_ONE_TENTH_NONGROWTH_GATES_PASSED'"),
 ('complete_certificate_verified=False, tenth_history_consumers_verified=True,\n            different_seed_fibre_controls_verified=True, control_actual196_membership_claimed=False,', 'complete_certificate_verified=True, tenth_nongrowth_consumer_verified=True,\n            four_column_growth_obstruction_verified=True,'),
]
for before,after in changes:
 assert runner.count(before)==1,(before,runner.count(before))
 runner=runner.replace(before,after)
ast.parse(runner)
(OUT/'runner.py').write_text(runner)
(PREP/'runner.py.diff').write_text(''.join(difflib.unified_diff((BASE/'frozen_packet/runner.py').read_text().splitlines(True),runner.splitlines(True),fromfile='accepted_prior_runner.py',tofile='tenth_growth_runner.py')))
p['accepted_research_modules']=[row for row in p['accepted_research_modules'] if row['artifact_label']!='accepted_bnine_control']
del p['accepted_research_artifacts']['accepted_bnine_control']
for row in p['accepted_research_modules']:
 src=BASE/'frozen_packet'/row['source_file']; dst=OUT/row['source_file'];dst.parent.mkdir(parents=True,exist_ok=True)
 assert sha(read(src))==row['source_sha256'];shutil.copyfile(src,dst)
target=next(row for row in json.loads(read(BASE/'pins.json'))['modules'] if row['module']=='P196Research13.BDeltaOneTenthProfiles')
state=next(row for row in report['modules'] if row['module']==target['module'])
assert state['status']=='COMPILE_REPLAY_IMPORTED_AUDIT_PASSED' and state['same_object'] is True
obj=BASE/'candidate_objects/P196Research13/BDeltaOneTenthProfiles.olean'
assert sha(read(obj))==state['object_sha256_after_audit']==state['object_sha256_after_replay']==state['object_sha256_before_replay']
art=BASE.parent/'artifact17799987556.zip'
pin={'artifact_id':17799987556,'run_id':51664353056,'run_attempt':1,
 'source_commit':report['workflow_commit'],'zip_sha256':sha(read(art)),
 'aggregate_status':report['status'],'expected_conclusion':'failure',
 'receipt_sha256':sha(read(BASE/'receipt.json')),'pins_sha256':sha(read(BASE/'pins.json')),
 'runner_sha256':sha(read(BASE/'frozen_packet/runner.py'))}
p['accepted_research_artifacts']['accepted_tenth_profiles']=pin
row={'artifact_label':'accepted_tenth_profiles','module':target['module'],
 'module_status':state['status'],'source_file':'accepted_research_sources/P196Research13/BDeltaOneTenthProfiles.lean.txt',
 'source_file_in_artifact':'frozen_packet/'+target['source_file'],
 'source_bytes':target['source_bytes'],'source_sha256':target['source_sha256'],
 'object_file_in_artifact':'candidate_objects/P196Research13/BDeltaOneTenthProfiles.olean',
 'object_bytes':obj.stat().st_size,'object_sha256':sha(read(obj)),
 'audited_endpoints':target['audited_endpoints']}
p['accepted_research_modules'].append(row)
dst=OUT/row['source_file'];dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(BASE/'frozen_packet'/target['source_file'],dst)
files=[
 ('BTenthGrowthPrefixDefs',ROOT/'nonfull_b_tenth_growth/BTenthGrowthPrefixDefs.lean.txt','fd539c9c491e55f1364c998ad426ce7dadf953d70f2c91f89939d8dc7c0376dd','P196Research13.BTenthGrowthPrefix'),
 ('BTenthGrowthPrefixActual',ROOT/'nonfull_b_tenth_growth/BTenthGrowthPrefixActual.lean.txt','29f858f3ebea4c3f676feaa89e8c9caec0a756f1ee48192de5ee70471c2766f4','P196Research13.BTenthGrowthPrefix'),
 ('BDeltaOneTenthNongrowth',ROOT/'tenth_nongrowth_review/BDeltaOneTenthNongrowth.lean.txt','e4630d45f7b4cf2e2fbcad24a5508c941f021585dfaee0bb6c5571a1be04563e','P196Research13.BDeltaOneTenthNongrowth')]
p['modules']=[]
for name,src,expected,namespace in files:
 raw=read(src);assert sha(raw)==expected
 module='P196Research13.'+name;source_file='sources/P196Research13/'+name+'.lean.txt';audit_file='audits/'+name+'.lean.txt'
 dst=OUT/source_file;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(raw)
 text=raw.decode();endpoints=[namespace+'.'+x for x in re.findall(r'^theorem\s+([^\s:(]+)',text,re.M)]
 audit='import '+module+'\n'+''.join('#print axioms '+x+'\n' for x in endpoints)
 dst=OUT/audit_file;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_text(audit)
 p['modules'].append({'module':module,'namespace':namespace,'source_file':source_file,'source_bytes':len(raw),
  'source_sha256':expected,'imports':re.findall(r'^import\s+([^\s]+)',text,re.M),'audited_endpoints':endpoints,
  'audit_file':audit_file,'allowed_axioms':p['allowed_axioms'],'compile_mode':'fresh_compile'})
p['module_count']=3;p['schema']='p196-r13-tenth-growth-obstruction-v1';p['preparation_hold']=True
p['workflow_file']='serotine13-tenth-growth-obstruction.yml'
p['prior_source_checkpoint']='57380f9a220a5daff8c1ceb218749b66031936e8'
p['claims']={'accepted_native_stages_repeated':False,'canonical_whole_project_pass':False,
 'checker_rebuilt':False,'new_theorems_already_verified':False,'p196_proved_or_disproved':False,'runtime_rebuilt':False}
p['scope']={'new_modules':3,'new_public_endpoints':6,'accepted_p196_modules':91,'accepted_research_modules':48,
 'accepted_native_stages_repeated':0,'generic_four_column_obstruction':{
 'clock':[1,1,0,0,0,1,1,0,0,0],'minimum_row_width':8,'source_prefixes':[[9,13,5],[9,13,14]],
 'target_prefix':[11,11,0,0],'all_original_column_joins_retained':True,'centre_condition':False,'modular_condition':False},
 'actual196_consumer':{'minimum_t':110,'minimum_m':4,'delta':1,'tenth_predecessor_carry':0,'tenth_predecessor_width':'2*m+6',
 'tenth_predecessor_prefixes':[[5,1,9],[5,1,14],[5,6,9]],'source_checkpoint':'411f06b1ca4d34f7b7dc8af7c94c8aceed3ac314'},
 'unrelated_fibre_controls_included':False,'p196_proved_or_disproved':False}
(OUT/'README.md').write_text('''# Held tenth-growth obstruction gate

SOURCE PREPARATION ONLY. Exactly three new modules and six public endpoints are scheduled for strict compilation, same-object official replay, and separate imported axiom audits. The actual196 consumer depends on the generic ten-transition four-column obstruction. All three remain unverified until those fresh gates pass.

The48 accepted research dependencies and91 accepted P196 dependencies retain their exact source/object identities and genuine earlier gate evidence. The newest selected dependency is only the fully passed TenthProfiles subresult from the failed aggregate51664353056; no fibre Actual acceptance is inferred. The existing Defs compilation attribution and Weights missing historical post-audit hash caveat remain unchanged.

This packet is held. No workflow/ref action or local native process is authorized by its creation. The official Lean4.19 runtime and checker are restored from the exact original export; neither is rebuilt. Limits remain8GiB and1200CPU/wall seconds, one native process at a time. The coordinator owns activation on the existing temporary publisher ref.

The pending generic source snapshot is57380f9a220a5daff8c1ceb218749b66031936e8. The pending actual consumer is411f06b1ca4d34f7b7dc8af7c94c8aceed3ac314. The general P196 conjecture remains unresolved.
''')
p['prepared_files']={str(x.relative_to(OUT)):sha(read(x)) for x in sorted(OUT.rglob('*')) if x.is_file()}
(OUT/'pins.json').write_text(json.dumps(p,indent=2,sort_keys=True)+'\n')
(PREP/'intake.json').write_text(json.dumps({'status':'SOURCE_PREPARATION_ONLY','native_processes':0,
 'base_run':51664353056,'base_aggregate_status':'FAILED','selected_new_reuse':row,
 'selected_new_artifact':pin,'new_modules':p['modules'],'old_dependencies_unchanged':True,
 'runtime_unchanged':True,'held':True},indent=2)+'\n')
print(json.dumps({'packet':str(OUT),'modules':len(p['modules']),'audits':sum(len(x['audited_endpoints']) for x in p['modules']),
 'accepted_research':len(p['accepted_research_modules']),'p196':len(p['dependencies']),
 'runner_sha256':sha(read(OUT/'runner.py')),'pins_sha256':sha(read(OUT/'pins.json')),
 'helper_sha256':sha(read(OUT/'accepted_research.py')),'new_reuse_artifact':pin},indent=2))
