from pathlib import Path
import ast,hashlib,json,os,shutil

base=Path(__file__).resolve().parent
root=base/'native'
root.mkdir(exist_ok=True)
old=Path('/workspace/scratch/root468-following-lower-canonical-retry164')
pub=json.loads((base/'SOURCE_PUBLICATION_COMPLETE.json').read_text())
readback=json.loads((base/'SOURCE_READBACK_PUBLICATION_COMPLETE.json').read_text())
inputs=json.loads((old/'INPUT_BINDINGS.json').read_text())
completed=json.loads((old/'LEAN_VERIFICATION.json').read_text())
assert completed['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
def pin(p):
    b=Path(p).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
inputs.update({'status':'SOURCE165_FIRST_NATIVE_PREPARATION_DISABLED','module':'LowerNineReflectedZeroExclusion','source_commit':pub['commit'],'source_root':pub['root'],'source_readback':readback['commit'],'source_readback_root':readback['root'],'object_count':60,'explicit_imports':['UpperTenLowerNineSuccessor'],'explicit_project_imports':['UpperTenLowerNineSuccessor']})
rows=[]
for item in inputs['objects']:
    target=root/'objects'/item['relative_path'];target.parent.mkdir(parents=True,exist_ok=True)
    if not target.exists():os.link(item['path'],target)
    assert pin(target)==item['binding']
    rows.append({**item,'path':str(target),'restoration_source':item['path']})
parentobj=old/'objects/UpperTenLowerNineSuccessor.olean';newobj=root/'objects/UpperTenLowerNineSuccessor.olean'
if not newobj.exists():os.link(parentobj,newobj)
assert pin(newobj)==completed['generated_objects']['UpperTenLowerNineSuccessor']
rows.append({'module':'UpperTenLowerNineSuccessor','relative_path':'UpperTenLowerNineSuccessor.olean','path':str(newobj),'restoration_source':str(parentobj),'binding':pin(newobj),'permissions':newobj.stat().st_mode&0o777,'checked_commit':'39098c5f440c4258a8d8d4550306384fbd0ecf0b','readback_commit':'e59adb3b486d6d0c71d40a537643394e834f7061'})
inputs['objects']=rows;assert len(rows)==60 and len({x['module'] for x in rows})==60
inputs['sources']={}
for label,name in [('source','LowerNineReflectedZeroExclusion.lean'),('audit','LowerNineReflectedZeroExclusionAudit.lean')]:
    dest=root/'source'/name;dest.parent.mkdir(exist_ok=True);shutil.copy2(base/'source_packet'/name,dest)
    inputs['sources'][label]={'path':str(dest),'relative_path':name,'binding':pin(dest),'permissions':dest.stat().st_mode&0o777}
inputs['search_path']['LEAN_PATH']=str(root/'objects')+':/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/lib/lean'
(root/'INPUT_BINDINGS.json').write_text(json.dumps(inputs,indent=2)+'\n')
history=json.loads((old/'PRIOR_ATTEMPT_HISTORY.json').read_text())
history.update({'scope':'Lower-nine reflected-zero extension; entire previous lower-nine execution history carried','prior_native_attempts':3,'prior_comparable_native_seconds':'115.37173012099588','prior_full_history_lower_bound_seconds':'140.93194683299588','last_checked_component':'39098c5f440c4258a8d8d4550306384fbd0ecf0b','last_checked_readback':'e59adb3b486d6d0c71d40a537643394e834f7061','last_canonical_wrapper_seconds':'59.22419499','last_canonical_native_seconds':completed['current_comparable_native_seconds'],'last_canonical_native_processes':3,'cost_reset':False})
(root/'PRIOR_ATTEMPT_HISTORY.json').write_text(json.dumps(history,indent=2)+'\n')
original=(old/'verify_three_stages.py').read_text();runner=original;ops=[]
def replace(before,after,count=1):
    global runner
    assert runner.count(before)==count,(before,runner.count(before),count)
    runner=runner.replace(before,after);ops.append({'before':before,'after':after,'count':count})
replace("==59", "==60")
replace("'input_objects':59", "'input_objects':60")
replace("authority['fence']==3", "authority['fence']==1")
replace("authority['task']['fence']==3", "authority['task']['fence']==1")
replace('p196-f86-upperten-following-lower-nine-full51','p196-f86-lower-nine-reflected-zero-exclusion')
replace('b06c992312ba606c7a91611d08afa89a05fa65a5',pub['commit'])
replace('UpperTenLowerNineSuccessor','LowerNineReflectedZeroExclusion',2)
replace("['UpperTenLowerReturnInterior']","['UpperTenLowerNineSuccessor']")
replace("Decimal('81.70775184299588')", "Decimal('140.93194683299588')")
replace("Decimal('74.92109131599588')", "Decimal('115.37173012099588')")
replace("names=['same_lower_nine_low_zero_successor','same_u26_nine_one_fourteen_upper_ten_lower_nine_successor']", "names=['same_lower_nine_reflected_carry_one','same_lower_nine_next_eighteen_impossible','same_u26_nine_one_fourteen_lower_nine_eighteen_excluded']")
replace('audit_names=source_names', "audit_names=['literal_'+x for x in names]")
ast.parse(runner)
inverse=runner
for op in reversed(ops):
    assert inverse.count(op['after'])==op['count']
    inverse=inverse.replace(op['after'],op['before'])
assert inverse==original
(root/'verify_three_stages.py').write_text(runner)
(root/'RUNNER_EXACT_DELTA.json').write_text(json.dumps({'schema':1,'donor':str(old/'verify_three_stages.py'),'donor_binding':pin(old/'verify_three_stages.py'),'groups':ops,'whole_forward_and_inverse_exact':True,'AST_pass':True,'unchanged_stage_and_cost_logic':True,'native_executions':0},indent=2)+'\n')
(root/'DISABLED_PREPARATION.json').write_text(json.dumps({'schema':1,'native_enabled':False,'current_source_review':'PENDING_GENUINE_UNIFORM_REVIEW','current_authority':None,'source':pub['commit'],'source_readback':readback['commit'],'dependencies':60,'parent_native_reruns':0,'P196':'UNDECIDED'},indent=2)+'\n')
(root/'ROOT_PREPARATION_REVIEW.json').write_text(json.dumps({'schema':1,'status':'PASS_DISABLED_STATIC_PREPARATION','source_files':inputs['sources'],'existing59_checked_objects_unchanged':True,'one_new_parent_object':pin(parentobj),'all60_physical_hashes':True,'runtime_and_standard_map_unchanged':1476,'prior_costs_carried':history,'exact_runner_groups':len(ops),'root_source_is_author_review_only':True,'genuine_peer_pending':True,'native_executions':0},indent=2)+'\n')
packet=root/'preparation_packet';packet.mkdir(exist_ok=True)
for name in ['verify_three_stages.py','INPUT_BINDINGS.json','PRIOR_ATTEMPT_HISTORY.json','RUNNER_EXACT_DELTA.json','DISABLED_PREPARATION.json','ROOT_PREPARATION_REVIEW.json','source/LowerNineReflectedZeroExclusion.lean','source/LowerNineReflectedZeroExclusionAudit.lean']:
    target=packet/name;target.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(root/name,target)
shutil.copy2(Path(__file__),packet/'PREPARE_NATIVE.py')
manifest={str(f.relative_to(packet)):pin(f) for f in sorted(packet.rglob('*')) if f.is_file()}
(root/'PREPARATION_MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({'status':'PREPARED_DISABLED','files':len(manifest),'objects':60,'runner':pin(root/'verify_three_stages.py'),'inputs':pin(root/'INPUT_BINDINGS.json'),'inverse_groups':len(ops),'prior_lower_bound':history['prior_full_history_lower_bound_seconds'],'native':0}))
