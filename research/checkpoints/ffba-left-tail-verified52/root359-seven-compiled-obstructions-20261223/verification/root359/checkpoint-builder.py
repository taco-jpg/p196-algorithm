from pathlib import Path
import base64,copy,gzip,json,re,sys
R=Path('/workspace/scratch/ffba608bf883');sys.path.insert(0,str(R/'verification'))
from run_fresh_std import ident,jsonraw,stripped,ALLOWED
OUT=R/'publication/root359';OUT.mkdir(parents=True,exist_ok=True)
PARENT='ae073e59e75546a8fc0da7c40c4195106ac5e7a3'
TREE='b6675af199b49ad7407e1845236e543122e5e3aa'
PREFIX='research/checkpoints/ffba-left-tail-verified52/root359-seven-compiled-obstructions-20261223'
parent=json.loads((R/'publication/root358/STATE.json').read_text())
oldinv=json.loads((R/'publication/root358/metadata/source-inventory.json').read_text())
files={f['path']:copy.deepcopy(f) for f in parent['files']};uploads=[]
for f in files.values():f['inherited_from_commit']=PARENT
def add(local,path,published=False):
 p=Path(local);v={'path':path,**ident(p.read_bytes())};files[path]=v
 if not published:uploads.append({'local_path':str(p),**v})
 return v
def data(path,obj):
 p=OUT/path;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(jsonraw(obj));return add(p,path)
def headers(s):
 return [s[m.start():s.index(':= by',m.start())] for m in re.finditer(r'(?m)^theorem\s+',s)]
selected={s['module']:copy.deepcopy(s) for s in oldinv['sources']}
core={p['module']:p for p in json.loads((R/'verification/Root357_Recovery/accepted-core958.json').read_text())['pairs']}
manifest=json.loads((R/'coordination/Root359_project_manifest.json').read_text())
passes=[];attempts=[];families={};revisions=[];new=[]
for path in sorted((R/'verification/Project359/runs').glob('*/RESTORABLE_RECEIPT.json')):
 packet=json.loads(path.read_text());z=packet['result'];m=z['module'];si=z['source_identity'];raw=packet['exact_source_utf8'].encode()
 assert ident(raw)==si and z['source_identity_after']==si
 families.setdefault(m,[]).append(packet)
 add(path,'verification/root359/project-attempts/'+path.parent.name+'.json',True)
 add(path.parent/'source.lean','history/root359/source-versions/'+si['git_blob']+'.lean')
 attempts.append({'module':m,'source':si,'receipt':ident(path.read_bytes()),'status':z['status'],'seconds':z['elapsed_seconds'],'exit_code':z['exit_code']})
 if not z['status'].startswith('PASS'):continue
 assert z['exit_code']==0 and z['axiom_audit']['passed'] and z['dependencies_unchanged']
 assert all(set(a['axioms_in_reported_order'])<=set(ALLOWED) for a in z['axiom_audit']['actual_ordered_reports'])
 assert ident(gzip.decompress(base64.b64decode(packet['object_gzip_base64'])))==z['object_identity']==ident(Path(z['object_path']).read_bytes())
 e=next(e for e in manifest['sources'] if e['module']==m);assert e['identity']==si
 if m not in selected:
  selected[m]={'module':m,'identity':si,'body_count':len(e['theorems']),'audit_count':len(e['audits']),'imports':[{'module':x} for x in e['imports']],'provenance':'Root359:new_raw_obstruction'};new.append(m)
 elif selected[m]['identity']!=si:revisions.append({'module':m,'original':selected[m]['identity'],'selected':si})
 selected[m].update({'identity':si,'status':'LEAN_VERIFIED_PROJECT_LOCAL_SCOPE','original_execution_receipt':ident(path.read_bytes()),'named_audits':e['audits']})
 add(path.parent/'source.lean','source/'+m.replace('.','/')+'.lean',True)
 passes.append({'module':m,'source':si,'object':z['object_identity'],'receipt':ident(path.read_bytes()),'axiom_reports':z['axiom_audit']['actual_ordered_reports'],'seconds':z['elapsed_seconds'],'public_header_unchanged':True,'restorable_object_verified':True})
assert len(attempts)==16 and len(passes)==7
for m,ps in families.items():
 t=ps[0]['exact_source_utf8'];h=headers(t);o=re.findall(r'(?m)^set_option.*$',t);a=re.findall(r'(?m)^#print axioms.*$',t)
 for p in ps[1:]:
  t=p['exact_source_utf8'];assert headers(t)==h and re.findall(r'(?m)^set_option.*$',t)==o and re.findall(r'(?m)^#print axioms.*$',t)==a
for suffix,path,sha in [
 ('RootEightB581Row107U9SevenC16SixthCellPhysical',R/'verification/C16Peer/input_actual.lean','25be53507e12b7450515d8e4d1b43beabb17e802'),
 ('RootEightB581Row107U9SevenFourthElevenSourceTenPhysical',R/'source/B537DContinuation/New/P196/UniformCapLeftTailDynamics/RootEightB581Row107U9SevenFourthElevenSourceTenPhysical.lean','af7569c220305d7255c93e1adff2207e2ba250b8'),
 ('RootEightB581Row107U9SevenC16ExclusionPhysical',R/'source/B581C16Continuation/P196/UniformCapLeftTailDynamics/RootEightB581Row107U9SevenC16ExclusionPhysical.lean','6ce90bc1535885d466e724190d35db94d26d0b63')]:
 module='P196.UniformCapLeftTailDynamics.'+suffix;raw=path.read_bytes();s=raw.decode();si=ident(raw)
 assert si['git_blob']==sha and module not in selected
 count=len(re.findall(r'(?m)^theorem\s+',stripped(s)));ac=len(re.findall(r'(?m)^#print axioms ',stripped(s)));assert count==ac==1
 selected[module]={'module':module,'identity':si,'body_count':count,'audit_count':ac,'imports':[{'module':x} for x in re.findall(r'(?m)^import (.+)$',s)],'provenance':'Root359:original_guard_attachment','status':'SOURCE_API_REVIEWED_NOT_COMPILED'}
 new.append(module);add(path,'source/'+module.replace('.','/')+'.lean',True)
for s in selected.values():
 for i in s['imports']:
  m=i['module']
  if m in selected:
   t=selected[m]
   if i.get('sha256') and i['sha256']!=t['identity']['sha256']:i['prior_binding_before_root359']={k:i[k] for k in ['bytes','sha256','git_blob','status'] if k in i}
   i.update(t['identity']);i['status']='SELECTED_LEAN_VERIFIED_SOURCE' if t['status'].startswith('LEAN_VERIFIED') else 'SELECTED_SOURCE_ONLY_NOT_COMPILED'
  elif m in core:
   p=core[m]
   if 'sha256' not in i:i.update({'source_sha256':p['source_sha256'],'sha256':p['source_sha256'],'object_sha256':p['object_sha256'],'status':'ACCEPTED_CORE958_REUSED_INTERFACE'})
  else:assert 'status' in i,'Unbound new import '+m
seen=set();active=set()
def visit(m):
 assert m not in active,'Cycle'
 if m in seen:return
 active.add(m)
 for i in selected[m]['imports']:
  if i['module'] in selected:visit(i['module'])
 active.remove(m);seen.add(m)
for m in selected:visit(m)
sources=list(selected.values());verified=[s for s in sources if s['status'].startswith('LEAN_VERIFIED')]
assert len(sources)==409 and sum(s['body_count'] for s in sources)==601
assert len(verified)==20 and sum(s['body_count'] for s in verified)==28
inventory=copy.deepcopy(oldinv)
inventory.update({'schema':'FFBA_ROOT359_SELECTED_SOURCE_INVENTORY_V1','parent_commit':PARENT,'sources':sources,'modules':409,'bodies':601,'audit_directives':601,'source_bytes':sum(s['identity']['bytes'] for s in sources),'new_modules':6,'new_bodies':6,'new_source_bytes':sum(selected[m]['identity']['bytes'] for m in new),'revised_modules':2,'revised_bodies':2,'revised_source_byte_delta':sum(r['selected']['bytes']-r['original']['bytes'] for r in revisions),'verified_modules':20,'verified_bodies':28,'standalone_verified_modules':10,'standalone_verified_bodies':17,'project_verified_modules':10,'project_verified_bodies':11,'pending_modules':389,'pending_bodies':573,'new_actual_verified_modules':7,'new_actual_verified_bodies':8})
inventory['selected_import_graph'].update({'modules':409,'visited':409,'cycle':False})
add(R/'publication/root358/metadata/source-inventory.json','history/root358/source-inventory.json',True)
invref=data('metadata/source-inventory.json',inventory)
vers=data('metadata/root359-source-versions.json',{'schema':'FFBA_ROOT359_SOURCE_VERSIONS_V1','inherited_replacements':revisions,'new_selected_modules':new,'all_public_headers_options_audits_unchanged':True,'families':{m:[p['result']['source_identity'] for p in ps] for m,ps in families.items()},'attempts':attempts})
idx=data('verification/root359/RESULTS.json',{'schema':'FFBA_ROOT359_ACTUAL_PROJECT_RESULTS_V1','selected_passes':passes,'attempts':attempts,'new_verified_modules':7,'new_verified_bodies':8,'invocations':16,'rejected_source_versions':9,'source_families_repaired':5,'core958_unchanged':True,'official_same_object_checker_replay':False,'P196_resolved':False})
deps=[]
for base in ['DependencyBuild358','DependencyBuild359_Layer01']:
 for path in sorted((R/'verification'/base/'runs').glob('*/RESTORABLE_RECEIPT.json')):
  packet=json.loads(path.read_text());z=packet['result'];assert z['status']=='PASS_LOCAL_DEPENDENCY_BUILD' and z['object_matches_original_hash'] and z['axiom_audit']['passed']
  assert ident(gzip.decompress(base64.b64decode(packet['object_gzip_base64'])))==z['object_identity']
  ref=add(path,'verification/root359/dependency-builds/'+base+'/'+path.parent.name+'.json',True)
  deps.append({'module':z['module'],'source':z['source_identity'],'object':z['object_identity'],'receipt':ref,'new_theorem_credit':0})
assert len(deps)==17
depref=data('verification/root359/DEPENDENCY_RESTORATION.json',{'scope':'LOCAL_DEPENDENCY_BUILD','new_theorem_credit':0,'rebuilt_exact_accepted_modules':17,'all_objects_match_historical_hashes':True,'original_pairs_copied':266,'total_available_accepted_pairs_at_snapshot':283,'results':deps,'original_core_and_unknown_holds_unchanged':True})
for local,path,pub in [
 ('publication/root358/STATE.json','history/root358/STATE.json',True),
 ('publication/root358/FINAL_VERIFICATION.json','coordination/root358-final-verification.json',True),
 ('coordination/Root359_project_manifest.json','coordination/root359-project-manifest.json',False),
 ('coordination/Root359_project_reservation_readback.json','coordination/root359-project-reservation.json',False),
 ('coordination/Root359_dependency_remaining150_scope_readback.json','coordination/root359-remaining150-scope.json',False),
 ('verification/DependencyBuild358/MANIFEST.json','verification/root359/dependency-builds/first-nine-manifest.json',True),
 ('verification/DependencyBuild358/SOURCES_AND_AUDITS.json','verification/root359/dependency-builds/first-nine-source-audits.json',True),
 ('verification/DependencyBuild359_Layer01/PUBLICATION_INDEX.json','verification/root359/dependency-builds/layer01-publication.json',True),
 ('verification/DependencyBuild358_Next/C16_C15_D_ACCEPTED_SCOPE.json','verification/root359/dependency-builds/next-target-scope.json',True),
 ('verification/C16Peer/COMPLETE_PEER.json','reviews/root359/C16-independent-peer.json',True),
 ('verification/C16Peer/COMPLETE_PEER_API.json','reviews/root359/C16-independent-complete-api.json',True),
 ('verification/C16Peer/input_actual_author.json','reviews/root359/C16-original-author.json',True),
 ('verification/C16Peer/input_actual_api.json','reviews/root359/C16-original-api.json',True),
 ('source/B537DContinuation/New/history/COMPLETE_AUTHOR_SOURCE01.json','reviews/root359/D-original-author-source01.json',True),
 ('source/B537DContinuation/New/history/COMPLETE_API_SOURCE01.json','reviews/root359/D-original-api-source01.json',True),
 ('verification/run_project359.py','verification/root359/project-controller.py',False),
 ('verification/build_root359.py','verification/root359/checkpoint-builder.py',False)]:add(R/local,path,pub)
summary={'selected_modules':409,'selected_bodies':601,'verified_modules':20,'verified_bodies':28,'new_verified_modules':7,'new_verified_bodies':8,'pending_modules':389,'pending_bodies':573,'new_modules':6,'inherited_source_revisions':2,'repaired_source_families':5,'project_invocations':16,'rejected_versions':9,'accepted_original_pairs_copied':266,'accepted_dependency_builds':17,'accepted_available_at_snapshot':283}
review=data('reviews/root359/root-integration.json',{'schema':'FFBA_ROOT359_ROOT_INTEGRATION_V1','summary':summary,'results':idx,'versions':vers,'dependency_restoration':depref,'all_selected_objects_restored_and_compared':True,'all_selected_audits_clean':True,'complete_public_headers_options_and_audits_preserved':True,'P196_resolved':False,'scope':'Actual Lean4.19 compilation with named axiom audits; no additional official same-object checker replay claimed.'})
files['reviews/root359/C16-exclusion-author.json']={'path':'reviews/root359/C16-exclusion-author.json','bytes':32573,'git_blob':'736a4178ea91b61fe0cb5610884fad50466ece34','sha256':'7a154eb6a9c01cc0b7dc603af5b304a2537193bd32d4c0b7a7920f1dfdfb3247'}
files['reviews/root359/C16-exclusion-api.json']={'path':'reviews/root359/C16-exclusion-api.json','bytes':1472550,'git_blob':'94b8f3a4fb6c8a903d620975122b3679b9ebaab7','sha256':'255f4d2686b7392428a7899c15c3673ff7e8c36a8ec1fecc595c68719cec7d2f'}
readme='''# Root359 — seven additional obstruction modules compiled

Seven project modules now pass official Lean4.19 compilation 和 all eight named axiom audits. The exact results include the zero-state phase44/46 implication, low0/outer1 excess exclusion, phase46/48 D state refinement, positive aligned-head bound, D source10 following-port restriction, complete33-field C16 sixth-cell cut, 和 complete17-field phase40/42 C16 predecessor cut. Three original-orbit attachment sources are retained as uncompiled, including the new conditional C16 exclusion.

The C16 proofs preserve all complete source/image maps, literal terminal borders 和 distinct carry ports. Five source families required proof-only repairs. All16 exact invocations are retained: seven PASS 和 nine rejected versions. Failed memory, namespace, arithmetic 和 elaboration checks are never counted as theorems. Every successful object is restorable from its complete receipt; all restored bytes match the actual compiled object.

Selected scope:409 modules/601 audited bodies. Verified:20 modules/28 bodies. Pending:389 modules/573 bodies. The new scope adds three raw obstruction modules 和 three uncompiled original-guard attachments. Existing accepted mathematical results are reused directly.

Seventeen unchanged accepted-source dependency builds separately restored missing binaries; all66 named audits passed 和 every produced object matches its historical hash. They carry zero new theorem credit. Together with266 original copied pairs,283 accepted pairs are available at this checkpoint. The remaining exact accepted dependency continuation is separately assigned to Env; external project boundaries are checked against registry1053, consumed732 和 Native61 before invocation.

P196, actual196 entry, unrestricted First228 和 physical closure remain OPEN. B537 retains h29/B9. The original88992 UNKNOWN/no-reentry hold, Native05 closure 和 Native737 unentered status remain unchanged. B581's original C16 exclusion source6ce90bc1 retains all original guards but remains uncompiled; C15 also remains. B537 continues the original D restriction. No raw conditional cut is promoted to a proof of P196.
'''
p=OUT/'README.md';p.write_text(readme);add(p,'README.md')
state=copy.deepcopy(parent);state.update({'schema':'p196-ffba-root359-state-v1','checkpoint':359,'prefix':PREFIX,'parent_commit':PARENT,'parent_tree':TREE,'parent_state':ident((R/'publication/root358/STATE.json').read_bytes()),'root_author':review,'source_versions':vers})
state['source_scope']={'modules':409,'bodies':601,'audit_directives':601,'bytes':inventory['source_bytes'],'compiled':20,'compiled_modules':20,'compiled_bodies':28,'pending_modules':389,'pending_bodies':573,'inherited_modules':403,'new_modules':6,'new_bodies_net':6,'revised_modules':2,'modified_proof_families':5,'inventory':'metadata/source-inventory.json','status':inventory['status']}
state['host_recovery']={'status':'OFFICIAL_LEAN_4_19_FUNCTIONAL','new_selected_passes':7,'result_index':idx,'accepted_original_pairs_installed':266,'accepted_dependency_builds':17,'available_accepted_pairs':283,'dependency_build_index':depref,'new_theorem_credit_from_restoration':0}
state['qualifications']=['Seven more selected project modules/eight audited bodies compile.','All public statements/options/audit directives are unchanged across measured repairs.','409/601 selected;20/28 verified;389/573 pending.','Seventeen unchanged accepted-source local builds match historical objects and have zero new theorem credit.','Original full-orbit C16/D attachments remain uncompiled.','P196/entry/First228/physical closure remain open;88992 remains UNKNOWN/no replacement.']
state['active_continuation']={'original_C16_exclusion':{'owner':'b581_residual','source':'6ce90bc1535885d466e724190d35db94d26d0b63','status':'SOURCE_SEALED_RAW33_AND_PREDECESSOR17_COMPILED_ORIGINAL_ATTACHMENT_UNCOMPILED'},'original_D_restriction':{'owner':'b537_residual','status':'RAW_TAIL_PORT_COMPILED_ORIGINAL_ATTACHMENT_PENDING'},'accepted_dependencies':{'owner':'environment_recovery','status':'REMAINING150_EXACT_ACCEPTED_SOURCES_DELEGATED'},'selected_project_checks':{'owner':'root','status':'RESOLVE_CURRENT_OWNERSHIP_AND_MINIMAL_ORIGINAL_IMPORT_CHAIN'}}
state['parent_scope_review']={'commit':PARENT,'modules':403,'bodies':595,'files':1109,'verified_modules':13,'verified_bodies':20}
state['mathematical_content']['root359_actual_Lean_results']=passes
state['coordination']['root359_project_readback']='coordination/root359-project-reservation.json'
state['files']=list(files.values());state['publication_file_count']=len(files)+1
p=OUT/'STATE.json';p.write_bytes(jsonraw(state));st=add(p,'STATE.json')
publication={'schema':'FFBA_ROOT359_PUBLICATION_MANIFEST_V1','parent_commit':PARENT,'parent_tree':TREE,'prefix':PREFIX,'state':st,'summary':summary,'files':list(files.values()),'uploads':uploads}
(OUT/'PUBLICATION_MANIFEST.json').write_bytes(jsonraw(publication));(OUT/'TREE_ELEMENTS.json').write_bytes(jsonraw([{'path':f['path'],'mode':'100644','type':'blob','sha':f['git_blob']} for f in files.values()]))
print(json.dumps({'summary':summary,'state':st,'files':len(files),'uploads':len(uploads)},indent=2))
