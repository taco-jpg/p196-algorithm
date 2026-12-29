from pathlib import Path
import json,hashlib,re,shutil
R=Path('/tmp/p196-2fda-cp162-hosted');C=R/'local060-control';B=Path('/tmp/p196-2fda-local060/p196-2fda-native162');P=R/'local-shared-pool/p196-2fda-native162'
assert not C.exists() and not B.exists()
def pin(b):return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
cfg=json.loads((R/'local059-control/native162-inputs.json').read_bytes())
cfg.update(base_commit='b4546b49951317dc52291f536362bd5a1d5a74f4',status='FROZEN_LOCAL060_FIRST_NATIVE_ACTUAL_C2_D9_P_LEMMAS',parents=json.loads((R/'accepted-parents-through059.json').read_bytes()))
assert len(cfg['parents'])==338
accepted=json.loads((R/'acceptance-through059-global003.json').read_bytes());assert accepted['accepted_pair_count']==219
entries=[
 ('c2-six-column-obstruction','P196.Actual196C2NongrowingSixColumnObstruction','ba1a44a5f209022ffc635810edec92f9b6623095','dbd4bf549d751929a486812090240d430f18328b',2),
 ('fifteen-nine-one-joint-zero-obstruction','P196.Actual196FifteenNineOneSmallFifthObstruction','53be528084423efe8765eede2f200c98bf6ef2cd','a5e9eebc7b55aaa67f5e73367b8f9754a577a614',1),
 ('one-nine-seventeen-zero-fifth-restriction','P196.Actual196OneNineSeventeenZeroFifthRestriction','b61735db66f951101737d93f20eda6e98afc907c','73545c44f7be95f2c648b0f77fc9e2751c76df9e',1),
 ('five-family-final-p-growing','P196.Actual196TwoFourteenOuterOneZeroFiveFamilyFinalPGrowing','ec22d67233a3ea82033ae4e4b69086485d1053ec','62b798d5ac374a7a73c3ca23c2138e57833a1b36',4)]
C.mkdir();(C/'sources').mkdir();(B/'evidence').mkdir(parents=True);(B/'wire').mkdir();(B/'parents').symlink_to(P/'parents')
targets=[];seen={r['module'] for r in cfg['parents']}
for key,module,sha,intake,credit in entries:
 raw=(R/'public-blob-cache'/sha).read_bytes();assert pin(raw)['blob']==sha
 assert not any(a['source']['blob']==sha for a in accepted['accepted'])
 text=raw.decode();namespaces=re.findall(r'^namespace\s+(\S+)\s*$',text,re.M);assert len(namespaces)==1;ns=namespaces[0]
 imports=re.findall(r'^import\s+(\S+)\s*$',text,re.M);assert all(n in seen or n in ('Std','Lean') or n.startswith('Init.') for n in imports)
 exports=[ns+'.'+n for n in re.findall(r'^theorem\s+([A-Za-z0-9_]+)',text,re.M)];prints=re.findall(r'^#print axioms\s+(\S+)\s*$',text,re.M);assert [n if '.' in n else ns+'.'+n for n in prints]==exports
 assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe\s+(?:def|theorem))\b',text,re.M)
 source=C/'sources'/(module+'.lean');source.write_bytes(raw);source.chmod(0o444);(B/'wire'/sha).symlink_to(source)
 targets.append({'key':key,'module':module,'source':pin(raw),'imports':imports,'endpoints':exports,'namespace':ns,'source_only_intake':pin((R/'public-blob-cache'/intake).read_bytes()),'historical_interface_exports':[],'new_mathematical_endpoint_count':credit,'computation_support_only':False,'expected_object':None,'prior_source_invocation_count':0});seen.add(module)
cfg['targets']=targets;cfg['counts']={'accepted_parent_pairs':338,'new_target_modules':4,'target_export_entries':sum(len(t['endpoints']) for t in targets),'new_mathematical_endpoint_count':sum(t['new_mathematical_endpoint_count'] for t in targets),'provider_compilations':0,'provider_replays':0}
cfg['provenance']={'previous_accepted':pin((R/'acceptance-through059-global003.json').read_bytes()),'original059_source_commit':cfg['base_commit'],'source_only_intakes':[t['source_only_intake'] for t in targets],'execution_scope':'Four first native source executions. The original growingC2 repair and blocked original consumers are separate. Every selected source is absent from the full accepted ledger. All imported providers are reused as exact accepted objects.','accepted_provider_compilations':0,'accepted_provider_replays':0,'current_runtime_qualification':pin((Path('/tmp/p196-2fda-local059/p196-2fda-native162/evidence')/'current-runtime-payload-qualification.json').read_bytes()),'source_peer_status':{'c2-six-column-obstruction':'Existing exact source/API peer7ead074923367010fc9a164509a629aebc184194; original decisions still require native gates.','remaining_three':'Full author source contracts; first native strict, official replay and imported full audit required. No extra static peer is claimed.'}}
body=(json.dumps(cfg,indent=2)+'\n').encode();(C/'native162-inputs.json').write_bytes(body)
driver=(R/'local059-control/native162_driver.py').read_bytes();assert pin(driver)['blob']=='26cba655829a0c4b45ae26cd4f9b99f78fc19b7a';(C/'native162_driver.py').write_bytes(driver)
rows=[]
for row in cfg['parents']:
 rel=row['module'].replace('.','/')
 for kind,sub,ext in [('source','sources','.lean'),('object','lib','.olean')]:assert pin((P/'parents'/sub/(rel+ext)).read_bytes())==row[kind],(row['module'],kind)
 rows.append({'module':row['module'],'source':row['source'],'object':row['object']})
reuse={'schema':'p196.cp162.local060.exact-accepted-parent-reuse.v1','status':'PASSED','configuration':pin(body),'accepted_parent_pairs':338,'rows':rows,'provider_compilations':0,'provider_replays':0,'new_object_encodings':0,'new_source_decodes':0,'new_object_decodes':0,'shared_parent_path':str(P/'parents'),'previous_restoration':pin((R/'accepted336-materialization.json').read_bytes()),'historical013_restoration':pin((R/'historical-eightzero-restoration.json').read_bytes()),'original059_verification':pin((R/'attempt059-evidence-verification.json').read_bytes())}
(B/'evidence/materialization.json').write_text(json.dumps(reuse,indent=2)+'\n')
for name in ['runtime.json','current-runtime-payload-qualification.json']:shutil.copyfile(Path('/tmp/p196-2fda-local059/p196-2fda-native162/evidence')/name,B/'evidence'/name)
launcher=(R/'run_local059.py').read_text().replace('059','060').replace("len(cfg['parents'])==336","len(cfg['parents'])==338")
(R/'run_local060.py').write_text(launcher)
observer=json.loads((R/'local059-resource-observer-plan.json').read_bytes());observer.update(schema='p196.cp162.local060.resource-observer-plan.v1',attempt='060',launcher=pin(launcher.encode()));(R/'local060-resource-observer-plan.json').write_text(json.dumps(observer,indent=2)+'\n')
plan={'schema':'p196.cp162.local060.source-preparation.v1','configuration':pin(body),'driver':pin(driver),'launcher':pin(launcher.encode()),'counts':cfg['counts'],'targets':[{'key':t['key'],'module':t['module'],'source':t['source'],'endpoints':t['endpoints']} for t in targets],'native_started':False,'mathematical_scope':'Actual 196 C2 six-column obstruction and D9/P ancestors. No complete first-hit or global196 closure is claimed.'}
(R/'local060-preparation.json').write_text(json.dumps(plan,indent=2)+'\n');print(json.dumps(plan,indent=2))
