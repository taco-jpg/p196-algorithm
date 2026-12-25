from pathlib import Path
import base64,hashlib,json,os,stat,zipfile,zlib
R=Path('/workspace/scratch/2fda1e9ac317')
OLD=R/'cap_analysis/recovery01_delta10'
OUT=Path('/dev/shm/p196_root_delta11_2fda1e9ac317')
OUT.mkdir(exist_ok=True)
sha=lambda b:hashlib.sha256(b).hexdigest()
git=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def encode(b):return {'encoding':'zlib-base64','data':base64.b64encode(zlib.compress(b,9)).decode(),'bytes':len(b),'sha256':sha(b)}
def decode(d):
 b=zlib.decompress(base64.b64decode(d['data'],validate=True))
 assert sha(b)==d['sha256'] and len(b)==d['bytes']
 return b
def dump(n,d):
 b=(json.dumps(d,sort_keys=True,indent=2,ensure_ascii=True)+'\n').encode()
 p=OUT/n;assert not p.exists();p.write_bytes(b);p.chmod(0o444)
 return {'path':str(p),'sha256':sha(b),'bytes':len(b),'blob':git(b)}
oldb=(OLD/'ACCEPTED299_TO309_DELTA_BUNDLE.json').read_bytes()
assert sha(oldb)=='ddff3edbcc58f372da1c452102ef89a2b993323a46ff40026c40e85a4086ed98'
p=json.loads(oldb);old_manifest=json.loads((OLD/'ACCEPTED299_TO309_DELTA_MANIFEST.json').read_bytes())
assert p['added_pair_count']==10 and p['member_count']==20
base=json.loads(p['old_registry']['utf8']);prior=json.loads(p['new_registry']['utf8'])
newb=(R/'restored_after_native05/root_checkpoint33/ACCEPTED_PAIR_REGISTRY_LIVE.json').read_bytes()
assert sha(newb)=='4b215713567ff6a453aa9fee89ceba4fc0b4a62d14ca6f01305433a441bf4dbe'
new=json.loads(newb)
maps=[{x['module']:x for x in q['pairs']} for q in [base,prior,new]]
B,P,N=maps
assert (len(B),len(P),len(N))==(299,309,310)
assert all(P[n]==v==N[n] for n,v in B.items())
assert all(N[n]==v for n,v in P.items())
extra=set(N)-set(P);assert extra=={'P196.NeutralNineCap.EightBulkFourteenTenClosingRows'}
added=set(N)-set(B);assert len(added)==11
rb=(R/'restored_after_native05/root_hosted_continuation02/accepted/ready/ROOT_ACCEPTANCE.json').read_bytes()
assert sha(rb)=='422b35c1f0e22f2823ca50639459dbc2e8c07475c5a019c96b32274b070d0193' and git(rb)=='ff8813d42c3fe673c06e3b9bc00b9cd834b25883'
receipt=json.loads(rb)
assert receipt['schema']=='p196.root-original-hosted-continuation02-acceptance.v1'
assert receipt['status']=='ACCEPT_COMPLETE_ORIGINAL_TRIPLES_ONLY'
assert receipt['input_count']==304 and receipt['all608_input_bytes_verified']
assert receipt['new_accepted_count']==1 and receipt['new_endpoint_count']==2
assert receipt['run_id']=='51720408338' and receipt['run_attempt']==1
assert receipt['source_commit']=='2d1d7c765b12bf5697c19f196f9d9352c030a69e'
assert receipt['original_master_status_unchanged']=='failed'
assert receipt['proof_tool_invocations_by_this_audit']==0
all_receipts={}
for group,item in p['root_acceptance_receipts'].items():
 b=decode(item);assert git(b)==item['blob']
 all_receipts[group]=json.loads(b)
all_receipts['ready']=receipt
fresh=[];identities={}
for group,a in all_receipts.items():
 for pair in a['accepted_pairs']:
  name=pair['module'];assert name in added
  assert [s['stage'] for s in pair['stages']]==['build','replay','endpoint_audit']
  assert all(s['exit_code']==0 for s in pair['stages'])
  for kind,prefix,ext in [('source','sources/','.lean'),('object','lib/','.olean')]:
   path=Path(pair[kind+'_path']);st=path.stat();assert stat.S_ISREG(st.st_mode) and stat.S_IMODE(st.st_mode)==0o444
   b=path.read_bytes();h=sha(b);assert h==pair[kind+'_sha256']==N[name][kind+'_sha256']
   rel=prefix+name.replace('.','/')+ext
   identities[str(path)]=(st.st_dev,st.st_ino,st.st_size,stat.S_IMODE(st.st_mode),st.st_nlink)
   if name in P:assert b==decode(p['files'][rel])
   else:p['files'][rel]={'module':name,'kind':kind,'mode':0o444,**encode(b)}
   fresh.append({'group':group,'module':name,'kind':kind,'path':str(path),'relative':rel,'sha256':h,'bytes':len(b),'mode':0o444})
assert len(fresh)==22 and len({x['relative'] for x in fresh})==22
archive=Path('/dev/shm/p196_root_continuation02/P196_HostedContinuation02_Ready_Original.zip')
assert sha(archive.read_bytes())=='dafcb1e7d628e2194dbeaddffb25ccb80f852a8dcde0143a6a598d1fb5f3a12d'
original=[]
with zipfile.ZipFile(archive) as z:
 for name,pin in receipt['checked_original_files'].items():
  b=z.read(name);assert sha(b)==pin['sha256'] and len(b)==pin['bytes']
  original.append({'path':name,**pin})
for path,identity in identities.items():
 st=Path(path).stat();assert identity==(st.st_dev,st.st_ino,st.st_size,stat.S_IMODE(st.st_mode),st.st_nlink)
p['schema']='p196.accepted299-to310.exact-readonly-delta-bundle.v1'
p['checkpoint']={'registry_blob':'836083701e0268a55b36bb0d17bb7708764aafba','registry_sha256':sha(newb),'scope':'Immutable root310 snapshot, including the one original Continuation02 accepted pair; active03 excluded.'}
p['new_registry']={'blob':'836083701e0268a55b36bb0d17bb7708764aafba','sha256':sha(newb),'bytes':len(newb),'count':310,'utf8':newb.decode()}
p['pairs']=[N[n] for n in sorted(added)]
p['root_acceptance_receipts']['ready']={'blob':git(rb),'root_receipt_scope':'One original strict/replay/imported-endpoint accepted triple from terminal Continuation02; the failed target and unattempted successors remain unchanged.',**encode(rb)}
p['added_pair_count']=11;p['member_count']=22
p['raw_member_bytes']=sum(f['bytes'] for f in p['files'].values())
p['total_raw_member_bytes']=p['base_raw_member_bytes']+p['raw_member_bytes']
bundle=dump('ACCEPTED299_TO310_DELTA_BUNDLE.json',p)
raw=(OUT/'ACCEPTED299_TO310_DELTA_BUNDLE.json').read_bytes();parts=[]
for i,start in enumerate(range(0,len(raw),2*1024**2)):
 b=raw[start:start+2*1024**2];n=f'delta-part-{i:03d}.jsonpart';path=OUT/n;assert not path.exists();path.write_bytes(b);path.chmod(0o444)
 parts.append({'index':i,'name':n,'path':str(path),'blob':git(b),'sha256':sha(b),'bytes':len(b)})
assert b''.join(Path(x['path']).read_bytes() for x in parts)==raw
prep={'schema':'p196.accepted299-to310.data-preparation.v1','status':'EXACT_IMMUTABLE_DATA_PACKAGED_NO_PROOF_EXECUTION','base_delta10':{'bundle_blob':git(oldb),'bundle_sha256':sha(oldb),'bytes':len(oldb),'unchanged':True},'registry310':{'blob':'836083701e0268a55b36bb0d17bb7708764aafba','sha256':sha(newb),'bytes':len(newb)},'old299_records_unchanged':True,'prior309_records_unchanged':True,'all22_raw_members_freshly_rehashed':fresh,'new_ready_original_artifact':{'artifact_id':17824600033,'sha256':sha(archive.read_bytes()),'bytes':archive.stat().st_size,'library_file_id':'libfile_a8cee79ae1148191a3ef2777cdbc2e52'},'all_ready_root_checked_original_records_freshly_rehashed':original,'modes_inodes_sizes_linkcounts_unchanged':True,'old299_raw_files_rehashed_by_this_packager':False,'unchanged_original299_hydrator_still_required':True,'proof_invocations':0,'hydrator_invocations':0,'accepted_proof_rebuilds':0,'later_active03_results_included':False,'bundle':bundle,'parts':parts,'source':{'path':str(Path(__file__)),'sha256':sha(Path(__file__).read_bytes()),'bytes':Path(__file__).stat().st_size,'blob':git(Path(__file__).read_bytes())}}
preppin=dump('DELTA11_DATA_PREPARATION_BINDING.json',prep)
m=old_manifest.copy();m['schema']='p196.accepted299-to310.exact-hydration-delta-manifest.v1'
m['checkpoint']=p['checkpoint'];m['new_registry']={k:p['new_registry'][k] for k in ['count','blob','sha256','bytes']}
m['bundle']={'schema':p['schema'],'blob':bundle['blob'],'sha256':bundle['sha256'],'bytes':bundle['bytes'],'added_pairs':11,'member_count':22,'raw_member_bytes':p['raw_member_bytes'],'total_raw_member_bytes':p['total_raw_member_bytes']}
m['parts']=[{k:x[k] for k in ['index','blob','sha256','bytes']} for x in parts]
m['root_acceptance_receipts']={g:{k:v for k,v in r.items() if k not in ['encoding','data']} for g,r in p['root_acceptance_receipts'].items()}
m['pairs']=p['pairs'];m['member_bindings']={n:{k:r[k] for k in ['module','kind','sha256','bytes','mode']} for n,r in p['files'].items()}
m['preserved_prior_deltas']=old_manifest['preserved_prior_deltas']+[{'manifest_blob':'62f90001c27e9038eed347e534de73edaa532683','manifest_sha256':'396140c7b0a8f93f8dd0257ae423c95496e00fb2d78ef32fbdef72f54acf6c49','unchanged':True}]
m['preparation']={**preppin,'all22_raw_members_freshly_rehashed':True,'ready_original_records_rehashed':len(original),'modes_inodes_sizes_linkcounts_unchanged':True,'old299_raw_objects_rehashed_here':False}
manifest=dump('ACCEPTED299_TO310_DELTA_MANIFEST.json',m)
(OUT/'ACCEPTED_PAIR_REGISTRY_310.json').write_bytes(newb);(OUT/'ACCEPTED_PAIR_REGISTRY_310.json').chmod(0o444)
result={'manifest':manifest,'bundle':bundle,'parts':parts,'preparation':preppin,'registry':m['new_registry'],'counts':{'pairs':310,'added_pairs':11,'files':620,'added_files':22,'added_raw_bytes':p['raw_member_bytes'],'total_raw_bytes':p['total_raw_member_bytes'],'ready_original_records':len(original)},'proof_invocations':0}
dump('DELTA11_DATA_PREPUBLICATION.json',result)
print(json.dumps(result))
