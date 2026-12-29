import pathlib,json,hashlib,base64
ROOT=pathlib.Path('/workspace/scratch/p196-388-N1122-high-native-v114')
OUT=ROOT/'portable';OUT.mkdir(exist_ok=True)
def pin(p):
 p=pathlib.Path(p);b=p.read_bytes();return {'path':str(p),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def pbytes(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def write(path,data):
 path=pathlib.Path(path);path.parent.mkdir(parents=True,exist_ok=True)
 raw=json.dumps(data,ensure_ascii=False,indent=2)+'\n'
 with path.open('x') as f:f.write(raw)
 return pin(path)
R=json.loads((ROOT/'RESULT.json').read_text());P=json.loads((ROOT/'PLAN.json').read_text());C=json.loads((ROOT/'CONFIG.json').read_text())
assert R['status']!='RUNNING'
assert not (OUT/'OBJECT_ARCHIVE.json').exists()
objects=[];parts=[]
for kind,obj in R.get('outputs',{}).items():
 src=pathlib.Path(obj['path']);b=src.read_bytes();assert pbytes(b)=={k:obj[k] for k in ('bytes','sha256','git_blob')}
 count=(len(b)+131071)//131072;these=[]
 for j in range(count):
  raw=b[j*131072:(j+1)*131072];encoded=base64.b64encode(raw).decode()
  data={'schema':'p196-388-N1122-object-part-v1','kind':kind,'part':j,'parts':count,'offset':j*131072,'raw_bytes':len(raw),'raw_sha256':hashlib.sha256(raw).hexdigest(),'data_base64':encoded}
  item=write(OUT/'object-parts'/kind/f'{j:04d}.json',data)
  assert item['bytes']<=196608
  item.update({'kind':kind,'part':j,'raw_bytes':len(raw),'encoded_bytes':len(encoded)})
  these.append(item);parts.append(item)
 reconstructed=b''.join(base64.b64decode(json.loads(pathlib.Path(x['path']).read_text())['data_base64']) for x in these)
 assert reconstructed==b
 objects.append({'kind':kind,'whole':obj,'whole_git_blob_upload_status':'COMPUTED_ONLY_NOT_UPLOADED_WHOLE','parts':these,'raw_roundtrip_exact':True})
archive=write(OUT/'OBJECT_ARCHIVE.json',{'schema':'p196-388-N1122-object-archive-v1','native_status':R['status'],'source':R['selected']['source'],'module':R['module'],'objects':objects,'raw_chunk_bytes':131072,'maximum_part_file_bytes':max([x['bytes'] for x in parts] or [0]),'encoded_part_limit':196608,'accepted_dependencies_not_reencoded':True,'accepted_closure':P['accepted_closure']})
routes=write(OUT/'ROUTING_AND_ACCOUNTING.json',{'schema':'p196-388-N1122-routing-accounting-v1','claim':C['claim'],'initial_import_descriptor':C['routing_history']['initial_descriptor'],'actual_import':'P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction','closure_modules':[x['module'] for x in P['accepted_closure']],'provider_executions':0,'author_checker_executions':0,'native_invocation_count':1,'new_family_allowance':300,'default_replay_cap':120,'active_seconds':R['active_seconds'],'remaining_seconds':R['remaining_active_seconds'],'cleanup_seconds':R['cleanup_seconds'],'NOPQ_family_unchanged':C['NOPQ_family_unchanged'],'no_original196_closure':True})
selected_paths=['CONFIG.json','PREPARE.py','RUN.py','INPUT.json','MATERIALIZATION.json','PLAN.json','RESULT.json','NATIVE_ATTEMPT_STARTED.json','PREPARATION.json','ARCHIVE.py','evidence/DONOR_PLAN.json','evidence/DONOR_RESULT.json','evidence/FIRST_DISPATCH.json','evidence/PREPARE_DISPATCH.json','evidence/PREPARE_COMPLETION.json','author/INDEX.json','author/REVIEW.json','author/COMPLETE_INPUT.json','audit/ImportedAudit.lean',str(pathlib.Path('sources')/pathlib.Path(*C['module'].split('.')).with_suffix('.lean'))]
paths=[ROOT/x for x in selected_paths]+sorted((ROOT/'logs').glob('*'))+[pathlib.Path(archive['path']),pathlib.Path(routes['path'])]+[pathlib.Path(x['path']) for x in parts]
rows=[{**pin(x),'relative':str(x.relative_to(ROOT))} for x in paths]
assert len({x['relative'] for x in rows})==len(rows)
check=write(OUT/'PACKAGING.json',{'status':'PASS_LOCAL_PORTABLE_PACKAGING','source':C['sourcePin'],'audit':C['auditPin'],'native_status':R['status'],'native_stages':[{'name':x['name'],'status':x['status'],'active_seconds':x['active_seconds']} for x in R['stages']],'member_files':len(rows),'object_parts':len(parts),'objects':len(objects),'all_raw_roundtrips_exact':True,'provider_reexecution':0,'inverse_calls':0,'rank_calls':0,'source_mutations':0,'audit_mutations':0,'accounting':routes})
rows.append({**check,'relative':str(pathlib.Path(check['path']).relative_to(ROOT))})
index=write(OUT/'FILE_INDEX.json',{'schema':'p196-388-N1122-file-index-v1','members':rows,'member_count':len(rows),'objects':archive,'packaging':check,'native_result':pin(ROOT/'RESULT.json'),'source':C['sourcePin'],'audit':C['auditPin'],'status':'LOCAL_COMPLETE_REMOTE_PUBLICATION_PENDING'})
print(json.dumps({'index':index,'objects':archive,'packaging':check,'members':len(rows),'parts':len(parts),'native_result':pin(ROOT/'RESULT.json'),'native_status':R['status'],'active_seconds':R['active_seconds']}))
