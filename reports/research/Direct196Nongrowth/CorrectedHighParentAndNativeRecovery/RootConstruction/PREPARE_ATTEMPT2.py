import pathlib,json,hashlib,os,decimal,ast
D=decimal.Decimal
old=pathlib.Path('/workspace/scratch/p196-387-ten-nine-eleven-high-native-v115')
r=old/'attempt2-private-binder-labels';r.mkdir()
def pin(p):
 b=pathlib.Path(p).read_bytes();return {'path':str(p),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def write(p,obj):
 with pathlib.Path(p).open('x') as f:json.dump(obj,f,indent=2);f.write('\n');f.flush();os.fsync(f.fileno())
def move(x):
 if isinstance(x,str):return x.replace(str(old),str(r))
 if isinstance(x,list):return [move(y) for y in x]
 if isinstance(x,dict):return {k:move(v) for k,v in x.items()}
 return x
d=move(json.loads((old/'INPUT.json').read_text()));m=move(json.loads((old/'MATERIALIZATION.json').read_text()))
failure=json.loads((old/'RESULT.json').read_text());assert failure['status']=='FAILED_COMPILE'
assert pin(old/'RESULT.json')['git_blob']=='6d9b88d9fd9403b8010796b3d327a336270428c7'
prior=D(str(failure['active_seconds']));remaining=D(300)-prior
source0=pathlib.Path(failure['selected']['source']['path']).read_text();source=source0
edits=[]
for name in ['column_nine_zero_zero','column_eight_one_one']:
 start=source.index('private theorem '+name+' ')
 end=source.index('\n\n',start)
 block=source[start:end];assert block.count('(hr :')==1
 changed=block.replace('(hr :','(_hr :')
 edits.append({'old':block,'new':changed});source=source[:start]+changed+source[end:]
assert source[source.index('\ntheorem ten_nine'):]==source0[source0.index('\ntheorem ten_nine'):]
back=source
for e in reversed(edits):assert back.count(e['new'])==1;back=back.replace(e['new'],e['old'])
assert back==source0
sp=pathlib.Path(d['sourcePin']['path']);sp.parent.mkdir(parents=True);sp.write_text(source)
ap=pathlib.Path(d['auditPin']['path']);ap.parent.mkdir(parents=True);ap.write_text(d['audit'])
d['source']=source;d['sourcePin']=pin(sp);d['auditPin']=pin(ap)
d['bounds']['cumulative_active_seconds']=float(remaining);d['prior_native_calls']=1
d['qualification']='Second explicit selected attempt; first compile failed only for two unused private hr labels. Public full6/full12 and audit unchanged. Prior actual cost retained within original300-second family budget; no new allowance.'
d['peer']['selected_source']=pin(sp)['git_blob'];d['peer']['first_native_result']=pin(old/'RESULT.json')
d['peer']['repair']='Only two unused private hr binders renamed _hr; no proof, public type, hypothesis, or linter option changed.'
m['source']=pin(sp);m['audit']=pin(ap);m['native_calls']=0;m['links']=[]
closure=[]
oldplan=json.loads((old/'PLAN.json').read_text())
for row0,row in zip(oldplan['accepted_closure'],d['closure']['rows']):
 for kind in ['source','object']:
  origin=pathlib.Path(row0[kind]['path']);dest=pathlib.Path(row[kind]['path']);dest.parent.mkdir(parents=True,exist_ok=True);os.link(origin,dest)
  assert pin(dest)['sha256']==row0[kind]['sha256']
  row[kind]=pin(dest);m['links'].append({'kind':kind,'module':row['module'],'origin':str(origin),'target':str(dest),'pin':pin(dest),'method':'EXACT_ACCEPTED_HARDLINK_NO_EXECUTION'})
 closure.append(row)
m['accepted_closure']=closure;m['dependency_source']=closure[0]['source'];m['dependency_object']=closure[0]['object']
write(r/'INPUT.json',d);write(r/'MATERIALIZATION.json',m)
run=(old/'RUN.py').read_text();(r/'RUN.py').write_text(run)
family={'schema':'root370-P-native-family-ledger-v1','first_result':pin(old/'RESULT.json'),'first_status':'FAILED_COMPILE','prior_native_attempts':1,'prior_active_seconds_decimal':str(prior),'prior_cleanup_seconds_decimal':str(failure['cleanup_seconds']),'original_family_cap_decimal':'300','remaining_active_seconds_decimal':str(remaining),'selected_attempt_cap_float':float(remaining),'new_allowance_seconds':0,'first_partial_ilean':'DIAGNOSTIC_ONLY_NOT_ACCEPTED'}
write(r/'FAMILY_HISTORY.json',family)
guard=(old/'GUARD.py').read_text()
guard=guard.replace('import hashlib,json,os,re,resource,runpy,sys,time','import hashlib,json,os,re,resource,runpy,sys,time,decimal')
anchor='p=json.loads((r/"PLAN.json").read_text())'
guard=guard.replace(anchor,anchor+'\nfam=json.loads((r/"FAMILY_HISTORY.json").read_text())\nD=decimal.Decimal\nprior=D(fam["prior_active_seconds_decimal"])\nremaining=float(D(fam["original_family_cap_decimal"])-prior)\nneed(sha(fam["first_result"]["path"])==fam["first_result"]["sha256"],"Original failed receipt changed")')
guard=guard.replace('a.get("family_active_seconds")==0 and a.get("additional_active_seconds")==300','a.get("family_active_seconds")==float(prior) and a.get("additional_active_seconds")==remaining')
guard=guard.replace('("RUN.py","runner_sha256"),("GUARD.py","guard_sha256")','("RUN.py","runner_sha256"),("GUARD.py","guard_sha256"),("FAMILY_HISTORY.json","family_history_sha256")')
guard=guard.replace('{"cumulative_active_seconds":300,"replay_seconds":120}','{"cumulative_active_seconds":remaining,"replay_seconds":120}')
guard=guard.replace('"active_cap":result.get("active_seconds",301)<=300,','"active_cap":result.get("active_seconds",301)<=remaining and prior+D(str(result.get("active_seconds",301)))<=D(300),')
guard=guard.replace('"active_seconds":result.get("active_seconds"),"cleanup_seconds":result.get("cleanup_seconds"),','"active_seconds":result.get("active_seconds"),"cleanup_seconds":result.get("cleanup_seconds"),\n     "prior_active_seconds_decimal":str(prior),"family_active_seconds_decimal":str(prior+D(str(result.get("active_seconds",0)))),"family_history_sha256":sha(r/"FAMILY_HISTORY.json"),')
ast.parse(guard);(r/'GUARD.py').write_text(guard)
write(r/'SOURCE_REPAIR.json',{'schema':'root370-P-private-binder-label-repair-v1','old':failure['selected']['source'],'selected':pin(sp),'edits':edits,'public_type_and_proof_suffix_literal':True,'full_audit_literal':ap.read_bytes()==pathlib.Path(failure['selected']['audit']['path']).read_bytes(),'native_failure':pin(old/'RESULT.json'),'inverse_exact':True,'no_linter_suppression':True})
write(r/'ACTIVATION.json',{'enabled':False,'reason':'Second exact-source Root review pending','native_calls':0})
print(json.dumps({'root':str(r),'source':pin(sp),'audit':pin(ap),'family':family,'guard':pin(r/'GUARD.py'),'source_inverse':pin(r/'SOURCE_REPAIR.json'),'native_calls':0}))
