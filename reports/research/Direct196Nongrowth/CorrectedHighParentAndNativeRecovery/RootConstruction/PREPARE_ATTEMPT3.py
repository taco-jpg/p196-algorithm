import pathlib,json,hashlib,os,decimal,ast
D=decimal.Decimal
base=pathlib.Path('/workspace/scratch/p196-387-ten-nine-eleven-high-native-v115');old=base/'attempt2-private-binder-labels';r=base/'attempt3-correct-unused-labels';r.mkdir()
def pin(p):
 b=pathlib.Path(p).read_bytes();return {'path':str(p),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def write(p,o):
 with pathlib.Path(p).open('x') as f:json.dump(o,f,indent=2);f.write('\n');f.flush();os.fsync(f.fileno())
def move(x):
 if isinstance(x,str):return x.replace(str(old),str(r))
 if isinstance(x,list):return [move(y) for y in x]
 if isinstance(x,dict):return {k:move(v) for k,v in x.items()}
 return x
d=move(json.loads((old/'INPUT.json').read_text()));m=move(json.loads((old/'MATERIALIZATION.json').read_text()))
hist=[json.loads((q/'RESULT.json').read_text()) for q in [base,old]]
pins=[pin(q/'RESULT.json') for q in [base,old]]
assert [p['git_blob'] for p in pins]==['6d9b88d9fd9403b8010796b3d327a336270428c7','b486914ed15b2d1faa3a0bb9b66b38104b452517']
assert all(h['status']=='FAILED_COMPILE' for h in hist)
prior=sum(D(str(h['active_seconds'])) for h in hist);remaining=D(300)-prior
source0=pathlib.Path(hist[-1]['selected']['source']['path']).read_text();source=source0;edits=[]
for name,frm,to in [('column_eight_one_one','(_hr :','(hr :'),('column_nine_one_one','(hr :','(_hr :')]:
 st=source.index('private theorem '+name+' ');en=source.index('\n\n',st);a=source[st:en];assert a.count(frm)==1;b=a.replace(frm,to);edits.append({'old':a,'new':b});source=source[:st]+b+source[en:]
assert source[source.index('\ntheorem ten_nine'):]==source0[source0.index('\ntheorem ten_nine'):]
back=source
for e in reversed(edits):assert back.count(e['new'])==1;back=back.replace(e['new'],e['old'])
assert back==source0
sp=pathlib.Path(d['sourcePin']['path']);sp.parent.mkdir(parents=True);sp.write_text(source)
ap=pathlib.Path(d['auditPin']['path']);ap.parent.mkdir(parents=True);ap.write_text(d['audit'])
d['source']=source;d['sourcePin']=pin(sp);d['auditPin']=pin(ap);d['bounds']['cumulative_active_seconds']=float(remaining);d['prior_native_calls']=2
d['qualification']='Third exact selected attempt. Root second patch mislabeled the unused tail9 helper as tail8; second native retained error54. This corrects tail9 label and restores unnecessary tail8 label edit. Public statements/proofs/audit/linter options remain literal. Both failed attempts retained within original300-second family cap.'
d['peer']['selected_source']=pin(sp)['git_blob'];d['peer']['prior_native_results']=pins;d['peer']['repair']='Actual line54 belongs to column_nine_one_one; only two private labels relative to originala2e4 now differ.'
m['source']=pin(sp);m['audit']=pin(ap);m['links']=[]
op=json.loads((old/'PLAN.json').read_text());closure=[]
for row0,row in zip(op['accepted_closure'],d['closure']['rows']):
 for k in ['source','object']:
  src=pathlib.Path(row0[k]['path']);dest=pathlib.Path(row[k]['path']);dest.parent.mkdir(parents=True,exist_ok=True);os.link(src,dest);row[k]=pin(dest);assert row[k]['sha256']==row0[k]['sha256']
  m['links'].append({'kind':k,'module':row['module'],'origin':str(src),'target':str(dest),'pin':row[k],'method':'EXACT_ACCEPTED_HARDLINK_NO_EXECUTION'})
 closure.append(row)
m['accepted_closure']=closure;m['dependency_source']=closure[0]['source'];m['dependency_object']=closure[0]['object']
write(r/'INPUT.json',d);write(r/'MATERIALIZATION.json',m);(r/'RUN.py').write_bytes((old/'RUN.py').read_bytes())
family={'schema':'root370-P-native-family-ledger-v2','prior_results':pins,'prior_statuses':[h['status'] for h in hist],'prior_native_attempts':2,'individual_active_seconds_decimal':[str(h['active_seconds']) for h in hist],'prior_active_seconds_decimal':str(prior),'prior_cleanup_seconds_decimal':'0','original_family_cap_decimal':'300','remaining_active_seconds_decimal':str(remaining),'selected_attempt_cap_float':float(remaining),'new_allowance_seconds':0,'prior_partial_ilean':'DIAGNOSTIC_ONLY_NOT_ACCEPTED'}
write(r/'FAMILY_HISTORY.json',family)
g=(old/'GUARD.py').read_text();needle='need(sha(fam["first_result"]["path"])==fam["first_result"]["sha256"],"Original failed receipt changed")'
assert g.count(needle)==1
g=g.replace(needle,'for previous in fam["prior_results"]:\n need(sha(previous["path"])==previous["sha256"],"Original failed receipt changed")');ast.parse(g);(r/'GUARD.py').write_text(g)
write(r/'SOURCE_REPAIR.json',{'schema':'root370-P-correct-unused-labels-v1','previous':hist[-1]['selected']['source'],'selected':pin(sp),'edits':edits,'public_suffix_literal':True,'audit_literal':ap.read_bytes()==pathlib.Path(hist[-1]['selected']['audit']['path']).read_bytes(),'inverse_exact':True,'prior_results':pins,'root_earlier_repair_error':'Second patch changed column_eight_one_one instead of actual line54 column_nine_one_one; actual two failed attempts are preserved.','no_linter_suppression':True})
write(r/'ACTIVATION.json',{'enabled':False,'reason':'Third exact-source review pending','native_calls':0})
print(json.dumps({'root':str(r),'selected':pin(sp),'audit':pin(ap),'source_inverse':pin(r/'SOURCE_REPAIR.json'),'family':family,'native_calls':0}))
