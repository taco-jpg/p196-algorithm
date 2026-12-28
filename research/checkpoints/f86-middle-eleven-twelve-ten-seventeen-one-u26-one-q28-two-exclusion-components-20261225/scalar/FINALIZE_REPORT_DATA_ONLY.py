import hashlib,json,pathlib,re
P=pathlib.Path(__file__).resolve().parent;M='SeventeenOneU26OneQ28TwoScalar30'
def fp(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
raw=P.joinpath('LEAN_VERIFICATION.json').read_bytes();r=json.loads(raw)
assert r['status']=='RUNNING' and len(r['stages'])==3
assert all(x['returncode']==0 and not x['timed_out'] and x['dependency_objects_unchanged'] for x in r['stages'])
assert r['source']==fp(P.joinpath(M+'.lean').read_bytes()) and r['audit']==fp(P.joinpath(M+'Audit.lean').read_bytes())
assert r['object']==fp(P.joinpath(M+'.olean').read_bytes())
expected=['finite_AP30_port','same_ancestor_ten_next_port','three_zero_back_small','three_one_back_nines'];records=[]
pat=re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")
for name in ['compile','official_replay','imported_audit']:
 text=P.joinpath(name+'.log').read_text();stage=next(x for x in r['stages'] if x['stage']==name)
 assert hashlib.sha256(text.encode()).hexdigest()==stage['log_sha256'] and 'sorryAx' not in text
 if name=='official_replay':assert text=='';continue
 rows=pat.findall(text);assert [n for n,_ in rows]==['P196.Research.'+M+'.'+x for x in expected]
 assert pat.sub('',text).strip()==''
 for n,body in rows:
  axioms=[x.strip() for x in body.split(',') if x.strip()];assert set(axioms)<={'propext','Classical.choice','Quot.sound'}
  records.append({'stage':name,'declaration':n,'axioms':axioms})
assert len(records)==8
r['status']='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT';r['axioms']=sorted(set(x for row in records for x in row['axioms']))
r['postcheck_recovery']={'kind':'DATA_ONLY','initial_report':fp(raw),'initial_wrapper_error':'AssertionError at len(groups)==8: the prior regex counted only depends-on-axioms lines and omitted four valid no-axioms reports.','exact_endpoint_records':records,'native_stages_repeated':0,'source_or_object_changed':False,'audit_scope':'Every complete public type is imported; the two AP port types explicitly reference the four complete local arithmetic definitions retained in the source.'}
P.joinpath('LEAN_VERIFICATION_COMPLETE.json').write_text(json.dumps(r,indent=2)+'\n')
P.joinpath('WRAPPER_POSTCHECK_RECOVERY.json').write_text(json.dumps(r['postcheck_recovery'],indent=2)+'\n')
print(json.dumps({'status':r['status'],'actual_processes':3,'total_seconds':sum(x['seconds'] for x in r['stages']),'wrapper_failure_retained':True,'native_stages_repeated':0,'records':len(records)}))
