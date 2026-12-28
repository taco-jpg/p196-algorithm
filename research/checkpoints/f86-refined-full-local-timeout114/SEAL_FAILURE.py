import hashlib,json,pathlib,shutil
B=pathlib.Path(__file__).resolve().parent
P=B/'closed_failure'
P.mkdir(exist_ok=False)
def fp(p):
 b=p.read_bytes()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
run=json.loads((B/'target_01/RUN.json').read_text())
assert run['status']=='FAILED_COMPILE' and len(run['stages'])==1
assert run['stages'][0]['returncode']==-9 and run['stages'][0]['timed_out']
assert run['processes_started']==1 and 'object' not in run
files=[p for p in B.iterdir() if p.is_file() and p.suffix in ['.json','.py']]
files+=list((B/'target_01').rglob('*'))
files+=[B/'target_00/RUN.json']
for p in files:
 if not p.is_file():continue
 assert p.suffix!='.olean'
 rel=p.relative_to(B);q=P/rel;q.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,q)
scope={'schema':1,'status':'CLOSED_FAILED_COMPILE_WALL_TIMEOUT','candidate':run['candidate'],'source':run['source'],'audit':run['audit'],'stage':run['stages'][0],'processes_started':1,'official_replay_started':False,'literal_audit_started':False,'output_object_created':False,'source_modified':False,'predecessor_reuse':'target_00/RUN.json is an exact copy of completed Forward113, not another execution','current_claim_recovered_after_launch':{'task_id':'p196-r64-refined-after-checked-forward-local-full','agent':64,'fence':2},'native_admission':False,'P196':'UNDECIDED'}
(P/'FAILURE_SCOPE.json').write_text(json.dumps(scope,indent=2)+'\n')
manifest={str(p.relative_to(P)):fp(p) for p in sorted(P.rglob('*')) if p.is_file()}
(B/'CLOSED_FAILURE_MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({'status':scope['status'],'files':len(manifest),'bytes':sum(x['bytes'] for x in manifest.values())}))
