#!/usr/bin/env python3
"""Post-reset evidence verifier/encoder. Replacement for a lost helper, not
the original implementation. No Lean or checker invocation. Reuses the exact
original native driver's pin/import/axiom parsers."""
from pathlib import Path
import ast,base64,gzip,hashlib,json,os,re,sys
R=Path(os.environ['RUNNER_TEMP'])/'p196-hosted063-export'
P=Path(os.environ['RUNNER_TEMP'])/'p196-2fda-native162'
ALLOWED={'propext','Classical.choice','Quot.sound'}
DRIVER_BLOB='26cba655829a0c4b45ae26cd4f9b99f78fc19b7a'
def initial_pin(b):
 return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def exact(b,p):
 assert initial_pin(b)=={k:p[k] for k in ['blob','sha256','bytes']},('identity',p,initial_pin(b))
 return b
def write_once(path,b):
 path.parent.mkdir(parents=True,exist_ok=True)
 if path.exists():assert path.read_bytes()==b,('existing output differs',str(path))
 else:
  tmp=path.with_name(path.name+'.tmp')
  with tmp.open('xb') as f:f.write(b)
  tmp.replace(path)
def json_bytes(x):return (json.dumps(x,indent=2)+'\n').encode()
def verify(n,verify_only):
 B=P;C=Path(os.environ['P196_PACKET']);E=B/'evidence'
 cfg_bytes=(C/'native162-inputs.json').read_bytes();cfg=json.loads(cfg_bytes)
 frozen=json.loads((R/('local'+n+'-source-commit.json')).read_bytes());exact(cfg_bytes,frozen['config'])
 driver_bytes=(C/'native162_driver.py').read_bytes();assert initial_pin(driver_bytes)['blob']==DRIVER_BLOB
 tree=ast.parse(driver_bytes.decode());parts=[]
 for name in ['pin','imports','axioms']:
  node=next(x for x in tree.body if isinstance(x,ast.FunctionDef) and x.name==name)
  parts.append(ast.get_source_segment(driver_bytes.decode(),node))
 ns={'hashlib':hashlib,'re':re,'ALLOWED':ALLOWED};exec('\n\n'.join(parts),ns)
 pin,imports,axioms=ns['pin'],ns['imports'],ns['axioms']
 assert pin(cfg_bytes)==frozen['config']
 parent_rows={r['module']:r for r in cfg['parents']}
 statuses=[];accepted=[];new_encodings=0;verified=0
 old_index_path=R/('attempt'+n+'-accepted-objects-index.json')
 old_index={x['key']:x for x in json.loads(old_index_path.read_bytes())} if old_index_path.exists() else {}
 for t in cfg['targets']:
  run=E/t['key'];rp=run/'result.json'
  if not rp.exists():
   statuses.append({'key':t['key'],'status':'UNSTARTED','result':None,'stages':[]});continue
  rb=rp.read_bytes();x=json.loads(rb)
  assert x['target']==t and x['configuration']==pin(cfg_bytes) and x['driver']==pin(driver_bytes)
  statuses.append({'key':t['key'],'status':x['status'],'result':pin(rb),'stages':[{'name':s['name'],'exit_code':s['exit_code'],'seconds':s['elapsed_seconds']} for s in x['stages']]})
  if x['status']!='PASSED':continue
  assert x['same_object_unchanged'] is True and x['input_files_unchanged'] is True
  assert x['terminal_identity_errors']==[] and x['actual196_resolved'] is False
  assert all(x[k]==0 for k in ['provider_compilations','provider_replays','new_object_encodings'])
  assert x['audited_public_theorems']==len(t['endpoints']) and x['proof_invocations']==3
  stages=x['stages'];assert [s['name'] for s in stages]==['strict-build','official-replay','imported-audit']
  assert all(s['status']=='passed' and s['exit_code']==0 and s['wall_timeout'] is False for s in stages)
  rawsource=exact((run/'source.lean.txt').read_bytes(),t['source']);text=rawsource.decode()
  assert imports(text)==t['imports']
  assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe\s+(?:def|theorem))\b',text,re.M)
  assert 'set_option warningAsError false' not in text
  assert re.findall(r'^namespace\s+(\S+)\s*$',text,re.M)==[t['namespace']]
  names=[t['namespace']+'.'+v for v in re.findall(r'^theorem\s+([A-Za-z0-9_]+)',text,re.M)]
  prints=re.findall(r'^#print axioms\s+(\S+)\s*$',text,re.M)
  assert names==t['endpoints'] and [v if '.' in v else t['namespace']+'.'+v for v in prints]==names
  pb=exact((run/'plan.json').read_bytes(),x['plan']);plan=json.loads(pb)
  assert all(plan[k]==t[k] for k in ['source','imports','endpoints'])
  assert plan['allowed_axioms']==sorted(ALLOWED) and plan['provider_compilations']==plan['provider_replays']==0
  assert plan['actual_used_library']==str(B/'parents/lib')
  needed=set()
  def visit(m):
   if m in ['Std','Lean'] or m.startswith('Init.'):return
   if m in needed:return
   assert m in parent_rows,('missing accepted import',m)
   for d in parent_rows[m]['imports']:visit(d)
   needed.add(m)
  for m in t['imports']:visit(m)
  snapshot={}
  for m in sorted(needed):
   row=parent_rows[m];rel=m.replace('.','/')
   for kind,sub,suffix in [('source','sources','.lean'),('object','lib','.olean')]:
    path=P/'parents'/sub/(rel+suffix);exact(path.read_bytes(),row[kind])
    snapshot[str(B/'parents'/sub/(rel+suffix))]=row[kind]
  assert plan['native_parent_count']==len(needed) and plan['input_files']==snapshot
  runtime=plan['runtime'];assert runtime['status']=='PASSED'
  assert runtime==json.loads((E/'runtime.json').read_bytes())
  for label in ['compiler','checker']:
   row=runtime[label];data=Path(row['path']).read_bytes()
   assert len(data)==row['bytes'] and hashlib.sha256(data).hexdigest()==row['sha256']
  compiler=runtime['compiler']['path'];checker=runtime['checker']['path']
  objpath=run/(t['module'].split('.')[-1]+'.olean')
  sourcepath=B/'candidates'/t['key']/(t['module'].replace('.','/')+'.lean')
  auditpath=run/'ImportedAudit.lean'
  cmds=[[compiler,'-j1','-DwarningAsError=true','-Dprofiler=true','-Dprofiler.threshold=1000','-o',str(objpath),str(sourcepath)],[checker,t['module']],[compiler,'-j1','-DwarningAsError=true',str(auditpath)]]
  for s,cmd in zip(stages,cmds):
   assert s['command']==cmd and s['LEAN_PATH']==str(B/'parents/lib')
   assert s['cwd']==str(B/'candidates'/t['key']) and s['limits']==plan['limits']
   assert s['limits']=={'address_space_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1210,'threads':1}
   assert len(s['cpu_affinity'])==1 and s['cpu_affinity']==stages[0]['cpu_affinity']
   assert json.loads((run/(s['name']+'.json')).read_bytes())==s
   exact((run/(s['name']+'.log')).read_bytes(),s['log_pin'])
  assert auditpath.read_text()=='import '+t['module']+'\n'+''.join('#check @'+a+'\n#print axioms '+a+'\n' for a in names)
  ba=axioms((run/'strict-build.log').read_text(),names);ia=axioms((run/'imported-audit.log').read_text(),names)
  assert ba==ia==x['build_axioms']==x['imported_axioms']
  raw=exact(objpath.read_bytes(),x['object'])
  exact((P/'parents/lib'/(t['module'].replace('.','/')+'.olean')).read_bytes(),x['object'])
  exact((P/'parents/sources'/(t['module'].replace('.','/')+'.lean')).read_bytes(),t['source'])
  verified+=1
  parent_rows[t['module']]={'module':t['module'],'source':t['source'],'object':x['object'],'imports':t['imports']}
  if verify_only:
   if t['key'] in old_index:
    old=old_index[t['key']]
    assert all(old[k]==v for k,v in [('module',t['module']),('source',t['source']),('object',x['object']),('result',pin(rb)),('endpoints',names)])
   continue
  op=R/('attempt'+n+'-object-transports')/(t['key']+'.olean.gz.b64.txt')
  result_copy=R/('attempt'+n+'-original')/t['key']/'result.json'
  if op.exists():
   wire=op.read_bytes();exact(gzip.decompress(base64.b64decode(wire,validate=False)),x['object'])
  else:
   wire=base64.b64encode(gzip.compress(raw,compresslevel=9,mtime=0))+b'\n'
   exact(gzip.decompress(base64.b64decode(wire,validate=False)),x['object'])
   write_once(op,wire);new_encodings+=1
  write_once(result_copy,rb)
  row={'key':t['key'],'module':t['module'],'source':t['source'],'object':x['object'],'opaque':pin(wire),'opaque_path':str(op),
       'imports':t['imports'],'endpoints':names,'historical_interface_exports':t.get('historical_interface_exports',[]),
       'result':pin(rb),'result_path':str(result_copy),'codec':'gzip-base64-literal','accepted_native':True,
       'proof_repeated':False,'transport_newly_encoded_once':True}
  if t['key'] in old_index:assert old_index[t['key']]==row
  accepted.append(row)
 if not verify_only:
  write_once(old_index_path,json_bytes(accepted));write_once(R/('attempt'+n+'-statuses.json'),json_bytes(statuses))
 report={'schema':'p196.post-reset.evidence-verifier.v1','attempt':n,'verify_only':verify_only,'configuration':pin(cfg_bytes),'driver':pin(driver_bytes),
  'helper':pin(Path(__file__).read_bytes()),'verified_passed_targets':verified,'verified_export_entries':sum(len(t['endpoints']) for t in cfg['targets'] if any(s['key']==t['key'] and s['status']=='PASSED' for s in statuses)),
  'target_statuses':[{k:r[k] for k in ['key','status']} for r in statuses],'new_object_encodings':new_encodings,'native_invocations':0,
  'proof_replays':0,'helper_replaces_missing_old_implementation':True,'axiom_parser':'exact original pinned native162 driver function'}
 if not verify_only:write_once(R/('attempt'+n+'-evidence-verification.json'),json_bytes(report))
 return report

def inline_records(raw,identity):
 exact(raw,identity)
 text=raw.decode("utf-8")
 yield "CP162_HOSTED063_INLINE_BLOB_BEGIN "+json.dumps(identity,separators=(",",":"))
 start=0
 while start<len(text):
  stop=min(len(text),start+32000)
  while True:
   record="CP162_HOSTED063_INLINE_CHUNK "+json.dumps(
    {"blob":identity["blob"],"start_character":start,"text":text[start:stop]},
    ensure_ascii=False,separators=(",",":"))
   if len(record.encode("utf-8"))<=60000:break
   assert stop-start>1
   stop=start+(stop-start)//2
  yield record
  start=stop
 yield "CP162_HOSTED063_INLINE_BLOB_END "+identity["blob"]

def hosted_main():
 import traceback
 n="063";R.mkdir(parents=True,exist_ok=True)
 control_root=Path(os.environ["P196_PACKET"])
 cfg_bytes=(control_root/"native162-inputs.json").read_bytes()
 controls=json.loads((control_root/"controls.json").read_bytes())
 expected=controls["files"]["native162-inputs.json"]
 exact(cfg_bytes,expected)
 frozen={"commit":os.environ["GITHUB_SHA"],"config":expected}
 write_once(R/"local062-source-commit.json",json_bytes(frozen))
 try:
  report=verify(n,False)
 except BaseException as error:
  report={"schema":"p196.hosted063.export-verification-failure.v1","status":"FAILED_VERIFICATION",
   "error":{"type":type(error).__name__,"message":str(error),"traceback":traceback.format_exc()},
   "native_invocations":0,"proof_replays":0}
  write_once(R/"attempt062-export-verification-failure.json",json_bytes(report))
 known={}
 def add_known(p):
  p={k:p[k] for k in ("blob","sha256","bytes")}
  assert len(p["blob"])==40 and len(p["sha256"])==64
  assert all(c in "0123456789abcdef" for c in p["blob"]+p["sha256"])
  assert isinstance(p["bytes"],int) and not isinstance(p["bytes"],bool) and p["bytes"]>=0
  if p["blob"] in known:assert known[p["blob"]]==p
  else:known[p["blob"]]=p
 for p in controls["files"].values():add_known(p)
 for p in json.loads((control_root/"wire-manifest.json").read_bytes())["entries"]:add_known(p)
 extras=controls.get("already_public_extra_utf8_pins",[])
 for p in extras:add_known(p)
 for name in ("controls.json","launch.json"):add_known(initial_pin((control_root/name).read_bytes()))
 add_known(initial_pin(Path(".github/workflows/2fda-checkpoint162-hosted063.yml").read_bytes()))
 files=[];new={}
 for label,root in (("native",P/"evidence"),("export",R)):
  for path in sorted(root.rglob("*")):
   if not path.is_file() or path.suffix==".olean":continue
   raw=path.read_bytes();body=raw.decode("utf-8");identity=initial_pin(raw)
   if identity["blob"] in known:exact(raw,known[identity["blob"]])
   files.append({"path":label+"/"+path.relative_to(root).as_posix(),"pin":identity,
    "text_storage":"existing_git_blob" if identity["blob"] in known else "inline_evidence_packets"})
   if identity["blob"] not in known:
    if identity["blob"] in new:assert new[identity["blob"]]["body"]==body
    else:new[identity["blob"]]={"pin":identity,"body":body}
 publication=R/"publication";publication.mkdir()
 packets=[];batch=[]
 def emit_batch():
  nonlocal batch
  if not batch:return
  payload={"schema":"p196.hosted063.original-utf8-evidence-packet.v1","commit":os.environ["GITHUB_SHA"],
   "run_id":int(os.environ["GITHUB_RUN_ID"]),"sequence":len(packets),"fragments":batch}
  raw=(json.dumps(payload,ensure_ascii=False,separators=(",",":"))+"\n").encode()
  assert len(raw)<=1000000
  identity=initial_pin(raw);path=publication/("packet-%03d.json"%len(packets))
  write_once(path,raw);packets.append({"path":path.name,"pin":identity});batch=[]
 for item in new.values():
  body=item["body"];start=0
  while start<len(body) or (start==0 and not body):
   stop=min(len(body),start+180000)
   while True:
    fragment={"file":item["pin"],"start_character":start,"end_character_exclusive":stop,"text":body[start:stop]}
    fragment_bytes=len(json.dumps([fragment],ensure_ascii=False,separators=(",",":")).encode())
    if fragment_bytes<=780000:break
    assert stop-start>1
    stop=start+(stop-start)//2
   candidate=batch+[fragment]
   if len(json.dumps(candidate,ensure_ascii=False,separators=(",",":")).encode())>800000:emit_batch()
   batch.append(fragment)
   if not body:break
   start=stop
 emit_batch()
 artifact_outcome=os.environ.get("P196_NATIVE_ARTIFACT_OUTCOME","UNKNOWN")
 artifact_id=os.environ.get("P196_NATIVE_ARTIFACT_ID","")
 manifest={"schema":"p196.hosted063.complete-original-evidence-manifest.v1","commit":os.environ["GITHUB_SHA"],
  "run_id":int(os.environ["GITHUB_RUN_ID"]),"run_attempt":int(os.environ["GITHUB_RUN_ATTEMPT"]),
  "slice":os.environ["P196_SLICE"],"selected_keys":json.loads(os.environ["P196_SELECTED_KEYS"]),
  "configuration":expected,"driver":controls["files"]["native162_driver.py"],"exporter":initial_pin(Path(__file__).read_bytes()),
  "report":report,"files":files,"packets":packets,"new_unique_text_files":len(new),
  "already_public_extra_utf8_pins":extras,
  "raw_object_artifact_step_outcome":artifact_outcome,"raw_object_artifact_id":artifact_id,
  "inline_offset_unit":"Unicode code points, matching Python string indices",
  "provider_recompilations":0,"provider_replays":0,"native_invocations_by_exporter":0,
  "publication_api_calls":0,"connected_publication_pending":True}
 manifest_raw=json_bytes(manifest);write_once(publication/"manifest.json",manifest_raw)
 receipt={"schema":"p196.hosted063.inline-evidence-emission-receipt.v1","status":"RUNNING","commit":os.environ["GITHUB_SHA"],
  "run_id":int(os.environ["GITHUB_RUN_ID"]),"run_attempt":int(os.environ["GITHUB_RUN_ATTEMPT"]),
  "manifest":initial_pin(manifest_raw),"packet_count":len(packets),
  "slice":os.environ["P196_SLICE"],"selected_keys":json.loads(os.environ["P196_SELECTED_KEYS"]),
  "raw_object_artifact_step_outcome":artifact_outcome,"raw_object_artifact_id":artifact_id,
  "emitted":[],"published":[],"publication_api_calls":0,
  "native_invocations":0,"branch_mutations":0,"connected_publication_pending":True}
 def emit_exact(raw,identity):
  for record in inline_records(raw,identity):print(record,flush=True)
  receipt["emitted"].append(identity)
 for packet in packets:
  emit_exact((publication/packet["path"]).read_bytes(),packet["pin"])
 emit_exact(manifest_raw,receipt["manifest"])
 receipt["status"]="ORIGINALS_EMITTED_FOR_CONNECTED_PUBLICATION"
 receipt_raw=json_bytes(receipt);write_once(publication/"receipt.json",receipt_raw)
 for record in inline_records(receipt_raw,initial_pin(receipt_raw)):print(record,flush=True)
 print("CP162_HOSTED063_PUBLICATION_BEGIN",flush=True)
 print(json.dumps(receipt,separators=(",",":")),flush=True)
 print("CP162_HOSTED063_PUBLICATION_END",flush=True)
 if report.get("status")=="FAILED_VERIFICATION":raise SystemExit(1)
if __name__=="__main__":hosted_main()
