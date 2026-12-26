import pathlib,json,zipfile,re,hashlib,os
B=pathlib.Path(__file__).resolve().parent
expected=json.loads((B/'EXPECTED_DEPENDENCIES.json').read_text())
z=zipfile.ZipFile(B.parent/'original_frozen18_r1.zip')
prefix='r91-q16-reviewed-closure-run/work/'
work=B/'work';work.mkdir(exist_ok=True)
seen={}
def sha(b):return hashlib.sha256(b).hexdigest()
def visit(module):
 if module in seen:return
 assert module in expected, module
 rel=module.replace('.','/')
 src=z.read(prefix+rel+'.lean');obj=z.read(prefix+rel+'.olean')
 pins=expected[module]
 assert sha(src)==pins['source_sha256'],module+' source'
 assert sha(obj)==pins['object_sha256'],module+' object'
 row={'source_bytes':len(src),'source_sha256':sha(src),'object_bytes':len(obj),'object_sha256':sha(obj),'artifact_prefix':prefix}
 seen[module]=row
 for ext,body in [('.lean',src),('.olean',obj)]:
  p=work/(rel+ext);p.parent.mkdir(parents=True,exist_ok=True)
  if p.exists():assert p.read_bytes()==body
  else:p.write_bytes(body)
 if 'trace_sha256' in pins:
  body=z.read(prefix+rel+'.trace');assert sha(body)==pins['trace_sha256']
  (work/(rel+'.trace')).write_bytes(body);row['trace_sha256']=sha(body)
 imports=re.findall(r'^import\s+([\w.]+)',src.decode(),re.M)
 for dep in imports:
  if dep.startswith('P196.'):visit(dep)
visit('P196.Direct196Nongrowth.ElevenSixFourteenIncomingTenth')
source=(B/'IncomingEleventh.original-r1.lean.txt').read_text()
assert sha(source.encode())=='99531c8c8482e88d5ba04609e221300647679c4a3c4eb3b7f36b3cdea576a951'
rows=source.splitlines(keepends=True)
declarations=[(i+1,l.strip())for i,l in enumerate(rows)if re.match(r'^(private theorem|theorem) ',l)]
instrumented=[]
for i,line in enumerate(rows):
 if re.match(r'^(private theorem|theorem) ',line):instrumented.append('#check '+json.dumps('R1 before line '+str(i+1)+' '+line.strip())+'\n')
 instrumented.append(line)
p=work/'P196/Direct196Nongrowth/ElevenSixFourteenIncomingEleventh.lean'
p.write_text(''.join(instrumented))
report={'status':'EXACT_ACCEPTED_DEPENDENCIES_STAGED_DIAGNOSTIC_ONLY','artifact_id':17879693182,'artifact_bytes':58611261,'artifact_sha256':'7bead147f8f39f0ae87bf01a51fd1daa7820881c8f1782deff1de8f0c3890be2','dependency_count':len(seen),'dependencies':seen,'old_compilations':0,'old_replays':0,'source_sha256':sha(source.encode()),'instrumented_source_sha256':sha(p.read_bytes()),'instrumentation':'Top-level #check string markers before each declaration only; exact R1 proofs otherwise unchanged.','declarations':declarations,'runtime_limit':'Partial local runtime; diagnostic is not canonical acceptance.'}
(B/'PREPARATION.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'dependencies':len(seen),'object_bytes':sum(v['object_bytes']for v in seen.values()),'declarations':declarations,'source_sha256':sha(p.read_bytes())}))
