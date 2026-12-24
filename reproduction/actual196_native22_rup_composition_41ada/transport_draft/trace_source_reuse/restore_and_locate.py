import pathlib,zipfile,hashlib,json,re,ast
R=pathlib.Path('/workspace/scratch/41adaf5a294f');D=R/'post_v13_defect_delta';Z=R/'restored_v13/accepted_object_archives/P196_Native22_TraceData_Kernel_PASS_51601125356.zip'
assert hashlib.file_digest(Z.open('rb'),'sha256').hexdigest()=='34de52f1f29bcdde52681c9f9af3ad756170a71c919cdab794c41381e61f1335'
z=zipfile.ZipFile(Z);m=json.loads(z.read('accepted-native22-trace-objects/accepted_objects.json'));sources=[];blocks=[]
for row in m['modules']:
 module=row['module'];name='accepted-native22-trace-objects/'+module.replace('.','/')+'/source.lean';data=z.read(name)
 pin=row['files']['source.lean'];assert hashlib.sha256(data).hexdigest()==pin['sha256']and len(data)==pin['bytes']
 p=D/'trace_source_reuse'/pathlib.Path(module.replace('.','/')+'.lean.snapshot');p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(data)
 sources.append({'module':module,'sha256':pin['sha256'],'bytes':pin['bytes'],'accepted_key':row['accepted_key'],'snapshot':str(p.relative_to(D))})
 s=data.decode()
 for hit in re.finditer(r'def (traceBlock\d{3}) : List Std.Tactic.BVDecide.LRAT.IntAction := \[\n([\s\S]*?)\n\]',s):
  name=hit.group(1);acts=[]
  for line in hit.group(2).splitlines():
   line=line.strip().rstrip(',')
   if line.startswith('.del #['):
    acts.append({'kind':'del','ids':ast.literal_eval(line[len('.del #'):])})
   elif line.startswith('.addRup '):
    q=re.fullmatch(r'\.addRup (\d+) #(\[.*?\]) #(\[.*?\])',line);assert q,line
    acts.append({'kind':'rup','id':int(q.group(1)),'clause':ast.literal_eval(q.group(2)),'hints':ast.literal_eval(q.group(3))})
   elif line.startswith('.addEmpty '):
    q=re.fullmatch(r'\.addEmpty (\d+) #(\[.*?\])',line);assert q,line
    acts.append({'kind':'empty','id':int(q.group(1)),'clause':[],'hints':ast.literal_eval(q.group(2))})
   else:raise ValueError(line[:80])
  blocks.append({'name':name,'module':module,'width':len(acts),'actions':acts})
blocks.sort(key=lambda x:x['name']);assert len(blocks)==87
actions=[a for b in blocks for a in b['actions']]
normalized=json.dumps(actions,separators=(',',':')).encode()
EXPECTED_NORMALIZED='ec56474d1b74891c95d03c8e26dbd74477849fc979c87b1267533b45a17ddc60'
assert hashlib.sha256(normalized).hexdigest()==EXPECTED_NORMALIZED
locations=[];learned=[]
for i,a in enumerate(actions):
 if a['kind']!='del':
  assert a['id']==19463+len(locations)
  assert all(0<h<a['id']for h in a['hints'])
  locations.append(i);learned.append(a['id'])
assert len(actions)==22118 and len(locations)==11649 and actions[-1]['kind']=='empty'
out=D/'trace_source_reuse';(out/'learned_locations.json').write_text(json.dumps(locations,separators=(',',':'))+'\n')
r={'schema':'p196-accepted-trace-source-reuse-v1','artifact_id':17775740504,'artifact_sha256':hashlib.file_digest(Z.open('rb'),'sha256').hexdigest(),'normalized_action_sha256':hashlib.sha256(normalized).hexdigest(),'source_modules':sources,'blocks':[{k:v for k,v in b.items()if k!='actions'}for b in blocks],'action_count':len(actions),'learned_count':len(locations),'locations_sha256':hashlib.sha256((out/'learned_locations.json').read_bytes()).hexdigest(),'scope':'Exact source restoration and syntactic position extraction only; no compiler, checker, solver or trajectory.'}
(out/'manifest.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({'sources':len(sources),'blocks':len(blocks),'actions':len(actions),'learned':len(locations),'locations_sha256':r['locations_sha256'],'normalized_action_sha256':r['normalized_action_sha256']}))
