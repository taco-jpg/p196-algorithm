from pathlib import Path
import hashlib,json,re,zipfile
ROOT=Path('/home/agent/f86_row129_predicate_artifact_51726897000')
OUT=Path('/home/agent/f86_row128_profile_0001')
NEW=json.loads(r'''{"P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.Phase128":{"path":"lean/P196/PeriodicCapReturn/Full684QuadCertificate/Cut2/Phase128.lean","sha256":"a5593c4fa22065681a0bd13555ee223247ccf1e6bc01f1384e0d149bc28f9d97","bytes":646,"imports":["P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.Row128.ReadData"]},"P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.Row128.ReadData":{"path":"lean/P196/PeriodicCapReturn/Full684QuadCertificate/Cut2/Row128/ReadData.lean","sha256":"885d0c5fac186da209cce1a4a24e596b74fbb2475ecefd6bd9371da4cff79a90","bytes":57210,"imports":["P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.ReadNormalForm"]},"P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Chunk000":{"path":"lean/P196/PeriodicCapReturn/Full684QuadCertificate/Cut2/SparseChecks/Phase128/Chunk000.lean","sha256":"1c95c4d60536dbad1034ad253cfca0b52813df6e857c917c41f16a3a9f573fc7","bytes":4501,"imports":["P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Context"]},"P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Chunk001":{"path":"lean/P196/PeriodicCapReturn/Full684QuadCertificate/Cut2/SparseChecks/Phase128/Chunk001.lean","sha256":"7d3ecd87ca5791c874184068f8b8869725eca2be6373f0a680d741e7c9f649a6","bytes":4501,"imports":["P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Context"]},"P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Chunk002":{"path":"lean/P196/PeriodicCapReturn/Full684QuadCertificate/Cut2/SparseChecks/Phase128/Chunk002.lean","sha256":"f0ea05f61e86aedcb51feefd5127b7eeccd7c87c692737c76d6ea3d62ce539cb","bytes":4501,"imports":["P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Context"]},"P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Chunk003":{"path":"lean/P196/PeriodicCapReturn/Full684QuadCertificate/Cut2/SparseChecks/Phase128/Chunk003.lean","sha256":"79a7940417150fc680555b8c5ce3ea78bd55bfd3c317135b0459f89453501a75","bytes":4501,"imports":["P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Context"]},"P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Chunk004":{"path":"lean/P196/PeriodicCapReturn/Full684QuadCertificate/Cut2/SparseChecks/Phase128/Chunk004.lean","sha256":"c149e7075929ce2172b95c6b8bbc8f3ebf57c927e7a21a41ab6d6c55efb845be","bytes":4501,"imports":["P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Context"]},"P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Chunk005":{"path":"lean/P196/PeriodicCapReturn/Full684QuadCertificate/Cut2/SparseChecks/Phase128/Chunk005.lean","sha256":"7f6ed2c7f95391924e0bfdd3baa381a1ecae0f2672b70b6fceb93e5ea10b89e9","bytes":4501,"imports":["P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Context"]},"P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Chunk006":{"path":"lean/P196/PeriodicCapReturn/Full684QuadCertificate/Cut2/SparseChecks/Phase128/Chunk006.lean","sha256":"e4a86260510604849a90f52ee05aeeb9a6fa13a5cfd8b528f4e5d069b3f45992","bytes":4501,"imports":["P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Context"]},"P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Chunk007":{"path":"lean/P196/PeriodicCapReturn/Full684QuadCertificate/Cut2/SparseChecks/Phase128/Chunk007.lean","sha256":"b510f1820b9dd92f4c81e70a1be1a473684005003696eec5a8d85004a4945cb8","bytes":4501,"imports":["P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Context"]},"P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Chunk008":{"path":"lean/P196/PeriodicCapReturn/Full684QuadCertificate/Cut2/SparseChecks/Phase128/Chunk008.lean","sha256":"778dc58dee4990859bce75062a216384f18e378e56ab5f16a613c79962d16f37","bytes":1951,"imports":["P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Context"]},"P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Context":{"path":"lean/P196/PeriodicCapReturn/Full684QuadCertificate/Cut2/SparseChecks/Phase128/Context.lean","sha256":"46d233e51054767eb9a4134fc1638ee9ceadc4e40acd46201b3252b6c2ff8a58","bytes":3966,"imports":["P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.Phase128","P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.ReadBindings","P196.PeriodicCapReturn.Full684QuadCertificate.SparseCoverage"]},"P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128":{"path":"lean/P196/PeriodicCapReturn/Full684QuadCertificate/Cut2/SparseChecks/Phase128.lean","sha256":"51df3bc2f79329c9bb5a6b994694770fd605dec24d4bb1426c73654d1e22aaae","bytes":3752,"imports":["P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Chunk000","P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Chunk001","P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Chunk002","P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Chunk003","P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Chunk004","P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Chunk005","P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Chunk006","P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Chunk007","P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Chunk008"]}}''')
PINS={
 'accepted_objects/FILE_MANIFEST.json':'5c4ac84e91379d36413b505d7756f43a1aa3395b870b23e61361ee67a422bb7c',
 'round_0001/verification.json':'fe046ac93ae86b92c9ad0a027d641f03eb787fab2b873dfee7c4098ba5b11a69',
 'acceptance_receipt.json':'70b91e6d72fb1f044231a866c02f04595da232aaf4a36eefd236f1fb5b1d25d3',
 'accepted_objects/lean/.lake/kernel-replay-ok.json':'2bd354756337d50489c97840d25d54ac2399f4e0006b42ab806593881f52bf1b',
 'round_0001/source_receipt.json':'8bf3289488b956acadcc27e889d857e2e1dd251ec2f018b95192cd0b9235bb5c'}
def digest(b):return hashlib.sha256(b).hexdigest()
def exact_json(rel):
 b=(ROOT/'exact_members'/rel).read_bytes()
 assert digest(b)==PINS[rel],rel
 return json.loads(b)
manifest=exact_json('accepted_objects/FILE_MANIFEST.json')
report=exact_json('round_0001/verification.json')
acceptance=exact_json('acceptance_receipt.json')
ledger=exact_json('accepted_objects/lean/.lake/kernel-replay-ok.json')
source=exact_json('round_0001/source_receipt.json')
assert manifest['schema_version']==2
assert manifest['status']=='ACCEPTED_SOURCE_AND_IMPORT_OBJECTS_PRESERVED'
assert report['status']=='passed' and report['errors']==[]
assert all(report['phases'][p]['status']=='passed' for p in ['rules','build','kernel_replay','axioms'])
assert acceptance['commit']==source['commit']==manifest['source_commit']==report['source_commit']=='e24cea6cd4749c8e99ebf4713224eee6439087f4'
modules={r['module']:r for r in manifest['P196_import_closure']}
files={r['path']:r for r in manifest['files']}
assert len(modules)==352 and len(ledger)==244 and len(files)==2828
assert not set(NEW)&set(modules)
assert not set(NEW)&set(report['source_modules_sha256'])
assert not set(NEW)&set(ledger)
# Metadata-only lexical import parsing, following the inspected 95d3a207 source.
STRING=re.compile(r'"(?:\\.|[^"\\])*"',re.S)
def strip(src):
 out=[];i=0;n=len(src);depth=0
 while i<n:
  tokens=("/-","-/") if depth else ("/-","--",'"')
  positions=[(src.find(t,i),t) for t in tokens]
  j,token=min(((p,t) for p,t in positions if p>=0),default=(n,None))
  out.append("\n"*src.count("\n",i,j) if depth else src[i:j])
  if token is None:break
  i=j+len(token)
  if token=="/-":depth+=1
  elif depth:depth-=1
  elif token=='"':
   m=STRING.match(src,j);out.append('""');i=m.end() if m else n
  else:
   j=src.find("\n",i);i=n if j<0 else j
 return "".join(out)
def imports(src):
 return [m for line in re.findall(r"^[ \t]*(?:public[ \t]+)?import[ \t]+([^\n]+)",strip(src),re.M) for m in line.split()]
required={};visited=set();todo=list(NEW);external=set()
zpath=ROOT/'P196_Row129_Predicate_Conversion_51726897000_Original_Artifact.zip'
with zipfile.ZipFile(zpath) as z:
 while todo:
  m=todo.pop()
  if m in visited:continue
  visited.add(m)
  if m in NEW:deps=NEW[m]['imports']
  else:
   assert m in modules,m
   row=modules[m];rel=row['source'];raw=z.read('accepted_objects/'+rel);pin=files[rel]
   assert len(raw)==pin['bytes'] and digest(raw)==pin['sha256']==row['source_sha256']==report['source_modules_sha256'][m],m
   deps=imports(raw.decode())
   assert deps==row['imports'],m
   source_pin={k:pin[k] for k in ('path','bytes','sha256','mode')}
   object_pin={k:files[row['olean']][k] for k in ('path','bytes','sha256','mode')}
   traces=[{k:files[p][k] for k in ('path','bytes','sha256','mode')} for p in row['associated_files'] if p.endswith('.trace')]
   required[m]={'module':m,'imports':deps,'source':source_pin,'olean':object_pin,'trace_records':traces,'official_replay_key':row['official_replay_key'],'replay_scope':row['replay_scope']}
  for dep in deps:
   if dep=='P196' or dep.startswith('P196.'):todo.append(dep)
   else:external.add(dep)
immediate=sorted({dep for row in NEW.values() for dep in row['imports'] if dep not in NEW and (dep=='P196' or dep.startswith('P196.'))})
selected=acceptance['own_source_modules']
new_prior_selected={m:selected[m] for m in sorted(set(required)&set(selected))}
assert set(selected)==set(report['phases']['kernel_replay']['accepted_module_keys'])
for m in new_prior_selected:
 assert ledger[m]==report['phases']['kernel_replay']['accepted_module_keys'][m]==modules[m]['official_replay_key']
pilot='P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.Pilot129'
assert pilot not in required
result={
 'schema':1,'status':'EXACT_SOURCE_IMPORT_CLOSURE_ONLY_UNCOMPILED',
 'original_archive':{'path':str(zpath),'artifact_id':17827335233,'run_id':51726897000,'bytes':239419106,'sha256':'fd6e563703f68ee9c966def2481c7679e7cd201645c388c45f99d899b515811b','new_acquisition':False,'whole_archive_reaudit_performed':False},
 'source_parser_reference_sha256':'95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764',
 'genuine_upstream_receipt_pins':PINS,'new_modules':NEW,
 'direct_old_imports':immediate,'required_old_modules':required,
 'required_old_count':len(required),'new_module_count':len(NEW),
 'complete_visited_count':len(visited),'external_imports':sorted(external),
 'preserved_old_export_count':len(modules),'preserved_old_raw_ledger_count':len(ledger),
 'required_prior_selected_modules':new_prior_selected,
 'old_pilot129_required_or_selected':False,
 'new_modules_disjoint_from_export_report_and_raw_ledger':True,
 'conditional_after_all_13_pass':{'export_modules':len(modules)+len(NEW),'raw_ledger_entries':len(ledger)+len(NEW),'condition':'All thirteen exact selected new modules pass original canonical replay; original 352 object records and 244 ledger entries remain unchanged.'},
 'upstream_selected_modules':selected,'upstream_manifest_summary':{k:v for k,v in manifest.items() if k not in ('files','P196_import_closure')},
 'upstream_receipt_file_pins':{p:files[p] for p in ['receipts/acceptance_receipt.json','receipts/verification.json','receipts/source_receipt.json','receipts/verification_exit.json','lean/.lake/kernel-replay-ok.json']},
 'source_receipt':source,'Lean_or_kernel_processes':0,'numerical_predicate_evaluations':0,'graph_or_SCC_traversals':0,'provider_transfers':0,'activation':False}
OUT.mkdir(parents=True,exist_ok=True)
target=OUT/'EXACT_IMPORT_CLOSURE.json'
raw=(json.dumps(result,indent=2,sort_keys=True)+'\n').encode()
with target.open('xb') as f:f.write(raw)
print(json.dumps({'result':result,'receipt':{'path':str(target),'sha256':digest(raw),'bytes':len(raw)}}))
