#!/usr/bin/env python3
"""Exact byte restoration and deterministic inputs only; no native gate."""
from pathlib import Path, PurePosixPath
import ast, base64, gzip, hashlib, io, json, re, tarfile, zipfile
HERE=Path(__file__).resolve().parent
REC=HERE.parent
WORK=Path('/home/agent/p196-r4-work')
OUT=Path('/home/agent/p196-r4-input-packet1489')
PIN='1d91503f64e17e0995e380245a6bf77b67a89a543f15d952eba2d180a4e1aa1e'
OLDPIN='33f6f69651a1478876fd68e1d58a61daa0f1269fbcfc59421a646d829444cb33'
ZIP=REC.parent/'stationary_path_lift/evidence/accepted_stationary_triple.zip'
ZIP_SHA='502f249cb395e422b47fe8fb6a6f1306976629d305f28de46d402fdf41cbf3a2'
ORDER=['StationaryFourthScalar','StationaryFourthProjection','StationaryFourthStream','OddCutMemory','StationaryFourthFibre','StationaryFourthFinite']
CHECKPOINT={'repository':'taco-jpg/p196-algorithm','commit':'bcd097f9ae91fa21634e41355c6cfb3e08dd05ce','path':'research/checkpoints/serotine4-stationary-fourth-projection/checkpoint02.tar.gz','sha256':'2997a983382ce14e4537eb688086130264bf8000916f84bd4936bc8bfb4464dd','bytes':1404157,'git_blob':'b831d7ddb81efa4c1a6f61f0b1f69b250e908659'}
sha=lambda b:hashlib.sha256(b).hexdigest()
jb=lambda x:(json.dumps(x,sort_keys=True,indent=2,ensure_ascii=True)+'\n').encode()
imports=lambda b:re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$',b.decode(),re.M)
def read(p):
 p=Path(p);assert p.is_file() and not p.is_symlink(),str(p);return p.read_bytes()
def atomic(p,x):
 t=p.with_name(p.name+'.tmp');t.write_bytes(jb(x));t.replace(p)
def main():
 ir=read(REC/'intake_with_paths.json');orr=read(REC/'intake.json')
 assert sha(ir)==PIN and sha(orr)==OLDPIN
 intake=json.loads(ir);old=json.loads(orr);base=intake['modules'];assert len(base)==132 and not intake['missing']
 pr=read(intake['sources']['original_paths_intake']['path']);assert sha(pr)==intake['sources']['original_paths_intake']['sha256'];paths=json.loads(pr)
 oldb={r['module']:r['bindings'] for r in old['bindings']}
 assert sha(read(ZIP))==ZIP_SHA
 report={'status':'COPY_RECOVERY_IN_PROGRESS','original132_intake_sha256':PIN,'original130_intake_sha256':OLDPIN,'bindings':{},'source_inputs':{},'missing':[],'compiler_calls':0,'checker_calls':0,'frozen_intakes_modified':False,'raw_historical_receipt_gaps':intake['raw_historical_receipt_gaps']}
 rp=HERE/'RESTORATION_REPORT.json';atomic(rp,report)
 files={};imps={}
 def add(n,b):
  p=PurePosixPath(n);assert n not in files and not p.is_absolute() and '..' not in p.parts;files[n]=b
 def candidate(p,h):
  p=Path(p)
  if not p.is_file() or p.is_symlink():return None
  b=p.read_bytes();return (b,{'kind':'existing-exact-file','path':str(p)}) if sha(b)==h else None
 flat=[Path('/workspace/scratch/ffba608bf883/cloud_checkpoint235/unpacked/lean'),Path('/workspace/scratch/e2a3b61ec171/p196-followup/lean'),Path('/workspace/scratch/e2a3b61ec171/p196-consolidation/lean')]
 split=[Path('/workspace/scratch/e8e69f9d0f3e/recovery/native154_exact_intake_control/payload'),Path('/workspace/scratch/b5e8c4a6db8c/projection_review/dependency_intake'),Path('/workspace/scratch/b5e8c4a6db8c/projection_review/graph_adapter_intake')]
 with zipfile.ZipFile(ZIP) as z:
  zn=set(z.namelist())
  for index,(name,binding) in enumerate(sorted(base.items())):
   rel=Path(*name.split('.'));pair={}
   for kind,ext,sub in [('source','.lean','sources'),('object','.olean','lib')]:
    h=binding[kind+'_sha256'];member=sub+'/'+rel.with_suffix(ext).as_posix();dest=WORK/rel.with_suffix(ext)
    if kind in binding:assert binding[kind]==member
    found=candidate(dest,h);origin=oldb.get(name,{}).get(kind,{}).get('origin',{})
    if found is None:
     possible=[origin.get('member'),'payload/'+member]
     for m in possible:
      if m in zn:
       raw=z.read(m)
       if sha(raw)==h:found=(raw,{'kind':'accepted-zip-member','path':str(ZIP),'member':m,'archive_sha256':ZIP_SHA});break
    if found is None and name in paths['modules']:
     for f in paths['modules'][name]['files']:
      if f['sha256']==h:
       found=candidate(f['absolute_path'],h)
       if found is not None:break
    if found is None and kind=='object':
     encoded=REC/(name.split('.')[-1]+'.olean.gz.b64')
     if encoded.is_file():
      encodedraw=read(encoded);raw=gzip.decompress(base64.b64decode(encodedraw))
      if sha(raw)==h:found=(raw,{'kind':'existing-accepted-encoded-object','path':str(encoded),'encoded_sha256':sha(encodedraw)})
    if found is None:
     candidates=[Path(origin['path'])] if origin.get('path') else []
     if kind=='source':candidates.append(REC/(name.split('.')[-1]+'.lean.txt'))
     candidates.extend(p/rel.with_suffix(ext) for p in flat);candidates.extend(p/member for p in split)
     if kind=='object':candidates.extend(p/'.lake/build/lib/lean'/rel.with_suffix(ext) for p in flat)
     for p in candidates:
      found=candidate(p,h)
      if found is not None:break
    if found is None:report['missing'].append({'module':name,'role':kind,'sha256':h});continue
    raw,selected=found;dest.parent.mkdir(parents=True,exist_ok=True)
    if dest.exists():assert sha(read(dest))==h
    else:dest.write_bytes(raw);dest.chmod(0o444)
    add(member,raw);pair[kind]={'path':member,'local_path':str(dest),'sha256':h,'bytes':len(raw),'copy_origin':selected}
    if kind=='source':imps[name]=imports(raw);assert imps[name]==binding['imports'],name
   report['bindings'][name]=pair
   if (index+1)%20==0:atomic(rp,report);print(json.dumps({'pairs_processed':index+1,'missing':len(report['missing'])}),flush=True)
 if report['missing']:
  report['status']='INCOMPLETE_EXACT_COPY_RECOVERY';atomic(rp,report);raise RuntimeError(json.dumps(report['missing']))
 assert len(report['bindings'])==132 and all(len(b)==2 for b in report['bindings'].values())
 for n,ds in imps.items():assert all(d in base for d in ds if d.startswith('P196.')),n
 cr=read(REC/'grouped/components.json');assert sha(cr)=='8ced76d780b546b693a8f3fba5c3c0e105abbcdaf17dbb61b9a79420c48ce4a4'
 components=json.loads(cr);rows={r['module'].split('.')[-1]:r for r in components['components']}
 rr=read(REC/'run_one_target.py');assert sha(rr)=='95ab388c91bfe8de18a53f91426aaedde6d3e60668f00083adcc86bcd1799ecf'
 tree=ast.parse(rr.decode());pins=ast.literal_eval(next(n.value for n in tree.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='TARGETS' for t in n.targets)));assert list(pins)==ORDER
 targets={};endpoints=[];ready=set(base)
 for short in ORDER:
  row=rows[short];name=row['module'];h,es=pins[short];assert h==row['source_sha256'] and es==row['public_endpoints']
  snapshot=REC/'grouped'/row['snapshot'];raw=read(snapshot);assert sha(raw)==h and len(raw)==row['source_bytes']
  assert re.findall(rb'^#print axioms ([A-Za-z0-9_.]+)\s*$',raw,re.M)==[e.encode() for e in es]
  ds=imports(raw);assert all(d in ready for d in ds if d.startswith('P196.'))
  rel=Path(*name.split('.'));dest=WORK/rel.with_suffix('.lean');dest.parent.mkdir(parents=True,exist_ok=True)
  if dest.exists():assert read(dest)==raw
  else:dest.write_bytes(raw);dest.chmod(0o444)
  assert not (WORK/rel.with_suffix('.olean')).exists()
  member='sources/'+rel.with_suffix('.lean').as_posix();add(member,raw)
  full=[row['namespace']+'.'+e for e in es]
  targets[name]={'source':member,'source_sha256':h,'source_bytes':len(raw),'imports':ds,'endpoints':full,'object_provided':False,'status':'SOURCE_INPUT_ONLY_NO_OBJECT_OR_NEW_ACCEPTANCE','source_git_blob':row['source_git_blob'],'attribution':row['attribution'],'checkpoint_member':'fourth_recovery/grouped/'+row['snapshot']}
  report['source_inputs'][name]={'sha256':h,'bytes':len(raw),'copy_origin':str(snapshot)};imps[name]=ds;ready.add(name);endpoints.extend(full)
 seen=set();active=set()
 def visit(n):
  if n in seen:return
  assert n not in active,'Cyclic project imports';active.add(n)
  for d in imps[n]:
   if d.startswith('P196.'):assert d in imps;visit(d)
  active.remove(n);seen.add(n)
 for n in imps:visit(n)
 assert len(seen)==138 and len(endpoints)==21 and len(files)==270
 payload_bytes=sum(map(len,files.values()));external=sorted({d for ds in imps.values() for d in ds if not d.startswith('P196.')})
 report.update(status='COMPLETE_EXACT_COPY_RECOVERY_NO_NATIVE_RUN',accepted_pairs=132,continuation_sources=6,project_import_closure_complete=True,payload_bytes=payload_bytes,external_standard_imports=external);atomic(rp,report)
 print(json.dumps({'restoration':report['status'],'accepted_pairs':132,'sources':6}),flush=True)
 add('intake_with_paths.json',ir);add('provenance/intake_original130.json',orr);add('provenance/COPY_ONLY_PROVENANCE.json',pr)
 raw=read(REC/'original_source_pins.json');assert sha(raw)==old['source_pins_sha256'];add('provenance/original_source_pins.json',raw)
 for n,b in old['historical_records'].items():
  raw=read(b['path']);assert sha(raw)==b['sha256'] and len(raw)==b['bytes'];add('provenance/historical/'+n,raw)
 for b in paths['modules'].values():
  for f in b['files']:
   if f['relative_path'].startswith('evidence/'):
    raw=read(f['absolute_path']);assert sha(raw)==f['sha256'] and len(raw)==f['bytes'];add('provenance/accepted_paths/'+Path(f['relative_path']).name,raw)
 add('provenance/RESTORATION_REPORT.json',read(rp));add('ENDPOINTS.txt',('\n'.join(endpoints)+'\n').encode())
 add('ENDPOINTS.json',jb({'target_order':list(targets),'endpoint_count':21,'targets':{n:b['endpoints'] for n,b in targets.items()},'d13_attribution':components['attributed_original_results']}))
 inspected=[]
 for p in [ZIP,Path(paths['archive']['path'])]:
  with zipfile.ZipFile(p) as z:ns=z.namelist()
  inspected.append({'path':str(p),'bytes':p.stat().st_size,'sha256':sha(read(p)),'members':len(ns),'required132_source_path_coverage':sum(any(s.endswith(n.replace('.','/')+'.lean') for s in ns) for n in base),'required132_object_path_coverage':sum(any(s.endswith(n.replace('.','/')+'.olean') for s in ns) for n in base),'coverage_kind':'filename inspection; incomplete132 input set'})
 add('EXISTING_ARCHIVES.json',jb({'complete_existing132_packet_found':False,'surviving_archives_inspected':inspected,'pre_reset_inspections':[{'path':'/home/agent/p196-imports.zip','bytes':107088734,'members':1949,'required132_source_path_coverage':0,'required132_object_path_coverage':1,'current_state':'lost in home reset'},{'checkpoint':CHECKPOINT,'members':75,'plain_source_count':0,'plain_object_count':2,'original132_namespace_omitted':True,'current_state':'local RAM archive lost; immutable remote locator retained'},{'path':'/home/agent/p196-checkpoint04/checkpoint04.tar.gz','bytes':3628597,'sha256':'53336fd4637f39bd5c9964bff30cf5fbb39ca132c2e16453306dd1a4e57842fe','members':123,'plain_source_count':4,'plain_object_count':4,'original132_namespace_omitted':True,'current_state':'local RAM archive lost'}]}))
 loc={'checkpoint02':CHECKPOINT,'original_source_pins':{'repository':'taco-jpg/p196-algorithm','commit':old['source_receipt_commit'],'path':old['source_pins_published_path'],'sha256':old['source_pins_sha256'],'bytes':old['source_pins_bytes'],'git_blob':old['source_pins_git_blob']},'paths_original_acceptance':paths['original_acceptance'],'paths_original_canonical_receipt':{'repository':'taco-jpg/p196-algorithm','commit':paths['canonical_receipt_commit'],'path':paths['canonical_receipt_path']},'paths_original_source_commit':paths['canonical_source_commit'],'raw_historical_receipt_gaps':intake['raw_historical_receipt_gaps'],'missing_frozen_returning_manifest':{'sha256':old['missing_frozen_returning_manifest_sha256'],'recovered':False},'qualification':old['historical_acceptance_qualification'],'long_wrappers_referenced_not_duplicated':{'checkpoint':CHECKPOINT,'members':['fourth_recovery/run_one_target.py','fourth_recovery/run_short_bundle.py','fourth_recovery/short_native.py','fourth_recovery/original_d13_gate.py']},'actual014_outcome':{'status':'failed','completed_targets':[],'archive_sha256':'de6f684b7ac037e28458b09d303003c80615e0677b336936e85f71e568c1814f','index_sha256':'c08ac665d7e03bc0f81d5f0016193c6acdd685e0fcbaad88f22e2d184cbeffbc'}}
 add('PROVENANCE_LOCATORS.json',jb(loc));add('RESTORE.md',RESTORE.encode())
 packet={'schema':'p196.executor5-continuation1489.copy-only-input-packet.v1','status':'EXACT_INPUT_BYTES_PACKAGED_NO_NATIVE_EXECUTION_NO_NEW_ACCEPTANCE','sole_executor_researcher':5,'assignment_reference':'1489','base_intake':{'path':'intake_with_paths.json','sha256':PIN,'module_count':132,'original_record_fields_preserved':True},'modules':base,'actual_pair_bindings':report['bindings'],'target_order':list(targets),'targets':targets,'endpoint_count':21,'d13_attribution':components['attributed_original_results'],'source_checkpoint':CHECKPOINT,'files':{n:{'sha256':sha(b),'bytes':len(b)} for n,b in sorted(files.items())},'validation':{'accepted_pairs':132,'continuation_sources':6,'payload_file_count':270,'payload_bytes':payload_bytes,'project_import_closure_complete':True,'project_import_cycles':False,'external_standard_imports':external,'source_object_gaps':[],'new_target_objects_provided':False,'future_oddblocks_or_oddsource_sources_included':False},'qualifications':{'raw_historical_receipt_gaps':intake['raw_historical_receipt_gaps'],'historical_acceptance_qualification':old['historical_acceptance_qualification'],'missing_frozen_returning_manifest_sha256':old['missing_frozen_returning_manifest_sha256'],'returning_manifest_recovered':False,'canonical_keys_or_acceptance_records_synthesized':False,'external_runtime_included':False},'operations':{'compiler_calls':0,'checker_calls':0,'native_preflight_calls':0,'mock_calls':0,'accepted_proof_reconstruction':False,'native_runner_or_workflow_created':False,'source_files_edited':False,'publication_performed':False,'heavy_build_storage':'/home/agent RAM'},'determinism':{'member_order':'lexicographic','tar_format':'PAX','uid':0,'gid':0,'uname':'','gname':'','mode':'0444','mtime':0,'gzip_mtime':0,'gzip_filename':'','gzip_compresslevel':1,'generated_json':'sorted keys, indent2, ASCII, LF; no timestamp'}}
 add('INPUT_PACKET.json',jb(packet))
 if OUT.exists():assert not any(OUT.iterdir()),'Never overwrite an existing packet'
 else:OUT.mkdir(parents=True)
 archive=OUT/'p196-executor5-1489-inputs.tar.gz'
 with archive.open('xb') as stream:
  with gzip.GzipFile(fileobj=stream,mode='wb',filename='',mtime=0,compresslevel=1) as compressed:
   with tarfile.open(fileobj=compressed,mode='w',format=tarfile.PAX_FORMAT) as tf:
    for n,b in sorted(files.items()):
     item=tarfile.TarInfo(n);item.size=len(b);item.mode=0o444;item.uid=item.gid=item.mtime=0;item.uname=item.gname='';tf.addfile(item,io.BytesIO(b))
 ar=read(archive);idx={'schema':'p196.deterministic-input-archive-index.v1','archive':archive.name,'archive_sha256':sha(ar),'archive_bytes':len(ar),'members':{n:{'sha256':sha(b),'bytes':len(b)} for n,b in sorted(files.items())}}
 (OUT/'ARCHIVE_INDEX.json').write_bytes(jb(idx));seen=set()
 with tarfile.open(fileobj=io.BytesIO(ar),mode='r:gz') as tf:
  for item in tf:
   p=PurePosixPath(item.name);assert item.isfile() and not p.is_absolute() and '..' not in p.parts and item.name not in seen
   b=tf.extractfile(item).read();assert b==files[item.name] and sha(b)==idx['members'][item.name]['sha256'];seen.add(item.name)
 assert seen==set(files)
 for n in ['INPUT_PACKET.json','ENDPOINTS.json','ENDPOINTS.txt','PROVENANCE_LOCATORS.json','EXISTING_ARCHIVES.json','RESTORE.md']:(OUT/n).write_bytes(files[n])
 summary={'status':packet['status'],'directory':str(OUT),'archive':str(archive),'archive_sha256':sha(ar),'archive_bytes':len(ar),'index':str(OUT/'ARCHIVE_INDEX.json'),'index_sha256':sha(read(OUT/'ARCHIVE_INDEX.json')),'index_bytes':(OUT/'ARCHIVE_INDEX.json').stat().st_size,'manifest':str(OUT/'INPUT_PACKET.json'),'manifest_sha256':sha(files['INPUT_PACKET.json']),'manifest_bytes':len(files['INPUT_PACKET.json']),'member_count':len(files),'accepted_pairs':132,'continuation_sources':6,'endpoint_count':21,'payload_bytes':payload_bytes,'source_object_or_project_import_gaps':[],'historical_raw_receipt_gaps':4,'external_runtime_included':False,'compiler_calls':0,'checker_calls':0,'native_preflight_calls':0,'mock_calls':0,'native_runner_or_workflow_created':False,'publication_performed':False,'assembly_script_sha256':sha(read(__file__)),'restoration_report_sha256':sha(read(rp))}
 atomic(OUT/'PACKET_SUMMARY.json',summary);atomic(HERE/'PACKET_SUMMARY.json',summary)
 assert sha(read(REC/'intake.json'))==OLDPIN and sha(read(REC/'intake_with_paths.json'))==PIN
 print(json.dumps(dict(summary,summary_sha256=sha(read(HERE/'PACKET_SUMMARY.json'))),indent=2),flush=True)

RESTORE='''# Exact inputs for researcher5 continuation1489

This copy-only packet serves sole assigned executor5. It contains132 original accepted source/object pairs and six original individual continuation sources. It supplies no native runner, workflow, target object, native authorization or new acceptance record. OddBlocks and OddSource sources are excluded.

Verify the external ARCHIVE_INDEX.json archive hash and every member hash. Extract only into a new empty isolated directory. Reject absolute paths, parent traversal, duplicate members, links and existing destination files; never overlay an accepted checkout.

Original paths are sources/P196/...lean and lib/P196/...olean. All132 accepted modules have both files; six continuation modules have sources only. The full project import closure is preserved. Use the restored lib directory alongside the assigned matching standard library. Accepted proofs need no reconstruction, compilation or replay to restore these bytes.

Unchanged intake_with_paths.json has SHA256 1d91503f64e17e0995e380245a6bf77b67a89a543f15d952eba2d180a4e1aa1e. Six sources retain original individual snapshots and pins from immutable checkpoint bcd097f9ae91fa21634e41355c6cfb3e08dd05ce. ENDPOINTS.json/TXT retain all21 names and d13 attribution for two OddCutMemory results.

External Lean4.19 toolchain/standard library and official checker are not bundled. Recorded pins: compiler92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023; checker4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9; checker source e11f65c651edd58d68ba260015d2bfde5102cd7f. Packaging has not executed or freshly verified that runtime.

provenance/ preserves original intake fields, source pins, recovery/acceptance metadata and original Paths/Basic raw build/replay records. Absolute paths there remain historical locators, not extraction destinations. PROVENANCE_LOCATORS.json retains immutable publication references. Long historical wrappers remain in checkpoint02; this is not a competing gate.

Four historical raw-receipt gaps remain: UniformCapGluing.LeftTail, UniformLeftTailTemporal.Countermodel, UniformLeftTemporal.Relation and UniformLeftTemporal.SecondTail. The unrecovered returning-manifest digest remains explicit. No gaps are filled or reclassified; no canonical keys or receipts are invented. This packet is not a replacement archive of all historical raw receipts.

Actual014 stopped at its first Scalar strict-build timeout without an object or accepted target; five later modules were unstarted. Earlier observed passes with lost raw evidence are not restored. The six continuation sources require the assigned actual verification process.

The previous assembly was interrupted by a confirmed /home reset before a completed archive/hash was observed. Current restoration copies only existing exact accepted bytes and preserves frozen old intakes; the separate report records actual copy origins.

Determinism: sorted members, fixed tar owner/mode/time, gzip empty filename/mtime0, canonical generated JSON, no generation timestamp. Hash/import checks concern exact inputs; archive round-trip verification concerns transport only. No native tool, preflight, graph query or mock ran. Heavy files were built in /home/agent RAM; parent owns publication.
'''
if __name__=='__main__':main()
