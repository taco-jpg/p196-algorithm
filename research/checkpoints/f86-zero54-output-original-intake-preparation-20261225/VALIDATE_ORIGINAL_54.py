from pathlib import Path, PurePosixPath
import hashlib,json,zipfile,zlib,stat
ROOT=Path(__file__).resolve().parent
OUTER=ROOT/'P196_Root64_Zero54_Output_Original_52049564513.zip'
INNER=ROOT/'ORIGINAL_INNER_EVIDENCE.zip'
STEM='r64-fourteen-four-zero-output-qualification-native'
BOOT='r64-fourteen-four-zero-output-qualification-bootstrap'
MANIFEST=STEM+'-export-manifest.json'
LEAF='OuterElevenTenEightSeventeenFourteenFourFifteenthZeroExclusion'
MODULE='P196.Actual196NongrowthAdjacency.'+LEAF
def fp(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
outer=OUTER.read_bytes()
assert len(outer)==48007486 and fp(outer)['sha256']=='59ccc0e490fb2219e150d4eb55f02f4852e5ea014dc252d2cf86b8c43853ba36'
with zipfile.ZipFile(OUTER) as z:
 assert z.namelist()==[STEM+'-evidence.zip']
 info=z.getinfo(STEM+'-evidence.zip');inner=z.read(info)
 assert len(inner)==info.file_size and zlib.crc32(inner)==info.CRC
 outer_info={'path':info.filename,**fp(inner),'crc32':f'{info.CRC:08x}','original_zip_mode':info.external_attr>>16,'original_permission_mode':stat.S_IMODE(info.external_attr>>16)}
if INNER.exists():assert INNER.read_bytes()==inner
else:INNER.write_bytes(inner)
selected={MANIFEST,STEM+'/evidence/run.json',BOOT+'.log',STEM+'-controller.log','r64-fourteen-four-zero-output-qualification-runtime-hydration.json','r64-fourteen-four-zero-output-qualification-runtime-bootstrap-status.json','runtime-evidence/runtime_manifest.json','runtime-evidence/export_receipt.json','runtime-evidence/job_outcomes.json',BOOT+'/gate_pins.json',BOOT+'/INDEPENDENT_CONTROL_REVIEW.json',BOOT+'/accepted_imports.json',STEM+'/lean/P196/Actual196NongrowthAdjacency/'+LEAF+'.lean',STEM+'/lean/Audits/'+LEAF+'.lean',STEM+'/objects/P196/Actual196NongrowthAdjacency/'+LEAF+'.olean'}
rows=[];kept=[]
with zipfile.ZipFile(INNER) as z:
 infos=z.infolist();assert len({i.filename for i in infos})==len(infos)
 assert sum(i.file_size for i in infos)<2*1024**3
 manifest=json.loads(z.read(MANIFEST));run=json.loads(z.read(STEM+'/evidence/run.json'))
 assert run['source_commit']=='b70ea705bb4ff53a012da9abecd217b9ed50d4ea' and run['status']=='passed'
 assert run['scope']=={'accepted_inputs':54,'new_modules':1,'new_endpoints':1,'native_stages':3}
 assert run['native_processes_started']==3 and len(run['stages'])==3
 assert [s['stage'] for s in run['stages']]==['compile','official_replay','imported_audit']
 assert all(s['status']=='passed' and s['returncode']==0 and s['module']==MODULE for s in run['stages'])
 for s in run['stages']:selected.add(STEM+'/evidence/'+s['log'])
 for info in infos:
  n=info.filename;path=PurePosixPath(n)
  assert path.as_posix()==n and not path.is_absolute() and '..' not in path.parts and not info.is_dir() and stat.S_IFMT(info.external_attr>>16) in (0,stat.S_IFREG)
  sha=hashlib.sha256();git=hashlib.sha1(b'blob '+str(info.file_size).encode()+b'\0');crc=0;count=0;parts=[] if n in selected else None
  with z.open(info) as stream:
   while chunk:=stream.read(1048576):
    sha.update(chunk);git.update(chunk);crc=zlib.crc32(chunk,crc);count+=len(chunk)
    if parts is not None:parts.append(chunk)
  assert count==info.file_size and crc==info.CRC
  row={'path':n,'bytes':count,'sha256':sha.hexdigest(),'git_blob_sha1':git.hexdigest(),'crc32':f'{crc:08x}','original_zip_mode':info.external_attr>>16,'original_permission_mode':stat.S_IMODE(info.external_attr>>16),'repository_mode':'100644'}
  if n!=MANIFEST:assert manifest['members'][n]['bytes']==count and manifest['members'][n]['sha256']==sha.hexdigest(),n
  rows.append(row)
  if parts is not None:
   body=b''.join(parts);out=ROOT/'selected_originals'/n;out.parent.mkdir(parents=True,exist_ok=True)
   if out.exists():assert out.read_bytes()==body,n
   else:out.write_bytes(body)
   kept.append(row)
 assert set(manifest['members'])==set(z.namelist())-{MANIFEST} and selected=={r['path'] for r in kept}
 lookup={r['path']:r for r in kept};target=run['targets'][0]
 assert len(run['targets'])==1 and target['module']==MODULE and target['status']=='passed'
 src=lookup[STEM+'/lean/P196/Actual196NongrowthAdjacency/'+LEAF+'.lean'];audit=lookup[STEM+'/lean/Audits/'+LEAF+'.lean'];obj=lookup[STEM+'/objects/P196/Actual196NongrowthAdjacency/'+LEAF+'.olean']
 assert (src['bytes'],src['sha256'])==(63833,'595ce76cd4d098d646451f4d8096a0a442b0f668a2cb38fd4c8a5972d1f76158')
 assert (audit['bytes'],audit['sha256'])==(8429,'f509cc7e4f193c129d03422fd416ca10a869d24edcea72c97c7c34eb4d42b58a')
 assert target['source_sha256']==src['sha256'] and target['audit_sha256']==audit['sha256'] and target['object_sha256']==obj['sha256']
 relobj='P196/Actual196NongrowthAdjacency/'+LEAF+'.olean'
 for stage in run['stages']:
  assert lookup[STEM+'/evidence/'+stage['log']]['sha256']==stage['log_sha256']
  assert stage['postcheck']['new_object_hashes']=={relobj:obj['sha256']}
  post=stage['postcheck'];assert post['accepted_import_count']==post['actual_link_count']==54 and post['status']=='passed'
  assert post['runtime']['actual_entries']==5151 and post['runtime']['status']=='passed'
 assert run['accepted_import_count']==len(run['accepted_import_snapshot'])==len(run['accepted_import_links'])==54
 assert run['old_source_compilations']==run['old_replays']==run['canonical_key_updates']==run['version_probes']==0 and run['canonical_activation'] is False
 assert len(run['source_graph'])==55
 reached=set()
 def visit(n):
  if n=='Std' or n in reached:return
  reached.add(n)
  for child in run['source_graph'][n]:visit(child)
 visit(MODULE)

 context=json.loads((ROOT/'EXPECTED_EXECUTION_CONTEXT.json').read_text())
 assert run['source_graph']==context['source_graph']
 assert run['pins_sha256']==context['archive_context_bindings'][BOOT+'/gate_pins.json']['sha256']
 for path,expected in context['archive_context_bindings'].items():
  actual=lookup[path]
  assert {k:actual[k] for k in ('bytes','sha256','git_blob_sha1')}=={k:expected[k] for k in ('bytes','sha256','git_blob_sha1')},path
 assert target['endpoint_axioms']=={context['endpoint']:['propext','Classical.choice','Quot.sound']}
 assert target['trace_sha256'] is None and target['canonical_replay_key'] is None
 for stage in run['stages']:
  post=stage['postcheck'];runtime=post['runtime']
  assert not post['failures'] and not post['mode_failures']
  assert runtime['manifest_sha256']==context['runtime_manifest_sha256']
  assert runtime['expected_records_sha256']==runtime['actual_records_sha256']==context['runtime_records_sha256']
  assert runtime['declared_records']==5145 and runtime['actual_entries']==5151 and runtime['declared_regular_files']==4672
  assert len(runtime['hydrator_parent_directories'])==6
  assert runtime['missing']==runtime['extra']==runtime['changed']==[]
 assert sum(x.startswith('P196.') for ds in run['source_graph'].values() for x in ds)==91
 assert sum(x=='Std' or x.startswith('Std.') for ds in run['source_graph'].values() for x in ds)==5
 result={'schema':1,'status':'PASS_COMPLETE_ORIGINAL54_ARCHIVES_ALL_MEMBERS_AND_THREE_STAGES','P196':'UNDECIDED','original':{'head':run['source_commit'],'run':52049564513,'job':160937136890,'attempt':1,'workflow_id':469850594,'aggregate':'success','artifact_id':17952341047,'reusable_file_id':'file_000000005f0891f5a2dd0412d0494898'},'outer':fp(outer),'inner':fp(inner),'outer_inner_member':outer_info,'outer_members':1,'inner_members':len(infos),'sealed_manifest_members':len(manifest['members']),'all_inner_crc_and_complete_hash_reads':len(infos),'total_inner_uncompressed_bytes':sum(r['bytes'] for r in rows),'selected_members':len(kept),'selected_bytes':sum(r['bytes'] for r in kept),'selected':kept,'native_stages':[{k:s[k] for k in ['module','stage','status','returncode','seconds','log','log_sha256']} for s in run['stages']],'source':src,'audit':audit,'new_object':obj,'endpoint_axioms':target['endpoint_axioms'],'trace_sha256':target['trace_sha256'],'canonical_replay_key':target['canonical_replay_key'],'minimal_source_cone_count':len(reached),'retained_native_context':55,'native_retained_input_count':54,'unreachable_old_modules':sorted(set(run['source_graph'])-reached),'source_graph_counts':{'nodes':len(run['source_graph']),'project_edges':sum(x.startswith('P196.') for ds in run['source_graph'].values() for x in ds),'Std_edges':sum(x=='Std' or x.startswith('Std.') for ds in run['source_graph'].values() for x in ds)},'native_acceptance':False,'independent_original_review_pending':True,'scope_qualifications':{'old_import_roots_exported':manifest['old_import_roots_exported'],'runtime_binaries_exported':manifest['runtime_binary_archive_exported'],'no_old_object_or_runtime_binary_fresh_read_claim':True,'LOG1_transport_error_closed_ART1_complete':True}}
(ROOT/'ORIGINAL_ALL_MEMBERS.json').write_text(json.dumps({'schema':1,'members':rows},indent=2)+'\n')
(ROOT/'ORIGINAL_SELECTED_CUSTODY.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:result[k] for k in ['status','outer','inner','inner_members','selected_members','selected_bytes','new_object','native_stages','source_graph_counts','minimal_source_cone_count']}))
