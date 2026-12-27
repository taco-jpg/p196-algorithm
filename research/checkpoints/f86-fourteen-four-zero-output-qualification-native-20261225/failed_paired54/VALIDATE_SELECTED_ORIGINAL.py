from pathlib import Path, PurePosixPath
import hashlib,json,zipfile,zlib,stat
ROOT=Path(__file__).resolve().parent
OUTER=ROOT/'P196_Root64_Departure54_Output_Original_52040519477.zip'
INNER=ROOT/'ORIGINAL_INNER_EVIDENCE.zip'
STEM='r64-fourteen-first-departure-output-qualification-native'
BOOT='r64-fourteen-first-departure-output-qualification-bootstrap'
MANIFEST=STEM+'-export-manifest.json'
LEAVES=['OuterElevenTenEightSeventeenFourteenNineFirstDeparture','OuterElevenTenEightSeventeenFourteenFourFifteenthZeroExclusion']
def fp(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
outer=OUTER.read_bytes();inner=INNER.read_bytes()
assert len(outer)==45113958 and fp(outer)['sha256']=='c35dbc70a7366db75ac5065ec61e14b9d809223ec811e895a337eea84aa08538'
assert len(inner)==46293272 and fp(inner)['sha256']=='5098e6ba7bdefc4b7944d282ec4bb70591da91fe90d0ea6be274bb90de28585b'
with zipfile.ZipFile(OUTER) as z:
 assert z.namelist()==[STEM+'-evidence.zip'] and z.read(STEM+'-evidence.zip')==inner
selected={MANIFEST,STEM+'/evidence/run.json',BOOT+'.log',STEM+'-controller.log','r64-fourteen-first-departure-output-qualification-runtime-hydration.json','r64-fourteen-first-departure-output-qualification-runtime-bootstrap-status.json','runtime-evidence/runtime_manifest.json','runtime-evidence/export_receipt.json','runtime-evidence/job_outcomes.json',BOOT+'/gate_pins.json',BOOT+'/INDEPENDENT_CONTROL_REVIEW.json',BOOT+'/accepted_imports.json'}
for leaf in LEAVES:
 selected.update([STEM+'/lean/P196/Actual196NongrowthAdjacency/'+leaf+'.lean',STEM+'/lean/Audits/'+leaf+'.lean'])
selected.add(STEM+'/objects/P196/Actual196NongrowthAdjacency/'+LEAVES[0]+'.olean')
rows=[];kept=[]
with zipfile.ZipFile(INNER) as z:
 infos=z.infolist();assert len(infos)==3095 and len({i.filename for i in infos})==3095
 assert sum(i.file_size for i in infos)<2*1024**3
 manifest=json.loads(z.read(MANIFEST));run=json.loads(z.read(STEM+'/evidence/run.json'))
 assert run['source_commit']=='2f99f2d5389a26610820f7a2e81eee37399c4bb8' and run['status']=='failed'
 assert run['scope']=={'accepted_inputs':54,'new_modules':2,'new_endpoints':2,'native_stages':6}
 assert len(run['stages'])==4 and [s['returncode'] for s in run['stages']]==[0,0,0,1]
 for s in run['stages']:selected.add(STEM+'/evidence/'+s['log'])
 for info in infos:
  n=info.filename;path=PurePosixPath(n);assert not path.is_absolute() and '..' not in path.parts and not info.is_dir() and not stat.S_ISLNK(info.external_attr>>16)
  sha=hashlib.sha256();git=hashlib.sha1(b'blob '+str(info.file_size).encode()+b'\0');crc=0;count=0;parts=[] if n in selected else None
  with z.open(info) as f:
   while True:
    b=f.read(1024*1024)
    if not b:break
    sha.update(b);git.update(b);crc=zlib.crc32(b,crc);count+=len(b)
    if parts is not None:parts.append(b)
  assert count==info.file_size and crc==info.CRC
  row={'path':n,'bytes':count,'sha256':sha.hexdigest(),'git_blob_sha1':git.hexdigest(),'crc32':f'{crc:08x}','original_zip_mode':info.external_attr>>16,'original_permission_mode':(info.external_attr>>16)&0o777,'repository_mode':'100644'}
  if n!=MANIFEST:assert manifest['members'][n]['bytes']==count and manifest['members'][n]['sha256']==sha.hexdigest(),n
  rows.append(row)
  if parts is not None:
   b=b''.join(parts);out=ROOT/'selected_originals'/n;out.parent.mkdir(parents=True,exist_ok=True)
   if out.exists():assert out.read_bytes()==b,n
   else:out.write_bytes(b)
   kept.append(row)
 assert set(manifest['members'])==set(z.namelist())-{MANIFEST} and selected=={r['path'] for r in kept}
 name='P196.Actual196NongrowthAdjacency.'+LEAVES[0];obj='P196/Actual196NongrowthAdjacency/'+LEAVES[0]+'.olean'
 target=run['targets'][0];assert len(run['targets'])==1 and target['module']==name and target['status']=='passed'
 assert target['object_sha256']=='2676600bc89c78440590a962b9ab855407eedad2f1fc5c8488745224f304f632'
 assert all(s['postcheck']['new_object_hashes'][obj]==target['object_sha256'] for s in run['stages'])
 assert all(s['postcheck']['accepted_import_count']==54 and s['postcheck']['actual_link_count']==54 and s['postcheck']['status']=='passed' for s in run['stages'])
 assert run['accepted_import_count']==len(run['accepted_import_snapshot'])==len(run['accepted_import_links'])==54
 assert all(s['postcheck']['runtime']['actual_entries']==5151 and s['postcheck']['runtime']['status']=='passed' for s in run['stages'])
 assert len(run['source_graph'])==56
 reached=set()
 def visit(n):
  if n=='Std' or n in reached:return
  reached.add(n)
  for child in run['source_graph'][n]:visit(child)
 visit(name)
 assert STEM+'/objects/P196/Actual196NongrowthAdjacency/'+LEAVES[1]+'.olean' not in z.namelist()
 result={'schema':1,'status':'PASS_COMPLETE_ORIGINAL_ARTIFACT_CRC_HASHES_AND_SELECTED_CUSTODY','P196':'UNDECIDED','original':{'head':run['source_commit'],'run':52040519477,'job':160907910093,'attempt':1,'workflow_id':469796654,'aggregate':'failure','artifact_id':17948104195,'reusable_file_id':'file_000000005e7891f58218a63ccadf9d43'},'outer':fp(outer),'inner':fp(inner),'outer_inner_member':STEM+'-evidence.zip','outer_members':1,'inner_members':3095,'sealed_manifest_members':len(manifest['members']),'all_inner_crc_and_complete_hash_reads':3095,'total_inner_uncompressed_bytes':sum(r['bytes'] for r in rows),'selected_members':len(kept),'selected_bytes':sum(r['bytes'] for r in kept),'selected':kept,'native_stages':[{k:s[k] for k in ['module','stage','status','returncode','seconds','log','log_sha256']} for s in run['stages']],'successful_first_object':next(r for r in kept if r['path'].endswith(LEAVES[0]+'.olean')),'minimal_first_source_cone_count':len(reached),'native_retained_input_count':54,'retained_context_with_new_first_count':55,'unreachable_original_modules_for_first':sorted(set(run['source_graph'])-reached-{run['stages'][3]['module']}),'failed_second_object_present':False,'native_acceptance':False,'scope_qualifications':{'old_import_roots_exported':manifest['old_import_roots_exported'],'runtime_binaries_exported':manifest['runtime_binary_archive_exported'],'no_old_object_or_runtime_binary_fresh_read_claim':True,'LOG1_unusable_closed_ART1_complete':True}}
(ROOT/'ORIGINAL_ALL_MEMBERS.json').write_text(json.dumps({'schema':1,'members':rows},indent=2)+'\n')
(ROOT/'ORIGINAL_SELECTED_CUSTODY.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:result[k] for k in ['status','outer','inner','inner_members','selected_members','selected_bytes','minimal_first_source_cone_count','unreachable_original_modules_for_first','successful_first_object']}))
