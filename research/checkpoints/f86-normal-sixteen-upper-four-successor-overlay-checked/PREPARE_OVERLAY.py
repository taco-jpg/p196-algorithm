from pathlib import Path
import ast,hashlib,json,os,resource,shutil,stat,time

base=Path('/workspace/scratch/cap-normal-sixteen-upper-four-successor-repair-0001')
target=Path('/workspace/scratch/cap-row39-object-overlay-0001')
assert not target.exists();target.mkdir(mode=0o700)
objects=target/'objects';objects.mkdir();source_dir=target/'source';source_dir.mkdir()
runtime=Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
stdlib=runtime/'lean4/lib/lean'
foundation_root=Path('/workspace/scratch/cap-normal-sixteen-nine-return-0002/namespace_overlay')
foundation=foundation_root/'P196/Foundations/LychrelDigitSums.olean'
mirror_root=Path('/workspace/scratch/root64-forward-private14-full113/objects')
driver=(base/'verify_three_stages.py').read_text();ast.parse(driver)
deps=json.loads((base/'INPUT_OBJECT_BINDINGS.json').read_text())
run=json.loads((base/'LEAN_VERIFICATION.json').read_text())
up=Path('/workspace/scratch/uniform-small-phase-audit-overlay-0001/EXACT_OBJECT_OVERLAY.json')
uniform=json.loads(up.read_text())
def binding(path):
 p=Path(path);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1024*1024),b''):s.update(b);g.update(b)
 return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def save(n,d):(target/n).write_text(json.dumps(d,indent=2)+'\n')
assert binding(up)['sha256']=='e9d87693bf8bc6714b0ce40a9f52f39a60955b540b687c0961b96e819b8bb140'
assert run['source']['sha256']=='ab68c4c64b5ec201e8a2d65c9bfd74e280b868fa3c7f29a202174ca0cc05d322'
assert run['audit']['sha256']=='156eed2e4b3b289404e4da4bf6fc8cdeea032c59871b70b2856287323f41214a'
assert len(deps)==49 and run['dependency_count']==49
search=[str(base),*sorted({str(Path(p).parent) for p in deps}),str(foundation_root),str(mirror_root),str(stdlib)]
line=[x for x in driver.splitlines() if "env['LEAN_PATH']=" in x];assert len(line)==1
assert "os.pathsep.join([str(root),*sorted({str(pathlib.Path(p).parent) for p in deps}),str(foundation_root),'/workspace/scratch/root64-forward-private14-full113/objects',str(runtime/'lean4/lib/lean')])" in line[0]
registry=[]
for p,sha in deps.items():
 f=Path(p);rel=f.relative_to(mirror_root).as_posix() if f.is_relative_to(mirror_root) else f.name
 expected=run['dependency_objects_before'][p];assert expected['sha256']==sha
 registry.append({'module':rel[:-6].replace('/','.'),'relative_path':rel,'original_path':p,'expected_binding':expected,'role':'pinned_input'})
registry.append({'module':'P196.Foundations.LychrelDigitSums','relative_path':'P196/Foundations/LychrelDigitSums.olean','original_path':str(foundation),'expected_binding':run['foundation'],'role':'pinned_foundation'})
assert len({x['module'] for x in registry})==50
ub={x['module']:x for x in uniform['module_path_and_whole_byte_bindings']}
assert all(Path(p).is_dir() for p in search)
resolution=[];common=[];start=time.monotonic_ns();cross=0
for row in registry:
 p=Path(row['original_path']);assert p.is_file() and not p.is_symlink();actual=binding(p);assert actual==row['expected_binding']
 found=[]
 for i,root in enumerate(search):
  f=Path(root)/row['relative_path']
  if f.is_file():found.append({'root_index':i,'path':str(f),'binding':binding(f)})
 assert found and all(x['binding']==actual for x in found),row['module']
 resolution.append({'module':row['module'],'relative_path':row['relative_path'],'first_resolution':found[0]['path'],'all_existing_candidates':found,'authoritative_binding':actual})
 if row['module'] in ub:
  u=ub[row['module']];assert u['binding']==actual
  common.append({'module':row['module'],'same_whole_binding':True,'uniform_overlay':u['overlay_path']})
 if p.stat().st_dev!=objects.stat().st_dev:cross+=p.stat().st_size
free=shutil.disk_usage(target).free;assert free>=cross+33554432
mapped=[];counts={};total=0
for row in registry:
 src=Path(row['original_path']);dst=objects/row['relative_path'];dst.parent.mkdir(parents=True,exist_ok=True);assert not dst.exists()
 if src.stat().st_dev==dst.parent.stat().st_dev:os.link(src,dst);method='same_filesystem_hardlink'
 else:
  with src.open('rb') as fi,dst.open('xb') as fo:shutil.copyfileobj(fi,fo,1024*1024)
  method='cross_filesystem_exact_copy'
 actual=binding(dst);assert actual==row['expected_binding'] and binding(src)==actual
 st=src.stat();dt=dst.stat();assert stat.S_ISREG(dt.st_mode) and not dst.is_symlink()
 counts[method]=counts.get(method,0)+1;total+=dt.st_size
 mapped.append({**row,'overlay_path':str(dst),'binding':actual,'transfer':method,'original_device':st.st_dev,'overlay_device':dt.st_dev,'original_inode':st.st_ino,'overlay_inode':dt.st_ino,'permissions':stat.S_IMODE(dt.st_mode)})
copies=[]
for n in ['NormalSixteenUpperFourSuccessor.lean','NormalSixteenUpperFourSuccessorAudit.lean']:
 src=base/n;dst=source_dir/n;assert not dst.exists();dst.write_bytes(src.read_bytes());assert binding(src)==binding(dst)
 copies.append({'original_path':str(src),'overlay_path':str(dst),'binding':binding(dst)})
assert copies[0]['binding']==run['source'] and copies[1]['binding']==run['audit']
d={'schema':1,'status':'DATA_ONLY_EXACT50_OBJECT_OVERLAY_PREPARED_NO_NATIVE','basis':{'failed_correction_commit':'ba8229d1d87e9bb8447c4eafe22b5257cc41bb03','failed_correction_readback':'e350b95911125ffe2661dde33130c23d95f2ba79','source_commit':'30836beab02d3c76a213e5a21a33f4a7fd2b865a','source_readback':'222211517a66ec62216b774851ca7fa5105d5473','failed_report':{'path':str(base/'LEAN_VERIFICATION.json'),'binding':binding(base/'LEAN_VERIFICATION.json')},'driver_read_as_DATA':{'path':str(base/'verify_three_stages.py'),'binding':binding(base/'verify_three_stages.py'),'literal_search_assignment':line[0]}},'uniform_precedent':{'path':str(up),'binding':binding(up),'scope':'Saved DATA-only overlay approach; no Uniform native operation or performance conclusion.','common_exact_modules':common},'module_mapping_rule':'Flat source module basename for the49 saved inputs, except the exact P196 path under the known original-object root. Foundation retains its complete P196/Foundations relative path.','old_lean_path':search,'old_search_root_count':len(search),'old_module_resolution':resolution,'project_object_root':str(objects),'planned_source_cwd':str(source_dir),'planned_lean_path':[str(objects),str(stdlib)],'planned_output_object':str(objects/'NormalSixteenUpperFourSuccessor.olean'),'module_path_and_whole_byte_bindings':mapped,'source_and_audit_copies':copies,'pinned_project_input_count':49,'separate_foundation_count':1,'total_objects':50,'compiled_result_objects':0,'total_object_bytes':total,'transfer_counts':counts,'cross_filesystem_bytes_required':cross,'available_disk_before_transfer':free,'whole_standard_runtime_equivalence_established':False,'runtime_basis':run['runtime'],'native_processes_launched':0,'compile_repeated':False,'replay_repeated':False,'audit_repeated':False,'prior_native_attempts':4,'prior_cumulative_combined_seconds':205.426634469,'DATA_elapsed_seconds':(time.monotonic_ns()-start)/1e9,'stream_chunk_bytes':1048576,'DATA_self_maxrss_kib':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,'inference_limit':'All existing selected module resolutions are byte-correct. The overlay gives one explicit project-object directory plus the standard library. This establishes no timeout cause or performance improvement. Native use needs Root scheduling and a distinct exact wrapper.'}
save('EXACT_OBJECT_OVERLAY.json',d);save('OLD_49_INPUT_BINDINGS.json',deps)
print(json.dumps({'status':d['status'],'old_roots':len(search),'objects':len(mapped),'common_uniform':len(common),'all_current_resolutions_exact':True,'transfers':counts,'bytes':total,'native_processes':0,'receipt_binding':binding(target/'EXACT_OBJECT_OVERLAY.json')}))
