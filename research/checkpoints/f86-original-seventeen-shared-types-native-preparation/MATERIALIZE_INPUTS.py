from pathlib import Path
import copy, errno, hashlib, json, os, shutil, time
root=Path(__file__).resolve().parent
baseline=json.loads((root/'reference/BASELINE_INPUT_BINDINGS.json').read_text())
spec=json.loads((root/'SOURCE_PUBLICATION_BINDINGS.json').read_text())
def pin(p):
    p=Path(p);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
    return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def write(name,value):
    p=root/name;p.parent.mkdir(parents=True,exist_ok=True);t=p.with_name(p.name+'.tmp');t.write_text(json.dumps(value,indent=2)+'\n');os.replace(t,p)
start=time.monotonic_ns();rows=[];runtime_rows=[];free=shutil.disk_usage(root).free
try:
    assert len(baseline['objects'])==228 and len(baseline['runtime_and_standard'])==1476
    assert spec['source']['commit']=='d10027d6c106be2646a6a5934303f95b494e38ad'
    assert spec['source']['root']=='research/checkpoints/f86-original-seventeen-compact-shared-types-source'
    assert spec['readback']['commit']=='12ac977d768c0ad2f34b9f0020ff9ea6a96534c3'
    current=copy.deepcopy(baseline)
    for x in current['objects']:
        prior=Path(x['path']);binding=x['binding'];assert pin(prior)==binding,str(prior)
        assert prior.stat().st_mode&0o777==x['permissions'],str(prior)
        rel=Path(x['relative_path']);assert not rel.is_absolute() and '..' not in rel.parts
        dest=root/'objects'/rel;dest.parent.mkdir(parents=True,exist_ok=True)
        if dest.exists():method='exact_existing_owned_alias';assert pin(dest)==binding
        else:
            try:os.link(prior,dest);method='hardlink'
            except OSError as e:
                if e.errno!=errno.EXDEV:raise
                assert shutil.disk_usage(root).free>binding['bytes']+67108864,'Insufficient space for exact EXDEV copy'
                shutil.copyfile(prior,dest);os.chmod(dest,x['permissions']);method='exact_copy_after_EXDEV'
        assert pin(dest)==binding and dest.stat().st_mode&0o777==x['permissions'],str(dest)
        assert pin(prior)==binding,str(prior)
        rows.append({'relative_path':x['relative_path'],'source_path':str(prior),'destination_path':str(dest),'binding':binding,'permissions':x['permissions'],'method':method,'source_unchanged':True})
        x.update({'path':str(dest),'source_path':str(prior),'method':method,'authority':'Exact accepted Root compact-native156 input; no supplier or accepted-parent execution'})
    for x in current['runtime_and_standard']:
        actual=pin(x['path']);assert actual=={k:x[k] for k in ['bytes','sha256','git_blob_sha1','mode']},x['path']
        assert Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path']
        runtime_rows.append({'path':x['path'],'kind':x['kind'],'binding':actual,'permissions':x['permissions']})
    current.update({'source_commit':spec['source']['commit'],'source_readback':spec['readback']['commit'],'source_root':spec['source']['root'],'source_readback_root':spec['readback']['root'],'baseline_input_map':pin(root/'reference/BASELINE_INPUT_BINDINGS.json')})
    for key,row in spec['files'].items():
        p=root/'source'/row['native_path'];assert pin(p)==row['binding'],str(p)
        current['sources'][key]={'path':str(p),'relative_path':row['native_path'],'binding':row['binding'],'candidate_path':row['candidate_path'],'source_commit':spec['source']['commit'],'source_root':spec['source']['root'],'source_readback':spec['readback']['commit']}
    current['search_path']['LEAN_PATH']=str(root/'objects')+':/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/lib/lean'
    current['native_processes_started']=0
    expected={x['relative_path'] for x in current['objects']};actual={str(p.relative_to(root/'objects')) for p in (root/'objects').rglob('*.olean')}
    assert actual==expected
    assert all(n.replace('.','/')+'.olean' not in actual for n in [current['core_module'],current['module']])
    write('INPUT_BINDINGS.json',current)
    report={'schema':1,'status':'PASS_EXACT_DATA_ONLY_INPUT_OVERLAY','source_commit':spec['source']['commit'],'source_root':spec['source']['root'],'source_readback':spec['readback']['commit'],'source_readback_root':spec['readback']['root'],'object_count':228,'standard_objects':sum(x['kind']=='standard' for x in runtime_rows),'runtime_components':sum(x['kind']=='runtime' for x in runtime_rows),'source_files':4,'input_bindings':pin(root/'INPUT_BINDINGS.json'),'baseline_map':pin(root/'reference/BASELINE_INPUT_BINDINGS.json'),'objects':rows,'runtime_and_standard':runtime_rows,'free_bytes_before':free,'free_bytes_after':shutil.disk_usage(root).free,'data_preparation_seconds':str((time.monotonic_ns()-start)/1e9),'native_processes_started':0,'accepted_parent_stages_rerun':0,'whole5145_runtime_equivalence_claimed':False,'generated_target_objects':[]}
    write('INPUT_MATERIALIZATION.json',report)
    print(json.dumps({k:report[k] for k in ['status','object_count','standard_objects','runtime_components','source_files','free_bytes_before','free_bytes_after','native_processes_started']}))
except BaseException as e:
    write('INPUT_MATERIALIZATION_FAILURE.json',{'schema':1,'type':type(e).__name__,'message':str(e),'completed_objects':rows,'runtime_rows_completed':len(runtime_rows),'native_processes_started':0,'data_preparation_seconds':str((time.monotonic_ns()-start)/1e9)})
    raise
