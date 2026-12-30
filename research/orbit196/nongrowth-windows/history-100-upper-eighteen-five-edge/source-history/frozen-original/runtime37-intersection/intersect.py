#!/usr/bin/env python3
"""One bounded current-runtime exact-object intersection; no native tools."""
from pathlib import Path
import datetime,hashlib,json,os,subprocess,time
root=Path('/workspace/scratch/431c7bc01f16/current37_intersection607')
intake=json.loads((root/'PROVIDER_INTAKE.json').read_text())
expected=intake['providers'];assert len(expected)==37
byhash={r['object_sha256']:r for r in expected}
sizes={r['object_bytes'] for r in expected}
basenames={r['module'].split('.')[-1]+'.olean' for r in expected}
roots=[p for p in ['/workspace/scratch','/tmp','/mnt/data'] if Path(p).is_dir()]
command=['rg','--files','--hidden','--no-ignore','--follow','-0','-g','*.olean',*roots]
started=datetime.datetime.now(datetime.timezone.utc).isoformat();tic=time.monotonic()
timed_out=False
try:
    process=subprocess.run(command,capture_output=True,timeout=30)
    stdout,stderr,returncode=process.stdout,process.stderr,process.returncode
except subprocess.TimeoutExpired as e:
    stdout,stderr,returncode=e.stdout or b'',e.stderr or b'',None
    timed_out=True
paths=sorted(set(os.fsdecode(p) for p in stdout.split(b'\0') if p))
(root/'DISCOVERY_STDERR.txt').write_bytes(stderr)
candidates=[];errors=[];cache={};matches={r['module']:[] for r in expected}
hashed_bytes=0
def hash_file(path):
    h=hashlib.sha256()
    with open(path,'rb') as f:
        for block in iter(lambda:f.read(1024*1024),b''):h.update(block)
    return h.hexdigest()
for name in paths:
    p=Path(name)
    try:
        st=p.stat()
        if p.name not in basenames and st.st_size not in sizes:continue
        key=(st.st_dev,st.st_ino,st.st_size,st.st_mtime_ns)
        if key not in cache:
            h=hash_file(p);after=p.stat()
            if (after.st_dev,after.st_ino,after.st_size,after.st_mtime_ns)!=key:
                errors.append({'path':name,'error':'CHANGED_DURING_READ'});continue
            cache[key]=h;hashed_bytes+=st.st_size
        h=cache[key]
        item={'path':name,'resolved_path':str(p.resolve()),'bytes':st.st_size,'sha256':h,'expected_basename':p.name in basenames,'matched_module':byhash[h]['module'] if h in byhash else None}
        candidates.append(item)
        if h in byhash:
            row=byhash[h]
            source=p.with_suffix('.lean')
            s={'path':str(source),'present':source.is_file()}
            if s['present']:
                s['sha256']=hash_file(source);s['matches_expected']=s['sha256']==row['source_sha256']
            matches[row['module']].append({**item,'sibling_source':s})
    except (OSError,ValueError) as e:errors.append({'path':name,'error':str(e)})
records=[]
for r in expected:
    records.append({'module':r['module'],'expected_object_sha256':r['object_sha256'],'expected_object_bytes':r['object_bytes'],'expected_source_sha256':r['source_sha256'],'expected_source_git_blob':r['source_git_blob'],'matches':matches[r['module']],'status':'EXACT_OBJECT_FOUND' if matches[r['module']] else 'NO_MATCH_IN_RECORDED_CURRENT_ROOTS'})
matched=[r['module'] for r in records if r['matches']]
missing=[r['module'] for r in records if not r['matches']]
result={'schema':'P196BoundedCurrentRuntimeObjectIntersection/v1','status':'COMPLETE_MATCH' if not missing else 'PARTIAL_MATCH','intake_git_blob':'33269455837c69c1d3870dbe26b112117a5ae123','intake_source_commit':intake['source_commit'],'started_utc':started,'finished_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'wall_seconds':time.monotonic()-tic,'roots':roots,'command':command,'discovery_returncode':returncode,'discovery_timeout':timed_out,'discovery_stderr_bytes':len(stderr),'discovery_path_count':len(paths),'filtered_candidate_count':len(candidates),'unique_inodes_hashed':len(cache),'hashed_bytes':hashed_bytes,'filter':'Expected object byte size OR expected module basename; exact SHA256 match required. Duplicate inodes hashed once.','matched_module_count':len(matched),'missing_module_count':len(missing),'matched_modules':matched,'missing_modules':missing,'providers':records,'candidates':candidates,'errors':errors,'negative_scope':'Only the explicitly recorded current roots and this single rg enumeration; not remote archives or a global absence claim.','native_calls':0,'provider_rebuilds':0,'provider_replays':0,'provider_copies':0}
(root/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'status':result['status'],'matched':len(matched),'missing':len(missing),'discovery_paths':len(paths),'candidates':len(candidates),'inodes_hashed':len(cache),'hashed_bytes':hashed_bytes,'errors':len(errors),'rg_code':returncode,'rg_stderr_bytes':len(stderr),'timeout':timed_out,'wall_seconds':result['wall_seconds'],'matches':[{'module':r['module'],'paths':[p['path'] for p in r['matches']]} for r in records if r['matches']],'missing_modules':missing}))
