import copy, hashlib, json
from pathlib import Path, PurePosixPath

ROOT=Path('/workspace/scratch/p196-root370-checkpoint111')
DIRECTORY='reports/research/Direct196Nongrowth/VerifiedLMAndNOPQCompatibility'
PARENT='a6c49865d0a86ce33233d47faed26abc6d23d281'
BASE_TREE='f0b415c09966550cc3bc7ec23cb0e50a0726cb61'
BRANCH='research/serotine91-continuation-1105-20261224'
rows=[]
components=[]
def read(p): return json.loads(Path(p).read_text())
def pin(p):
    b=Path(p).read_bytes()
    return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def add(path,p,component,evidence,custody='wholeReadback'):
    assert not path.startswith('/') and '..' not in PurePosixPath(path).parts
    p={k:p[k] for k in ['git_blob','bytes','sha256']}
    rows.append({'path':DIRECTORY+'/'+path,'component':component,'pin':p,'custody':custody,'evidence':evidence})
def capsule(name,path,sha,later=None):
    d=read(path);p=pin(path);assert p['git_blob']==sha
    members=d.get('files',d.get('members'));assert isinstance(members,list)
    for m in members:
        whole=later or m.get('full_readback') or m.get('producer_whole_readback') or m.get('transport_status')=='WHOLE_READBACK' or m.get('remote_status')=='WHOLE_READ_CONFIRMED'
        add(name+'/'+m['path'],m.get('pin',m),name,later or sha,'wholeReadback' if whole else 'createAckReadbackPending')
    add(name+'/COMPLETE_MANIFEST.json',p,name,sha)
    components.append({'name':name,'complete':sha,'members':len(members),'status':d.get('status'),'later_readback_completion':later})
    return d
i6=capsule('ISixJNative','/workspace/scratch/p196-387-I-six-J-native-v110/publication-index/COMPLETE.json','aa960db6212bfa1d00c6a97873f58e489b640b2a')
jk=capsule('JKNative','/workspace/scratch/p196-387-J-to-K-native-v110/publication-index/COMPLETE.json','b7bfc21e671b943edb743f4ed4ec878025c50a3a')
l9=capsule('L448918Native',ROOT/'intake/rootL.json','d0f44391771bb692a8d062615900656fec296fbc')
kl=capsule('KLNative',ROOT/'intake/rootK.json','a6a3e932d3a68755505e6a336c871805aebb4404')
ef=capsule('ElevenFifthNative',ROOT/'intake/elevenCapsule.json','42f5559a45cecb9d0d13655a9976e16f76570749')
pa=capsule('PrefixAncestryRecovery',ROOT/'intake/prefixCapsule.json','77a2b8a8dd025bfc78446b2a816c70d3d313bdea','4e41efbe4e67fcabd934b140131c971a9499432b')
standalone=[
('ISixJNative/BINDING.json','/workspace/scratch/p196-387-I-six-J-native-v110/publication-index/BINDING.json','f959b01f13b7f8515d89ffd98d18b2a6c9d742ca'),
('ISixJNative/PACKET.json','/workspace/scratch/p196-387-I-six-J-native-v110/publication-index/PACKET.json','c0b9218ebcd518fbf1e187f13b406f12b17c6840'),
('JKNative/BINDING.json','/workspace/scratch/p196-387-J-to-K-native-v110/publication-index/BINDING.json','9df8d84e803a5bb7fe6053f8364411942ffd3eff'),
('JKNative/PACKET.json','/workspace/scratch/p196-387-J-to-K-native-v110/publication-index/PACKET.json','aef642e37c5c8ffc213df2a06ebd346e7a5b1386'),
('PrefixAncestryRecovery/READBACK_COMPLETION.json',ROOT/'intake/prefixCompletion.json','4e41efbe4e67fcabd934b140131c971a9499432b'),
('Prior110/READBACK_COMPLETION.json',ROOT/'intake/completion110.json','9f4faabe6e0594f3b405713fd59a80c5ee8fbe40'),
('NativeController/RUN.py','/workspace/scratch/p196-root370-runner-v111/RUN.py','921014bc8f07d50139131c2eaa4059178fbb4679'),
('NativeController/ORIGINAL_RUN.py','/workspace/scratch/p196-root370-runner-v111/ORIGINAL_RUN.py','8f783cc3ae4362c2a3bf35084fd7776067d896c8'),
('NativeController/DELTA.json','/workspace/scratch/p196-root370-runner-v111/DELTA.json','4073cefbd7b004985d43132d2a2d8b3c71872c95'),
('LOCAL_MEMBER_CHECK.json',ROOT/'LOCAL_MEMBER_CHECK.json','ba16e2db48ce3138a848559aa8188a8eb2b50df6')]
for dest,local,sha in standalone:
    p=pin(local);assert p['git_blob']==sha,(dest,p,sha)
    add(dest,p,dest.split('/')[0],sha)
for dest,key in [('ElevenFifthNative/selected/ElevenFifthSamePredecessors.lean','selected_source'),('ElevenFifthNative/audit/ImportedAudit.lean','selected_audit'),('ElevenFifthNative/RESULT.json','result')]:
    add(dest,ef[key],'ElevenFifthNative','42f5559a45cecb9d0d13655a9976e16f76570749')
native=[]
for name,root,c,arity,prior in [
('ISixJ','/workspace/scratch/p196-387-I-six-J-native-v110/attempt2-public-delimiter',i6,12,2.2801787440112093),
('JK','/workspace/scratch/p196-387-J-to-K-native-v110',jk,12,0),
('L448918','/workspace/scratch/p196-root370-L448918-native-v111',l9,[10,12],0),
('KL','/workspace/scratch/p196-root370-K-to-L-native-v111',kl,12,0)]:
    root=Path(root);r=read(root/'RESULT.json');assert r['status']=='THREEPASS_EXACT_SELECTED_TARGET'
    assert all(s['status']=='PASS' and s['exit_code']==0 for s in r['stages'])
    a=(root/'logs/3-imported_full_audit.stdout').read_text();assert 'sorryAx' not in a
    native.append({'name':name,'module':r['module'],'status':r['status'],'source':c.get('source') or c.get('selected_source'),'audit':c.get('audit') or c.get('selected_audit'),'result':pin(root/'RESULT.json'),'full_arities':arity,'stages':r['stages'],'outputs':r['outputs'],'prior_failed_active_seconds':prior,'cumulative_active_seconds':prior+sum(s['active_seconds']for s in r['stages']),'cleanup_seconds':r['cleanup_seconds'],'axiom_log':a})
native.append({'name':'ElevenFifth','module':'P196.Direct196Nongrowth.ElevenFifthSamePredecessors','status':'THREEPASS_SAME_OBJECT_AUDIT_ONLY_CONTINUATION','source':ef['selected_source'],'audit':ef['selected_audit'],'result':ef['result'],'full_public_audit_queries':7,'cumulative_active_seconds':98.17359622601361,'cleanup_seconds':0,'compile_seconds':30.503112023012363,'same_object_default_checker_seconds':10.910764910004218,'corrected_audit_only_seconds':1.2187068719940726,'prior_audit_failure_preserved':True,'extra_object_replays':0,'original8_caller_status':'UNCOMPILED_DEPENDENCY_CONE'})
assert len({r['path']for r in rows})==len(rows)
unique={}
for r in rows:
    p=r['pin'];sha=p['git_blob']
    if sha in unique:assert unique[sha]['bytes']==p['bytes'] and unique[sha]['sha256']==p['sha256']
    else:unique[sha]=dict(p,custody=r['custody'])
counts={'paths':len(rows),'distinct_blobs':len(unique),'distinct_bytes':sum(p['bytes']for p in unique.values()),'custody':{s:sum(p['custody']==s for p in unique.values())for s in ['wholeReadback','createAckReadbackPending']}}
manifest={'schema':'p196.root370.physical-manifest.v111','rows':rows,'unique':list(unique.values()),**counts,'qualification':'Physical remote blobs only. Frozen pending labels are preserved; later receipts complete custody additively.'}
previous=read('/workspace/scratch/p196-root370-checkpoint110/STATUS.json')
status={'schema':'p196.root370.checkpoint.v111','checkpoint':111,'parent':PARENT,'base_tree':BASE_TREE,'directory':DIRECTORY,'P196':'UNDECIDED','original_universal_false_obligations_open':7,'whole_branch_closures':0,'ownership':{'main':301,'root':370,'native_registry':365,'branch':BRANCH},'components':components,'native':native,'artifact_counts':counts,'previous_unresolved_work':previous['recovery'],'reproduction':{'accepted_dependency_replays':0,'objects':'Exact objects, failed attempts, logs and source histories are preserved through bounded encoded physical members.','build_scope':'Owned research directory and stable progress pointer only.'}}
extra=read(ROOT/'STATUS_DETAILS.json');status.update(extra)
progress=copy.deepcopy(status);progress['schema']='p196.root370.current-progress.v111'
for fn,d in [('STATUS.json',status),('CURRENT_PROGRESS.json',progress),('MANIFEST.json',manifest)]: (ROOT/fn).write_text(json.dumps(d,indent=2)+'\n')
(ROOT/'README.md').write_text('# Checkpoint111: verified predecessor constraints\n\nP196 remains undecided. All seven original universal-False obligations remain open.\n\n'+'\n\n'.join(status['mathematical_delta'])+'\n\nSTATUS.json binds literal source/audit pairs to actual native receipts and all failed attempts. MANIFEST.json lists every physical member. Complete capsules include exact objects, logs, inverse repairs, and reproduction tools. Prefix recovery reuses nine accepted providers without proof replay. Original8 wrappers remain outside the verified build.\n')
(ROOT/'TREE_ARTIFACTS.json').write_text(json.dumps([{'path':r['path'],'mode':'100644','type':'blob','sha':r['pin']['git_blob']}for r in rows],indent=2)+'\n')
print(json.dumps({'counts':counts,'metadata':{n:pin(ROOT/n)for n in ['STATUS.json','CURRENT_PROGRESS.json','MANIFEST.json','README.md']},'native_charges':{n['name']:n['cumulative_active_seconds']for n in native}},indent=2))
