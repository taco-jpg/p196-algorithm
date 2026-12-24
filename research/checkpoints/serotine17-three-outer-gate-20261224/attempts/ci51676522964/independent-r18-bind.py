from pathlib import Path
import hashlib,json,re,zipfile
p=Path('/workspace/scratch/8614d5bda595/p196-r17-generic-eight-attempts/ci51676522964')
checks=[]
def ck(label,ok):
    assert ok,label
    checks.append(label)
def sha(b): return hashlib.sha256(b).hexdigest()
def j(n): return json.loads((p/n).read_text())
control=j('control.json'); before=j('before.json'); after=j('after.json')
result=j('result.json'); module=j('modules/00-ThreeTenPredecessors/result.json')
base='modules/00-ThreeTenPredecessors/evidence/'
names=['three_ten_predecessor','canonical_three_ten_predecessor','canonical_three_ten_two_ancestors','actual196_three_ten_two_ancestors']
full=['P196.Actual196NongrowthAdjacency.ThreeTenPredecessors.'+n for n in names]
src=p/'work/P196/Actual196NongrowthAdjacency/ThreeTenPredecessors.lean'
obj=src.with_suffix('.olean')
audit=p/'work/ThreeTenPredecessorsAudit.lean'
ck('source exact5748',sha(src.read_bytes())=='57488faf3911ab18e8cc7dd33b4bb60666fe0671eedcb6de83fc2dc36e22a54d')
ck('object exacte540',sha(obj.read_bytes())=='e540febc82af9874ec8ed966d16323c3f524c5f79aacce9ce16a84e16138f511')
ck('object608512',obj.stat().st_size==608512)
ck('audit original644b',sha(audit.read_bytes())=='644b13f392257c05cad9be280137404d9859bd062a8859fb94e17875e4cd3d04')
ck('same source commit',module['source_commit']==result['source_commit']=='7bc5f2a1d0f395ed506d254361559216674b1a30')
ck('same actual run',module['workflow_run']==result['workflow_run']=='51676522964')
ck('only original4 endpoint names',module['endpoints']==full)
ck('only one accepted module',result['accepted_modules']==[module])
ck('failed later module retained',result['status']=='FAILED' and result['failed_module'].endswith('.OuterThreeBound'))
ck('six original dependency sets',len(before['dependencies'])==len(after['dependencies'])==len(control['dependencies'])==6)
ck('before after dependencies identical',before['dependencies']==after['dependencies'])
files=['result.json','progress.json','before.json','after.json','control.json','runtime-hydration.json','modules/00-ThreeTenPredecessors/result.json','work/ThreeTenPredecessorsAudit.lean']
for name,dep in before['dependencies'].items():
    old=control['dependencies'][name]
    ck(name+' original source/object identities',dep['source_sha256']==old['source_sha256'] and dep['object_sha256']==old['object_sha256'])
    path='work/'+name.replace('.','/')
    for suffix,key in [('.lean','source'),('.olean','object')]:
        f=p/(path+suffix)
        ck(name+' actual '+key,sha(f.read_bytes())==dep[key+'_sha256'] and f.stat().st_size==dep[key+'_bytes'])
        files.append(path+suffix)
for stage,record in zip(['compile','replay','audit'],module['records']):
    receipt=j(base+stage+'.json'); log=(p/(base+stage+'.log')).read_bytes()
    ck(stage+' receipt identical',receipt==record)
    ck(stage+' exit0',receipt['stage']==stage and receipt['status']=='PASS' and receipt['exit_code']==0)
    ck(stage+' original log binding',sha(log)==receipt['log_sha256'])
    ck(stage+' same source/object',receipt['source_sha256']==module['source_sha256'] and receipt['object_sha256']==module['object_sha256'])
    if stage!='compile': ck(stage+' actual input same object',receipt['input_object_sha256']==module['object_sha256'])
    ck(stage+' one thread',receipt['LEAN_NUM_THREADS']=='1')
    ck(stage+' declared memory',receipt['limits']['memory_bytes']==8589934592)
    ck(stage+' retained exact dependency receipt',receipt['dependency_reuse_sha256']==sha((p/(base+'dependency-reuse.json')).read_bytes()))
    if stage!='replay':
        ck(stage+' strict options',all(x in receipt['command'] for x in ['-DautoImplicit=false','-DElab.async=false','-DwarningAsError=true','-j1']))
    else:
        ck('actual official replay module',receipt['command'][-2:]==['-v','P196.Actual196NongrowthAdjacency.ThreeTenPredecessors'] and receipt['command'][0].endswith('/checker/.lake/build/bin/lean4checker'))
    files.extend([base+stage+'.json',base+stage+'.log'])
logs=(p/(base+'audit.log')).read_text()
axioms={n:[v.strip() for v in a.split(',')] for n,a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",logs,re.S)}
ck('four raw axiom reports',set(axioms)==set(full))
ck('only standard axioms',all(v==['propext','Classical.choice','Quot.sound'] for v in axioms.values()))
ck('receipt matches raw axioms',axioms==module['axioms'])
ck('five actual complete type examples',len(re.findall(r'^example\b',audit.read_text(),re.M))==5)
ck('four original axiom queries',re.findall(r'^#print axioms (\S+)',audit.read_text(),re.M)==full)
original=Path('/tmp/p196-r25-recovery/repo/research/checkpoints/serotine25-prior17-three-ten-20261224/attempts/ci51675476941/ThreeTenPredecessors-original-d8fd957d.lean.txt').read_text()
def headers(s): return {m.group(1):m.group(0) for m in re.finditer(r'^theorem\s+(\w+)\b[\s\S]*?:=\s*by',s,re.M)}
ck('all four public headers preserved',headers(original)==headers(src.read_text()) and set(headers(original))==set(names))
ck('zero accepted dependency native commands',module['dependency_compilations']==module['dependency_replays']==after['dependency_compilations']==after['dependency_replays']==0)
ck('three accepted stages only',module['native_processes']==3 and after['native_processes']==4)
hydr=j('runtime-hydration.json')
ck('original runtime bindings',hydr['manifest_sha256']==control['runtime']['manifest_sha256'] and hydr['export_receipt_sha256']==control['runtime']['export_receipt_sha256'])
ck('original full hydration counts',hydr['records_verified']==5145 and hydr['regular_files_verified']==4672)
zpath=p/'original-artifact.zip'
with zipfile.ZipFile(zpath) as z:
    ns=z.namelist()
    ck('complete original124 unique members',len(ns)==len(set(ns))==124)
    for f in files+['work/P196/Actual196NongrowthAdjacency/ThreeTenPredecessors.lean','work/P196/Actual196NongrowthAdjacency/ThreeTenPredecessors.olean',base+'dependency-reuse.json']:
        hits=[n for n in ns if n.endswith('/r17-three-outer-run/'+f)]
        ck('original member unique '+f,len(hits)==1)
        ck('original member bytes '+f,z.read(hits[0])==(p/f).read_bytes())
receipt={'status':'ORIGINAL_FOUR_ENDPOINT_ACCEPTANCE_BINDING_PASS','reviewer':18,'source_commit':module['source_commit'],'run':module['workflow_run'],'module':module['module'],'endpoints':full,'source_sha256':module['source_sha256'],'object_sha256':module['object_sha256'],'audit_sha256':module['audit_source_sha256'],'original_artifact_sha256':sha(zpath.read_bytes()),'original_artifact_bytes':zpath.stat().st_size,'assertions':len(checks),'checks':checks,'actual_native_records':module['records'],'new_native_processes_by_reviewer':0,'later_module_status':'OuterThree compile failed; not accepted','whole_run_status':'FAILED','original196':'UNRESOLVED'}
out=p/'independent-r18-acceptance.json'
out.write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps({'assertions':len(checks),'receipt_sha256':sha(out.read_bytes()),'receipt_bytes':out.stat().st_size,'original_artifact_sha256':receipt['original_artifact_sha256'],'accepted_endpoints':4,'new_native_by_reviewer':0}))
