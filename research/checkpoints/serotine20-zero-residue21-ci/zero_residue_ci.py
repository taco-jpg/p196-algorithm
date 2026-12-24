#!/usr/bin/env python3
"""Exact transport and Git scope for the fixed ZeroMass3/Residue21 gate."""
from pathlib import Path, PurePosixPath
import argparse, hashlib, importlib.util, json, os, subprocess, sys, zipfile
sys.dont_write_bytecode = True
MARKER = '__P196_ZERO_RESIDUE_CI_CONTROL__'
OLD = '2c1778b06bff820769ed2ed4ea4f3d250dbdc66f0caa39d434a8d265029fae2b'
ZERO = 'P196.Agent1PeriodicZeroCycle.Agent1PeriodicZeroMass'
RESIDUE = 'P196.Direct196Nongrowth.ZeroOneZeroPairs.ResidueConsumers'
def require(ok,message):
    if not ok: raise ValueError(message)
def sha(raw): return hashlib.sha256(raw).hexdigest()
def ordinary(path):
    path=Path(path).absolute()
    require(not any(p.is_symlink() for p in [path,*path.parents]),'Symlink rejected: '+str(path))
    require(path.is_file(),'Ordinary file required: '+str(path));return path
def relative(root,name):
    p=PurePosixPath(name)
    require(p.parts and not p.is_absolute() and '..' not in p.parts and '\\' not in name and p.as_posix()==name,'Unsafe relative path')
    return ordinary(root/name)
def exact(path,pin):
    raw=ordinary(path).read_bytes()
    require(len(raw)==pin['bytes'] and sha(raw)==pin['sha256'],'File differs: '+str(path));return raw
def install(path,raw):
    path=Path(path).absolute()
    require(not any(p.is_symlink() for p in [path,*path.parents]),'Write symlink rejected')
    if path.exists():
        require(path.is_file() and path.read_bytes()==raw,'Existing bytes differ; no overwrite');return False
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open('xb') as f:f.write(raw)
    require(path.read_bytes()==raw,'Write readback differs');return True
def helper(path):
    spec=importlib.util.spec_from_file_location('r20_historical_data',path)
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
def verify(packet,expected):
    packet=packet.absolute();raw=relative(packet,'ci-control.json').read_bytes()
    require(sha(raw)==expected,'Outer control differs');c=json.loads(raw)
    require(c['schema']=='p196-zero-residue21-isolated-ci-v1' and c['target_order']==[ZERO,RESIDUE],'Wrong scope')
    require(not any(p.is_symlink() for p in packet.rglob('*')),'Packet symlink rejected')
    names={p.relative_to(packet).as_posix() for p in packet.rglob('*') if p.is_file()}
    require(names==set(c['files'])|{'ci-control.json'},'Packet file set differs')
    for n,p in c['files'].items():exact(relative(packet,n),p)
    workflow=relative(packet.parents[2],c['workflow_path']).read_bytes()
    require(workflow.count(expected.encode())==1 and sha(workflow.replace(expected.encode(),MARKER.encode()))==c['workflow_template_sha256'],'Workflow binding differs')
    oldraw=relative(packet,'legacy/ci-control.json').read_bytes();require(sha(oldraw)==OLD,'Historical packet differs');old=json.loads(oldraw)
    names={p.relative_to(packet/'legacy').as_posix() for p in (packet/'legacy').rglob('*') if p.is_file()}
    require(names==set(old['files'])|{'ci-control.json'},'Historical member set differs')
    for n,p in old['files'].items():exact(relative(packet/'legacy',n),p)
    raw=relative(packet,'native/two_target_control.json').read_bytes();require(sha(raw)==c['native_control_sha256'],'Native control differs');native=json.loads(raw)
    require(native['target_order']==[ZERO,RESIDUE],'Native target order differs')
    sources={ZERO:'30475f3361b471aee4e8dd98f318137c0165c25651689f6c52031268d8331afe',RESIDUE:'3a1a87c6cbcc7e774c44523c7c28477fa998b7f2383ef6f28db690118df703ed'}
    require({n:t['source_sha256'] for n,t in native['targets'].items()}==sources,'Fixed source differs')
    require(native['targets'][ZERO]['new_math_credit']==0 and native['targets'][RESIDUE]['new_math_credit']==21,'Credit differs')
    donor=native['canonical_consumers_required']
    require(donor['source_sha256']=='ee2e95b38685abb0ee5cb69b844214831f39ae433042778e2ff45e540674ecdb' and donor['object_sha256']=='3a48b62c11b08ecafd77ccdc38da681dd547524e2a9f5da3d829f583245d94e3' and donor['receipt_sha256']=='121fc1af64e15ebec1bf4e08b34b7ae0253a6907b3f03a4eb6ff471d950dd326','Actual donor differs')
    raw=relative(packet,'native-source-review.json').read_bytes();require(sha(raw)==c['native_review_sha256'],'Review digest differs');r=json.loads(raw)
    require(r['status']=='PASS_SOURCE_REVIEW' and r['control_sha256']==c['native_control_sha256'] and r['runner_sha256']==native['files']['two_target_gate.py']['sha256'] and r['target_source_sha256']==sources and r['native_processes_launched']==0,'Review binding differs')
    return c,old
def archives(packet,c,destination):
    require(destination.parent==Path('/tmp') and destination.name.startswith('p196-r20-zero-residue-inputs-'),'Private transport path required')
    outputs=[]
    for name,base,out,key in [('legacy/accepted-inputs.parts/manifest.json','legacy','accepted-inputs.zip','accepted_archive'),('canonical10/original-artifact.parts.json','canonical10','canonical10.zip','canonical10_archive')]:
        m=json.loads(relative(packet,name).read_text())
        raw=b''.join(exact(relative(packet/base,p.get('path',p.get('name'))),p) for p in m['parts'])
        require(len(raw)==m.get('archive_bytes',m.get('bytes'))==c[key]['bytes'] and sha(raw)==m.get('archive_sha256',m.get('sha256'))==c[key]['sha256'],'Archive identity differs')
        path=destination/out;install(path,raw);outputs.append(path)
    return outputs
def validate_archives(packet,old,accepted,donor):
    h=helper(relative(packet,'legacy/ci_packet.py'));mapping=json.loads(relative(packet,'legacy/data-map.json').read_text())
    require(mapping['native_control_sha256']==old['gate_control_sha256'] and mapping['dependency_manifest_sha256']==old['dependencies_sha256'],'Historical binding differs')
    targets=set()
    for e in mapping['destinations']:
        name=e['path'];p=Path(name)
        require(p.is_absolute() and p.as_posix()==name and '..' not in p.parts and any(name.startswith(prefix) for prefix in h.ALLOWED),'Historical destination rejected')
        require(name not in targets,'Duplicate historical destination');targets.add(name)
        q=mapping['blobs'][e['blob']];require(q['bytes']==e['bytes'] and q['sha256']==e['sha256'],'Historical alias differs')
    require(len(targets)==262 and len(mapping['blobs'])==241,'Historical scope differs')
    with zipfile.ZipFile(accepted) as z:
        names=z.namelist();require(len(names)==len(set(names)) and set(names)==set(mapping['blobs']),'Historical archive member set differs')
        for n,p in mapping['blobs'].items():
            b=z.read(n);require(len(b)==p['bytes'] and sha(b)==p['sha256'],'Historical content differs')
    m=json.loads(relative(packet,'canonical10/artifact-member-manifest.json').read_text());rows={e['path']:e for e in m['members']}
    require(len(rows)==len(m['members'])==97 and m['artifact_id']==17799255592,'Donor scope differs')
    with zipfile.ZipFile(donor) as z:
        names=z.namelist();require(len(names)==len(set(names)) and set(names)==set(rows),'Donor member set differs')
        for n,p in rows.items():
            rel=PurePosixPath(n);require(not rel.is_absolute() and '..' not in rel.parts and rel.as_posix()==n,'Unsafe donor name')
            b=z.read(n);require(len(b)==p['bytes'] and sha(b)==p['sha256'],'Donor content differs')
    return h,mapping,rows
def scope(packet,c):
    require(os.environ.get('GITHUB_ACTIONS')=='true' and os.environ.get('GITHUB_EVENT_NAME')=='push','Hosted push required')
    require(os.environ.get('GITHUB_REF_NAME')==c['temporary_branch'] and os.environ.get('GITHUB_REPOSITORY')==c['repository'],'Repository/publisher differs')
    repo=packet.absolute().parents[2]
    def git(*args):return subprocess.check_output(['git','-C',str(repo),*args]).decode()
    p=git('rev-list','--parents','-n','1','HEAD').split()
    require(len(p)==3 and p[0]==os.environ.get('GITHUB_SHA') and p[1:]==[c['base_parent'],c['preserved_checkpoint']],'Exactly two frozen parents required')
    data=git('diff','--name-status','--no-renames','-z',p[1],p[0],'--').split('\0')[:-1];require(len(data)%2==0,'Git diff shape differs')
    rows=list(zip(data[::2],data[1::2]));expected={c['packet_path']+'/'+n for n in c['files']}|{c['packet_path']+'/ci-control.json',c['workflow_path']}
    require({n for _,n in rows}==expected and all(s=='A' for s,_ in rows),'Only exact new packet/workflow additions allowed')
    require(not (repo/'.github/workflows/serotine20-canonical-consumers-64287e59-ci.yml').exists(),'Accepted10 workflow must be absent')
    return {'status':'EXACT_SCOPE_PASS','commit':p[0],'parents':p[1:],'additions':len(expected),'accepted10_reexecution':False}
def collect(packet,output,receipts,destination):
    require(not destination.exists(),'Collector destination must be fresh');destination.mkdir(parents=True)
    def copy(source,name):install(destination/name,ordinary(source).read_bytes())
    for n in ['gate-result.json','ACCEPTED-CONTINUATION.json']:
        if (output/n).is_file():copy(output/n,n)
    for folder,module in [('ZeroMass3',ZERO),('ResidueConsumers21',RESIDUE)]:
        root=output/folder
        if (root/'ImportedAudit.lean').is_file():copy(root/'ImportedAudit.lean',folder+'/ImportedAudit.lean')
        for ext in ['.lean','.olean','.trace']:
            n='work/'+module.replace('.','/')+ext
            if (root/n).is_file():copy(root/n,folder+'/'+n)
        if (root/'evidence').is_dir():
            for p in sorted((root/'evidence').rglob('*')):
                if p.is_file():copy(p,folder+'/evidence/'+p.relative_to(root/'evidence').as_posix())
    for p in sorted((packet/'native').iterdir()):
        if p.is_file():copy(p,'controls/native/'+p.name)
    for n in ['ci-control.json','native-source-review.json','zero_residue_ci.py','canonical10/original-artifact.parts.json','canonical10/artifact-member-manifest.json','legacy/ci-control.json','legacy/accepted-inputs.parts/manifest.json']:copy(packet/n,'controls/'+n)
    c=json.loads((packet/'ci-control.json').read_text());copy(packet.parents[2]/c['workflow_path'],'controls/workflow.yml')
    if receipts.is_dir():
        for p in sorted(receipts.rglob('*')):
            if p.is_file():copy(p,'ci-receipts/'+p.relative_to(receipts).as_posix())
    rt=Path('/workspace/scratch/ffba608bf883/native_runtime/export_evidence')
    for n in ['export_receipt.json','runtime_manifest.json','job_outcomes.json']:
        if (rt/n).is_file():copy(rt/n,'accepted-runtime-provenance/'+n)
    outcomes={k:os.environ.get(k) for k in ['INPUTS_OUTCOME','SCOPE_OUTCOME','DATA_OUTCOME','DOWNLOAD_OUTCOME','RUNTIME_OUTCOME','GATE_OUTCOME']}
    install(destination/'job-outcomes.json',(json.dumps({'run_id':os.environ.get('GITHUB_RUN_ID'),'commit':os.environ.get('GITHUB_SHA'),'outcomes':outcomes,'collector_native_invocations':0},indent=2)+'\n').encode())
    rows=[{'path':p.relative_to(destination).as_posix(),'bytes':p.stat().st_size,'sha256':sha(p.read_bytes())} for p in sorted(destination.rglob('*')) if p.is_file()]
    install(destination/'retained-manifest.json',(json.dumps({'files':rows},indent=2)+'\n').encode());return {'status':'ACTUAL_TARGETS_AND_FAILURES_RETAINED','files':len(rows),'native_invocations':0}
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--packet',type=Path,required=True);p.add_argument('--expected-control');p.add_argument('--mode',choices=['inputs','scope','hydrate','collect'],required=True)
    for n in ['transport','canonical-intake','receipt','output','receipts','destination']:p.add_argument('--'+n,type=Path)
    a=p.parse_args();result={'native_processes_launched':0,'mode':a.mode};code=0
    try:
        if a.mode=='collect':result.update(collect(a.packet.absolute(),a.output,a.receipts,a.destination))
        else:
            c,old=verify(a.packet,a.expected_control)
            if a.mode=='scope':result.update(scope(a.packet,c))
            else:
                accepted,donor=archives(a.packet,c,a.transport);h,mapping,rows=validate_archives(a.packet,old,accepted,donor)
                if a.mode=='hydrate':
                    require(os.environ.get('GITHUB_ACTIONS')=='true','Hosted data restoration required')
                    root=a.canonical_intake.absolute();require(root.parent==Path('/tmp') and root.name.startswith('p196-r20-canonical10-intake-'),'Private donor directory required')
                    oldresult=h.hydrate(a.packet/'legacy',mapping,accepted);created=0
                    with zipfile.ZipFile(donor) as z:
                        for n in rows:created+=install(root/n,z.read(n))
                    result.update(status='ACTUAL_67_AND_CANONICAL10_DATA_HYDRATED',old_data=oldresult,donor_members=97,donor_created=created)
                else:result.update(status='EXACT_ARCHIVES_AND_SOURCE_PINS_PASS',old_aliases=262,old_contents=241,donor_members=97)
    except Exception as error:result.update(status='FAIL',error=type(error).__name__+': '+str(error));code=1
    if a.receipt:
        require(not a.receipt.exists(),'Existing receipt must be preserved');install(a.receipt,(json.dumps(result,indent=2)+'\n').encode())
    print(json.dumps(result,sort_keys=True));return code
if __name__=='__main__':sys.exit(main())
