#!/usr/bin/env python3
"""Copy exact accepted objects and stage three new reviewed sources, without proof execution."""
import argparse, base64, hashlib, importlib.util, json, os, sys, urllib.request
from pathlib import Path, PurePosixPath
sys.dont_write_bytecode=True
REPOSITORY='taco-jpg/p196-algorithm'
DIRECTORY="research/checkpoints/serotine91-zero-following-three-r1-verification-20261224"
BRANCH="research/serotine91-zero-following-three-r1-verify-20261224"
FOUNDATION='P196.Foundations.LychrelDigitSums'
REPEAT_ZERO="P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero"
MODULES=["P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroCenterGap","P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming","P196.Direct196Nongrowth.ElevenFiveFourZeroPreviousQColumnFilter"]
AUTHORITIES={"P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroCenterGap":["3c184c25634bb72ec99212d826f3f1ae503c842d","a7b7501d71bd84ddf63c1c363491465ebd3f2fca"],"P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming":["a3d785682db57fa2aa6fd33311d7f2e4b5e90de2","845dd9e8616efeecf3ba0b68aec35cc82e45fa26"],"P196.Direct196Nongrowth.ElevenFiveFourZeroPreviousQColumnFilter":["766d9b7bbbed4254ea7523bc344395d032c3a2b0","eb15cba6db1dad9babc0250268c32d5c738ad98e"]}
REVIEW_EXPECTATIONS = [["PASS_EXACT_ONE_BYTE_PRIVATE_ALPHA_REPAIR_FULL1_UNCHANGED_NATIVE_PENDING",37],["PASS_SOURCE_API_MATH_ONLY_NATIVE_PENDING",112],["PASS_SOURCE_API_FULL1_NATIVE_PENDING",75]]
def require(ok,message):
    if not ok: raise ValueError(message)
def pin(raw):
    return dict(bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest())
def safe(name):
    p=PurePosixPath(name)
    require(p.parts and not p.is_absolute() and '..' not in p.parts and '.' not in p.parts and '\\' not in name and p.as_posix()==name,'Unsafe relative path')
    return Path(name)
def ordinary(path):
    path=Path(path).absolute(); require(not any(p.is_symlink() for p in (path,*path.parents)),'Symlink rejected'); return path
def install(path,raw):
    ordinary(path); path.parent.mkdir(parents=True,exist_ok=True)
    with path.open('xb') as f: f.write(raw)
    require(path.read_bytes()==raw,'Exact staged readback differs')
def save(path,value): install(path,(json.dumps(value,ensure_ascii=False,indent=2)+'\n').encode())
def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path); module=importlib.util.module_from_spec(spec); spec.loader.exec_module(module); return module
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,request,fp,code,msg,headers,newurl): raise ValueError('Unexpected Git-blob redirect')
def fetch(descriptor):
    git=descriptor['git_blob']; require(len(git)==40 and all(c in '0123456789abcdef' for c in git),'Invalid Git blob')
    require(isinstance(descriptor['bytes'],int) and 0<=descriptor['bytes']<=32*1024*1024,'Original member size outside fixed bound')
    token=os.environ.get('GH_TOKEN'); require(bool(token),'Scoped workflow token absent')
    request=urllib.request.Request('https://api.github.com/repos/'+REPOSITORY+'/git/blobs/'+git,headers={'Authorization':'Bearer '+token,'Accept':'application/vnd.github+json','X-GitHub-Api-Version':'2022-11-28'})
    opener=urllib.request.build_opener(NoRedirect()); limit=descriptor['bytes']*2+2*1024*1024
    with opener.open(request,timeout=120) as response:
        require(response.status==200,'Pinned Git blob unavailable'); raw_response=response.read(limit+1)
    require(len(raw_response)<=limit,'Pinned blob exceeds response bound'); blob=json.loads(raw_response)
    require(blob['sha']==git and blob['encoding']=='base64' and blob['size']==descriptor['bytes'],'Pinned Git descriptor differs')
    raw=base64.b64decode(''.join(blob['content'].split()),validate=True)
    require(pin(raw)=={k:descriptor[k] for k in ('bytes','sha256','git_blob')},'Original exact Git bytes differ'); return raw
def file_body(record): return record if isinstance(record,str) else record['content']

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo',type=Path,required=True); parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--expected-manifest',required=True); parser.add_argument('--expected-control',required=True)
    args=parser.parse_args(); output=ordinary(args.output)
    require(not output.exists(),'Fresh output required'); output.mkdir(parents=True,mode=0o700); copied=[]
    try:
        require(os.environ.get('GITHUB_ACTIONS')=='true' and os.environ.get('GITHUB_REF_NAME')==BRANCH and os.environ.get('GITHUB_REPOSITORY')==REPOSITORY,'Only assigned hosted cohort branch may prepare')
        directory=ordinary(args.repo/DIRECTORY); manifest_raw=ordinary(directory/'payload_manifest.json').read_bytes()
        require(pin(manifest_raw)['sha256']==args.expected_manifest,'Exact manifest differs'); manifest=json.loads(manifest_raw)
        require(manifest['schema']=='p196-zero-following-three-payload-v1','Manifest schema differs')
        require({p.relative_to(directory).as_posix() for p in directory.rglob('*') if p.is_file()}==set(manifest['files'])|{'payload_manifest.json'},'Payload membership differs')
        payload={}
        for name,expected in manifest['files'].items():
            raw=ordinary(directory/safe(name)).read_bytes()
            require(len(raw)==expected['bytes'] and pin(raw)['sha256']==expected['sha256'],'Frozen payload differs: '+name)
            payload[name]=raw; install(output/'frozen-payload'/name,raw)
        install(output/'frozen-payload/payload_manifest.json',manifest_raw)
        spec=json.loads(payload['input.json'])
        require(spec['schema']=='p196-r91-zero-following-three-input-v1' and spec['expected_branch']==BRANCH and [r['module'] for r in spec['modules']]==MODULES,'Exact cohort scope differs')
        adapter=load('r91_cohort_original_binding',directory/'repeat_zero_binding.py')
        binding=adapter.require_ready(spec)
        require(set(spec['dependencies'])=={FOUNDATION,REPEAT_ZERO} and spec['dependencies'][REPEAT_ZERO]==binding['identity'],'Exact two original dependencies required')
        engine=load('r91_cohort_original_engine',directory/'successor_gate.py'); policy=load('r91_cohort_source_policy',directory/'lean_source.py')
        require(engine.NATIVE_PROCESSES==0,'Data validation cannot execute native')
        for index,row in enumerate(spec['modules']):
            short=row['module'].split('.')[-1]; prefix='targets/'+short+'/'
            raw_packet=payload[prefix+'SOURCE_PACKET.json']; raw_review=payload[prefix+'support_source_review.json']
            require([pin(raw_packet)['git_blob'],pin(raw_review)['git_blob']]==AUTHORITIES[row['module']],'Exact source/review authority differs')
            packet=json.loads(raw_packet); review=json.loads(raw_review); metadata=json.loads(payload[prefix+'ENDPOINTS.json'])
            source=payload['sources/'+short+'.lean.txt']; audit=payload[row['audit_path']]
            require(file_body(packet['files'][short+'.lean.txt']).encode()==source and file_body(packet['files']['ImportedAudit.lean.txt']).encode()==audit,'Exact source packet bodies differ')
            for kind,raw in [('source',source),('audit',audit)]:
                require(all(review[kind][k]==pin(raw)[k] for k in ('bytes','sha256','git_blob')),'Independent reviewed bytes differ')
                require(row[kind+'_bytes']==len(raw) and row[kind+'_sha256']==pin(raw)['sha256'],'Current row identity differs')
            require([review['status'],review['check_count']]==REVIEW_EXPECTATIONS[index],'Exact review scope differs')
            if index==0:
                old_review_raw=payload['history/original-controller/'+prefix+'support_source_review.json']
                require(pin(old_review_raw)['git_blob']=='c0c4eb87052ffc809e3e6ff887677f6dee7a7462','Original independent full1 review differs')
                old_review=json.loads(old_review_raw)
                require([old_review['status'],old_review['check_count'],old_review['mathematical_finding_count']]==['PASS_SOURCE_API_MATH_NATIVE_PENDING',64,13],'Original full1 review scope differs')
                require(review['prior_independent_review']==pin(old_review_raw) and review['prior_source']==old_review['source'],'Repair original source/review binding differs')
                require(all(old_review['audit'][k]==pin(audit)[k] for k in ('bytes','sha256','git_blob')),'Original full1 audit identity differs')
                require(review['mathematical_finding_count']==8 and review['public_statement_unchanged'] is True and review['public_proof_unchanged'] is True and review['full_audit_unchanged'] is True and review['correction_requested'] is False,'Exact private alpha repair verdict differs')
                require(review['full_imported_audit']==audit.decode() and old_review['full_imported_example']==row['type_examples'][0],'Complete original and current full1 type differs')
                require(review['repair']['original_failure']=='ed59617a5bea714b62ccbc1ef2e9b7626f5c498b','Repair failure custody differs')
            for key in ('module','endpoints','audit_header','type_examples','audit_layout'): require(row[key]==metadata[key],'Complete intended type metadata differs')
            require(len(row['endpoints'])==len(row['type_examples'])==[1,2,1][index] and row['audit_layout']=='batched','Exact target full1/full2/full1 audits required')
            require(audit.decode()==row['audit_header']+'\n'.join(row['type_examples'])+'\n'+''.join('#print axioms '+n+'\n' for n in row['endpoints']),'Expanded audit differs')
            engine.validate_source(source,policy,row['imports']); engine.validate_source(audit,policy,[row['module']])
        expected_repeat_zero=json.loads(payload['repeat-zero/EXPECTED_ROW.json'])
        originals={role:fetch(descriptor) for role,descriptor in binding['files'].items()}
        repeat_zero_receipt=adapter.validate_repeat_zero(spec,originals,expected_repeat_zero,engine.parse_axioms)
        packet=output/'packet'
        for name in ('zero_following_three_gate.py','successor_gate.py','consumer_runtime_hydrate.py','lean_source.py','repeat_zero_binding.py'): install(packet/name,payload[name])
        for row in spec['modules']:
            short=row['module'].split('.')[-1]
            install(packet/('work/'+row['module'].replace('.','/')+'.lean'),payload['sources/'+short+'.lean.txt']); install(packet/row['audit_path'],payload[row['audit_path']])
            for name in ('SOURCE_PACKET.json','ENDPOINTS.json','support_source_review.json'):
                relative='targets/'+short+'/'+name; install(packet/'provenance'/relative,payload[relative])
        origin=json.loads(payload['FOUNDATION_ORIGIN.json'])
        require(origin['accepted_identity']==spec['dependencies'][FOUNDATION],'Foundation original identity differs')
        for suffix,key in [('.lean','source_sha256'),('.olean','object_sha256'),('.trace','trace_sha256')]:
            descriptor=origin['material'][suffix]
            require(descriptor['commit']=='17b2cf7b36f12dc5536cda75ca7510ac842755c3' and descriptor['path'].endswith('P196/Foundations/LychrelDigitSums'+suffix) and descriptor['sha256']==origin['accepted_identity'][key],'Original Foundation descriptor differs')
            raw=fetch(descriptor); install(packet/('work/'+FOUNDATION.replace('.','/')+suffix),raw); copied.append(dict(suffix=suffix,**pin(raw)))
        for role,suffix in [('source','.lean'),('object','.olean')]: install(packet/('work/'+REPEAT_ZERO.replace('.','/')+suffix),originals[role])
        for role,raw in originals.items():
            if role not in ('source','object'): install(packet/'provenance/repeat-zero'/role,raw)
        for name in ('input.json','FOUNDATION_ORIGIN.json','repeat-zero/EXPECTED_ROW.json'): install(packet/'provenance'/name,payload[name])
        save(packet/'provenance/REPEAT_ZERO_COPY_RECEIPT.json',repeat_zero_receipt)
        save(packet/'provenance/FOUNDATION_COPY_RECEIPT.json',dict(status='EXACT_ORIGINAL_FOUNDATION_GIT_BLOBS_COPIED_NO_NATIVE',carrier=origin['carrier'],files=copied,native_processes=0,dependency_compilations=0,dependency_replays=0,provider_proof_archives_downloaded=0))
        files={p.relative_to(packet).as_posix():{'bytes':p.stat().st_size,'sha256':pin(ordinary(p).read_bytes())['sha256']} for p in sorted(packet.rglob('*')) if p.is_file()}
        control=dict(schema='p196-r91-zero-following-three-control-v1',status=spec['status'],modules=spec['modules'],dependencies=spec['dependencies'],accepted_repeat_zero=binding,toolchain=spec['toolchain'],checker_commit=spec['checker_commit'],runtime=spec['runtime'],source_origins=spec['source_origins'],dependency_compilations=0,dependency_replays=0,files=files)
        raw=(json.dumps(control,ensure_ascii=False,indent=2)+'\n').encode(); require(pin(raw)['sha256']==args.expected_control,'Exact prepared control differs'); install(packet/'control.json',raw)
        result=dict(status='EXACT_THREE_TARGET_COHORT_PREPARED_NO_NATIVE',source_commit=os.environ.get('GITHUB_SHA'),workflow_run=os.environ.get('GITHUB_RUN_ID'),modules=MODULES,control_sha256=pin(raw)['sha256'],payload_manifest_sha256=args.expected_manifest,native_processes=0,dependency_compilations=0,dependency_replays=0,provider_proof_archives_downloaded=0)
        save(output/'preparation.json',result); print(json.dumps(result,sort_keys=True)); return 0
    except Exception as error:
        if not (output/'preparation.json').exists(): save(output/'preparation.json',dict(status='FAILED',error=repr(error),copied_foundation_blobs=copied,native_processes=0,dependency_compilations=0,dependency_replays=0,source_commit=os.environ.get('GITHUB_SHA'),workflow_run=os.environ.get('GITHUB_RUN_ID')))
        raise
if __name__=='__main__': sys.exit(main())
