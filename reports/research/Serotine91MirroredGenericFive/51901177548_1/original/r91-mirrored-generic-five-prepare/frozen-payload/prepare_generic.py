#!/usr/bin/env python3
"""Copy exact accepted Foundation and stage five new reviewed sources, without proof execution."""
import argparse, base64, hashlib, importlib.util, json, os, sys, urllib.request
from pathlib import Path, PurePosixPath
sys.dont_write_bytecode=True
REPOSITORY='taco-jpg/p196-algorithm'
DIRECTORY='research/checkpoints/serotine91-mirrored-generic-five-verification-20261224'
BRANCH='research/serotine91-mirrored-generic-five-verify-20261224'
FOUNDATION='P196.Foundations.LychrelDigitSums'
MODULES=['P196.Direct196Nongrowth.ElevenFiveFourMirroredUpperSixteen', 'P196.Direct196Nongrowth.ElevenFiveFourMirroredTwelveExclusion', 'P196.Direct196Nongrowth.ElevenFiveFourMirroredFourteenAdvance', 'P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero', 'P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenAdvance']
COUNTS=[1, 1, 2, 2, 2]
AUTHORITIES={'P196.Direct196Nongrowth.ElevenFiveFourMirroredUpperSixteen': ('6307b4eda7d0aba1fa5bd62fcb13dc608d062964', '69f1ad3c1401291abbfac60281e910b4789ff9de'), 'P196.Direct196Nongrowth.ElevenFiveFourMirroredTwelveExclusion': ('b10252db9f390d426d80afc13795f68cccf4290b', '9de187a2d06f78e1666f6a4995f0e079cfa57a5a'), 'P196.Direct196Nongrowth.ElevenFiveFourMirroredFourteenAdvance': ('70a5dcaac5e5b28ac1c30ef15aec2e37f44df0ca', '6d4fc3b64ef83d712a363f5902553df20056fcc7'), 'P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero': ('07c30409b9e0c658643645cca7d9a8386204ba0a', '7b7cf96b0ccc96171cdf96831d0c1d976e5faabc'), 'P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenAdvance': ('0710f4148c3a0fb4bc31ef61ff4fe93baa7420ce', '81bcba404a6998b9a26768c93a21e5c47d77f3ee')}
REVIEW_EXPECTATIONS={'P196.Direct196Nongrowth.ElevenFiveFourMirroredUpperSixteen': {'status': 'PASS_SOURCE_API_FULL1_NO_NATIVE', 'check_count': 88, 'mathematical_finding_count': 18, 'examples_field': 'full_imported_type', 'source_author': 'direct196_frontier'}, 'P196.Direct196Nongrowth.ElevenFiveFourMirroredTwelveExclusion': {'status': 'PASS_SOURCE_API_FULL1_NO_NATIVE', 'check_count': 96, 'mathematical_finding_count': 18, 'examples_field': 'full_imported_type', 'source_author': 'direct196_frontier'}, 'P196.Direct196Nongrowth.ElevenFiveFourMirroredFourteenAdvance': {'status': 'PASS_SOURCE_API_FULL2_NO_NATIVE', 'check_count': 79, 'mathematical_finding_count': 21, 'examples_field': 'full_imported_examples', 'source_author': 'direct196_frontier'}, 'P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero': {'status': 'PASS_SOURCE_API_FULL2_NO_NATIVE', 'check_count': 78, 'mathematical_finding_count': 16, 'examples_field': 'full_imported_examples', 'source_author': 'root'}, 'P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenAdvance': {'status': 'PASS_SOURCE_API_FULL2_NO_NATIVE', 'check_count': 98, 'mathematical_finding_count': 22, 'examples_field': 'full_imported_examples', 'source_author': 'direct196_frontier'}}
AUDIT_PRINT_NAMES=[['P196.Direct196Nongrowth.ElevenFiveFourMirroredUpperSixteen.physical_all_back_one_upper_sixteen'], ['P196.Direct196Nongrowth.ElevenFiveFourMirroredTwelveExclusion.physical_six_incoming_twelve_exit_impossible'], ['P196.Direct196Nongrowth.ElevenFiveFourMirroredFourteenAdvance.physical_low_one_one_zero_lower_eight', 'P196.Direct196Nongrowth.ElevenFiveFourMirroredFourteenAdvance.physical_mirrored_fourteen_advance'], ['P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero.actual_reflected_one_zero_following', 'P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero.physical_five_repeat_zero_following'], ['P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenAdvance.physical_low_zero_one_one_lower_two', 'P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenAdvance.physical_mirrored_thirteen_advance']]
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
        require(manifest['schema']=='p196-mirrored-generic-five-payload-v1','Manifest schema differs')
        require({p.relative_to(directory).as_posix() for p in directory.rglob('*') if p.is_file()}==set(manifest['files'])|{'payload_manifest.json'},'Payload membership differs')
        payload={}
        for name,expected in manifest['files'].items():
            raw=ordinary(directory/safe(name)).read_bytes()
            require(len(raw)==expected['bytes'] and pin(raw)['sha256']==expected['sha256'],'Frozen payload differs: '+name)
            payload[name]=raw; install(output/'frozen-payload'/name,raw)
        install(output/'frozen-payload/payload_manifest.json',manifest_raw)
        spec=json.loads(payload['input.json'])
        require(spec['schema']=='p196-r91-mirrored-generic-five-input-v1' and spec['expected_branch']==BRANCH and [r['module'] for r in spec['modules']]==MODULES,'Exact cohort scope differs')
        require(spec['status']=='READY_WITH_EXACT_ACCEPTED_FOUNDATION' and set(spec['dependencies'])=={FOUNDATION},'Exact accepted Foundation-only scope required')
        require([r['audit_print_names'] for r in spec['modules']]==AUDIT_PRINT_NAMES,'Exact original audit print spellings required')
        engine=load('r91_cohort_original_engine',directory/'successor_gate.py'); policy=load('r91_cohort_source_policy',directory/'lean_source.py')
        require(engine.NATIVE_PROCESSES==0,'Data validation cannot execute native')
        for index,row in enumerate(spec['modules']):
            short=row['module'].split('.')[-1]; prefix='targets/'+short+'/'
            raw_packet=payload[prefix+'SOURCE_PACKET.json']; raw_review=payload[prefix+'support_source_review.json']
            require((pin(raw_packet)['git_blob'],pin(raw_review)['git_blob'])==AUTHORITIES[row['module']],'Exact source/review authority differs')
            packet=json.loads(raw_packet); review=json.loads(raw_review); metadata=json.loads(payload[prefix+'ENDPOINTS.json'])
            source=payload['sources/'+short+'.lean.txt']; audit=payload[row['audit_path']]
            require(file_body(packet['files'][short+'.lean.txt']).encode()==source and file_body(packet['files']['ImportedAudit.lean.txt']).encode()==audit,'Exact source packet bodies differ')
            for kind,raw in [('source',source),('audit',audit)]:
                require(all(review[kind][k]==pin(raw)[k] for k in ('bytes','sha256','git_blob')),'Independent reviewed bytes differ')
                require(row[kind+'_bytes']==len(raw) and row[kind+'_sha256']==pin(raw)['sha256'],'Current row identity differs')
            expectation=REVIEW_EXPECTATIONS[row['module']]
            examples=review[expectation['examples_field']]
            if expectation['examples_field']=='full_imported_type': examples=[examples]
            require(all(review[key]==expectation[key] for key in ('status','check_count','mathematical_finding_count','source_author')) and examples==row['type_examples'],'Exact full independent review differs')
            require(review['module']==row['module'] and review['endpoints']==row['endpoints'],'Exact reviewed module and endpoints differ')
            require(review['packet']==pin(raw_packet),'Independent review packet identity differs')
            original_metadata=json.loads(file_body(packet['files']['ENDPOINTS.json'])) if 'ENDPOINTS.json' in packet['files'] else packet
            require(all(original_metadata[key]==row[key] for key in ('module','endpoints','audit_header','type_examples')),'Original packet full type differs')
            for key in ('module','endpoints','audit_print_names','audit_header','type_examples','audit_layout'): require(row[key]==metadata[key],'Complete intended type metadata differs')
            require(len(row['endpoints'])==len(row['type_examples'])==len(row['audit_print_names'])==COUNTS[index] and row['audit_layout']=='batched','Exact per-module full endpoint vector required')
            require(audit.decode()==row['audit_header']+'\n'.join(row['type_examples'])+'\n'+''.join('#print axioms '+n+'\n' for n in row['audit_print_names']),'Expanded audit differs')
            require(row['audit_print_names']==row['endpoints'],'Every audit print must use its exact full endpoint name')
            engine.validate_source(source,policy,row['imports']); engine.validate_source(audit,policy,[row['module']])
        packet=output/'packet'
        for name in ('mirrored_generic_five_gate.py','successor_gate.py','consumer_runtime_hydrate.py','lean_source.py'): install(packet/name,payload[name])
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
        for name in ('input.json','FOUNDATION_ORIGIN.json'): install(packet/'provenance'/name,payload[name])
        save(packet/'provenance/FOUNDATION_COPY_RECEIPT.json',dict(status='EXACT_ORIGINAL_FOUNDATION_GIT_BLOBS_COPIED_NO_NATIVE',carrier=origin['carrier'],files=copied,native_processes=0,dependency_compilations=0,dependency_replays=0,provider_proof_archives_downloaded=0))
        files={p.relative_to(packet).as_posix():{'bytes':p.stat().st_size,'sha256':pin(ordinary(p).read_bytes())['sha256']} for p in sorted(packet.rglob('*')) if p.is_file()}
        control=dict(schema='p196-r91-mirrored-generic-five-control-v1',status=spec['status'],modules=spec['modules'],dependencies=spec['dependencies'],toolchain=spec['toolchain'],checker_commit=spec['checker_commit'],runtime=spec['runtime'],source_origins=spec['source_origins'],dependency_compilations=0,dependency_replays=0,files=files)
        raw=(json.dumps(control,ensure_ascii=False,indent=2)+'\n').encode(); require(pin(raw)['sha256']==args.expected_control,'Exact prepared control differs'); install(packet/'control.json',raw)
        result=dict(status='EXACT_FIVE_TARGET_EIGHT_ENDPOINTS_PREPARED_NO_NATIVE',source_commit=os.environ.get('GITHUB_SHA'),workflow_run=os.environ.get('GITHUB_RUN_ID'),modules=MODULES,control_sha256=pin(raw)['sha256'],payload_manifest_sha256=args.expected_manifest,native_processes=0,dependency_compilations=0,dependency_replays=0,provider_proof_archives_downloaded=0)
        save(output/'preparation.json',result); print(json.dumps(result,sort_keys=True)); return 0
    except Exception as error:
        if not (output/'preparation.json').exists(): save(output/'preparation.json',dict(status='FAILED',error=repr(error),copied_foundation_blobs=copied,native_processes=0,dependency_compilations=0,dependency_replays=0,source_commit=os.environ.get('GITHUB_SHA'),workflow_run=os.environ.get('GITHUB_RUN_ID')))
        raise
if __name__=='__main__': sys.exit(main())
