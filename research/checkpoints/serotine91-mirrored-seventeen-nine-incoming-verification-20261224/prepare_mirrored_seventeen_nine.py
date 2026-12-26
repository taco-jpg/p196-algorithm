#!/usr/bin/env python3
"""Copy exact accepted Foundation and stage one new independently reviewed full1 source without proof execution."""
import argparse, base64, hashlib, importlib.util, json, os, sys, urllib.request
from pathlib import Path, PurePosixPath
sys.dont_write_bytecode=True
REPOSITORY='taco-jpg/p196-algorithm'
DIRECTORY='research/checkpoints/serotine91-mirrored-seventeen-nine-incoming-verification-20261224'
BRANCH='research/serotine91-mirrored-seventeen-nine-incoming-verify-20261224'
FOUNDATION='P196.Foundations.LychrelDigitSums'
MODULES=["P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming"]
AUTHORITIES={"P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming": ("bd720d5b91150485dfde5bc30f71874f9edfec89", "0ed21f10ee498773f707e94c1e450f9029ed3e26")}
AUDIT_PRINT_NAMES=[["P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming.physical_mirrored_seventeen_nine_incoming"]]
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
        require(manifest['schema']=='p196-mirrored-seventeen-nine-incoming-payload-v1','Manifest schema differs')
        require({p.relative_to(directory).as_posix() for p in directory.rglob('*') if p.is_file()}==set(manifest['files'])|{'payload_manifest.json'},'Payload membership differs')
        payload={}
        for name,expected in manifest['files'].items():
            raw=ordinary(directory/safe(name)).read_bytes()
            require(len(raw)==expected['bytes'] and pin(raw)['sha256']==expected['sha256'],'Frozen payload differs: '+name)
            payload[name]=raw; install(output/'frozen-payload'/name,raw)
        install(output/'frozen-payload/payload_manifest.json',manifest_raw)
        spec=json.loads(payload['input.json'])
        require(spec['schema']=='p196-r91-mirrored-seventeen-nine-incoming-input-v1' and spec['expected_branch']==BRANCH and [r['module'] for r in spec['modules']]==MODULES,'Exact cohort scope differs')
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
            source_name=short+'.lean.txt'
            require(file_body(packet['files'][source_name]).encode()==source and file_body(packet['files']['ImportedAudit.lean.txt']).encode()==audit,'Exact source packet bodies differ')
            for kind,raw in [('source',source),('audit',audit)]:
                require(all(review[kind][k]==pin(raw)[k] for k in ('bytes','sha256','git_blob')),'Independent reviewed bytes differ')
                require(row[kind+'_bytes']==len(raw) and row[kind+'_sha256']==pin(raw)['sha256'],'Current row identity differs')
            original_packet_raw=file_body(packet['files']['context/ORIGINAL_SOURCE_PACKET.json']).encode()
            original_review_raw=payload[prefix+'original_full_source_review.json']
            require(original_review_raw==file_body(packet['files']['context/ORIGINAL_FULL_SOURCE_REVIEW.json']).encode(),'Original full source review bytes differ')
            require(pin(original_packet_raw)['git_blob']=='7ac333aebbff616dfea0911360ac7abb58027f00' and pin(original_review_raw)['git_blob']=='32102c161a6b7ba73e30409a1ff00097ecf84257','Exact original full source authorities required')
            original_packet=json.loads(original_packet_raw); original_review=json.loads(original_review_raw)
            original_source=file_body(original_packet['files'][source_name]).encode()
            require(file_body(original_packet['files']['ImportedAudit.lean.txt']).encode()==audit,'Original complete full1 audit changed')
            require(original_review['status']=='PASS_INDEPENDENT_SOURCE_API_REVIEW_CURRENT_R1_NATIVE_PENDING' and original_review['reviewer']=='/root/support_witness_lean' and original_review['source_author']=='/root','Original independent full1 source review required')
            require(original_review['check_count']==210 and len(original_review['checks'])==210 and original_review['all_checks_pass'] is True and all(item['pass'] is True for item in original_review['checks']),'Original complete source checks required')
            require(original_review['mathematical_finding_count']==17 and len(original_review['findings'])==17 and original_review['source_correction_requested'] is False,'Original mathematical findings differ')
            require(original_review['module']==row['module'] and original_review['endpoints']==row['endpoints'] and original_review['packet']==pin(original_packet_raw),'Original source/API authority differs')
            require(original_review['source']==pin(original_source) and original_review['audit']==pin(audit),'Original reviewed source/audit identities differ')
            require(all(original_review['execution'][key]==0 for key in ('lean_invocations','checker_invocations','old_native_invocations','new_native_invocations','provider_original_acquisitions','ref_mutations')),'Original source-only review scope differs')
            prior_source=file_body(packet['files']['context/R2_SOURCE.lean.txt']).encode()
            prior_review_raw=file_body(packet['files']['context/R2_SOURCE_REVIEW.json']).encode()
            require(pin(prior_source)['git_blob']=='6fde4305a6306b8bb366b5cd8045b8df0edc9151' and pin(prior_review_raw)['git_blob']=='707b59d016c8945aeaca66fa96cb15b68009a7e2','Exact prior R2 source/review history required')
            prior_review=json.loads(prior_review_raw)
            require(prior_review['source']==pin(prior_source) and prior_review['audit']==pin(audit) and prior_review['module']==row['module'] and prior_review['endpoints']==row['endpoints'],'Prior reviewed source/audit/API differs')
            require(prior_review['check_count']==74 and len(prior_review['checks'])==74 and prior_review['all_checks_pass'] is True and all(item['pass'] is True for item in prior_review['checks']) and prior_review['finding_count']==8 and len(prior_review['findings'])==8,'Complete prior R2 independent review history required')
            require(review['status']=='PASS_INDEPENDENT_SOURCE_DELTA_API_MATH_REVIEW_NATIVE_PENDING' and review['reviewer']=='/root/support_witness_lean' and review['source_author']=='/root','Exact current independent R3 delta review required')
            require(review['check_count']==126 and len(review['checks'])==126 and review['all_checks_pass'] is True and all(item['pass'] is True for item in review['checks']),'Complete current R3 delta checks required')
            require(review['finding_count']==12 and len(review['findings'])==12,'Complete current R3 delta findings required')
            require(all(review['execution'][key]==0 for key in ('host_probes','native','old_native','provider_original_reads','ref_mutations','new_assignment_search')),'Current source-only review scope differs')
            require(review['module']==row['module'] and review['endpoints']==row['endpoints'] and review['packet']==pin(raw_packet) and review['source']==pin(source) and review['audit']==pin(audit),'Exact current source/audit authority differs')
            require(all(review['original_full_source_review'][key]==pin(original_review_raw)[key] for key in ('bytes','sha256','git_blob')) and review['original_full_source_review']['checks']==210 and review['original_full_source_review']['findings']==17,'Current delta does not bind the original full source review')
            require(all(review['prior_r2_delta_review'][key]==pin(prior_review_raw)[key] for key in ('bytes','sha256','git_blob')) and review['prior_r2_delta_review']['checks']==74 and review['prior_r2_delta_review']['findings']==8,'Current delta prior R2 review binding differs')
            repair=json.loads(file_body(packet['files']['SOURCE_REPAIR.json']))
            before=file_body(packet['files']['private/scalar_mirrored_seven_rows.before.lean.txt'])
            after=file_body(packet['files']['private/scalar_mirrored_seven_rows.after.lean.txt'])
            require(repair['declaration']=='scalar_mirrored_seven_rows' and repair['count']==1 and repair['before']==before and repair['after']==after,'Exact private-proof replacement text required')
            require(prior_source.decode().count(before)==1 and prior_source.decode().replace(before,after,1)==source.decode() and source.decode().count(after)==1 and source.decode().replace(after,before,1)==prior_source.decode(),'Exact whole-source forward/inverse proof replacement required')
            require(before.split(' := by',1)[0]==after.split(' := by',1)[0] and all(repair[key] is False for key in ('public_statement_changed','public_proof_changed','full_audit_changed')) and repair['limits_unchanged'] is True,'Private header/public endpoint/audit/resource scope changed')
            require(review['delta']['declaration']=='scalar_mirrored_seven_rows' and review['delta']['before_pin']==pin(before.encode()) and review['delta']['after_pin']==pin(after.encode()) and review['delta']['whole_source_byte_delta']==len(source)-len(prior_source),'Reviewed exact private-proof delta differs')
            require(review['delta']['exact_forward_inverse'] is True and review['delta']['scalar_header_unchanged'] is True and review['delta']['public_type_proof_audit_unchanged'] is True,'Complete source delta preservation claims required')
            require(review['full_audit']==original_review['full_audit']==audit.decode() and metadata['type_examples']==[review['full_expanded_example']]==[original_review['full_expanded_example']],'Exact unchanged full audit and expanded example differ')
            require(metadata['schema']=='p196-complete-literal-full1-source-review-derived-metadata-v1' and metadata['imports']==['P196.Foundations.LychrelDigitSums'],'Exact derived full1 metadata scope differs')
            require(metadata['source']==pin(source) and metadata['audit']==pin(audit),'Derived metadata byte identities differ')
            require(metadata['metadata_origin']==dict(kind='EXACT_UNCHANGED_FULL1_AUDIT_ORIGINAL_REVIEW_AND_R3_DELTA',source_packet=pin(raw_packet),independent_source_review=pin(raw_review),original_source_packet=pin(original_packet_raw),original_full_source_review=pin(original_review_raw),prior_r2_source=pin(prior_source),prior_r2_delta_review=pin(prior_review_raw),full_example_field='full_expanded_example',full_audit_field='full_audit'),'Exact derived R3 metadata authorities differ')
            for key in ('module','endpoints','audit_header','type_examples','audit_layout'): require(row[key]==metadata[key],'Complete intended type metadata differs')
            require(len(row['endpoints'])==len(row['type_examples'])==1 and row['audit_layout']=='batched','The new target requires the complete full1 audit')
            require(audit.decode()==row['audit_header']+'\n'.join(row['type_examples'])+'\n'+''.join('#print axioms '+n+'\n' for n in row['audit_print_names']),'Expanded audit differs')
            require(row['audit_print_names']==row['endpoints'],'Exact fully qualified full1 audit print names required')
            engine.validate_source(source,policy,row['imports']); engine.validate_source(audit,policy,[row['module']])
        packet=output/'packet'
        for name in ('mirrored_seventeen_nine_gate.py','successor_gate.py','consumer_runtime_hydrate.py','lean_source.py'): install(packet/name,payload[name])
        for row in spec['modules']:
            short=row['module'].split('.')[-1]
            install(packet/('work/'+row['module'].replace('.','/')+'.lean'),payload['sources/'+short+'.lean.txt']); install(packet/row['audit_path'],payload[row['audit_path']])
            for name in ('SOURCE_PACKET.json','ENDPOINTS.json','support_source_review.json','original_full_source_review.json'):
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
        control=dict(schema='p196-r91-mirrored-seventeen-nine-incoming-control-v1',status=spec['status'],modules=spec['modules'],dependencies=spec['dependencies'],toolchain=spec['toolchain'],checker_commit=spec['checker_commit'],runtime=spec['runtime'],source_origins=spec['source_origins'],dependency_compilations=0,dependency_replays=0,files=files)
        raw=(json.dumps(control,ensure_ascii=False,indent=2)+'\n').encode(); require(pin(raw)['sha256']==args.expected_control,'Exact prepared control differs'); install(packet/'control.json',raw)
        result=dict(status='EXACT_ONE_TARGET_MIRRORED_SEVENTEEN_NINE_FULL1_PREPARED_NO_NATIVE',source_commit=os.environ.get('GITHUB_SHA'),workflow_run=os.environ.get('GITHUB_RUN_ID'),modules=MODULES,control_sha256=pin(raw)['sha256'],payload_manifest_sha256=args.expected_manifest,native_processes=0,dependency_compilations=0,dependency_replays=0,provider_proof_archives_downloaded=0)
        save(output/'preparation.json',result); print(json.dumps(result,sort_keys=True)); return 0
    except Exception as error:
        if not (output/'preparation.json').exists(): save(output/'preparation.json',dict(status='FAILED',error=repr(error),copied_foundation_blobs=copied,native_processes=0,dependency_compilations=0,dependency_replays=0,source_commit=os.environ.get('GITHUB_SHA'),workflow_run=os.environ.get('GITHUB_RUN_ID')))
        raise
if __name__=='__main__': sys.exit(main())
