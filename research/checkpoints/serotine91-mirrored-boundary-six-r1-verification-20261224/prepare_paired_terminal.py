#!/usr/bin/env python3
"""Prepare six generic boundary targets using exactly five accepted imports and no old native execution."""
import argparse, base64, hashlib, importlib.util, json, os, sys, urllib.request
from pathlib import Path, PurePosixPath
sys.dont_write_bytecode=True
REPOSITORY='taco-jpg/p196-algorithm'
DIRECTORY = 'research/checkpoints/serotine91-mirrored-boundary-six-r1-verification-20261224'
BRANCH = 'research/serotine91-mirrored-boundary-six-r1-verify-20261224'
FOUNDATION='P196.Foundations.LychrelDigitSums'
MODULES = ['P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenFollowing', 'P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroNineBoundary', 'P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneNoTwelve', 'P196.Direct196Nongrowth.ElevenFiveFourMirroredOneOneOneFourteen', 'P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneNoTen', 'P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneComplete']
COUNTS = [2, 3, 2, 3, 2, 3]
OLD_MODULES = ['P196.Foundations.LychrelDigitSums', 'P196.Direct196Nongrowth.ElevenFiveFourMirroredInletCore', 'P196.Direct196Nongrowth.ElevenFiveFourMirroredFourNineInlet', 'P196.Direct196Nongrowth.ElevenFiveFourMirroredSevenFiveReturn', 'P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit']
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
        require(manifest['schema']=='p196-mirrored-boundary-six-payload-v1','Manifest schema differs')
        require({p.relative_to(directory).as_posix() for p in directory.rglob('*') if p.is_file()}==set(manifest['files'])|{'payload_manifest.json'},'Payload membership differs')
        payload={}
        for name,expected in manifest['files'].items():
            raw=ordinary(directory/safe(name)).read_bytes()
            require(len(raw)==expected['bytes'] and pin(raw)['sha256']==expected['sha256'],'Frozen payload differs: '+name)
            payload[name]=raw; install(output/'frozen-payload'/name,raw)
        install(output/'frozen-payload/payload_manifest.json',manifest_raw)
        spec=json.loads(payload['input.json'])
        require(spec['schema']=='p196-r91-mirrored-boundary-six-input-v1'
                and spec['status']=='READY_WITH_6_REVIEWED_SOURCES_AND_5_EXACT_ACCEPTED_IMPORTS'
                and spec['expected_branch']==BRANCH and [r['module'] for r in spec['modules']]==MODULES,
                'Exact generic six-source scope differs')
        require(spec['scope']=={'new_module_count':6,'new_endpoint_count':15,'new_native_processes':18,
                'old_module_count':5,'old_native_processes':0,'project_import_closure_count':11},
                'Exact six/full15/18/old5/closure11 scope required')
        old_spec=json.loads(payload['ACCEPTED_IMPORTS.json'])
        source_spec=json.loads(payload['SOURCE_AUTHORITIES.json'])
        require(pin(payload['ACCEPTED_IMPORTS.json'])==spec['accepted_imports']['spec']
                and spec['accepted_imports']['spec_file']=='ACCEPTED_IMPORTS.json',
                'Exact old-context authority differs')
        require(pin(payload['SOURCE_AUTHORITIES.json'])==spec['source_authorities']['spec']
                and spec['source_authorities']['spec_file']=='SOURCE_AUTHORITIES.json',
                'Exact source-review authority differs')
        require(spec['dependencies']==old_spec['dependencies']
                and old_spec['semantic_order']==OLD_MODULES
                and len(spec['dependencies'])==5 and not set(MODULES)&set(OLD_MODULES),
                'Exact accepted import membership differs')
        require(spec['runtime']==old_spec['runtime'] and spec['toolchain']==old_spec['toolchain']
                and spec['checker_commit']==old_spec['checker_commit'],
                'Original accepted runtime and checker authority differs')
        engine=load('r91_paired_terminal_original_engine',directory/'successor_gate.py')
        policy=load('r91_paired_terminal_source_policy',directory/'lean_source.py')
        source_adapter=load('r91_paired_terminal_source_binding',directory/'source_authority_binding.py')
        base_adapter=load('r91_paired_terminal_base_contexts',directory/'accepted_context_binding.py')
        e17_adapter=load('r91_paired_terminal_e17_context',directory/'e17_context_binding.py')
        old_adapter=load('r91_paired_terminal_accepted_contexts',directory/'accepted_six_contexts.py')
        prior_adapter=load('r91_six_prior_generic_contexts',directory/'accepted_generic_contexts.py')
        first_adapter=load('r91_six_first_exit_context',directory/'first_exit_context_binding.py')
        require(engine.NATIVE_PROCESSES==0,'Data validation cannot execute native')
        source_receipt=source_adapter.validate_sources(
            source_spec,payload,spec['modules'],spec['source_origins'],engine,policy)
        evidence={path:payload[path] for path in old_adapter.required_files(old_spec)}
        context_receipt=old_adapter.validate_contexts(old_spec,evidence,engine,base_adapter,e17_adapter,prior_adapter,first_adapter)
        materials={}
        for name in OLD_MODULES:
            materials[name]={}
            for suffix,descriptor in old_spec['materials'][name]['material'].items():
                raw=fetch(descriptor)
                materials[name][suffix]=raw
                copied.append(dict(module=name,suffix=suffix,**pin(raw)))
        copy_receipt=old_adapter.make_copy_receipt(old_spec,context_receipt,materials)
        old_sources={name:materials[name]['.lean'] for name in OLD_MODULES}
        available=set(OLD_MODULES)
        all_sources=dict(old_sources)
        for row in spec['modules']:
            source=payload['sources/'+row['module'].split('.')[-1]+'.lean.txt']
            require(set(module for module in row['imports'] if module.startswith('P196.'))<=available,
                    'Forward or missing project dependency')
            all_sources[row['module']]=source; available.add(row['module'])
        todo=MODULES[:]; closure=set()
        while todo:
            name=todo.pop()
            if name in closure:
                continue
            require(name in all_sources,'Missing project source: '+name)
            closure.add(name)
            todo.extend(module for module in policy.imports(all_sources[name].decode()) if module.startswith('P196.'))
        require(closure==set(MODULES)|set(OLD_MODULES) and len(closure)==11,
                'Exact reachable six-new/five-old closure differs')
        packet=output/'packet'
        for name in ('paired_terminal_gate.py','successor_gate.py','consumer_runtime_hydrate.py',
                     'lean_source.py','accepted_context_binding.py','source_authority_binding.py',
                     'accepted_generic_contexts.py','e17_context_binding.py','accepted_six_contexts.py','first_exit_context_binding.py'):
            install(packet/name,payload[name])
        for name in OLD_MODULES:
            for suffix,raw in materials[name].items():
                install(packet/('work/'+name.replace('.','/')+suffix),raw)
        for row in spec['modules']:
            short=row['module'].split('.')[-1]
            install(packet/('work/'+row['module'].replace('.','/')+'.lean'),payload['sources/'+short+'.lean.txt'])
            install(packet/row['audit_path'],payload[row['audit_path']])
        for name in sorted(source_adapter.required_files(source_spec)):
            if not name.startswith(('sources/','audits/')):
                install(packet/'provenance'/name,payload[name])
        for name in sorted(old_adapter.required_files(old_spec)):
            install(packet/'provenance'/name,payload[name])
        for name in ('input.json','ACCEPTED_IMPORTS.json'):
            install(packet/'provenance'/name,payload[name])
        save(packet/'provenance/ACCEPTED_CONTEXT_VALIDATION.json',context_receipt)
        save(packet/'provenance/ACCEPTED_IMPORT_COPY_RECEIPT.json',copy_receipt)
        save(packet/'provenance/SOURCE_VALIDATION.json',source_receipt)
        require(engine.NATIVE_PROCESSES==0,'Preparation executed native')
        files={p.relative_to(packet).as_posix():{'bytes':p.stat().st_size,'sha256':pin(ordinary(p).read_bytes())['sha256']}
               for p in sorted(packet.rglob('*')) if p.is_file()}
        control=dict(schema='p196-r91-mirrored-boundary-six-control-v1',status=spec['status'],
                     modules=spec['modules'],dependencies=spec['dependencies'],
                     accepted_imports=spec['accepted_imports'],source_authorities=spec['source_authorities'],
                     toolchain=spec['toolchain'],checker_commit=spec['checker_commit'],runtime=spec['runtime'],
                     source_origins=spec['source_origins'],dependency_compilations=0,dependency_replays=0,files=files)
        raw=(json.dumps(control,ensure_ascii=False,indent=2)+'\n').encode()
        require(pin(raw)['sha256']==args.expected_control,'Exact prepared control differs')
        install(packet/'control.json',raw)
        result=dict(status='EXACT_SIX_TARGETS_FIFTEEN_ENDPOINTS_PREPARED_NO_NATIVE',
                    source_commit=os.environ.get('GITHUB_SHA'),workflow_run=os.environ.get('GITHUB_RUN_ID'),
                    modules=MODULES,control_sha256=pin(raw)['sha256'],payload_manifest_sha256=args.expected_manifest,
                    copied_old_module_count=5,copied_old_file_count=11,
                    native_processes=0,dependency_compilations=0,dependency_replays=0,
                    provider_proof_archives_downloaded=0)
        save(output/'preparation.json',result); print(json.dumps(result,sort_keys=True)); return 0
    except Exception as error:
        if not (output/'preparation.json').exists():
            save(output/'preparation.json',dict(status='FAILED',error=repr(error),copied_old_blobs=copied,
                 native_processes=0,dependency_compilations=0,dependency_replays=0,
                 source_commit=os.environ.get('GITHUB_SHA'),workflow_run=os.environ.get('GITHUB_RUN_ID')))
        raise
if __name__=='__main__': sys.exit(main())
