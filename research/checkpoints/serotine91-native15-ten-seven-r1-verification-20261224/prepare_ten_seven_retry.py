#!/usr/bin/env python3
"""Prepare only repaired TenSeven after validating original old43 and Root-admitted prefix14 copies."""
import argparse, base64, hashlib, importlib.util, json, os, sys, urllib.request
from pathlib import Path, PurePosixPath
sys.dont_write_bytecode=True
REPOSITORY='taco-jpg/p196-algorithm'
DIRECTORY = "research/checkpoints/serotine91-native15-ten-seven-r1-verification-20261224"
BRANCH = "research/serotine91-native15-ten-seven-r1-verify-20261224"
FOUNDATION='P196.Foundations.LychrelDigitSums'
MODULES = ["P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven"]
COUNTS = [1]
BASE_OLD_MODULES = ["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.OuterOneSupportScalar","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Direct196Nongrowth.OuterOneSupportWitness","P196.Direct196Nongrowth.OuterOneSupport","P196.Direct196Nongrowth.Prefix10618Ancestry","P196.Direct196Nongrowth.OuterOne17159Fifth","P196.Direct196Nongrowth.Prefix10690Ancestry","P196.Direct196Nongrowth.Prefix17159RemainingAncestry","P196.Direct196Nongrowth.Prefix17159AfterFive","P196.Direct196Nongrowth.Prefix1715SamePredecessor","P196.Direct196Nongrowth.ElevenFifthSamePredecessors","P196.Agent104P620Witness.PrefixCertificate","P196.Agent104P620Witness.PrefixInverse","P196.Agent104P620Witness.ActualPrefix","P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts","P196.Direct196Nongrowth.EarlierFiveAncestryCuts","P196.Direct196Nongrowth.NeighborFiveRankCertificate","P196.Direct196Nongrowth.ElevenGrandparentGrowth","P196.Direct196Nongrowth.ActualElevenFifthThirdGrowth","P196.Direct196Nongrowth.ElevenSixFourteenIncomingSeventh","P196.Direct196Nongrowth.ElevenSixFourteenIncomingEighth","P196.Direct196Nongrowth.ElevenIncomingSixthCorridor","P196.Direct196Nongrowth.ElevenUpperSixthReflectedCut","P196.Direct196Nongrowth.ElevenSixFourteenCoupledPrefix","P196.Direct196Nongrowth.ElevenSixFourteenSixthCoupling","P196.Direct196Nongrowth.Q1127161714FourStepObstruction","P196.Direct196Nongrowth.ElevenSixFourteenSeventhPalindrome","P196.Direct196Nongrowth.ElevenSixFourteenFutureSeventhCuts","P196.Direct196Nongrowth.ElevenSixFourteenFutureEighthCuts","P196.Direct196Nongrowth.ElevenSixFourteenReflectedExitTransport","P196.Direct196Nongrowth.Q1127161716NineTailStep","P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix","P196.Direct196Nongrowth.Q1127161716FourTailStep","P196.Direct196Nongrowth.ElevenFiveFourFiveIncomingCore","P196.Direct196Nongrowth.ElevenFiveFourFiveCenterGap","P196.Direct196Nongrowth.ElevenFiveFourFiveNextScalar","P196.Direct196Nongrowth.ElevenFiveFourFiveNextPhysical","P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero","P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroCenterGap","P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming","P196.Direct196Nongrowth.ElevenFiveFourZeroPreviousQColumnFilter","P196.Direct196Nongrowth.ElevenFiveFourTenSevenIncoming"]
PREFIX_MODULES = ["P196.Direct196Nongrowth.Q1127161716TwoTailExclusion","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun","P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun","P196.Direct196Nongrowth.Q1127161716OrdinaryTwoExitExclusion","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveNineReturn","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFollowing","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourCenterGap","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveCenterGap","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveNineRows","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZero","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered"]
OLD_MODULES = ["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.OuterOneSupportScalar","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Direct196Nongrowth.OuterOneSupportWitness","P196.Direct196Nongrowth.OuterOneSupport","P196.Direct196Nongrowth.Prefix10618Ancestry","P196.Direct196Nongrowth.OuterOne17159Fifth","P196.Direct196Nongrowth.Prefix10690Ancestry","P196.Direct196Nongrowth.Prefix17159RemainingAncestry","P196.Direct196Nongrowth.Prefix17159AfterFive","P196.Direct196Nongrowth.Prefix1715SamePredecessor","P196.Direct196Nongrowth.ElevenFifthSamePredecessors","P196.Agent104P620Witness.PrefixCertificate","P196.Agent104P620Witness.PrefixInverse","P196.Agent104P620Witness.ActualPrefix","P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts","P196.Direct196Nongrowth.EarlierFiveAncestryCuts","P196.Direct196Nongrowth.NeighborFiveRankCertificate","P196.Direct196Nongrowth.ElevenGrandparentGrowth","P196.Direct196Nongrowth.ActualElevenFifthThirdGrowth","P196.Direct196Nongrowth.ElevenSixFourteenIncomingSeventh","P196.Direct196Nongrowth.ElevenSixFourteenIncomingEighth","P196.Direct196Nongrowth.ElevenIncomingSixthCorridor","P196.Direct196Nongrowth.ElevenUpperSixthReflectedCut","P196.Direct196Nongrowth.ElevenSixFourteenCoupledPrefix","P196.Direct196Nongrowth.ElevenSixFourteenSixthCoupling","P196.Direct196Nongrowth.Q1127161714FourStepObstruction","P196.Direct196Nongrowth.ElevenSixFourteenSeventhPalindrome","P196.Direct196Nongrowth.ElevenSixFourteenFutureSeventhCuts","P196.Direct196Nongrowth.ElevenSixFourteenFutureEighthCuts","P196.Direct196Nongrowth.ElevenSixFourteenReflectedExitTransport","P196.Direct196Nongrowth.Q1127161716NineTailStep","P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix","P196.Direct196Nongrowth.Q1127161716FourTailStep","P196.Direct196Nongrowth.ElevenFiveFourFiveIncomingCore","P196.Direct196Nongrowth.ElevenFiveFourFiveCenterGap","P196.Direct196Nongrowth.ElevenFiveFourFiveNextScalar","P196.Direct196Nongrowth.ElevenFiveFourFiveNextPhysical","P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero","P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroCenterGap","P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming","P196.Direct196Nongrowth.ElevenFiveFourZeroPreviousQColumnFilter","P196.Direct196Nongrowth.ElevenFiveFourTenSevenIncoming","P196.Direct196Nongrowth.Q1127161716TwoTailExclusion","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun","P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun","P196.Direct196Nongrowth.Q1127161716OrdinaryTwoExitExclusion","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveNineReturn","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFollowing","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourCenterGap","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveCenterGap","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveNineRows","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZero","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered"]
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
        require(manifest['schema']=='p196-native15-ten-seven-r1-payload-v1','Manifest schema differs')
        require({p.relative_to(directory).as_posix() for p in directory.rglob('*') if p.is_file()}==set(manifest['files'])|{'payload_manifest.json'},'Payload membership differs')
        payload={}
        for name,expected in manifest['files'].items():
            raw=ordinary(directory/safe(name)).read_bytes()
            require(len(raw)==expected['bytes'] and pin(raw)['sha256']==expected['sha256'],'Frozen payload differs: '+name)
            payload[name]=raw; install(output/'frozen-payload'/name,raw)
        install(output/'frozen-payload/payload_manifest.json',manifest_raw)
        spec=json.loads(payload['input.json'])
        require(spec['schema']=='p196-r91-native15-ten-seven-r1-input-v1'
                and spec['status']=='READY_WITH_REPAIRED_TEN_SEVEN_AND_57_EXACT_ACCEPTED_IMPORTS'
                and spec['expected_branch']==BRANCH and [r['module'] for r in spec['modules']]==MODULES,
                'Exact repaired TenSeven source scope differs')
        require(spec['scope']=={'new_module_count':1,'new_endpoint_count':1,'new_native_processes':3,
                'old_module_count':57,'old_native_processes':0,'project_import_closure_count':58},
                'Exact one/full1/three/old57/closure58 scope required')
        old_spec=json.loads(payload['ACCEPTED_CONTEXTS.json'])
        source_spec=json.loads(payload['SOURCE_AUTHORITIES.json'])
        prefix_spec=json.loads(payload['ACCEPTED_PREFIX.json'])
        require(pin(payload['ACCEPTED_CONTEXTS.json'])==spec['accepted_imports']['spec']
                and spec['accepted_imports']['spec_file']=='ACCEPTED_CONTEXTS.json',
                'Exact old-context authority differs')
        require(pin(payload['SOURCE_AUTHORITIES.json'])==spec['source_authorities']['spec']
                and spec['source_authorities']['spec_file']=='SOURCE_AUTHORITIES.json',
                'Exact source-review authority differs')
        require(pin(payload['ACCEPTED_PREFIX.json'])==spec['accepted_prefix']['spec']
                and spec['accepted_prefix']['spec_file']=='ACCEPTED_PREFIX.json',
                'Exact Root-admitted prefix authority differs')
        require(spec['dependencies']=={**old_spec['dependencies'],**prefix_spec['dependencies']}
                and list(old_spec['semantic_order'])==BASE_OLD_MODULES
                and prefix_spec['prefix_order']==PREFIX_MODULES
                and len(spec['dependencies'])==57 and not set(MODULES)&set(OLD_MODULES),
                'Exact accepted import membership differs')
        require(spec['runtime']==old_spec['runtime'] and spec['toolchain']==old_spec['toolchain']
                and spec['checker_commit']==old_spec['checker_commit'],
                'Original accepted runtime and checker authority differs')
        engine=load('r91_fifteen_original_engine',directory/'successor_gate.py')
        policy=load('r91_fifteen_source_policy',directory/'lean_source.py')
        source_adapter=load('r91_fifteen_source_binding',directory/'source_authority_binding.py')
        old_adapter=load('r91_fifteen_original_contexts',directory/'accepted_context_binding.py')
        prefix_adapter=load('r91_ten_seven_original_prefix',directory/'native15_prefix_binding.py')
        require(engine.NATIVE_PROCESSES==0,'Data validation cannot execute native')
        source_receipt=source_adapter.validate_sources(
            source_spec,payload,spec['modules'],spec['source_origins'],engine,policy)
        evidence={path:payload[path] for path in old_spec['evidence']}
        materials={}
        for name in BASE_OLD_MODULES:
            materials[name]={}
            for suffix in ('.lean','.olean','.trace'):
                descriptor=old_spec['materials'][name]['material'].get(suffix)
                if descriptor is None:
                    continue
                raw=fetch(descriptor)
                materials[name][suffix]=raw
                copied.append(dict(module=name,suffix=suffix,**pin(raw)))
        base_materials=dict(materials)
        base_sources={name:materials[name]['.lean'] for name in BASE_OLD_MODULES}
        context_receipt=old_adapter.validate_contexts(old_spec,evidence,base_sources,engine.parse_axioms)
        copy_receipt=old_adapter.make_copy_receipt(old_spec,context_receipt,base_materials)
        prefix_evidence={path:payload[path] for path in prefix_adapter.required_files(prefix_spec)}
        prefix_materials={}
        for item in prefix_spec['modules']:
            name=item['module']; prefix_materials[name]={}
            for suffix in ('.lean','.olean'):
                raw=fetch(item['material'][suffix])
                prefix_materials[name][suffix]=raw
                copied.append(dict(module=name,suffix=suffix,**pin(raw)))
        prefix_validation=prefix_adapter.validate_prefix(
            prefix_spec,prefix_evidence,prefix_materials,old_spec,context_receipt,engine.parse_axioms)
        prefix_copy=prefix_adapter.make_copy_receipt(prefix_spec,prefix_validation,prefix_materials)
        materials.update(prefix_materials)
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
        require(closure==set(MODULES)|set(OLD_MODULES) and len(closure)==58,
                'Exact reachable one-new/fifty-seven-old closure differs')
        packet=output/'packet'
        for name in ('ten_seven_retry_gate.py','successor_gate.py','consumer_runtime_hydrate.py',
                     'lean_source.py','accepted_context_binding.py','source_authority_binding.py',
                     'native15_prefix_binding.py'):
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
        for name in sorted(old_spec['evidence']):
            install(packet/'provenance'/name,payload[name])
        for name in sorted(prefix_adapter.required_files(prefix_spec)):
            install(packet/'provenance'/name,payload[name])
        for name in ('input.json','ACCEPTED_CONTEXTS.json','ACCEPTED_PREFIX.json'):
            install(packet/'provenance'/name,payload[name])
        save(packet/'provenance/ACCEPTED_CONTEXT_VALIDATION.json',context_receipt)
        save(packet/'provenance/ACCEPTED_IMPORT_COPY_RECEIPT.json',copy_receipt)
        save(packet/'provenance/SOURCE_VALIDATION.json',source_receipt)
        save(packet/'provenance/NATIVE15_PREFIX_VALIDATION.json',prefix_validation)
        save(packet/'provenance/NATIVE15_PREFIX_COPY_RECEIPT.json',prefix_copy)
        require(engine.NATIVE_PROCESSES==0,'Preparation executed native')
        files={p.relative_to(packet).as_posix():{'bytes':p.stat().st_size,'sha256':pin(ordinary(p).read_bytes())['sha256']}
               for p in sorted(packet.rglob('*')) if p.is_file()}
        control=dict(schema='p196-r91-native15-ten-seven-r1-control-v1',status=spec['status'],
                     modules=spec['modules'],dependencies=spec['dependencies'],
                     accepted_imports=spec['accepted_imports'],source_authorities=spec['source_authorities'],
                     accepted_prefix=spec['accepted_prefix'],
                     toolchain=spec['toolchain'],checker_commit=spec['checker_commit'],runtime=spec['runtime'],
                     source_origins=spec['source_origins'],dependency_compilations=0,dependency_replays=0,files=files)
        raw=(json.dumps(control,ensure_ascii=False,indent=2)+'\n').encode()
        require(pin(raw)['sha256']==args.expected_control,'Exact prepared control differs')
        install(packet/'control.json',raw)
        result=dict(status='EXACT_TEN_SEVEN_FULL1_PREPARED_NO_NATIVE',
                    source_commit=os.environ.get('GITHUB_SHA'),workflow_run=os.environ.get('GITHUB_RUN_ID'),
                    modules=MODULES,control_sha256=pin(raw)['sha256'],payload_manifest_sha256=args.expected_manifest,
                    copied_old_module_count=57,copied_old_file_count=119,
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
