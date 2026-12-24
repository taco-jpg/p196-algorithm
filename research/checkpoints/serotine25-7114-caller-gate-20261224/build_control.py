"""Bind the fixed target and original artifact metadata. Data-only construction."""
from pathlib import Path
import hashlib, io, json, zipfile
import lean_source
ROOT=Path(__file__).resolve().parent
REPO=ROOT.parents[2]
def sha(b):return hashlib.sha256(b).hexdigest()
def pin(b):return {'bytes':len(b),'sha256':sha(b)}
def readjson(p):return json.loads(p.read_bytes())
def save(p,x):p.write_text(json.dumps(x,indent=2,sort_keys=True)+'\n')
def main():
    closure=readjson(ROOT/'intake/reachable-import-closure.json')
    index=readjson(ROOT/'intake/original-archive-product-index.json')
    config={};local={};opened={}
    def archive(key,commit,path,where):
        data=Path(where).read_bytes();local[key]=str(where)
        config[key]={'commit':commit,'parts':[{'path':path,**pin(data)}],**pin(data)}
        opened[(key,)]=zipfile.ZipFile(io.BytesIO(data))
    root38='086c8d23e7f50b3c56b9db10c253b7dd2f2ce171'
    pre='research/checkpoints/serotine10-000-adjacent-20261224/integration/ci51664889811/'
    data=Path(index['archives']['root38']['local_path']).read_bytes();local['root38']=index['archives']['root38']['local_path']
    parts=[];offset=0
    for n,size in [('part01',8388606),('part02',8388606),('part03',157716)]:
        b=data[offset:offset+size];offset+=size;parts.append({'path':pre+'original-ci-artifact.zip.'+n,**pin(b)})
    assert offset==len(data)
    config['root38']={'commit':root38,'parts':parts,**pin(data)};opened[('root38',)]=zipfile.ZipFile(io.BytesIO(data))
    forward='ae6f81abef17acc10d43ab28a30035d85ef213e0'
    forwardprefix='research/checkpoints/serotine10-forward-four-native-20261224/accepted/ci51680939676/'
    parts=readjson(ROOT/'intake/root-forward-original-parts.json')
    data=Path('/tmp/p196-root10-forward4-accepted/original.zip').read_bytes()
    assert sha(data)==parts['original_sha256']
    config['rootforwardfull']={'commit':forward,'bytes':len(data),'sha256':sha(data),
          'parts':[{'path':forwardprefix+p['path'],'bytes':p['bytes'],'sha256':p['sha256']} for p in parts['parts']]}
    local['rootforwardfull']='/tmp/p196-root10-forward4-accepted/original.zip';opened[('rootforwardfull',)]=zipfile.ZipFile(io.BytesIO(data))
    r94pub=readjson(ROOT/'intake/r94-original-publication.json')['archive']
    data=Path('/tmp/p196-r25-7114-downloads/r94-four-original.zip').read_bytes()
    config['r94four']={'commit':'f1ac287c8afbd43c46e87d21a511e4aa3dc6cda1','bytes':r94pub['bytes'],'sha256':r94pub['sha256'],
          'parts':[{'path':p['path'],'bytes':p['bytes'],'sha256':p['sha256']} for p in r94pub['parts']],
          'local_original_alternatives':[{**pin(data),'run_id':51678632202,'artifact_id':17806515413,
             'description':'Original GitHub Actions ZIP; permanent carrier is its original tar wrapping. Selected member bytes are independently pinned.'}]}
    local['r94four']='/tmp/p196-r25-7114-downloads/r94-four-original.zip';opened[('r94four',)]=zipfile.ZipFile(io.BytesIO(data))
    archive('r89transport','be4538a97c3f6c8ca51a2291cb11fd89a09bb4ca',
            'research/checkpoints/serotine89-prefix10171/branch1279/accepted/proof-evidence.zip',index['archives']['r89transport']['local_path'])
    for key,n in [('r89nine','r89-nine-intake.json'),('r89further','r89-further-intake.json'),('r89fourth','r89-fourth-intake.json')]:
        d=readjson(ROOT/'intake'/n);path=index['archives'][key]['local_path']
        archive(key,'fad19d32f4d73a397df634fa790185202bbb4504',d['archive']['repository_path'],path)
        assert config[key]['sha256']==d['archive']['sha256']
    def loc(key,member,nested=()):
        chain=(key,)
        for n in nested:
            nextchain=chain+(n,)
            if nextchain not in opened:opened[nextchain]=zipfile.ZipFile(io.BytesIO(opened[chain].read(n)))
            chain=nextchain
        b=opened[chain].read(member)
        return {'archive':key,'nested':list(nested),'member':member,**pin(b)}
    def indexloc(row):
        if row['origin'][0]=='rootforward2':
            return loc('rootforwardfull','p196-algorithm/p196-algorithm/'+row['member'])
        return loc(row['origin'][0],row['member'],row['origin'][1:])
    contexts={}
    def context(name,key,member):
        contexts[name]=loc(key,member)
        return json.loads(opened[(key,)].read(member))
    rootctx=context('root44-after.json','rootforwardfull','_temp/r10-forward-four-evidence/after.json')
    context('root-forward-report.json','rootforwardfull','_temp/r10-forward-four-evidence/verification.json')
    context('root38-report.json','root38','_temp/r17-adjacency-verification.json')
    r94=context('r94-selected-imports.json','r94four','selected-dependency-intake.json')
    context('r94-cache-provenance-validation.json','r94four','original-cache-provenance-validation.json')
    rawtargets={}
    for stem in ['TenSeventeenSixAncestralInverse','TenSeventeenSixHistory','TenSeventeenSixCanonicalHistory']:
        name='r94-'+stem+'-acceptance.json'
        rawtargets['P196.Direct196Nongrowth.'+stem]=(name,context(name,'r94four','acceptance-'+stem+'.json'))
    transport=context('r89-transport-summary.json','r89transport','evidence/summary.json')
    for key in ['r89nine','r89further','r89fourth']:context(key+'-result.json',key,'result.json')
    rootrows={**rootctx['inherited_product_sets'],**rootctx['new_modules']}
    imports={};cacheonly=[]
    for name,row in closure['modules'].items():
        source=indexloc(row['source']);obj=indexloc(row['object'])
        assert source['sha256']==row['source']['sha256'] and obj['sha256']==row['object']['sha256']
        out={'imports':row['imports'],'source':source,'object':obj,'trace':None,'original_replay_key':None}
        trace_sha=None
        if name in rootrows:
            original=rootrows[name]
            assert original['source_sha256']==source['sha256'] and original['object_sha256']==obj['sha256']
            out.update(context_kind='ORIGINAL_ROOT_ACCEPTED_CONTEXT',original_context_record=original,
                       original_replay_key=original['canonical_replay_key'])
            trace_sha=original['trace_sha256']
        elif name in r94['module_bindings']:
            original=r94['module_bindings'][name]
            assert original['source']['sha256']==source['sha256'] and original['object']['sha256']==obj['sha256']
            out.update(context_kind='R94_ORIGINAL_SELECTED_IMPORT',original_context_record=original,
                       original_replay_key=original['original_accepted_key'])
            trace_sha=(original['original_trace'] or {}).get('sha256')
            if original['acceptance_kind']=='ORIGINAL_COMPILED_IMPORT_CACHE':
                assert original['original_accepted_key'] is None;cacheonly.append(name)
        elif name in rawtargets:
            contextfile,original=rawtargets[name]
            assert original['source']['sha256']==source['sha256'] and original['object']['sha256']==obj['sha256']
            out.update(context_kind='R94_ORIGINAL_TARGET_ONLY',context_file=contextfile,
                       original_stage_files={p:loc('r94four',p) for p in original['actual_stage_receipts']})
        elif name=='P196.Prefix10171.Branch1279.PhysicalTransport':
            out.update(context_kind='R89_ORIGINAL_TRANSPORT',context_file='r89-transport-summary.json')
        else:
            key={'P196.Prefix10176.NineFourth':'r89nine','P196.Prefix10176.FurtherGrowthBound':'r89further',
                 'P196.Prefix10176.FourthChain7114':'r89fourth'}[name]
            out.update(context_kind='R89_ORIGINAL_TARGET_ONLY',context_file=key+'-result.json')
        if trace_sha:
            tr=next(x for x in index['products'] if x['relative']==name.replace('.','/')+'.trace' and x['sha256']==trace_sha)
            out['trace']=indexloc(tr)
        imports[name]=out
    assert len(cacheonly)==3 and len(imports)==27
    stem='research/checkpoints/serotine25-7114-caller-gate-20261224/'
    sp=stem+'sources/Incoming10176SevenOneFourteenFuture.lean.txt'
    ap=stem+'audits/ImportedAudit.lean.txt'
    source=(REPO/sp).read_bytes();audit=(REPO/ap).read_bytes()
    assert sha(source)=='592c39be6f0c2b41ba94677fca68772a72d5075a3d0de87e84a10d74527cfb25'
    assert sha(audit)=='79d9dded5734ed2197639e43a8bb1cb7f50f6f2cce014778e2814c1a893d2724'
    module='P196.Actual196NongrowthAdjacency.Incoming10176SevenOneFourteenFuture'
    target={'module':module,'source_path':sp,'source_bytes':len(source),'source_sha256':sha(source),
            'audit_path':ap,'audit_bytes':len(audit),'audit_sha256':sha(audit),'imports':lean_source.imports(source.decode()),
            'endpoints':[module+'.canonical_after_four_7114_future1000',module+'.actual196_after_four_7114_future1000']}
    c={'schema':'p196-r25-raw7114-one-module-two-endpoints-v1','authorized_branch':'research/serotine10-prior10-nine-verify-20261224',
       'toolchain':'leanprover/lean4:v4.19.0','compiler_sha256':'92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023',
       'compiler_version':'Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)',
       'lean_shared_sha256':'2ab605c74c78f9ba4431a7b5305a4b28a9071d8a826f223eb14fe5530f78e14d',
       'checker_commit':'e11f65c651edd58d68ba260015d2bfde5102cd7f',
       'prior_official_checker_sha256':'4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9',
       'new_modules':1,'new_endpoints':2,'new_native_stages':3,'accepted_import_count':27,
       'dependency_compilations':0,'dependency_replays':0,'memory_bytes':8589934592,'cpu_count':1,
       'combined_native_budget_seconds':1200,'compiled_cache_context_rows':sorted(cacheonly),'target':target,
       'archives':config,'contexts':contexts,'imports':imports,
       'files':{n:pin((ROOT/n).read_bytes()) for n in ['prepare.py','run_gate.py','bootstrap_runtime.py','successor_gate.py','lean_source.py',
                    'sources/Incoming10176SevenOneFourteenFuture.lean.txt','audits/ImportedAudit.lean.txt']}}
    save(ROOT/'control.json',c);save(ROOT/'local-originals.json',local)
    print(json.dumps({'control_sha256':sha((ROOT/'control.json').read_bytes()),'imports':len(imports),
                      'archives':len(config),'contexts':len(contexts),'cache_context_only':cacheonly,'native_invocations':0}))
if __name__=='__main__':main()
