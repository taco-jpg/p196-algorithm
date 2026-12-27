from pathlib import Path
import hashlib, json, re, sys

def fingerprint(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
            'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}

def check_packet(root):
    rows=[]
    def ck(name, ok, detail):
        rows.append({'name':name,'passed':bool(ok),'details':detail})
        if not ok: raise AssertionError(name)
    def read(p): return (root/p).read_bytes()
    old=read('original/Source.lean.txt'); new=read('draft/OuterElevenTenEightSeventeenFourteenFourFifteenthZeroExclusion.lean.txt')
    audit=read('draft/FullTypeAudit.lean.txt'); ops=json.loads(read('REPAIR_OPERATIONS.json'))
    ck('original.source',fingerprint(old)['sha256']=='e93d89917c425f31a7e2419b2b6b39417164224ec877c0c334b12238f7b330cd',fingerprint(old))
    ck('original.audit',fingerprint(audit)['sha256']=='f509cc7e4f193c129d03422fd416ca10a869d24edcea72c97c7c34eb4d42b58a',fingerprint(audit))
    ck('audit.byte.exact',audit==read('original/Audit.lean.txt'),fingerprint(audit))
    ck('single.operation',len(ops)==1 and ops[0]['kind']=='identifier_qualification',ops)
    a=ops[0]['old'].encode(); b=ops[0]['replacement'].encode()
    ck('old.token.unique',old.count(a)==1,old.count(a))
    ck('new.token.unique',new.count(b)==1,new.count(b))
    ck('whole.forward',old.replace(a,b)==new,fingerprint(new))
    ck('whole.inverse',new.replace(b,a)==old,fingerprint(old))
    ck('size.delta.fourteen',len(new)==63833 and len(new)-len(old)==14,[len(old),len(new)])
    ck('remaining.unqualified.output',re.search(rb'(?<![\w.])output\b',new) is None,'No remaining unqualified output token.')
    def declarations(data):
        starts=list(re.finditer(rb'^(private )?(theorem|def) ([A-Za-z0-9_]+)',data,re.M))
        result=[]
        for i,m in enumerate(starts):
            end=starts[i+1].start() if i+1<len(starts) else len(data)
            chunk=data[m.start():end]; cut=chunk.index(b' :=')
            result.append((m.group(3).decode(),bool(m.group(1)),chunk[:cut],chunk[cut:]))
        return result
    od=declarations(old); nd=declarations(new)
    ck('declaration.names',[(x[0],x[1]) for x in od]==[(x[0],x[1]) for x in nd],[x[0] for x in od])
    for x,y in zip(od,nd):
        expected=x[2].replace(b'output q i',b'DecimalDigits.output q i') if x[0]=='growth_identity' else x[2]
        ck('statement.'+x[0],expected==y[2],{'private':x[1],'qualified':x[0]=='growth_identity'})
        ck('proof.body.'+x[0],x[3]==y[3],fingerprint(y[3]))
    opub=re.search(rb'^theorem ',old,re.M); npub=re.search(rb'^theorem ',new,re.M)
    ck('entire.public.suffix',opub is not None and npub is not None and old[opub.start():]==new[npub.start():],fingerprint(new[npub.start():]))
    for name,pattern in [('imports',rb'^import .+$'),('options',rb'^set_option .+$'),('namespaces',rb'^(?:namespace|end|open) .+$')]:
        ck(name+'.unchanged',re.findall(pattern,old,re.M)==re.findall(pattern,new,re.M),[x.decode() for x in re.findall(pattern,new,re.M)])
    clean=re.sub(rb'/\-[\s\S]*?\-/',b'',new); clean=re.sub(rb'--[^\n]*',b'',clean)
    ck('no.proof.escape',re.search(rb'\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b',clean) is None,'Source-only; actual compilation and full audit remain required.')
    run=json.loads(read('original/run.json')); stages=run['stages']
    ck('actual.head',run['source_commit']=='2f99f2d5389a26610820f7a2e81eee37399c4bb8',run['source_commit'])
    ck('actual.four.stages',len(stages)==4 and [s['returncode'] for s in stages]==[0,0,0,1],[{'stage':s['stage'],'returncode':s['returncode']} for s in stages])
    ck('aggregate.failed',run['status']=='failed',run['status'])
    log=read('original/compile.log')
    ck('failed.compile.log',fingerprint(log)['sha256']=='3dd03ec468bd0a85f8efbcd6a60dc1861d477d61a99f9aa8bb15fe735bb5fb7d',fingerprint(log))
    ck('actual.name.diagnostic',b'output q' in log and b'application type mismatch' in log,'Actual second-target compile log preserved.')
    ck('failed.recovery.not.admitted',b'sorryAx' in log,'Failed elaboration recovery is not an accepted theorem.')
    first=read('original/FirstDepartureSource.lean.txt')
    ck('successful.first.source',fingerprint(first)['sha256']=='cadd1294c6a1d51d5b18911baee9c065cea16822488aa443b45a24a9f7892795',fingerprint(first))
    def growth(data):
        start=data.index(b'private theorem growth_identity ')
        end=data.index(b'\nprivate ',start+1)
        return data[start:end].strip()
    ck('growth.exact.successful.first.copy',growth(new)==growth(first),fingerprint(growth(new)))
    return {'schema':1,'status':'PASS_DATA_ONLY_SINGLE_OUTPUT_QUALIFICATION','checks':len(rows),'records':rows,
        'source':fingerprint(new),'audit':fingerprint(audit),'public_suffix_byte_exact':True,
        'private_growth_statement_qualified':True,'all_proof_bodies_byte_exact':True,
        'native_execution':False,'compiled':False}

if __name__=='__main__':
    result=check_packet(Path(sys.argv[1])); text=json.dumps(result,indent=2,ensure_ascii=False)+'\n'
    Path(sys.argv[2]).write_text(text)
    print(json.dumps({k:v for k,v in result.items() if k!='records'},ensure_ascii=False))
