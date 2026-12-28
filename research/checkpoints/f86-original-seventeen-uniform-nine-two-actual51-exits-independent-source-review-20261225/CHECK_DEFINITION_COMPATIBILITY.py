from pathlib import Path
import hashlib,json,re,sys

def verify(root):
    root=Path(root);p=root/'state/definitions';rows=[]
    def ck(name,a,b=True):rows.append({'name':name,'passed':a==b,'actual':a,'expected':b})
    def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
    actual=(p/'OuterElevenSupport.lean.txt').read_text();generic=(p/'SeventeenOneHistory24.lean').read_text();saved=json.loads((p/'HISTORY24_SAVED_VERIFICATION.json').read_text())
    ck('actual.definition_source_sha',sha(p/'OuterElevenSupport.lean.txt'),'5b3fce97f0485b9d0671730e112a797849a8d173bfbb0bb7f336141b44171b9f')
    ck('generic.definition_source_sha',sha(p/'SeventeenOneHistory24.lean'),saved['source']['sha256'])
    ck('actual.namespace','namespace P196.Actual196NongrowthAdjacency.OuterElevenSupport' in actual)
    ck('generic.namespace','namespace P196.Research.SeventeenOneHistory24' in generic)
    for name,body in [('T','nextColumns U L'),('R','nextColumns (T U L) L'),('Q','nextColumns (R U L) L')]:
        a=re.search(r'(?m)^def '+name+r' \(U : Nat → Nat\) \(L : Nat\) : Nat → Nat :=\n  ([^\n]+)',actual)
        g=re.search(r'(?m)^abbrev '+name+r' \(U : Nat → Nat\) \(L : Nat\) := ([^\n]+)',generic)
        ck(name+'.actual_reducible_body',a.group(1) if a else None,body)
        ck(name+'.generic_reducible_body',g.group(1) if g else None,body)
    closure=json.loads((root/'input/EXACT_SOURCE_CLOSURE.json').read_text())
    row=next(x for x in closure['standalone_checked_object_union']['rows'] if x['module']=='SeventeenOneHistory24')
    ck('generic.saved_object_matches_supplier_manifest',saved['object']['sha256'],row['sha256'])
    source=(root/'input'/json.loads((root/'input/PUBLIC_TYPES.json').read_text())['source']['file']).read_text()
    ck('consumer.no_redefinition',re.search(r'(?m)^(?:def|abbrev) (?:T|R|Q)\b',source)is None)
    failed=[x['name']for x in rows if not x['passed']]
    return {'schema':1,'status':'PASS_EXACT_REDUCIBLE_DEFINITION_COMPATIBILITY'if not failed else'FAIL_DEFINITION_COMPATIBILITY','checks':len(rows),'failed':len(failed),'records':rows,'scope':'Read-only definition/interface binding. The equal T/R/Q bodies unfold to the same nextColumns terms by three transparent definitions. No Lean or old source suite was executed.','prior_actual_source_locator':{'commit':'c4c514dbdf969d5d39bf304746e645e7e60acfb7','root':'research/checkpoints/f86-fourteen-three-nine-seven-twentieth-fourteen-normalized-native-20261225','path':'original61/original60/original59/original58/original57/original56/first_source/reference/OuterElevenSupport.lean.txt'},'qualification':'The old definition source comment remains historical; this check assigns no new acceptance or compilation status.'}

if __name__=='__main__':
    r=verify(sys.argv[1]);Path(sys.argv[2]).write_text(json.dumps(r,indent=2,ensure_ascii=False)+'\n');print(json.dumps({'status':r['status'],'checks':r['checks'],'failed':r['failed']}));sys.exit(bool(r['failed']))
