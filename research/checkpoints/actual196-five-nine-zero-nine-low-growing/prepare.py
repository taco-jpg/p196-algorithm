from pathlib import Path
import json,re,hashlib
P=Path('/tmp/p196-root95-five-nine-zero-nine-low')
M=json.loads(Path('/tmp/p196-root95-170-continuations-inputs/MANIFEST.json').read_text())
three=json.loads((P/'ACCEPTED_THREE.json').read_text())
ex=json.loads(Path(M['local_extra_inputs']['path']).read_text())
rr=json.loads(Path(M['local_reuse_inputs']['path']).read_text())
table={x['git_blob']:x['path'] for x in ex['files']+[r[k] for r in rr['rows'] for k in ['source','object']]}
providers={p['module']:p for p in M['providers']}
for p in three['providers']:
    providers[p['module']]=p
    short=p['module'].split('.')[-1]
    base=Path('/tmp/p196-root95-170-continuations-run-1/p196-root95-evidence/targets')/short
    table[p['source']['git_blob']]=str(base/'source.lean.txt')
    table[p['object']['git_blob']]=str(base/'objects'/Path(*p['module'].split('.')).with_suffix('.olean'))
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def same(a,b):return all(a[k]==b[k] for k in ['bytes','sha256','git_blob'])
def source_of(p):
    b=Path(table[p['source']['git_blob']]).read_bytes()
    assert same(pin(b),p['source']),p['module']
    return b.decode()
S=(P/'FiveNineZeroNineLowGrowing.lean').read_text();A=(P/'ImportedAudit.lean').read_text()
api=json.loads((P/'API_BINDINGS.json').read_text());checks=[]
def ck(n,b):
    checks.append(dict(name=n,passed=bool(b)));assert b,n
ck('exact complete candidate source',same(pin(S.encode()),api['source']))
ck('exact complete imported audit',same(pin(A.encode()),api['audit']))
closure={}
def visit(name):
    if name in closure or name in ['Lean','Init','Std']:return
    p=providers[name];body=source_of(p);closure[name]=p
    for dep in re.findall(r'^import (\S+)',body,re.M):visit(dep)
imports=re.findall(r'^import (\S+)',S,re.M)
for name in imports:visit(name)
ck('both direct imports are accepted source/object pairs',len(imports)==2 and all(x in closure for x in imports))
strong=source_of(providers[imports[0]])
zero=source_of(providers[imports[1]])
ck('exact accepted strong sourcef50dc839',providers[imports[0]]['source']['git_blob']=='f50dc8391032715feab3ef561859159d6549cce0')
ck('exact accepted ZeroUpper source21bf2fd1',providers[imports[1]]['source']['git_blob']=='21bf2fd1e5a623e8b094d5e831a01aa14c24d50f')
ck('accepted ZeroUpper has three successful original stages',all(x['status']=='PASS' for x in providers[imports[1]]['acceptance']['stages']) and len(providers[imports[1]]['acceptance']['stages'])==3)
for full in api['endpoints']:
    name=full.split('.')[-1]
    raw=re.search(r'^theorem '+name+r'([\s\S]*?)\s*:=',S,re.M).group(1).rstrip()
    ck('whole public interface '+name,raw==api['raw_public_types'][full])
    ck('whole imported interface '+name,'example'+raw+' :=' in A)
    ck('explicit five caller arguments '+name,full+' '+' '.join(api['argument_order'][full]) in A)
ck('two exact public endpoints',len(re.findall(r'^theorem ',S,re.M))==2)
ck('original orbit canonical entry on both',all('Canonical (orbit 196 k) d W' in r for r in api['raw_public_types'].values()))
ck('no invented width or clock entry hypotheses',all('(hW' not in r and '(hk' not in r for r in api['raw_public_types'].values()))
ck('no proof placeholders or custom axioms',not re.search(r'\b(sorry|admit|native_decide|axiom)\b',re.sub(r'/-[\s\S]*?-/', '',S)))
oldinner=api['inner_replacement']['before'];newinner=api['inner_replacement']['after']
first=api['raw_public_types'][api['endpoints'][0]].split(' :\n    FiveNineEarlierAt',1)[1]
parent=api['parent_raw_type'].split(' :\n    FiveNineEarlierAt',1)[1]
ck('entire2466-byte parent conclusion restored by exact erasure',first.removesuffix(api['new_tail']).replace(newinner,oldinner)==parent)
ck('parent2466-byte statement equals actual accepted declaration',re.search(r'^theorem actual196_five_nine_zero_fourth_lower_history([\s\S]*?)\s*:=',strong,re.M).group(1).rstrip()==api['parent_raw_type'])
outer=api['raw_public_types'][api['endpoints'][1]].split(' :\n    TenEighteenEarlierAt',1)[1]
oparent=api['outer_parent_raw_type'].split(' :\n    TenEighteenEarlierAt',1)[1]
ck('entire3842-byte outer parent conclusion restored by exact erasure',outer.removesuffix(api['outer_tail']).replace(newinner,oldinner).replace(api['new_tail'],'')==oparent)
ck('outer3842-byte statement equals actual accepted declaration',re.search(r'^theorem actual196_ten_eighteen_zero_fourth_lower_history([\s\S]*?)\s*:=',strong,re.M).group(1).rstrip()==api['outer_parent_raw_type'])
interfaces=[]
for mod,names in [(imports[0],['actual196_five_nine_zero_fourth_lower_history','actual196_ten_eighteen_zero_fourth_lower_history']),(imports[1],['actual196_eleven_seven_twelve_fourth_zero'])]:
    body=source_of(providers[mod])
    for name in names:
        raw=re.search(r'^theorem '+name+r'([\s\S]*?)\s*:=',body,re.M).group(1).rstrip()
        interfaces.append(dict(module=mod,name=mod+'.'+name,full_type=raw,source=providers[mod]['source'],object=providers[mod]['object'],private=False))
predmod='P196.Direct196Overflow.BTenEighteenZeroNineReturn';predsource=source_of(providers[predmod]);predicates={}
for name in ['FiveNineEarlierAt','TenEighteenEarlierAt']:
    a=predsource.index('def '+name);m=re.search(r'\n(?:(?:private )?(?:def|theorem|lemma)|/--|end )',predsource[a+5:]);end=a+5+m.start() if m else len(predsource)
    predicates[name]=predsource[a:end].rstrip()
api['complete_predicate_bodies']=predicates
api['complete_predicate_sources']={n:dict(module=predmod,source=providers[predmod]['source'],object=providers[predmod]['object']) for n in predicates}
ck('both entire inherited history predicates retained',len(predicates)==2 and all(x.startswith('def '+n) for n,x in predicates.items()))
ck('inner theorem targets same actual predecessor witnesses','((k-1)-1) J b c e' in S and 'canS prefixS reverseS emittedS qChoice' in S)
ck('outer theorem invokes strengthened inner on exact same p','(k-1) L p canP prefixP4' in S)
ck('physical outer carry and selected fourth retained','columnSum p L 3=9 ∧ c=0' in S)
ck('zero growing bit and both fourth alternatives retained','6≤J ∧ b=0 ∧ wordPrefix (columnSum s J) 3=[11,7,3]' in S and 'columnSum s J 3=1+9*c' in S and 'columnSum s J 3=6+9*c' in S)
(P/'API_BINDINGS.json').write_text(json.dumps(api,indent=2,ensure_ascii=False)+'\n')
deps=dict(schema='p196-accepted-dependencies-v1',accepted_providers=list(closure.values()),full_interfaces=interfaces,complete_predicate_bodies=predicates,proof_repetitions=0,accepted_provider_replays=0)
(P/'DEPENDENCY_BINDINGS.json').write_text(json.dumps(deps,indent=2,ensure_ascii=False)+'\n')
out=dict(status='SOURCE_ONLY_UNCOMPILED',source=api['source'],audit=api['audit'],checks=checks,checks_passed=sum(x['passed'] for x in checks),checks_failed=sum(not x['passed'] for x in checks),accepted_providers=len(closure),full_public_types=2,explicit_callers=10,complete_inherited_predicates=2,full_accepted_interfaces=3,native_invocations=0)
(P/'PREPARATION_RESULT.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k!='checks'}))
