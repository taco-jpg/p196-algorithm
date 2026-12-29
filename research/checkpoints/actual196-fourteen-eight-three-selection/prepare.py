from pathlib import Path
import json,re,hashlib
P=Path('/tmp/p196-root95-fourteen-eight-three');R=Path('/tmp/p196-accepted173-reuse-618')
providers={p['module']:p for p in json.loads((R/'PROVIDERS173.json').read_text())['providers']}
E=json.loads((R/'LOCAL_EXTRA_INPUTS.json').read_text());U=json.loads((R/'LOCAL_REUSE_INPUTS.json').read_text())
table={x['git_blob']:x['path'] for x in E['files']+[r[k] for r in U['rows'] for k in ['source','object']]}
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def same(a,b):return all(a[k]==b[k] for k in ['bytes','sha256','git_blob'])
S=(P/'FourteenEightThreeSelection.lean').read_text();A=(P/'ImportedAudit.lean').read_text();api=json.loads((P/'API_BINDINGS.json').read_text());checks=[]
def ck(n,b):checks.append(dict(name=n,passed=bool(b)));assert b,n
ck('exact candidate source',same(pin(S.encode()),api['source']));ck('exact full audit',same(pin(A.encode()),api['audit']))
closure={};bodies={}
def visit(name):
    if name in closure or name in ['Init','Std','Lean']:return
    p=providers[name];b=Path(table[p['source']['git_blob']]).read_bytes();assert same(pin(b),p['source']),name
    closure[name]=p;bodies[name]=b.decode()
    for dep in re.findall(r'^import (\S+)',b.decode(),re.M):visit(dep)
for n in re.findall(r'^import (\S+)',S,re.M):visit(n)
for full,raw in api['raw_public_types'].items():
    name=full.split('.')[-1]
    ck('complete public interface '+name,re.search(r'^theorem '+name+r'([\s\S]*?)\s*:=',S,re.M).group(1).rstrip()==raw)
    ck('complete imported interface '+name,'example'+raw+' :=' in A)
    ck('explicit caller order '+name,full+' '+' '.join(api['argument_order'][full]) in A)
ck('two public endpoints',len(re.findall(r'^theorem ',S,re.M))==2)
ck('canonical original orbit retained',all('Canonical (orbit 196 k) d W' in x for x in api['raw_public_types'].values()))
ck('whole inverse uniqueness reused directly',S.count('Actual196BSecondNongrowingRootOneNongrowingUniqueness.interior_nongrowing_unique')==5)
ck('no proof placeholders or declared axioms',not re.search(r'\b(sorry|admit|native_decide|axiom)\b',re.sub(r'/-[\s\S]*?-/', '',S)))
ck('no old accepted proof bodies copied','theorem nongrowing_inverse_unique' not in S and 'theorem interior_nongrowing_unique' not in S)
ck('boundary741 leads to same3120 actual row','actual_three_twelve_small_impossible (k-1) K 0 e' in S)
ck('existing746 and7816 exclusions reused','actual_seven_four_small_impossible (k-1) K 6 e' in S and 'actual_seven_eight_large_impossible (k-1) K 16 e' in S)
ck('surviving7811 retains full actual join','Canonical (orbit 196 (k-1)) e K' in S and '(∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i)' in S)
ck('physical nongrowing mode retained','DecimalDigits.carry (columnSum e K) K=0' in S)
ck('no generic7811 exclusion claimed','wordPrefix (columnSum e K) 3=[7,8,11] := by' in S)
relevant={
 'P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness':['interior_nongrowing_unique'],
 'P196.Actual196FourteenSourceNineReturnSlice01':['actual_width_four_positive','image_three','short_forward_nongrowing','seven_four_growing_impossible','nongrowing_prefix','forward_head_gt_ten_nongrowing'],
 'P196.Actual196FourteenSourceNineReturnSlice02':['actual_three_twelve_small_impossible','actual_seven_eight_large_impossible'],
 'P196.Actual196FourteenSourceNineReturnSlice07':['actual_seven_four_small_impossible']}
interfaces=[]
for mod,names in relevant.items():
    body=bodies[mod];namespace=re.search(r'^namespace (\S+)',body,re.M).group(1)
    for n in names:
        m=re.search(r'^(private )?theorem '+n+r'([\s\S]*?)\s*:=',body,re.M);assert m,(mod,n)
        ck('actual public accepted interface '+n,m.group(1) is None)
        interfaces.append(dict(name=namespace+'.'+n,module=mod,full_type=m.group(2).rstrip(),private=False,source=providers[mod]['source'],object=providers[mod]['object']))
deps=dict(accepted_providers=list(closure.values()),full_interfaces=interfaces,complete_predicate_bodies={},proof_repetitions=0)
(P/'DEPENDENCY_BINDINGS.json').write_text(json.dumps(deps,indent=2,ensure_ascii=False)+'\n')
out=dict(status='SOURCE_ONLY_UNCOMPILED',checks=checks,checks_passed=len(checks),checks_failed=0,providers=len(closure),full_interfaces=len(interfaces),source=api['source'],audit=api['audit'],full_endpoint_count=2,explicit_callers=16,native_invocations=0)
(P/'PREPARATION_RESULT.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({k:v for k,v in out.items() if k!='checks'}))
