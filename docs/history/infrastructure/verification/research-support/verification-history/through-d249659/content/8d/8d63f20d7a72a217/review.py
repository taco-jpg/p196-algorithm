#!/usr/bin/env python3
"""Independent exact-source/API/graph inspection. No Lean, checker, or transition execution."""
from pathlib import Path
import collections,hashlib,json,re
W=Path(__file__).resolve().parent
I=W/'input/source_packet'
checks=[]
def check(ok,name,detail=None):
    row=dict(name=name,passed=bool(ok))
    if detail is not None:row['detail']=detail
    checks.append(row)
    if not ok:raise AssertionError(name)
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def norm(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))
def compact(s):return re.sub(r'\s+','',s)
def exact(p,row,label):check(dig(p.read_bytes())==norm(row),label)
def balanced(s,start):
    level=0
    for i in range(start,len(s)):
        if s[i]=='(':level+=1
        elif s[i]==')':
            level-=1
            if level==0:return s[start+1:i]
    raise AssertionError('unterminated annotated expression')
def output(p,x):
    b=(json.dumps(x,indent=2,ensure_ascii=False)+'\n').encode()
    check(not p.exists(),'fresh review output '+p.name)
    p.write_bytes(b)

m=json.loads((I/'path_map.json').read_bytes());p=json.loads((I/'dependency_plan.json').read_bytes());base=json.loads((I/'reference/base140.json').read_bytes())
check(dig((I/'path_map.json').read_bytes())['git_blob']=='9fb753a172da4f4ebe9bee2bcc4f586081a9cbb4','selected author map identity')
check(dig((I/'dependency_plan.json').read_bytes())['git_blob']=='363e57d93e500fb1f2320bc4d3307232536e1baa','selected dependency plan identity')
check(dig((I/'reference/base140.json').read_bytes())['git_blob']=='fc84d0afd73ebcc4eeb968f53b0d395433916e0f','published base140 identity')
check(m['author']=='issue_frontier' and m['status']=='SOURCE_ONLY_UNCOMPILED_PENDING_INDEPENDENT_REVIEW','original authorship and status retained')
check(len(m['payloads'])==37 and len({e['path'] for e in m['payloads']})==37,'complete37 distinct packet paths')
bygit={}
for e in m['payloads']:
    path=I/e['path'];exact(path,e,'whole packet body '+e['path']);bygit[e['git_blob']]=path
s=(I/'source/BSixteenSixteenReturn.lean').read_text();a=(I/'audit/BSixteenSixteenReturn.full3.audit.lean').read_text()
check(dig(s.encode())['git_blob']=='f79485daae38ee065bdac1a42b946de1352aa79f','exact selected source')
check(dig(a.encode())['git_blob']=='49d57ea882e1d308551255c71bc6d6d0546b9518','exact selected full3 audit')
NAME='P196.Direct196Overflow.BSixteenSixteenReturn';NS='Direct196Overflow.BSixteenSixteenReturn'
theorems=['actual_seventeen_zero_zero_impossible','previous_eight_eight_zero_or_four','previous_sixteen_sixteen_zero_or_nine']
predicates=['EightEightEarlierAt','SixteenSixteenEarlierAt']
check(re.findall(r'^theorem (\w+)',s,re.M)==theorems,'exact three public theorem inventory')
check(re.findall(r'^def (\w+)',s,re.M)==predicates,'exact two public predicate inventory')
check(re.findall(r'^namespace (.+)$',s,re.M)==[NS] and re.findall(r'^end (.+)$',s,re.M)==[NS],'single exact target namespace')
check(not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|run_cmd)\b',s),'no proof escape or native evaluation')
check(not re.search(r'\bby_contra\b',s),'no unavailable-by_contra dependency')
check(re.findall(r'^set_option (.+)$',s,re.M)==['autoImplicit false','Elab.async false','maxRecDepth 20000','maxHeartbeats 1000000'],'source options remain bounded and explicit')
check(re.findall(r'^\s*import\s+(\S+)\s*$',s,re.M)==p['imports']==['Lean','P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext','P196.Agent107FoldedTransducer.Agent107TransducerDefs'],'exact direct imports')
check(re.findall(r'^import (.+)$',a,re.M)==[NAME],'audit imports only its complete module')
eps=[NS+'.'+n for n in theorems+predicates]
check(re.findall(r'^#print axioms (.+)$',s,re.M)==eps,'all five source axiom endpoints in order')
check(re.findall(r'^#print axioms (.+)$',a,re.M)==eps,'all five audit axiom endpoints in order')
fullchecks=[balanced(a,m.end()-1) for m in re.finditer(r'#check\s*\(',a)]
check(len(fullchecks)==5 and len(re.findall(r'^example\b',a,re.M))==2 and a.count(':= rfl')==2,'full3 types and two signature/body assertions')
expected_types=[
 '(t n : Nat) → (d : Nat → Nat) → 4≤n → Canonical (orbit 196 t) d n → wordPrefix (columnSum d n) 3=[17,0,0] → False',
 '(t n v : Nat) → (d : Nat → Nat) → v<2 → 5≤n → Canonical (orbit 196 t) d n → wordPrefix (columnSum d n) 3=[8,8,4*v] → EightEightEarlierAt t n v d',
 '(t n v : Nat) → (d : Nat → Nat) → v<2 → 5≤n → Canonical (orbit 196 t) d n → wordPrefix (columnSum d n) 3=[16,16,9*v] → SixteenSixteenEarlierAt t n v d']
types=json.loads((I/'public_types.json').read_bytes())
check([r['name'] for r in types]==theorems,'complete public-type metadata order')
for i,r in enumerate(types):
    check(s.count(r['declaration'])==1,'whole public declaration literal '+r['name'])
    check(r['declaration'].startswith(r['statement']+' := by\n'),'complete declaration header boundary '+r['name'])
    check(len(r['declaration'].encode())==r['declaration_pin']['bytes'] and hashlib.sha256(r['declaration'].encode()).hexdigest()==r['declaration_pin']['sha256'],'complete declaration pin '+r['name'])
    check(compact(r['audit_type'])==compact(expected_types[i]),'independently selected whole public contract '+r['name'])
    check(compact(fullchecks[i])==compact('_root_.'+NS+'.'+r['name']+' : '+expected_types[i]),'whole annotated audit type '+r['name'])
    check(' (t n' in r['statement'] and '(can : Canonical' in r['statement'] and '(head : wordPrefix' in r['statement'],'supplied actual row inputs retained '+r['name'])
    check(not any(z in r['statement'] for z in ('t≥','0<t','4≤t','columnSum d n 3','NoOverflow','OverflowTail','∃')),'no added entry clock/fourth/history '+r['name'])
pbs=json.loads((I/'predicate_bodies.json').read_bytes());check([r['name'] for r in pbs]==predicates,'complete predicate metadata order')
for i,r in enumerate(pbs):
    check(s.count(r['declaration'])==1,'whole definition literal '+r['name'])
    check(compact(r['body'])==compact(r['audit_body']),'entire predicate body unchanged '+r['name'])
    check(compact('('+r['body']+') := rfl') in compact(a),'literal expanded predicate audit '+r['name'])
    check(compact(fullchecks[3+i])==compact('_root_.'+NS+'.'+r['name']+' : Nat → Nat → Nat → (Nat → Nat) → Prop'),'complete predicate signature '+r['name'])
    check('∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i' in r['body'],'full same-row pointwise map '+r['name'])
    for k in range(1,5):check('actualState R (columnSum r R) '+str(k)+'=' in r['body'],'physical cut '+str(k)+' retained '+r['name'])
check(s.count('ZeroGapASecondActual.previous_columns t n d')==2,'one actual predecessor selection in each new return')
check(s.count('have older:=previous_eight_eight_zero_or_four\n    (t-1) R v r vbit (by omega) canR source')==1,'nested return attached once to same selected r/R')
check(pbs[1]['body'].rstrip().endswith('EightEightEarlierAt (t-1) R v r'),'full incoming return remains same-row final conjunct')

helpers=json.loads((I/'literal_helpers.json').read_bytes());check(len(helpers)==7,'seven complete attributed utility copies')
for h in helpers:
    donor=bygit[h['donor_source']['git_blob']].read_text();body=h['body']
    check(body==h['donor_declaration'],'whole donor declaration equality '+h['name'])
    check(s.count(body)==1 and donor.count(body)==1,'literal full utility in donor and target '+h['name'])
    check(len(body.encode())==h['bytes'] and hashlib.sha256(body.encode()).hexdigest()==h['sha256'],'complete utility pin '+h['name'])
    check(h['new_mathematical_credit']==0,'zero new copied-math credit '+h['name'])
apis=json.loads((I/'api_bindings.json').read_bytes());check(len(apis)==13,'thirteen defining API bodies')
for q in apis:
    body=bygit[q['source']['git_blob']].read_text()
    check(body.count(q['declaration'])==1,'complete API declaration '+q['name'])
    check(q['source']['module'] in p['providers'],'API module available in selected graph '+q['name'])
    check(norm(q['source'])==norm(p['providers'][q['source']['module']]['source']),'API source authority literal '+q['name'])
private=next(q for q in apis if q['name']=='zero_zero_ports')
check(private['visibility']=='PRIVATE_OFFICIAL_MKPRIVATE_NAME_CORE' and private['declaration'].startswith('private theorem zero_zero_ports'),'existing private theorem disclosed exactly')
check(s.count('`P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext\n    `Actual196TwoFourteenOuterOneZero.zero_zero_ports')==1,'private constant names bind exact module and declared namespace')
check('Name.mkNum (privateHeader ++ mainModule) 0 ++ n' in (I/'reference/PrivateName.lean').read_text(),'official private-name construction verified')
check('private theorem zero_zero_ports' not in s and s.count('acceptedEightEightZeroPorts (q i)')==2,'existing zero-port proof reused at both zeros without recopy')
check(s.count('nine_zero_ports (q i)')==1,'neutral-nine boundary uses exact public nine-port API')

P=p['providers'];check(len(P)==p['provider_count']==126 and p['p196_graph_nodes']==127,'exact126/127 counts')
check(p['standard_runtime_roots']==['Lean','Std'],'exact standard runtime roots')
check(len(p['topological_order'])==126 and len(set(p['topological_order']))==126 and set(p['topological_order'])==set(P),'complete unique provider ordering')
PORT_PATH=Path('/workspace/library-files/p196-root94-extra-provider-recovery-5c8c105226cc/portable136.json')
port=json.loads(PORT_PATH.read_bytes());joins=[];seen=set();G={}
for name in p['topological_order']:
    q=P[name];check(q==base['providers'][name],'literal full original authority '+name)
    check(all(d in seen or d in ('Lean','Std') for d in q['imports']),'source import order '+name)
    actual=Path(port['providers'][name]['source']['path']);body=actual.read_bytes()
    exact(actual,q['source'],'actual retained source bytes '+name)
    ds=re.findall(r'^\s*import\s+(\S+)\s*$',body.decode(),re.M)
    check(ds==q['imports'],'actual complete source imports '+name)
    check(NS not in body.decode(),'no predeclared candidate namespace '+name)
    joins.append(dict(module=name,source=dig(body),source_path=str(actual),imports=ds,original_authority=q.get('original_authority',q.get('origin'))))
    seen.add(name);G[name]=ds
G[NAME]=p['imports'];needed=set();external=set()
def visit(n):
    if n in ('Lean','Std'):external.add(n);return
    if n in needed:return
    check(n in G,'resolved graph node '+n);needed.add(n)
    for d in G[n]:visit(d)
visit(NAME)
check(needed==set(G) and len(needed)==127 and external=={'Lean','Std'},'actual minimal whole import closure')
check(all(n not in P for n in ['P196.Direct196Overflow.BSixteenSevenZero','P196.Direct196Overflow.BSixFourteenFourteenReturn','P196.Direct196Overflow.BSixteenThirteenTripleReturn','P196.Direct196Overflow.BForbiddenEightTwoPair']),'copied donors are not runtime providers')
F=P['P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext']['evidence']
check(F['original_gate_count']==3 and F['historical_wall_seconds']==1210 and F['same_object'] is True,'FixedSourceNext original three-gate qualification')
check(F['fourth_gate_imputed'] is False and F['canonical_adoption_imputed'] is False,'no fourth historical gate or canonical adoption inferred')
check([r['original_action']['name'] for r in F['actions']]==['strict-build','official-replay','imported-audit'],'all three original FixedSourceNext action identities')
for r in F['actions']:
    z=r['original_action'];check(z['status']=='passed' and z['exit_code']==0 and z['wall_timeout'] is False,'retained original success '+z['name'])
    check(z['limits']==dict(cpu_seconds=1200,wall_seconds=1210,address_space_bytes=8589934592,threads=1),'original historical limits '+z['name'])

assessment_data=[
 ('Public obstruction scope','actual_seventeen_zero_zero_impossible assumes only its supplied canonical row, own width at least4 and head1700. Its positive clock is obtained from the old width-four API; no incoming mode or age is an entry assumption.'),
 ('Complete1700 contradiction','Outer17 forces nongrowth. The first non-nine cell gives source8, low0/far1. The second zero with high1 gives source10 and far0, changing low to1. The third zero is exactly the existing public low1/high0 impossibility. The same selected predecessor supplies all three cells.'),
 ('Zero-high-one local proof','The copied scalar uses the explicit coefficient bound below19, the reflected quotient1 and a zero sum of low digits. Its quotient0 alternative would force coefficient0 and contradict that quotient; quotient1 and remainder0 force10. This proof is local, including when its donor was source-only.'),
 ('Non-nine API hypotheses','The generic inverse is used only at outputs16,8,4 and17, each positive, at most17 and unequal to9. Its coefficient bound, both incoming bit bounds, reflected quotient and emission are obtained from the same admissible row.'),
 ('Both neutral-zero/nine inputs','For output9v the v=0 branch calls the exact old zero-zero-port theorem; v=1 calls nine_zero_ports. These give source4v, far v and low0. The non-nine inverse is never applied at the nine boundary.'),
 ('Zero/four secondary inputs','For output4v the zero branch again consumes the exact zero-port theorem. The v=1 branch uses the non-nine inverse at4, yielding source2, far0,low0. Thus both nongrowing440 and442 remain.'),
 ('First1616 predecessor','One previous_columns application chooses the canonical r/R. Outer16 forces its actual mode0 and hence R=n. Both16 cells yield8 and zero low/far ports; the third yields4v with far v. Its entire pointwise map remains in the result.'),
 ('88 predecessor choice','One previous_columns call chooses the incoming row of the supplied88 row before the mode split. R>=4 follows from output width>=5 and nextWidth<=R+1. Nongrowth preserves R=n; growth preserves R+1=n.'),
 ('Growing first and second cells','The old four-column growing frame gives first17 and the original OverflowTail. Low1 is1. Equal-balance at the second output8 yields source9a, low2=a, with actual far1=a and far2=b. No row or bit is reselected.'),
 ('Growing third v0','Equal-balance at output0 with prior9a yields source9b, low3=b and b<=a. The retained reverse equation carry(9a,b)=a also enforces a<=b. These are the exact zero-output balances.'),
 ('Growing third v1','Interior-balance at output4 gives source4+9b and low3=b. The reverse equation of the previous coefficient gives a<=b. The actual final reflected bit f remains subject to carry(4+9b,f)=b, with no unsupported f=1 restriction.'),
 ('Only actual1700 is removed','In v0, a=0 and b<=a produce the already-proved actual1700 obstruction on the same r/R. Therefore a=1; the first reverse equation forces b=1 and the second forces f=1. The proof does not exclude any other growing source.'),
 ('All four growing alternatives','The surviving v0 source is1799. For v1 the bit pairs(a,b)=(0,0),(0,1),(1,1) remain, yielding1704,17013,17913. These are a family statement with retained actual bit equations, not occurrence claims or a global1616 exclusion.'),
 ('Arbitrary fourth preserved','Both predicates keep the actual fourth coefficient without an entry restriction. Every fourth emission is derived from the selected same-row map. Nongrowth uses q3%10+(q3+c)%10; growth uses(q3+b)%10+(4v+9b+f)%10.'),
 ('Physical fourth ports','l and c are the actual carries at4 and R-4. Admissibility bounds them below2. The forward and reflected fourth equations are retained rather than existential abstract transition substitutes.'),
 ('All cuts retained','Each same-row predicate includes physical actualState cuts1 through4. The no-overflow delay remains Int(-1); growing delays are the exact prior-column residues, including7+a atcut1. The original NoOverflow or OverflowTail trace is retained.'),
 ('Growing width-four corner','At R=4 reflection equates the second and third source coefficients. The v1 values9a and4+9b cannot agree, so v=0. Its already-proved correlation gives a=b=f=1; reflection supplies fourth17. The corner is retained, not deleted by an added R>=5 premise.'),
 ('Growing width-five corner','At R=5 the center coefficient4v+9b must be even, forcing b=0. The v0 correlation contradicts b=0, so v=1. Then a<=b gives a=0, far3=low2 gives f=0, and reflection gives fourth0. Every equality stays conditional on R=5.'),
 ('Outer width-five bit corner','For the supplied1616 row, v=1 makes the center9 when n=5. Canonical center parity excludes this, deriving only the conditional n>=6. The v=0 width-five case remains allowed by the statement.'),
 ('Natural-subtraction clocks','The old width-five API gives time>=3 for88. Applying its complete theorem to the first1616 predecessor gives3<=t-1 and consequently4<=t. The selected rows use t-1 and the nested theorem uses its own subtraction; no extra entry clock is introduced.'),
 ('Same-witness nested attachment','The1616 theorem calls previous_eight_eight_zero_or_four exactly once on the existing r/R and its already-derived source head. Its complete EightEightEarlierAt conclusion is the final conjunct. No alternate r is substituted.'),
 ('Complete theorem audit','The three fully qualified annotated#check expressions cover all quantified variables, exact own-width guards, canonical inputs, heads and complete conclusions. The obstruction has width4; the two returns have width5 and the explicit v bit.'),
 ('Complete predicate audits','Both predicate signatures and entire expanded bodies are checked by rfl. All ports, clocks, maps, traces, mode disjunctions, correlations and corner implications appear literally; the audit is not a weakened projection.'),
 ('Existing private zero-port authority','The macro uses the exact imported FixedSourceNext module and declared zero_zero_ports namespace with the official Lean4.19 mkPrivateNameCore implementation. The full old declaration is bound to its exact source and historical same-object three-gate evidence; its proof is neither re-created nor credited as new.'),
 ('Literal utility attribution','All seven complete helper declarations match their disclosed donors byte-for-byte. The then-pending1670 helper is copied as a local proof, not assumed through a pending module import. The other copied source statuses remain historical, with zero new mathematical credit.'),
 ('Minimal source graph','All126 provider records equal the published base140 tuples. Each actual retained provider source matches its complete pin and declared imports. The candidate closes exactly127 P196 nodes plus Lean/Std, with none of the copied donor modules imported.'),
 ('Historical qualification','The original84 and all additional canonical/research/closed-history records remain literal. FixedSourceNext retains exactly its original three actions and1210-second wall bound; no fourth old gate, canonical adoption, or provider replay is inferred.'),
 ('Dedup and limits of review','The author bounded issue/search snapshot and existing scalar donor are preserved as evidence, without claiming exhaustive current repository absence. This review establishes source/API consistency only; strict compilation, official replay and both audits remain Root-owned future gates.')]
assessments=[dict(id='M%02d'%(i+1),topic=t,status='NO_FINDING',assessment=b) for i,(t,b) in enumerate(assessment_data)]
check(len(assessments)==28,'twenty-eight independently recorded mathematical/API assessments')
partition=dict(collections.Counter(q.get('origin',q.get('original_authority','UNLABELED')) for q in P.values()))
join=dict(schema='p196.sixteen-sixteen.actual-source-graph-read.v1',status='PASS_READ_ONLY',providers=126,nodes=127,external_roots=['Lean','Std'],actual_retained_source_rows=joins,original_partition=partition,source_graph=G,native_actions=0,provider_restorations=0,provider_replays=0)
summary=dict(schema='p196.sixteen-sixteen.independent-source-review.v1',status='PASS_SOURCE_ONLY_NATIVE_PENDING',reviewer='/root/lean_environment',source_author='/root/issue_frontier',
 source=dig(s.encode()),audit=dig(a.encode()),author_map=dig((I/'path_map.json').read_bytes()),dependency_plan=dig((I/'dependency_plan.json').read_bytes()),
 module=NAME,namespace=NS,full_theorems=3,definition_signatures=2,definition_body_equalities=2,axiom_endpoints=5,public_endpoints=[NS+'.'+n for n in theorems],predicates=[NS+'.'+n for n in predicates],
 checks=dict(passed=len(checks),failed=0),check_records=checks,mathematical_assessments=assessments,unresolved_findings=[],whole_packet_bodies=37,source_graph=dict(providers=126,nodes=127,standard_roots=['Lean','Std'],original_partition=partition),
 independence=dict(candidate_authorship=False,author_checker_executed=False,author230_checks_not_counted_as_independent=True,prior_controller_participation='Env prepared earlier supplier control contexts; no authorship of this candidate. Copied utilities and original sources are explicitly attributed.'),
 source_unchanged=True,audit_unchanged=True,native_actions=0,checker_actions=0,transition_queries=0,numeric_enumerations=0,accepted_provider_replays=0,accepted_provider_rebuilds=0,object_restorations=0,
 review_limits='Static whole-source/API/math review and read-only actual-source graph binding. No Lean elaboration or new target acceptance is asserted.',
 observer_note='An initial metadata display helper treated a list as a mapping and stopped after packet identity checks. It did not alter candidate bytes or execute native; the independent checker below does not use that display helper.',
 complete_reviewed_source=s,complete_reviewed_audit=a)
for name,obj in [('checks.json',checks),('mathematical_assessments.json',assessments),('source_graph_join.json',join),('review.json',summary)]:
    path=W/name
    if path.exists():raise AssertionError('review output exists '+name)
    path.write_text(json.dumps(obj,indent=2,ensure_ascii=False)+'\n')
print(json.dumps(dict(status=summary['status'],checks=summary['checks'],mathematical_assessments=len(assessments),source=summary['source'],audit=summary['audit'],providers=126,nodes=127,native_actions=0),indent=2))
