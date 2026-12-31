#!/usr/bin/env python3
"""Root's independent complete1670 source/API peer; no native execution."""
from pathlib import Path
import hashlib,json,re
W=Path(__file__).resolve().parent
checks=[]
def check(name,value):checks.append({'name':name,'passed':bool(value)})
def pin(p):
 b=p.read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def compact(x):return re.sub(r'\s+','',x)
maps={k:json.loads((W/(k+'_map.json')).read_bytes()) for k in ('original','repair')}
for scope,m in maps.items():
 for row in m['files']:
  check('exact '+scope+' payload '+row['path'],pin(W/'inputs'/scope/row['path'])=={k:row[k] for k in ('bytes','sha256','git_blob')})
src=(W/'selected_source.lean').read_text();old=(W/'original_source.lean.txt').read_text();aud=(W/'selected_audit.lean').read_text()
check('selected source exact',pin(W/'selected_source.lean')['git_blob']=='e5429c357bc82ca86110b07ae172ed7d2c331872')
check('original source exact',pin(W/'original_source.lean.txt')['git_blob']=='b4b39d01c952f10ee0577f45e96a8fdaccec11ef')
check('unchanged audit exact',pin(W/'selected_audit.lean')['git_blob']=='d8722036e6cea6e508fce7ae2ec5d3b83bd8f4ad')
repair=json.loads((W/'inputs/repair/repair.json').read_bytes())
forward=old
for i,e in enumerate(repair['edits']):
 check('unique exact repair target '+str(i),forward.count(e['old'])==1)
 forward=forward.replace(e['old'],e['new'])
check('complete three-edit forward equality',forward==src)
inverse=src
for e in reversed(repair['edits']):inverse=inverse.replace(e['new'],e['old'])
check('complete three-edit inverse equality',inverse==old)
public_start='theorem actual_two_zero_seventeen_impossible'
check('entire public five-theorem suffix literal',src[src.index(public_start):]==old[old.index(public_start):])
check('options literal',re.findall(r'^set_option .+$',src,re.M)==re.findall(r'^set_option .+$',old,re.M))
expected=[('actual_two_zero_seventeen_impossible','[2,0,17]'),('actual_four_one_fifteen_impossible','[4,1,15]'),('actual_eight_three_ten_impossible','[8,3,10]'),('actual_sixteen_seven_zero_impossible','[16,7,0]')]
family='actual_sixteen_seven_family_first_bit_one';names=[n for n,_ in expected]+[family]
check('exact five public declarations',re.findall(r'^(?:theorem|def) ([A-Za-z0-9_]+)',src,re.M)==names)
for name,head in expected:
 hdr=re.search(r'^theorem '+name+r'\b([\s\S]*?):= by',src,re.M).group(1)
 wanted=f'(t n : Nat) (d : Nat → Nat) (room : 5≤n) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 3={head}) : False '
 check('complete source type '+name,compact(hdr)==compact(wanted))
 at=f'(t n : Nat) → (d : Nat → Nat) → 5≤n → Canonical (orbit 196 t) d n → wordPrefix (columnSum d n) 3={head} → False'
 wanted=f'#check (_root_.Direct196Overflow.BSixteenSevenZero.{name} : {at})'
 check('complete audit type '+name,compact(wanted) in compact(aud))
hdr=re.search(r'^theorem '+family+r'\b([\s\S]*?):= by',src,re.M).group(1)
wanted='(t n u v : Nat) (d : Nat → Nat) (room : 5≤n) (ubit : u<2) (order : v≤u) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 3=[16,7+9*u,9*v]) : u=1 '
check('complete family source type',compact(hdr)==compact(wanted))
at='(t n u v : Nat) → (d : Nat → Nat) → 5≤n → u<2 → v≤u → Canonical (orbit 196 t) d n → wordPrefix (columnSum d n) 3=[16,7+9*u,9*v] → u=1'
check('complete family audit type',compact(f'#check (_root_.Direct196Overflow.BSixteenSevenZero.{family} : {at})') in compact(aud))
check('exactly five complete audit checks',len(re.findall(r'^#check ',aud,re.M))==5)
ends=['Direct196Overflow.BSixteenSevenZero.'+n for n in names]
check('source axiom endpoint list',re.findall(r'^#print axioms (.+)$',src,re.M)==ends)
check('audit axiom endpoint list',re.findall(r'^#print axioms (.+)$',aud,re.M)==ends)
check('no forbidden declaration or tactic',not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',src+'\n'+aud))
helpers=json.loads((W/'inputs/original/literal_helpers.json').read_bytes())
refs={pin(p)['git_blob']:p.read_text() for p in (W/'inputs/original/reference').glob('*.lean')}
for h in helpers:
 check('literal accepted helper '+h['name'],h['body'] in src and h['body'] in refs[h['source_git']])
donor=(W/'inputs/repair/reference/FixedSourceNext.lean.txt').read_text()
check('exact private accepted declaration',repair['donor']['exact_declaration'] in donor)
check('no lingering original private public call','Actual196TwoFourteenOuterOneZero.zero_zero_ports B y' not in src)
macro='open Lean in\nmacro "acceptedZeroZeroPorts" : term =>\n  pure (mkIdent (mkPrivateNameCore\n    `P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext\n    `Actual196TwoFourteenOuterOneZero.zero_zero_ports))'
check('exact private-name macro',src.count(macro)==1 and src.count('acceptedZeroZeroPorts B y hB hy hy1 hv1')==1)
official=(W/'inputs/repair/reference/PrivateName.lean').read_text()
check('official private-name construction','Name.mkNum (privateHeader ++ mainModule) 0 ++ n' in official)
check('private-name result fixed',repair['mechanism']['resulting_name']=='_private.P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext.0.Actual196TwoFourteenOuterOneZero.zero_zero_ports')
check('exact non-nine inversion outputs',list(map(int,re.findall(r'nongrowing_inverse_unique (\d+) ',src)))==[2,17,4,1,15,8,3,10,16,7])
check('same actual108 clock derived','have clock := actual_width_four_positive (t-1) K e (by omega) canK' in src and '(t-1) K 8 e clock (by omega) (by decide) canK source' in src)
old108=re.search(r'^theorem actual_one_zero_small_impossible\b([\s\S]*?):= by',donor,re.M).group(1)
check('accepted108 complete required guards',all(x in compact(old108) for x in ['(ht:0<t)','(hL:4≤L)','(hu:u≤8)','Canonical(orbit196t)dL','wordPrefix(columnSumdL)3=[1,0,u]']))
plan=json.loads((W/'inputs/repair/dependency_plan.json').read_bytes());prior=json.loads((W/'inputs/original/dependency_plan.json').read_bytes());base=json.loads((W/'inputs/original/reference/base140.json').read_bytes())
check('selected import statements',re.findall(r'^import (.+)$',src,re.M)==plan['imports']==['Lean','P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext'])
check('all original provider records retained',plan['providers']==prior['providers'])
check('original topological order retained',plan['topological_order']==prior['topological_order'])
check('125 providers126 P196 nodes',len(plan['providers'])==plan['provider_count']==125 and plan['p196_graph_nodes']==126)
check('standard roots exact',plan['standard_roots']==['Lean','Std'])
for n,r in plan['providers'].items():check('complete accepted metadata '+n,r==base['providers'][n])
seen=set();ordered=[];active=set();roots=set()
def visit(n):
 if not n.startswith('P196.'):
  roots.add(n);return
 if n in seen:return
 assert n not in active,('cycle',n)
 active.add(n)
 for i in plan['providers'][n]['imports']:visit(i)
 active.remove(n);seen.add(n);ordered.append(n)
for i in plan['imports']:visit(i)
check('exact transitive provider set',seen==set(plan['providers']))
order=plan['topological_order'];pos={n:i for i,n in enumerate(order)}
check('complete topological members',set(order)==seen and len(order)==125)
check('all dependency edges precede users',all(pos[i]<pos[n] for n,r in plan['providers'].items() for i in r['imports'] if i.startswith('P196.')))
check('computed standard roots',sorted(roots)==['Lean','Std'])
assessments=json.loads((W/'mathematical_assessments.json').read_bytes())
result={'schema':'p196.root-independent-full1670-source-review.v1','status':'PASS_SOURCE_REVIEW_PENDING_ROOT_NATIVE' if all(x['passed'] for x in checks) else 'SOURCE_REVIEW_FAILED','reviewer':'/root','candidate_author':'/root/issue_frontier','candidate_authorship':False,'prior_participation':'Root authored accepted BSixNineThirdImprovement, cited only as a reference for the private-name API mechanism. The1670 mathematical argument and source were authored by Frontier. Prior accepted helper results receive no new credit.','source':pin(W/'selected_source.lean'),'audit':pin(W/'selected_audit.lean'),'original_map':pin(W/'original_map.json'),'repair_map':pin(W/'repair_map.json'),'complete_payloads_checked':44,'executed_static_checks':{'passed':sum(x['passed'] for x in checks),'failed':sum(not x['passed'] for x in checks)},'checks':checks,'mathematical_assessments':assessments,'mathematical_assessment_count':len(assessments),'new_findings':[],'resolved_original_finding':pin(W/'initial_finding.json'),'public_full_types':5,'axiom_endpoints':ends,'provider_count':125,'p196_graph_nodes':126,'native_actions':0,'accepted_dependency_builds':0,'accepted_dependency_replays':0,'status_boundary':'All five complete source statements reviewed; no native acceptance, object production, or global P196 resolution is claimed.'}
(W/'review.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'status':result['status'],'checks':result['executed_static_checks'],'assessments':len(assessments),'failed':[x['name'] for x in checks if not x['passed']],'report':pin(W/'review.json')}))
raise SystemExit(bool(result['executed_static_checks']['failed']))
