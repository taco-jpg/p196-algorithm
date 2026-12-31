#!/usr/bin/env python3
"""Pure retained-source composition checks. Does not invoke Lean/checker."""
from pathlib import Path
import json,re
from prepare_packet import W,NS,MODULE,SOURCE,AUDIT,THEOREMS,DEFS,pin,load,decl,imports,np
checks=[]
def check(name,value,evidence=None):
 checks.append({'name':name,'pass':bool(value),'evidence':evidence})
 if not value:raise AssertionError(name)
def dump(n,v):(W/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
s=SOURCE.read_text();a=AUDIT.read_text();plan=load(W/'dependency_plan.json')
parents={k:load(W/('references/'+k+'.plan.json')) for k in ['1763','1060','10150']}
expected={
 '1763.source.lean':'7dd73de081bf608591a00154b26892dc5bf5a8b7',
 '1763.audit.lean':'be15980f1ab0cdb9995fd16726e2fe9e930eecc7',
 '1763.plan.json':'704170e1c925a21a7b540ae89b34d42c52c742fe',
 '1763.map.json':'29b298f3c8800902637450bfc4099121fff0f486',
 '1060.source.lean':'a77d695024e20bc4f8150b196027a4db12b19e22',
 '1060.audit.lean':'80d94c202a41191dffc4f04ce24cd538fa79d5d6',
 '1060.plan.json':'cac1f8d0e0bd4cdad79690c055df10a0a5673d65',
 '1060.map.json':'e61f69127f7c92aca61d1e36a49aee8a44af0554',
 '10150.source.lean':'84e795f844560c4a20881f6337787d6c19d6d458',
 '10150.audit.lean':'e725e6cf97fd529864fa5f4dd348400e43339bda',
 '10150.plan.json':'9c26e4d33364e6bac6c926b457ce0699dbc08c39',
 '10150.map.json':'b5d80c795f3569af155acd556d836cb8fe6153b7'}
for n,h in expected.items():check('exact frozen parent '+n,pin(W/'references'/n)['git_blob']==h,pin(W/'references'/n))
check('candidate source pin',pin(SOURCE)==plan['target']['source'])
check('candidate audit pin',pin(AUDIT)==plan['target']['audit'])
check('all140 accepted rows literal',plan['accepted_providers']==parents['1060']['providers'])
check('three pending parents retained',len(plan['pending_providers'])==3)
for label,p in parents.items():
 target=p['target'];r=plan['pending_providers'][target['module']]
 check('whole pending target retained '+label,r['original_target']==target)
 check('pending status explicit '+label,r['status']=='SOURCE_ONLY_NATIVE_PENDING_AT_COMPOSITION_FREEZE')
 check('parent actual source imports '+label,imports((W/('references/'+label+'.source.lean')).read_text())==r['imports'])
 check('parent exact full audit '+label,pin(W/('references/'+label+'.audit.lean'))==r['audit'])
 rows=p.get('providers',p.get('accepted_providers'))
 for m,row in rows.items():
  actual=plan['accepted_providers'][m]
  check('accepted overlap '+label+' '+m,all(np(row[k])==np(actual[k]) for k in ['source','object']) and row['imports']==actual['imports'])
graph={};order=[];standard=set()
def visit(m):
 if m in graph:return
 if m in ['Lean','Std']:standard.add(m);return
 graph[m]=imports(s) if m==MODULE else plan['pending_providers'][m]['imports'] if m in plan['pending_providers'] else plan['accepted_providers'][m]['imports']
 for dep in graph[m]:visit(dep)
 order.append(m)
visit(MODULE)
check('exact minimal144 graph',graph==plan['graph'] and order==plan['topological_order'] and len(graph)==144)
check('no unused graph nodes',set(graph)==set(plan['accepted_providers'])|set(plan['pending_providers'])|{MODULE})
check('Lean Std qualification',sorted(standard)==plan['standard_runtime_roots']==['Lean','Std'])
check('no old authority upgraded',plan['accepted_providers']['P196.Actual196BandP1TerminalHistories']==parents['1060']['providers']['P196.Actual196BandP1TerminalHistories'])
check('all action counters zero',all(plan[k]==0 for k in ['native_actions','accepted_proof_replays','raw_object_reads','restoration_actions','original_transition_queries']))
public=re.findall(r'^(theorem|def) (\w+)',s,re.M)
check('four public theorems two definitions',sorted(public)==sorted([('theorem',x) for x in THEOREMS]+[('def',x) for x in DEFS]))
check('no private helper or scalar proof','private theorem' not in s and 'macro ' not in s)
check('no fresh row selection','previous_columns' not in s and 'actual_nongrowing_four_relation' not in s)
check('no admissions',not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide)\b',re.sub(r'/\-![\s\S]*?\-/','',s)))
check('no bare by_contra','by_contra' not in s)
check('root-qualified parent open','open _root_.Direct196Overflow.BTwoFourteenTwelveSixReturn\n' in s)
check('source imports exactly parents',set(imports(s))==set(plan['pending_providers']))
check('audit import only candidate',imports(a)==[MODULE])
contracts=load(W/'public_contracts.json')
for r in contracts['theorems']:
 name=r['name'].split('.')[-1]
 check('whole theorem source '+name,r['complete_declaration']==decl(s,name))
 check('full theorem audit '+name,r['header'].replace('theorem '+name,'example',1) in a)
 check('theorem no new width/time binders '+name,not re.search(r'\((?:room|clock|wide|positive)\b',r['header']))
 check('source print '+name,'#print axioms '+r['name'] in s)
 check('audit print '+name,'#print axioms '+r['name'] in a)
inverses=load(W/'definition_inverse.json')['inverses']
parent=(W/'references/1763.source.lean').read_text()
for inv in inverses:
 old=decl(parent,inv['old_name']).rstrip().split(':=',1)[1]
 new=decl(s,inv['new_name']).rstrip().split(':=',1)[1]
 check('old complete predicate literal '+inv['old_name'],old==inv['old_rhs'])
 check('selected complete predicate literal '+inv['new_name'],new==inv['selected_rhs'])
 check('full inverse '+inv['new_name'],inv['inverse_rhs']==old and inv['literal_inverse'])
 check('entire original existential body present '+inv['new_name'],inv['literal_existential_body'] in new)
 check('entire original pre-existential prefix '+inv['new_name'],new.startswith(inv['literal_prefix']))
 check('literal full rfl audit '+inv['new_name'],inv['new_name']+' t n d = (\n'+new.strip()+') := rfl' in a)
 check('typed definition '+inv['new_name'],'#check ('+inv['new_name']+' : Nat → Nat → (Nat → Nat) → Prop)' in a)
 check('definition prints '+inv['new_name'],'#print axioms '+NS+'.'+inv['new_name'] in s and '#print axioms '+NS+'.'+inv['new_name'] in a)
one=decl(s,THEOREMS[0]);two=decl(s,THEOREMS[2]);p=decl(s,DEFS[0]);q=decl(s,DEFS[1])
check('one old whole body retained','have kept := body' in one and 'f,kept' in one)
check('one bit order consumed','ba,bc,' in one and 'have b0 : b=0 := by omega' in one)
check('same1060 source exactly once',one.count('BTenSixZeroFourthReturn.previous_ten_six_zero_three_or_twelve')==1 and '(t-1) R c r cbit canR lowHead' in one)
check('same10150 source exactly once',one.count('BTenFifteenZeroFourth.actual_ten_fifteen_zero_three_family_impossible')==1 and '(t-1) R c r cbit canR highZero' in one)
check('full1060 return not projected to head only','TenSixZeroThreeEarlierAt (t-1) R r)' in p and 'fun _ => deeper' in one)
check('000 and111 explicit','((a=0 ∧ b=0 ∧ c=0) ∨ (a=1 ∧ b=1 ∧ c=1))' in p)
check('a=b=c explicit',') ∧ a=b ∧ b=c ∧' in p)
check('final reflected bit retained','(R a b c f : Nat)' in p and 'carry (columnSum r R) (R-4)=f' in p)
check('outer original nested history retained','OneSevenSixThreeEarlierAt (t-1) R r' in q)
check('outer selected same r R','OneSevenSixThreeSelectedAt (t-1) R r' in q and 'refine_one_seven_six_three_history (t-1) R r inner' in two)
check('outer refines supplied inner without reselection','previous_one_seven_six_three' not in two and '_raw,inner' in two)
check('outer keeps entire body','have kept := body' in two and 'r,R,kept,selected' in two)
check('each actual wrapper calls original once',decl(s,THEOREMS[1]).count('BTwoFourteenTwelveSixReturn.previous_one_seven_six_three')==1 and decl(s,THEOREMS[3]).count('BTwoFourteenTwelveSixReturn.previous_two_fourteen_twelve_six')==1)
uses=load(W/'used_parent_declarations.json')
for key,r in uses.items():
 label,name=key.split('.',1);text=(W/('references/'+label+'.source.lean')).read_text()
 check('whole public supplier '+key,decl(text,name)==r['complete_declaration'] and not r['complete_declaration'].startswith('private '))
 check('supplier status pending '+key,r['status']=='SOURCE_ONLY_NATIVE_PENDING_AT_FREEZE')
coord=load(W/'references/coordination.after.json')
check('owned505 coordination only',coord['id']==8195182063 and 'Same-witness1763 selection' in coord['body'])
dump('author_checks.json',{'status':'PASS_SOURCE_ONLY_AUTHOR_CHECKS_PENDING_INDEPENDENT_PEER_AND_NATIVE',
 'passed':sum(c['pass'] for c in checks),'failed':sum(not c['pass'] for c in checks),'check_count':len(checks),
 'checks':checks,'native_actions':0,'accepted_proof_replays':0,'source_author_is_independent_reviewer':False})
print(json.dumps({'passed':len(checks),'failed':0,'theorems':4,'predicates':2,'accepted_providers':140,'pending_parents':3,'nodes':144}))
