#!/usr/bin/env python3
"""Pure full-audit and dependency-plan construction; no proof invocation."""
from pathlib import Path
import hashlib,json,re
W=Path(__file__).resolve().parent
NS='Direct196Overflow.BOneSevenSixThreeSelectedReturn';MODULE='P196.'+NS
SOURCE=W/'BOneSevenSixThreeSelectedReturn.lean';AUDIT=W/'BOneSevenSixThreeSelectedReturn.full4.audit.lean'
THEOREMS=['refine_one_seven_six_three_history','previous_one_seven_six_three_selected',
 'refine_two_fourteen_twelve_six_history','previous_two_fourteen_twelve_six_selected']
DEFS=['OneSevenSixThreeSelectedAt','TwoFourteenTwelveSixSelectedAt']
def pin(p):
 b=Path(p).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def load(p):return json.loads(Path(p).read_text())
def dump(n,v):(W/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
def decl(s,n):
 m=re.search(r'^(?:private )?(?:theorem|def) '+re.escape(n)+r'\b',s,re.M);assert m,n
 z=re.search(r'^(?:private )?(?:theorem|def|macro) |^end |^#print',s[m.end():],re.M)
 return s[m.start():m.end()+z.start() if z else len(s)].rstrip()+'\n'
def imports(s):return re.findall(r'^import\s+(\S+)',s,re.M)
def np(p):return {k:p[k] for k in ['bytes','sha256','git_blob']}
s=SOURCE.read_text();pre=s[s.index('namespace '):s.index('def OneSevenSixThreeSelectedAt')]
audit='import '+MODULE+'\n'+pre
contracts=[]
for name in THEOREMS:
 d=decl(s,name);h=d.split(':=',1)[0].rstrip()
 args='t n d history' if name.startswith('refine') else 't n d can head'
 audit+=h.replace('theorem '+name,'example',1)+' :=\n  '+name+' '+args+'\n\n'
 contracts.append({'name':NS+'.'+name,'header':h,'complete_declaration':d})
definitions=[]
for name in DEFS:
 d=decl(s,name);h,rhs=d.split(':=',1);rhs=rhs.strip()
 audit+='#check ('+name+' : Nat → Nat → (Nat → Nat) → Prop)\n'
 audit+='example (t n : Nat) (d : Nat → Nat) :\n    '+name+' t n d = (\n'+rhs+') := rfl\n\n'
 definitions.append({'name':NS+'.'+name,'header':h.rstrip(),'expanded_body':rhs,'complete_declaration':d})
audit+='end '+NS+'\n\n'+''.join('#print axioms '+NS+'.'+x+'\n' for x in THEOREMS+DEFS)
AUDIT.write_text(audit)
dump('public_contracts.json',{'theorems':contracts,'definitions':definitions})
parents={k:load(W/('references/'+k+'.plan.json')) for k in ['1763','1060','10150']}
base=parents['1060']['providers'];overlaps=[];pending={}
for label,p in parents.items():
 rows=p.get('providers',p.get('accepted_providers'))
 for m,row in rows.items():
  a=base[m]
  same=all(np(row[k])==np(a[k]) for k in ['source','object']) and row['imports']==a['imports']
  assert same,m
  overlaps.append({'parent':label,'module':m,'exact_source_object_import_tuple':same,'whole_row_literal':row==a})
 target=p['target'];module=target['module']
 source=pin(W/('references/'+label+'.source.lean'));au=pin(W/('references/'+label+'.audit.lean'))
 assert source==np(target['source']),label
 assert au==np(target['audit']),label
 actual_imports=imports((W/('references/'+label+'.source.lean')).read_text())
 assert actual_imports==target['imports'],label
 pending[module]={'module':module,'status':'SOURCE_ONLY_NATIVE_PENDING_AT_COMPOSITION_FREEZE',
  'source':source,'audit':au,'imports':actual_imports,
  'reference_source_path':'references/'+label+'.source.lean','reference_audit_path':'references/'+label+'.audit.lean',
  'original_target':target,'original_plan':pin(W/('references/'+label+'.plan.json')),
  'original_map':pin(W/('references/'+label+'.map.json'))}
graph={};order=[];external=set()
def visit(m):
 if m in graph:return
 if m in ['Lean','Std']:external.add(m);return
 deps=imports(s) if m==MODULE else pending[m]['imports'] if m in pending else base[m]['imports']
 graph[m]=deps
 for child in deps:visit(child)
 order.append(m)
visit(MODULE)
assert set(graph)==set(base)|set(pending)|{MODULE}
assert (len(base),len(pending),len(graph))==(140,3,144)
target={'module':MODULE,'source':pin(SOURCE),'audit':pin(AUDIT),'imports':imports(s),
 'source_path':SOURCE.name,'audit_path':AUDIT.name,'status':'SOURCE_ONLY_UNCOMPILED',
 'theorem_endpoints':[NS+'.'+x for x in THEOREMS],'definition_endpoints':[NS+'.'+x for x in DEFS],
 'full_theorem_count':4,'definition_count':2}
dump('dependency_plan.json',{'schema':'p196.1763-selected-composition.source-plan.v1',
 'status':'SOURCE_ONLY_UNCOMPILED_PENDING_THREE_PARENTS','accepted_providers':base,
 'pending_providers':pending,'target':target,'graph':graph,'topological_order':order,
 'accepted_provider_count':140,'pending_provider_count':3,'node_count':144,
 'standard_runtime_roots':sorted(external),'original_accepted_rows_literal_from':pin(W/'references/1060.plan.json'),
 'parent_plan_overlaps':overlaps,
 'qualification':'All140 accepted rows are literal to the1060 plan, including original three-gate CP162 qualifications. All three new parent modules remain separately source-only pending. Complete original target records/maps/plans are retained. No proof or object is replayed.',
 'native_actions':0,'accepted_proof_replays':0,'raw_object_reads':0,'restoration_actions':0,'original_transition_queries':0})
used={}
uses={'1763':['OneSevenSixThreeEarlierAt','TwoFourteenTwelveSixEarlierAt','previous_one_seven_six_three','previous_two_fourteen_twelve_six'],
 '1060':['TenSixZeroThreeEarlierAt','previous_ten_six_zero_three_or_twelve'],
 '10150':['actual_ten_fifteen_zero_three_family_impossible']}
for label,names in uses.items():
 text=(W/('references/'+label+'.source.lean')).read_text()
 for name in names:used[label+'.'+name]={'parent':parents[label]['target']['module'],
  'source':pin(W/('references/'+label+'.source.lean')),'status':'SOURCE_ONLY_NATIVE_PENDING_AT_FREEZE',
  'complete_declaration':decl(text,name),'new_credit':0}
dump('used_parent_declarations.json',used)
print(json.dumps({'source':pin(SOURCE),'audit':pin(AUDIT),'plan':pin(W/'dependency_plan.json'),
 'accepted':140,'pending':3,'nodes':144,'full_theorems':4,'predicate_bodies':2}))
