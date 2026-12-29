#!/usr/bin/env python3
"""Independent source/API review. No Lean invocation or object-byte access."""
from pathlib import Path
import hashlib, json, re
HERE=Path(__file__).resolve().parent
S=Path('/workspace/library-files/p196-root109-two-fourteen-twelve-six-source-5c8c105226cc')
B=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc')
OLD=B/'root105-six-two-one-native-v1/input/providers.json'
RAM=Path('/dev/shm/p196-5c8c-root107-621-ram-v2/sources')
PRIV=Path('/workspace/library-files/p196-root94-runtime-recovery-5c8c105226cc/official/lean-4.19.0-linux/src/lean/Lean/PrivateName.lean')
MODULE='P196.Direct196Overflow.BTwoFourteenTwelveSixReturn'
NS='Direct196Overflow.BTwoFourteenTwelveSixReturn'
checks=[]
def pin(b):
 if isinstance(b,str):b=b.encode()
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def need(n,v,d=None):
 r=dict(id=n,passed=bool(v))
 if d is not None:r['detail']=d
 checks.append(r)
 if not v:raise AssertionError(n)
def exact(b,p,n):
 a=pin(b);need(n,all(a[k]==p[k] for k in a),dict(expected={k:p[k] for k in a},actual=a));return a
def dump(n,v):(HERE/n).write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n')
def clean(s):
 out=[];i=0;depth=0;quoted=False
 while i<len(s):
  if depth:
   if s.startswith('/-',i):depth+=1;i+=2
   elif s.startswith('-/',i):depth-=1;i+=2
   else:
    if s[i]=='\n':out.append('\n')
    i+=1
  elif quoted:
   out.append(s[i])
   if s[i]=='\\' and i+1<len(s):out.append(s[i+1]);i+=2
   else:
    if s[i]=='"':quoted=False
    i+=1
  elif s.startswith('/-',i):depth=1;out.append(' ');i+=2
  elif s.startswith('--',i):
   j=s.find('\n',i);i=len(s) if j<0 else j
  else:
   out.append(s[i])
   if s[i]=='"':quoted=True
   i+=1
 if depth:raise AssertionError('Unclosed comment')
 return ''.join(out)
def imports(s):return [x for l in re.findall(r'(?m)^\s*import\s+([^\n]+)',clean(s)) for x in l.split()]
def decls(s):
 ms=list(re.finditer(r'(?m)^(?P<private>private\s+)?(?P<kind>theorem|def|structure|abbrev)\s+(?P<name>\w+)',s))
 return {m['name']:dict(kind=m['kind'],private=bool(m['private']),text=s[m.start():ms[i+1].start() if i+1<len(ms) else len(s)].rstrip(),start_line=s[:m.start()].count('\n')+1) for i,m in enumerate(ms)}
def main():
 planb=(S/'dependency_plan.json').read_bytes();P=json.loads(planb);T=P['target']
 sb=(S/'BTwoFourteenTwelveSixReturn.lean').read_bytes();ab=(S/'BTwoFourteenTwelveSixReturn.full2.audit.lean').read_bytes();src=sb.decode();audit=ab.decode()
 exact(sb,T['source'],'candidate.source');exact(ab,T['audit'],'candidate.audit')
 need('candidate.frozen_pins',(pin(sb)['git_blob'],pin(ab)['git_blob'],pin(planb)['git_blob'])==('7dd73de081bf608591a00154b26892dc5bf5a8b7','be15980f1ab0cdb9995fd16726e2fe9e930eecc7','704170e1c925a21a7b540ae89b34d42c52c742fe'))
 packet=[]
 for r in json.loads((S/'publication_rows.json').read_text()):
  b=Path(r['path']).read_bytes();exact(b,r,'packet.'+r['relative_path']);packet.append(dict(relative_path=r['relative_path'],**pin(b)))
 need('packet.eight',len(packet)==8)
 originb=Path(P['provider_table_origin']['path']).read_bytes();exact(originb,P['provider_table_origin'],'provider_origin');origin=json.loads(originb)
 oldb=OLD.read_bytes();old=json.loads(oldb)
 need('old124.pin',pin(oldb)['git_blob']=='78ea1351b97ce7611f4d3d843a64c1040b101294')
 need('providers.whole_origin_literal',P['providers']==origin['providers'])
 need('providers.whole_old124_literal',P['providers']==old['providers'])
 need('providers.counts',len(P['providers'])==124==P['accepted_provider_count'] and P['pending_provider_count']==0)
 bodies={};rows={};graph={}
 for m,r in sorted(P['providers'].items()):
  p=Path(r['source']['path'])
  if not p.exists():p=RAM/(m.replace('.','/')+'.lean')
  b=p.read_bytes();a=exact(b,r['source'],'source.'+m);body=b.decode();im=imports(body)
  need('imports.'+m,im==r['imports'],im);need('qualification.'+m,r==old['providers'][m])
  bodies[m]=body;graph[m]=im;rows[m]=dict(read_path=str(p),**a,actual_imports=im,object_metadata=r['object'],authority=r['authority'],object_bytes_read=False)
 graph[MODULE]=imports(src)
 need('target.imports',graph[MODULE]==T['imports']==['Lean','P196.Direct196Overflow.BTenEighteenZeroNineReturn'])
 need('audit.import',imports(audit)==[MODULE]);need('graph.whole',graph==P['graph'])
 seen=set();visiting=set();order=[];external=set()
 def visit(m):
  if m in ('Lean','Std'):external.add(m);return
  if m in seen:return
  need('graph.acyclic.'+m,m not in visiting);need('graph.present.'+m,m in graph);visiting.add(m)
  for d in graph[m]:visit(d)
  visiting.remove(m);seen.add(m);order.append(m)
 visit(MODULE)
 need('graph.minimal',seen==set(P['providers'])|{MODULE});need('graph.nodes',len(seen)==125==P['node_count'])
 need('graph.topological',order==P['topological_order']);need('graph.runtime',external==set(P['standard_runtime_roots'])=={'Lean','Std'})
 need('graph.no_pending_consumers',not any('FiveNineFiveFourteenSelected' in x or 'SixTwoOneObstruction' in x for x in seen))
 need('authority.349_reproduction',P['providers']['P196.Direct196Overflow.BThreeFourNineReturn']['authority']['kind']=='same_bytes_original_authority_plus_labeled_reproduction')
 need('authority.1018_core_only',P['providers']['P196.Direct196Overflow.BTenEighteenZeroNineReturn']['authority']['original_status']=='ONE_ACCEPTED_TARGET_SNAPSHOT')
 ds=decls(src);names=['previous_one_seven_six_three','previous_two_fourteen_twelve_six'];defs=['OneSevenSixThreeEarlierAt','TwoFourteenTwelveSixEarlierAt']
 need('public.theorems',[n for n,d in ds.items() if d['kind']=='theorem' and not d['private']]==names)
 need('public.predicates',[n for n,d in ds.items() if d['kind']=='def' and not d['private']]==defs)
 need('private.only_target_mode',[n for n,d in ds.items() if d['private']]==['mode_two_fourteen_twelve_six'])
 declared=json.loads((S/'public_contracts.json').read_text());contracts=dict(headers={},predicate_bodies={},predicate_signatures={})
 for name in names:
  h=ds[name]['text'].split(':= by',1)[0].removeprefix('theorem '+name).rstrip();contracts['headers'][name]=h
  need('audit.full_header.'+name,audit.count('example'+h+' :=\n  '+name+' t n d can head')==1)
  need('contract.header.'+name,h==declared['full_public_headers'][name])
  need('public.no_extra_guards.'+name,re.findall(r'\((\w+)\s*:',h)==['d','can','head'])
 for name in defs:
  text=ds[name]['text'];sig='def '+name+' (t n : Nat) (d : Nat → Nat) : Prop :=\n';need('predicate.signature.'+name,text.startswith(sig));body=text[len(sig):].rstrip()
  contracts['predicate_bodies'][name]=body;contracts['predicate_signatures'][name]='Nat → Nat → (Nat → Nat) → Prop';mark=name+' t n d = (\n'
  need('audit.body_unique.'+name,audit.count(mark)==1);need('audit.whole_body.'+name,audit.split(mark,1)[1].split(') := rfl',1)[0]==body)
  need('contract.body.'+name,body==declared['complete_predicate_bodies'][name]);need('audit.signature.'+name,audit.count('#check ('+name+' : Nat → Nat → (Nat → Nat) → Prop)')==1)
 endpoints=[NS+'.'+n for n in names+defs]
 need('source.endpoint_order',re.findall(r'(?m)^#print axioms (\S+)',src)==endpoints)
 need('audit.endpoint_order',re.findall(r'(?m)^#print axioms (\S+)',audit)==endpoints==T['axiom_endpoints'])
 need('audit.counts',(T['full_theorem_assertions'],T['definition_signatures'],T['definition_body_assertions'])==(2,2,2) and audit.count(') := rfl')==2)
 need('source.no_holes',not re.search(r'\b(sorry|admit|axiom|unsafe)\b',clean(src).replace('#print axioms','')))
 need('source.no_by_contra',not re.search(r'\bby_contra\b',clean(src)))
 for opt in ['set_option autoImplicit false','set_option Elab.async false','set_option maxHeartbeats 1000000']:need('option.'+opt,opt in src and opt in audit)
 from review_math import review_math
 supplier,scalar=review_math(src,audit,bodies,contracts,P,PRIV,decls,pin,need)
 dump('supplier_contracts.json',supplier);dump('scalar_checks.json',scalar);dump('contracts.json',contracts)
 dump('source_graph.json',dict(plan=pin(planb),original_table=pin(originb),old124_authority=pin(oldb),providers=rows,actual_graph=graph,topological_order=order,node_count=len(seen),external_runtime_roots=sorted(external),P196_provider_edges=sum(sum(x.startswith('P196.') for x in v) for m,v in graph.items() if m!=MODULE),provider_object_byte_reads=0,provider_native_actions=0))
 dump('input_manifest.json',dict(source_packet_payloads=packet,candidate_source=pin(sb),candidate_audit=pin(ab),candidate_plan=pin(planb),old124_inventory=dict(path=str(OLD),**pin(oldb)),provider_table_origin=P['provider_table_origin'],read_only=True,candidate_edits=0,native_actions=0,accepted_provider_replays=0))
 dump('checks.json',dict(schema='p196.independent214126.checks.v1',passed=len(checks),failed=0,checks=checks))
 print(json.dumps(dict(passed=len(checks),failed=0,providers=124,nodes=125,scalar_patterns=len(scalar['growing_solutions']),source=pin(sb),audit=pin(ab)),indent=2))
if __name__=='__main__':main()
