from pathlib import Path
import hashlib,json,re
B=Path(__file__).resolve().parent
P=Path('/workspace/scratch/cap-normal-sixteen-eighteen-five-return-0002')
M='NormalSixteenFiveNextPorts';E='same_u26_nine_one_nine_five_next_ports';G='nine_after_five_next_support'
parent=(P/'NormalSixteenEighteenFiveReturn.lean').read_text()
parent_audit=(P/'NormalSixteenEighteenFiveReturnAudit.lean').read_text()
def fp(s):
 b=s.encode() if isinstance(s,str) else s
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def span(s,n):
 ms=list(re.finditer(r'(?m)^(?:private )?(?:theorem|def) (\w+)',s))
 for i,m in enumerate(ms):
  if m.group(1)==n:return s[m.start():ms[i+1].start() if i+1<len(ms) else s.index('#print axioms',m.start())]
 raise ValueError(n)
def interface(s,n):
 h=span(s,n).split(':=',1)[0].rstrip();i=h.index('(');groups=[]
 while i<len(h):
  if h[i]==':':return groups,h[i+1:].strip(),h
  if h[i]!='(':i+=1;continue
  begin=i;i+=1;d=1
  while d:d+=(h[i]=='(')-(h[i]==')');i+=1
  groups.append(h[begin:i])
 raise ValueError(n)
def names(groups):return [n for g in groups for n in g[1:g.index(':')].split()]
gp,cp,_=interface(parent,'same_u26_nine_one_nine_eighteen_five_return')
ga,ca,_=interface(parent_audit,'literal_same_u26_nine_one_nine_eighteen_five_return')
assert gp==ga and len(names(gp))==51
prefix=parent[:parent.index('private theorem row_bit')].replace('import NormalSixteenEighteenReturnSuccessor','import NormalSixteenEighteenFiveReturn').replace('namespace P196.Research.NormalSixteenEighteenFiveReturn','namespace P196.Research.'+M)
prefix+='open P196.Research.NormalSixteenEighteenFiveReturn\n\n'
pieces=[];copies=[]
for n in ['row_bit','row_high','row_low','row_ng','row_grow','bit_cases']:
 t=span(parent,n);pieces.append(t);copies.append(dict(name=n,supplier_commit='0f92c0924e10fea3c6a455529502c3a460f435f2',supplier='NormalSixteenEighteenFiveReturn',span=fp(t)))
helpers=(B/'NEW_HELPERS.lean.txt').read_text();proof=(B/'PUBLIC_PROOF.lean.txt').read_text()
appendix='''(Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 →
      FiveNextRows (U 37) (T U L 37) (R U L 37) (Q U L 37)
        (carry U (L - 38)) (carry (T U L) (L - 38)) (carry (R U L) (L - 38)) ∧
      (U 37 = 0 ∨ U 37 = 1 ∨ U 37 = 4 ∨ U 37 = 9) ∧
      (P 37 = 9 ∨ P 37 = 10 ∨ P 37 = 11 ∨ P 37 = 14) ∧
      (P 37 ≤ 11 → Matched A V 37 (P 37 - 4)) ∧
      (P 37 = 14 → A 37 = 9 ∧ carry A 38 = 0 ∧
        carry A (V - 36) = 0 ∧ carry A (V - 37) = 1 ∧ carry A (V - 38) = 1) ∧
      39 ≤ V ∧ 41 ≤ L ∧ carry P 38 = P 37 / 10 ∧
      carry (nextColumns (Q U L) L) 37 = 1 ∧
      (Q U L 37 = 9 → carry (Q U L) (L - 37) = 1 ∧
        nextColumns (Q U L) L 37 = 9 ∧
        carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 37 = 1) ∧
      ¬ P196.Research.FutureNineFrame.Frame (Q U L) L 37)'''
row_body=span(helpers,'FiveNextRows').split(':=',1)[1].strip()
row_args=['(U 37)','(T U L 37)','(R U L 37)','(Q U L 37)','(carry U (L - 38))','(carry (T U L) (L - 38))','(carry (R U L) (L - 38))']
mapping=dict(zip(['u','t','r','q','a','b','c'],row_args))
literal_rows='('+re.sub(r'\b(u|t|r|q|a|b|c)\b',lambda m:mapping[m.group()],row_body)+')'
row_application='FiveNextRows (U 37) (T U L 37) (R U L 37) (Q U L 37)\n        (carry U (L - 38)) (carry (T U L) (L - 38)) (carry (R U L) (L - 38))'
frame='''(Q U L 37 = 9 ∧ carry (Q U L) 37 = 0 ∧ carry (Q U L) (L - 37) = 1 ∧
      nextColumns (Q U L) L 37 = 9 ∧ carry (nextColumns (Q U L) L) 37 = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 37 = 0)'''
substitutions=[(row_application,literal_rows),('Matched A V 37 (P 37 - 4)','(A 37 = P 37 - 4 + 9 * carry A (V - 37) ∧ carry A 38 = carry A (V - 37))'),('P196.Research.FutureNineFrame.Frame (Q U L) L 37',frame)]
literal=appendix
for x,y in substitutions:assert literal.count(x)==1;literal=literal.replace(x,y)
intro='  have current := same_u26_nine_one_nine_eighteen_five_return\n    '+' '.join(names(gp))+'\n'
source=prefix+''.join(pieces)+helpers+'theorem '+E+'\n    '+' '.join(gp)+' :\n    ('+cp+') ∧\n    '+appendix+' := by\n'+intro+proof+'\n#print axioms '+G+'\n#print axioms '+E+'\nend P196.Research.'+M+'\n'
gg,cg,_=interface(source,G)
support_body=span(helpers,'NineFiveNextSupport').split(':=',1)[1].strip()
generic_literal=cg.replace('NineFiveNextSupport (q (i + 1))','('+re.sub(r'\bq\b','(q (i + 1))',support_body)+')')
assert generic_literal!=cg
ap=prefix.replace('import NormalSixteenEighteenFiveReturn','import '+M).replace('namespace P196.Research.'+M,'namespace P196.Research.'+M+'Audit')
audit=ap+'theorem literal_'+G+'\n    '+' '.join(gg)+' :\n    '+generic_literal+' :=\n  P196.Research.'+M+'.'+G+' '+' '.join(names(gg))+'\n\n'
audit+='theorem literal_'+E+'\n    '+' '.join(ga)+' :\n    ('+ca+') ∧\n    '+literal+' :=\n  P196.Research.'+M+'.'+E+' '+' '.join(names(gp))+'\n\n#print axioms literal_'+G+'\n#print axioms literal_'+E+'\nend P196.Research.'+M+'Audit\n'
for n,t in [(M+'.lean',source),(M+'Audit.lean',audit)]:assert not (B/n).exists();(B/n).write_text(t)
(B/'EXACT_PRIVATE_COPIES.json').write_text(json.dumps(copies,indent=2)+'\n')
(B/'PARENT_BOUNDARY_BINDING.json').write_text(json.dumps(dict(schema=1,parent_commit='0f92c0924e10fea3c6a455529502c3a460f435f2',parent_readback='b0e3e74f8546c1ec53bf1227be8fc2aa8d7aca70',source=fp(parent),audit=fp(parent_audit),arguments=names(gp),whole_parent_source_conclusion=cp,whole_parent_literal_conclusion=ca,appendix=appendix,literal_appendix=literal,literal_substitutions=substitutions,generic_arguments=names(gg),generic_source_conclusion=cg,generic_literal_conclusion=generic_literal,generic_support_definition=support_body,rows_definition=row_body),indent=2)+'\n')
deps=json.loads((P/'INPUT_OBJECT_BINDINGS.json').read_text());deps[str(P/'NormalSixteenEighteenFiveReturn.olean')]='7b3cbf40b962d22421d24a68a23567c1ce5c0630c466062a70f077858bd4b032'
(B/'INPUT_OBJECT_BINDINGS.json').write_text(json.dumps(deps,indent=2)+'\n')
(B/'PREEXECUTION.json').write_text(json.dumps(dict(schema=1,status='READY_NEW_COMPONENT_ONLY',source=fp(source),audit=fp(audit),dependencies=len(deps),actual_arguments=51,generic_arguments=len(names(gg)),new_actual_public_assumptions=[],whole_original196_chain_compiled=False,old_stage_reruns=0,finite_enumeration_runs=1,finite_enumeration_input_ports=dict(future=152,triple=152),scope='Under the retained Q34=18,Q35=5 history, SAME future rows and current triple cuts yield ten exact next rows. SAME ancestors give P37 in9/10/11/14, normal matching for9/10/11 or the explicit upper wrap14, and derive V>=39,L>=41. The entire parent remains retained.',strict_room='The generic requires i+1<L, supplied at36 by inherited L>=40. Extra V>=39 is derived from matched terminal exclusion or the actual upper-wrap lowA38=0; no new public room premise.',cpu_selection='Prefer CPU2 when actually allowed; exactly oneCPU/60CPUwall/8GiB/64MiB.'),indent=2)+'\n')
driver=(P/'verify_three_stages.py').read_text().replace("module='NormalSixteenEighteenFiveReturn'","module='"+M+"'").replace("endpoint='same_u26_nine_one_nine_eighteen_five_return'","endpoint='"+E+"'").replace('five_with_fourteen_next_support',G)
(B/'verify_three_stages.py').write_text(driver)
print(json.dumps(dict(source=fp(source),audit=fp(audit),actual_arguments=51,generic_arguments=len(names(gg)),dependencies=len(deps),exact_copies=len(copies),declarations=len(re.findall(r'(?m)^(?:private )?(?:theorem|def) ',source)))))
