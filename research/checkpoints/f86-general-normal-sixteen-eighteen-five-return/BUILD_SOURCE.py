from pathlib import Path
import hashlib,json,re
B=Path(__file__).resolve().parent
P=Path('/workspace/scratch/cap-normal-sixteen-eighteen-return-successor-0002')
M='NormalSixteenEighteenFiveReturn';E='same_u26_nine_one_nine_eighteen_five_return';G='five_with_fourteen_next_support'
parent=(P/'NormalSixteenEighteenReturnSuccessor.lean').read_text();parent_audit=(P/'NormalSixteenEighteenReturnSuccessorAudit.lean').read_text()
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
gp,cp,_=interface(parent,'same_u26_nine_one_nine_eighteen_return_successor');ga,ca,_=interface(parent_audit,'literal_same_u26_nine_one_nine_eighteen_return_successor');assert gp==ga and len(names(gp))==51
prefix=parent[:parent.index('private theorem row_bit')].replace('import NormalSixteenZeroNextNineExclusion','import NormalSixteenEighteenReturnSuccessor').replace('namespace P196.Research.NormalSixteenEighteenReturnSuccessor','namespace P196.Research.'+M)
prefix+='open P196.Research.NormalSixteenEighteenReturnSuccessor\n\n'
pieces=[];copies=[]
for n in ['row_bit','row_high','row_low','row_ng','row_grow','bit_cases','eighteen_return_low_carries']:
 t=span(parent,n);pieces.append(t);copies.append(dict(name=n,supplier_commit='5021d665daf086cb73daa95794d054ba75fc9562',supplier='NormalSixteenEighteenReturnSuccessor',span=fp(t)))
helpers=(B/'NEW_HELPERS.lean.txt').read_text();proof=(B/'PUBLIC_PROOF.lean.txt').read_text()
appendix='''(Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 →
      U 36 = 18 ∧ T U L 36 = 17 ∧ R U L 36 = 14 ∧ Q U L 36 = 9 ∧
      P 36 = 9 ∧ Matched A V 36 4 ∧ 38 ≤ V ∧ 40 ≤ L ∧
      carry P 37 = 0 ∧ carry P (W - 36) = 1 ∧ carry P (W - 37) = 1 ∧
      carry U 37 = 1 ∧ carry (T U L) 37 = 1 ∧ carry (R U L) 37 = 1 ∧
      carry U (L - 37) = 0 ∧ carry (T U L) (L - 37) = 0 ∧ carry (R U L) (L - 37) = 0 ∧
      carry (Q U L) 36 = 0 ∧ carry (Q U L) 37 = 0 ∧
      nextColumns (Q U L) L 36 = 14 + carry (Q U L) (L - 36) ∧
      carry (nextColumns (Q U L) L) 36 = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 36 = 0 ∧
      carry (nextColumns (Q U L) L) ((L + 1) - 36) = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - 36) = 1 ∧
      ¬ P196.Research.FutureNineFrame.Frame (Q U L) L 36)'''
frame='''(Q U L 36 = 9 ∧ carry (Q U L) 36 = 0 ∧ carry (Q U L) (L - 36) = 1 ∧
      nextColumns (Q U L) L 36 = 9 ∧ carry (nextColumns (Q U L) L) 36 = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 36 = 0)'''
substitutions=[('Matched A V 36 4','(A 36 = 4 + 9 * carry A (V - 36) ∧ carry A 37 = carry A (V - 36))'),('P196.Research.FutureNineFrame.Frame (Q U L) L 36',frame)]
literal=appendix
for x,y in substitutions:literal=literal.replace(x,y)
source=prefix+''.join(pieces)+helpers+'theorem '+E+'\n    '+' '.join(gp)+' :\n    ('+cp+') ∧\n    '+appendix+' := by\n'+proof+'\n#print axioms '+G+'\n#print axioms '+E+'\nend P196.Research.'+M+'\n'
gg,cg,_=interface(source,G)
ap=prefix.replace('import NormalSixteenEighteenReturnSuccessor','import '+M).replace('namespace P196.Research.'+M,'namespace P196.Research.'+M+'Audit')
audit=ap+'theorem literal_'+G+'\n    '+' '.join(gg)+' :\n    '+cg+' :=\n  P196.Research.'+M+'.'+G+' '+' '.join(names(gg))+'\n\n'
audit+='theorem literal_'+E+'\n    '+' '.join(ga)+' :\n    ('+ca+') ∧\n    '+literal+' :=\n  P196.Research.'+M+'.'+E+' '+' '.join(names(gp))+'\n\n#print axioms literal_'+G+'\n#print axioms literal_'+E+'\nend P196.Research.'+M+'Audit\n'
for n,t in [(M+'.lean',source),(M+'Audit.lean',audit)]:assert not (B/n).exists();(B/n).write_text(t)
(B/'EXACT_PRIVATE_COPIES.json').write_text(json.dumps(copies,indent=2)+'\n')
(B/'PARENT_BOUNDARY_BINDING.json').write_text(json.dumps(dict(schema=1,parent_commit='5021d665daf086cb73daa95794d054ba75fc9562',parent_readback='ee791c1e3a23c1de735a4d4d43437785fbd930ea',source=fp(parent),audit=fp(parent_audit),arguments=names(gp),whole_parent_source_conclusion=cp,whole_parent_literal_conclusion=ca,appendix=appendix,literal_appendix=literal,literal_substitutions=substitutions,generic_arguments=names(gg),generic_source_type=' '.join(gg)+' :\n'+cg),indent=2)+'\n')
deps=json.loads((P/'INPUT_OBJECT_BINDINGS.json').read_text());deps[str(P/'NormalSixteenEighteenReturnSuccessor.olean')]='f47bf399767ab3a86412b59e51c9a7851b2341abaec60919a66ee9e2158b1f9a';(B/'INPUT_OBJECT_BINDINGS.json').write_text(json.dumps(deps,indent=2)+'\n')
(B/'PREEXECUTION.json').write_text(json.dumps(dict(schema=1,status='READY_NEW_COMPONENT_ONLY',source=fp(source),audit=fp(audit),dependencies=len(deps),actual_arguments=51,generic_arguments=len(names(gg)),new_actual_public_assumptions=[],whole_original196_chain_compiled=False,old_stage_reruns=0,finite_enumeration_runs=0,scope='Under the retained Q34=18,Q35=5 history, SAME future rows restrict Q36 to9or18 and the actual U/T/R carries force18/17/14/9. SAME ancestor output then gives P36=9,Matched A36base4 and V>=38,L>=40. Q35=0 and the full prior conclusion remain retained. The future frame at36 is explicitly not the standard B=9 frame.',strict_room='The new generic requires i+1<L. Its actual application at35 uses the already derived L>=39. V>=38,L>=40 follow from SAME matched terminal exclusion, not a new hypothesis.',cpu_selection='Prefer CPU2 when in the actual allowed affinity set; exactly one CPU; same60CPUwall/8GiB/64MiB limits.'),indent=2)+'\n')
driver=(P/'verify_three_stages.py').read_text().replace("module='NormalSixteenEighteenReturnSuccessor'","module='"+M+"'").replace("endpoint='same_u26_nine_one_nine_eighteen_return_successor'","endpoint='"+E+"'").replace('for name in [endpoint]:',"for name in ['"+G+"',endpoint]:")
(B/'verify_three_stages.py').write_text(driver)
print(json.dumps(dict(source=fp(source),audit=fp(audit),actual_arguments=51,generic_arguments=len(names(gg)),dependencies=len(deps),exact_copies=len(copies),declarations=len(re.findall(r'(?m)^(?:private )?(?:theorem|def) ',source)))))
