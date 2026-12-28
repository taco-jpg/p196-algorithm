from pathlib import Path
import hashlib,json,re
B=Path(__file__).resolve().parent
P=Path('/workspace/scratch/cap-normal-sixteen-five-next-ports-0001')
M='NormalSixteenFiveUpperFour';E='same_u26_nine_one_nine_five_upper_four';G='nine_with_next_carry_one_support'
parent=(P/'NormalSixteenFiveNextPorts.lean').read_text()
parent_audit=(P/'NormalSixteenFiveNextPortsAudit.lean').read_text()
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
def names(gs):return [n for g in gs for n in g[1:g.index(':')].split()]
gp,cp,_=interface(parent,'same_u26_nine_one_nine_five_next_ports')
ga,ca,_=interface(parent_audit,'literal_same_u26_nine_one_nine_five_next_ports')
assert gp==ga and len(names(gp))==51
prefix=parent[:parent.index('private theorem row_bit')].replace('import NormalSixteenEighteenFiveReturn','import NormalSixteenFiveNextPorts').replace('namespace P196.Research.NormalSixteenFiveNextPorts','namespace P196.Research.'+M)
prefix+='open P196.Research.NormalSixteenFiveNextPorts\n\n'
pieces=[];copies=[]
for n in ['row_bit','row_high','row_low','row_ng','row_grow','bit_cases','bounded_eighteen_cases','nine_cut_scalar']:
 s=span(parent,n);pieces.append(s);copies.append(dict(name=n,supplier_commit='e81bdd8c2abd5573ad7b4d4cb32066c69d6e089d',supplier='NormalSixteenFiveNextPorts',span=fp(s)))
helpers=(B/'NEW_HELPERS.lean.txt').read_text();proof=(B/'PUBLIC_PROOF.lean.txt').read_text()
appendix='''(Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 →
      (Q U L 37 = 9 →
        (Q U L 38 = 9 ∨ Q U L 38 = 10 ∨ Q U L 38 = 11 ∨
          Q U L 38 = 14 ∨ Q U L 38 = 15 ∨ Q U L 38 = 16) ∧
        carry (nextColumns (Q U L) L) 38 = 1 ∧
        (Q U L 38 = 9 → carry (Q U L) (L - 38) = 1 ∧
          nextColumns (Q U L) L 38 = 9 ∧
          carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 38 =
            1 - carry (nextColumns (Q U L) L) ((L + 1) - 39) ∧
          (carry (nextColumns (Q U L) L) ((L + 1) - 39) = 1 →
            P196.Research.FutureNineFrame.Frame (Q U L) L 38))) ∧
      (U 37 = 4 →
        P 37 = 14 ∧ U 38 = 4 ∧ T U L 38 = 9 ∧ R U L 38 = 9 ∧ Q U L 38 = 9 ∧
        carry U 38 = 0 ∧ carry (T U L) 38 = 1 ∧ carry (R U L) 38 = 1 ∧
        carry U (L - 39) = 1 ∧ carry (T U L) (L - 39) = 0 ∧
        carry (R U L) (L - 39) = 0 ∧ P 38 = 9 ∧ A 38 = 9 ∧ carry A 39 = 0 ∧
        carry A (V - 38) = 1 ∧ carry A (V - 39) = 1 ∧ carry P 39 = 1 ∧
        carry P (W - 38) = 0 ∧ carry P (W - 39) = 0 ∧ 40 ≤ V ∧ 42 ≤ L ∧
        U 39 = (P 39 + 1) % 10 + 9 ∧ 9 ≤ U 39))'''
literal=appendix.replace('P196.Research.FutureNineFrame.Frame (Q U L) L 38','''(Q U L 38 = 9 ∧ carry (Q U L) 38 = 0 ∧ carry (Q U L) (L - 38) = 1 ∧
            nextColumns (Q U L) L 38 = 9 ∧ carry (nextColumns (Q U L) L) 38 = 1 ∧
            carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 38 = 0)''')
assert literal!=appendix
source=prefix+''.join(pieces)+helpers+'theorem '+E+'\n    '+' '.join(gp)+' :\n    ('+cp+') ∧\n    '+appendix+' := by\n  have current := same_u26_nine_one_nine_five_next_ports\n    '+' '.join(names(gp))+'\n'+proof+'\n#print axioms '+G+'\n#print axioms '+E+'\nend P196.Research.'+M+'\n'
gg,cg,_=interface(source,G)
generic_literal=cg.replace('P196.Research.FutureNineFrame.Frame q L (i + 1)','''(q (i + 1) = 9 ∧ carry q (i + 1) = 0 ∧ carry q (L - (i + 1)) = 1 ∧
        nextColumns q L (i + 1) = 9 ∧ carry (nextColumns q L) (i + 1) = 1 ∧
        carry (nextColumns (nextColumns q L) (L + 1)) (i + 1) = 0)''')
assert generic_literal!=cg
ap=prefix.replace('import NormalSixteenFiveNextPorts','import '+M).replace('namespace P196.Research.'+M,'namespace P196.Research.'+M+'Audit')
audit=ap+'theorem literal_'+G+'\n    '+' '.join(gg)+' :\n    '+generic_literal+' :=\n  P196.Research.'+M+'.'+G+' '+' '.join(names(gg))+'\n\n'
audit+='theorem literal_'+E+'\n    '+' '.join(ga)+' :\n    ('+ca+') ∧\n    '+literal+' :=\n  P196.Research.'+M+'.'+E+' '+' '.join(names(gp))+'\n\n#print axioms literal_'+G+'\n#print axioms literal_'+E+'\nend P196.Research.'+M+'Audit\n'
for n,t in [(M+'.lean',source),(M+'Audit.lean',audit)]:assert not (B/n).exists();(B/n).write_text(t)
(B/'EXACT_PRIVATE_COPIES.json').write_text(json.dumps(copies,indent=2)+'\n')
(B/'PARENT_BOUNDARY_BINDING.json').write_text(json.dumps(dict(schema=1,parent_commit='e81bdd8c2abd5573ad7b4d4cb32066c69d6e089d',parent_readback='22d1669e1f6a3cf4eee9349d5a6b7aff4819da56',source=fp(parent),audit=fp(parent_audit),arguments=names(gp),whole_parent_source_conclusion=cp,whole_parent_literal_conclusion=ca,appendix=appendix,literal_appendix=literal,generic_arguments=names(gg),generic_source_conclusion=cg,generic_literal_conclusion=generic_literal),indent=2)+'\n')
deps=json.loads((P/'INPUT_OBJECT_BINDINGS.json').read_text());deps[str(P/'NormalSixteenFiveNextPorts.olean')]='57d30e6cbead7c6e6d85aa1b0397509072ab520bf3e2fa71f06dab80b93b5c0e'
(B/'INPUT_OBJECT_BINDINGS.json').write_text(json.dumps(deps,indent=2)+'\n')
(B/'PREEXECUTION.json').write_text(json.dumps(dict(schema=1,status='READY_NEW_COMPONENT_ONLY',source=fp(source),audit=fp(audit),dependencies=len(deps),actual_arguments=51,generic_arguments=len(names(gg)),new_actual_public_assumptions=[],whole_original196_chain_compiled=False,old_stage_reruns=0,scope='Refine the retained Q35=5 history. The actual Q37=9 branch supplies a nonstandard low-C-one future transition. The U37=4 upper wrap forces row38=4/9/9/9, SAME P38=A38=9 with lowA39=0, and derives V>=40,L>=42.',supplier_applicability='The retained UpperMismatchOneSuccessor requires a different StateFrame (U=1). FutureNineFourTransition requires lowR=0 and highR=1; current row38 has lowR=1 and highR=0. Neither is applied or reproved.',strict_room='Generic i+1<L is supplied at37 by inherited L>=41. Every actual A/P row38 and row39 equation uses inherited or newly derived room. V>=40 follows from actual lowA39=0 versus carry A V=1 at the only boundary V=39.',cpu_selection='Prefer CPU2 when actually allowed; exactly oneCPU/60CPUwall/8GiB/64MiB.'),indent=2)+'\n')
driver=(P/'verify_three_stages.py').read_text().replace("module='NormalSixteenFiveNextPorts'","module='"+M+"'").replace("endpoint='same_u26_nine_one_nine_five_next_ports'","endpoint='"+E+"'").replace('nine_after_five_next_support',G)
assert "module='"+M+"'" in driver
(B/'verify_three_stages.py').write_text(driver)
print(json.dumps(dict(source=fp(source),audit=fp(audit),actual_arguments=51,generic_arguments=len(names(gg)),dependencies=len(deps),exact_copies=len(copies),declarations=len(re.findall(r'(?m)^(?:private )?(?:theorem|def) ',source)))))
