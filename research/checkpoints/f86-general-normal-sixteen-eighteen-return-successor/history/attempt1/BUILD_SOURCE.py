from pathlib import Path
import hashlib,json,re
B=Path(__file__).resolve().parent
P=Path('/workspace/scratch/cap-normal-sixteen-zero-next-nine-exclusion-0001')
M='NormalSixteenEighteenReturnSuccessor';E='same_u26_nine_one_nine_eighteen_return_successor'
parent=(P/'NormalSixteenZeroNextNineExclusion.lean').read_text();parent_audit=(P/'NormalSixteenZeroNextNineExclusionAudit.lean').read_text()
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
gp,cp,_=interface(parent,'same_u26_nine_one_nine_zero_next_excludes_nine');ga,ca,_=interface(parent_audit,'literal_same_u26_nine_one_nine_zero_next_excludes_nine');assert gp==ga and len(names(gp))==51
prefix=parent[:parent.index('private theorem row_bit')].replace('import NormalSixteenZeroSuccessorAncestors','import NormalSixteenZeroNextNineExclusion').replace('namespace P196.Research.NormalSixteenZeroNextNineExclusion','namespace P196.Research.'+M)
prefix+='open P196.Research.NormalSixteenZeroNextNineExclusion\n\n'
pieces=[];copies=[]
for n in ['row_bit','row_high','row_low','row_ng','row_grow','bit_cases']:
 t=span(parent,n);pieces.append(t);copies.append(dict(name=n,supplier_commit='71fb91a49956eca4e56f4383d4b455332116e0c1',supplier='NormalSixteenZeroNextNineExclusion',span=fp(t)))
helpers=(B/'NEW_HELPERS.lean.txt').read_text();proof=(B/'PUBLIC_PROOF.lean.txt').read_text()
appendix='''(Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 → Q U L 34 = 18 →
      4 ≤ P 36 ∧ P 36 ≤ 15 ∧ 9 ≤ U 36 ∧ U 36 ≤ 18 ∧
      (Q U L 35 = 0 →
        U 36 = 9 ∧ T U L 36 = 9 ∧ R U L 36 = 9 ∧ Q U L 36 = 9 ∧
        P 36 = 10 ∧ Matched A V 36 5 ∧ 38 ≤ V ∧ 40 ≤ L ∧
        carry P 37 = 1 ∧ carry P (W - 36) = 1 ∧
        carry U 37 = 1 ∧ carry (T U L) 37 = 0 ∧ carry (R U L) 37 = 1 ∧
        carry U (L - 37) = 0 ∧ carry (T U L) (L - 37) = 1 ∧
        carry (R U L) (L - 37) = 0) ∧
      (Q U L 35 = 5 → 14 ≤ U 36))'''
substitutions=[('Matched A V 36 5','(A 36 = 5 + 9 * carry A (V - 36) ∧ carry A 37 = carry A (V - 36))')]
literal=appendix
for x,y in substitutions:literal=literal.replace(x,y)
source=prefix+''.join(pieces)+helpers+'theorem '+E+'\n    '+' '.join(gp)+' :\n    ('+cp+') ∧\n    '+appendix+' := by\n'+proof+'\n#print axioms '+E+'\nend P196.Research.'+M+'\n'
ap=prefix.replace('import NormalSixteenZeroNextNineExclusion','import '+M).replace('namespace P196.Research.'+M,'namespace P196.Research.'+M+'Audit')
audit=ap+'theorem literal_'+E+'\n    '+' '.join(ga)+' :\n    ('+ca+') ∧\n    '+literal+' :=\n  P196.Research.'+M+'.'+E+' '+' '.join(names(gp))+'\n\n#print axioms literal_'+E+'\nend P196.Research.'+M+'Audit\n'
for n,t in [(M+'.lean',source),(M+'Audit.lean',audit)]:assert not (B/n).exists();(B/n).write_text(t)
(B/'EXACT_PRIVATE_COPIES.json').write_text(json.dumps(copies,indent=2)+'\n')
(B/'PARENT_BOUNDARY_BINDING.json').write_text(json.dumps(dict(schema=1,parent_commit='71fb91a49956eca4e56f4383d4b455332116e0c1',parent_readback='8d078ebae14123f584a679013cf71ff74644c13d',source=fp(parent),audit=fp(parent_audit),arguments=names(gp),whole_parent_source_conclusion=cp,whole_parent_literal_conclusion=ca,appendix=appendix,literal_appendix=literal,literal_substitutions=substitutions),indent=2)+'\n')
dep=json.loads((P/'INPUT_OBJECT_BINDINGS.json').read_text());dep[str(P/'NormalSixteenZeroNextNineExclusion.olean')]='dfa1159657e0284563e722630182e993f634d7aed2bf936ee58fea963a40f0f0';(B/'INPUT_OBJECT_BINDINGS.json').write_text(json.dumps(dep,indent=2)+'\n')
(B/'PREEXECUTION.json').write_text(json.dumps(dict(schema=1,status='READY_NEW_COMPONENT_ONLY',source=fp(source),audit=fp(audit),dependencies=len(dep),actual_arguments=51,new_actual_public_assumptions=[],old_stage_reruns=0,whole_original196_chain_compiled=False,finite_enumeration_runs=0,scope='Under the retained Q34=18 history, SAME Matched A35 base5 and P35=8 give4<=P36<=15 and9<=U36<=18. Q35=0 forces P36=10 and all four current columns9; SAME matched transfer plus terminal exclusion derives V>=38,L>=40. Q35=5 is retained with U36>=14.',cpu_selection='Prefer CPU2 if in actual allowed affinity; otherwise smallest allowed CPU; exactly one CPU.'),indent=2)+'\n')
driver=(P/'verify_three_stages.py').read_text().replace("module='NormalSixteenZeroNextNineExclusion'","module='"+M+"'").replace("endpoint='same_u26_nine_one_nine_zero_next_excludes_nine'","endpoint='"+E+"'").replace("for name in ['eighteen_nine_with_high_B_forces_eighteen',endpoint]:","for name in [endpoint]:")
(B/'verify_three_stages.py').write_text(driver)
print(json.dumps(dict(source=fp(source),audit=fp(audit),actual_arguments=51,dependencies=len(dep),exact_copies=len(copies),declarations=len(re.findall(r'(?m)^(?:private )?(?:theorem|def) ',source)))))
