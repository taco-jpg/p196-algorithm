from pathlib import Path
import hashlib,json,re
B=Path(__file__).resolve().parent
P=Path('/workspace/scratch/cap-normal-sixteen-zero-return-successor-0002')
F=Path('/workspace/scratch/audit-complementary-future-nine-eighteen-nine-0001')
X=Path('/workspace/scratch/cap-normal-sixteen-eighteen-nine-exclusion-0002')
M='NormalSixteenZeroNextNineExclusion';E='same_u26_nine_one_nine_zero_next_excludes_nine';G='eighteen_nine_with_high_B_forces_eighteen'
parent=(P/'NormalSixteenZeroSuccessorAncestors.lean').read_text();parent_audit=(P/'NormalSixteenZeroSuccessorAncestorsAudit.lean').read_text()
future=(F/'ComplementaryFutureNineEighteenNine.lean').read_text();exclusion=(X/'NormalSixteenEighteenNineExclusion.lean').read_text()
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
gp,cp,_=interface(parent,'same_u26_nine_one_nine_zero_successor_ancestors');ga,ca,_=interface(parent_audit,'literal_same_u26_nine_one_nine_zero_successor_ancestors');assert gp==ga and len(names(gp))==51
prefix=parent[:parent.index('private theorem row_bit')].replace('import NormalSixteenZeroReturnRecurrence','import NormalSixteenZeroSuccessorAncestors').replace('namespace P196.Research.NormalSixteenZeroSuccessorAncestors','namespace P196.Research.'+M)
prefix+='open P196.Research.NormalSixteenZeroSuccessorAncestors\n\n'
pieces=[];copies=[]
for supplier,commit,nn,text in [
 ('NormalSixteenZeroSuccessorAncestors','7df3fd4c9f3607f8a0ee1aa2a4b43e5378456a4d',['row_bit','row_high','row_low','row_ng','row_grow'],parent),
 ('ComplementaryFutureNineEighteenNine','70b215a6e9cbea71716d1f46552d29d154a1203d',['bit_cases','eighteen_high','nine_high_one','eighteen_growth_forces_one','finite_eighteen','last_eighteen'],future),
 ('NormalSixteenEighteenNineExclusion','4148902a127bd38ade971a74198f8e6ec0eeb33f',['high_one_zero_low_not_eighteen'],exclusion)]:
 for n in nn:
  t=span(text,n);pieces.append(t);copies.append(dict(name=n,supplier_commit=commit,supplier=supplier,span=fp(t)))
helpers=(B/'NEW_HELPERS.lean.txt').read_text();proof=(B/'PUBLIC_PROOF.lean.txt').read_text()
ports=span(helpers,'EighteenReturnNextRows').split(':=',1)[1].strip()
appendix='''(Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 35 ≠ 9 ∧ U 35 ≠ 9 ∧
      (Q U L 34 = 18 → U 35 = 12 ∧ P 35 = 8 ∧ Matched A V 35 5 ∧
        EighteenReturnNextRows (T U L 35) (R U L 35) (Q U L 35)
          (carry U (L - 36)) (carry (T U L) (L - 36)) (carry (R U L) (L - 36))))'''
application='EighteenReturnNextRows (T U L 35) (R U L 35) (Q U L 35)\n          (carry U (L - 36)) (carry (T U L) (L - 36)) (carry (R U L) (L - 36))'
sub={'t':'(T U L 35)','r':'(R U L 35)','q':'(Q U L 35)','a':'(carry U (L - 36))','b':'(carry (T U L) (L - 36))','c':'(carry (R U L) (L - 36))'}
exp='('+re.sub(r'\b(t|r|q|a|b|c)\b',lambda m:sub[m.group()],ports)+')'
substitutions=[(application,exp),('Matched A V 35 5','(A 35 = 5 + 9 * carry A (V - 35) ∧ carry A 36 = carry A (V - 35))')]
literal=appendix
for x,y in substitutions:literal=literal.replace(x,y)
source=prefix+''.join(pieces)+helpers+'theorem '+E+'\n    '+' '.join(gp)+' :\n    ('+cp+') ∧\n    '+appendix+' := by\n'+proof+'\n#print axioms '+G+'\n#print axioms '+E+'\nend P196.Research.'+M+'\n'
gg,cg,hg=interface(source,G);assert len(names(gg))==10
ap=prefix.replace('import NormalSixteenZeroSuccessorAncestors','import '+M).replace('namespace P196.Research.'+M,'namespace P196.Research.'+M+'Audit')
audit=ap+'theorem literal_'+G+'\n    '+' '.join(gg)+' :\n    '+cg+' :=\n  P196.Research.'+M+'.'+G+' '+' '.join(names(gg))+'\n\n'
audit+='theorem literal_'+E+'\n    '+' '.join(ga)+' :\n    ('+ca+') ∧\n    '+literal+' :=\n  P196.Research.'+M+'.'+E+' '+' '.join(names(gp))+'\n\n#print axioms literal_'+G+'\n#print axioms literal_'+E+'\nend P196.Research.'+M+'Audit\n'
for n,t in [(M+'.lean',source),(M+'Audit.lean',audit)]:assert not (B/n).exists();(B/n).write_text(t)
(B/'EXACT_PRIVATE_COPIES.json').write_text(json.dumps(copies,indent=2)+'\n')
(B/'PARENT_BOUNDARY_BINDING.json').write_text(json.dumps(dict(schema=1,parent_commit='7df3fd4c9f3607f8a0ee1aa2a4b43e5378456a4d',parent_readback='6ab1c5276ff905b7e4b57fffe8a49d9d40ece2da',source=fp(parent),audit=fp(parent_audit),arguments=names(gp),whole_parent_source_conclusion=cp,whole_parent_literal_conclusion=ca,appendix=appendix,literal_appendix=literal,new_ports_definition=ports,literal_substitutions=substitutions,generic_interfaces=[dict(endpoint=G,source_header=hg,source_binders=gg,literal_binders=gg,source_conclusion=cg,literal_conclusion=cg,argument_count=10,argument_names=names(gg))],future_source=fp(future),exclusion_source=fp(exclusion)),indent=2)+'\n')
dep=json.loads((P/'INPUT_OBJECT_BINDINGS.json').read_text());dep[str(P/'NormalSixteenZeroSuccessorAncestors.olean')]='bebc10363e76c76474150d583d323af4e288ddaa73a055be53c6302c6cd1a1d5';(B/'INPUT_OBJECT_BINDINGS.json').write_text(json.dumps(dep,indent=2)+'\n')
(B/'PREEXECUTION.json').write_text(json.dumps(dict(schema=1,status='READY_NEW_COMPONENT_ONLY',source=fp(source),audit=fp(audit),dependencies=len(dep),generic_arguments=10,actual_arguments=51,new_actual_public_assumptions=[],old_stage_reruns=0,whole_original196_chain_compiled=False,finite_enumeration_runs=0,scope='The current ZeroReturnFrame reflected B cut forces q(i+2)=18 after q(i)=18,q(i+1)=9. Apply at34 and the SAME R36 zero-low/high-one obstruction to exclude Q35=9 and U35=9. Under retained Q34=18 only two U35=12 rows remain. Physical36<L follows from current L>=39.',cpu_selection='Prefer CPU2 if in actual allowed affinity; otherwise the smallest allowed CPU. Exactly one CPU; measured selection recorded by wrapper.'),indent=2)+'\n')
(B/'EXISTING_SUPPLIER_APPLICABILITY.json').write_text(json.dumps(dict(schema=1,checked_future_supplier='70b215a6e9cbea71716d1f46552d29d154a1203d',existing_public='future_nine_eighteen_nine_forces_eighteen',existing_public_guard='Requires an earlier q=9/lowq=1/B=0 row followed by18,9. Those extra antecedents are not asserted at current34.',reuse='Six exact private arithmetic declarations are copied; the new generic statement isolates only the actual high-B requirement for18,9.',complementary_nine_step='Its b=1 public guard requires B_i=(9+1)%10=0. The current Q35=9 candidate has B35=9, so that public frame is not applied.',old_scalar_or_stage_reruns=0),indent=2)+'\n')
print(json.dumps(dict(source=fp(source),audit=fp(audit),generic_arguments=10,actual_arguments=51,dependencies=len(dep),exact_copies=len(copies),declarations=len(re.findall(r'(?m)^(?:private )?(?:theorem|def) ',source)))))
