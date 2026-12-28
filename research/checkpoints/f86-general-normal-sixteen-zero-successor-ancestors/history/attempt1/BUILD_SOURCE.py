from pathlib import Path
import hashlib,json,re
B=Path(__file__).resolve().parent
P=Path('/workspace/scratch/cap-normal-sixteen-zero-return-recurrence-0001')
A=Path('/workspace/scratch/cap-normal-sixteen-next-ancestor-0002')
F=Path('/workspace/scratch/cap-normal-sixteen-eighteen-future-support-0002')
M='NormalSixteenZeroSuccessorAncestors'
E='same_u26_nine_one_nine_zero_successor_ancestors'
parent=(P/'NormalSixteenZeroReturnRecurrence.lean').read_text()
parent_audit=(P/'NormalSixteenZeroReturnRecurrenceAudit.lean').read_text()
ancestor=(A/'NormalSixteenNextAncestor.lean').read_text()
future=(F/'NormalSixteenEighteenFutureSupport.lean').read_text()
def fp(s):
 b=s.encode() if isinstance(s,str) else s
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def span(s,n):
 ms=list(re.finditer(r'(?m)^(?:private )?(?:theorem|def) (\w+)',s))
 for i,m in enumerate(ms):
  if m.group(1)==n:return s[m.start():ms[i+1].start() if i+1<len(ms) else s.find('#print axioms',m.start()) if '#print axioms' in s[m.start():] else len(s)]
 raise ValueError(n)
def interface(s,n):
 h=span(s,n).split(':=',1)[0].rstrip();i=h.index('(');groups=[]
 while i<len(h):
  if h[i]==':':return groups,h[i+1:].strip(),h
  if h[i]!='(':i+=1;continue
  begin=i;i+=1;depth=1
  while depth:depth+=(h[i]=='(')-(h[i]==')');i+=1
  groups.append(h[begin:i])
 raise ValueError('interface')
def names(groups):return [n for g in groups for n in g[1:g.index(':')].split()]
gp,cp,_=interface(parent,'same_u26_nine_one_nine_zero_return_recurrence')
ga,ca,_=interface(parent_audit,'literal_same_u26_nine_one_nine_zero_return_recurrence')
assert gp==ga and len(names(gp))==51
prefix=parent[:parent.index('private theorem row_bit')]
prefix=prefix.replace('import NormalSixteenZeroFutureReturn','import NormalSixteenZeroReturnRecurrence').replace('namespace P196.Research.NormalSixteenZeroReturnRecurrence','namespace P196.Research.'+M)
prefix+='open P196.Research.NormalSixteenZeroReturnRecurrence\n\n'
pieces=[];copies=[]
for supplier,commit,nameset,text in [
 ('NormalSixteenZeroReturnRecurrence','1bc66dbd24de1786078fa4eefc3528d72f3249b1',['row_bit','row_high','row_low','row_ng','row_grow'],parent),
 ('NormalSixteenNextAncestor','92d4934d1c07a1324915a5ec3f834efde9fcb23b',['self_matched_back_zero','add_ten_small_mod','small_base_next_bounds'],ancestor),
 ('NormalSixteenEighteenFutureSupport','46981b757278e5ff93c91e85c31f596ea9ebc63e',['bit_cases'],future)]:
 for n in nameset:
  t=span(text,n);pieces.append(t);copies.append(dict(name=n,supplier_commit=commit,supplier=supplier,span=fp(t)))
helpers=(B/'NEW_HELPERS.lean.txt').read_text();proof=(B/'PUBLIC_PROOF.lean.txt').read_text()
ports=span(helpers,'AncestorReturnPorts').split(':=',1)[1].strip()
frame=span(parent,'ZeroReturnFrame').split(':=',1)[1].strip()
def expand_variables(body,sub):
 return '('+re.sub(r'\b('+'|'.join(sub)+r')\b',lambda m:sub[m.group()],body)+')'
appendix='''(Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      AncestorReturnPorts (U 34) (Q U L 34) (U 35) (P 35) (A 34) ∧
      Matched A V 35 (P 35 - A 34) ∧
      37 ≤ V ∧ 39 ≤ L ∧ carry P 36 = 0 ∧ carry P (W - 35) = 0 ∧
      (Q U L 35 = 0 →
        (Q U L 36 = 9 → Q U L 37 = 0 ∨ (5 ≤ Q U L 37 ∧ Q U L 37 ≤ 8)) ∧
        (Q U L 36 = 18 → Q U L 37 = 0 ∨ (5 ≤ Q U L 37 ∧ Q U L 37 ≤ 9) ∨
          (14 ≤ Q U L 37 ∧ Q U L 37 ≤ 17)) ∧
        (Q U L 37 = 0 → ZeroReturnFrame (Q U L) L 38)))'''
substitutions=[
 ('AncestorReturnPorts (U 34) (Q U L 34) (U 35) (P 35) (A 34)',expand_variables(ports,{'u0':'(U 34)','q0':'(Q U L 34)','u':'(U 35)','p':'(P 35)','base':'(A 34)'})),
 ('Matched A V 35 (P 35 - A 34)','(A 35 = (P 35 - A 34) + 9 * carry A (V - 35) ∧ carry A 36 = carry A (V - 35))'),
 ('ZeroReturnFrame (Q U L) L 38',expand_variables(frame,{'q':'(Q U L)','i':'38'}))]
literal_appendix=appendix
for old,new in substitutions:literal_appendix=literal_appendix.replace(old,new)
source=prefix+''.join(pieces)+helpers+'theorem '+E+'\n    '+' '.join(gp)+' :\n    ('+cp+') ∧\n    '+appendix+' := by\n'+proof
source+='#print axioms '+E+'\nend P196.Research.'+M+'\n'
audit_prefix=prefix.replace('import NormalSixteenZeroReturnRecurrence','import '+M).replace('namespace P196.Research.'+M,'namespace P196.Research.'+M+'Audit')
audit=audit_prefix+'theorem literal_'+E+'\n    '+' '.join(ga)+' :\n    ('+ca+') ∧\n    '+literal_appendix+' :=\n  P196.Research.'+M+'.'+E+' '+' '.join(names(gp))+'\n\n'
audit+='#print axioms literal_'+E+'\nend P196.Research.'+M+'Audit\n'
for n,t in [(M+'.lean',source),(M+'Audit.lean',audit)]:
 assert not (B/n).exists();(B/n).write_text(t)
(B/'EXACT_PRIVATE_COPIES.json').write_text(json.dumps(copies,indent=2)+'\n')
(B/'PARENT_BOUNDARY_BINDING.json').write_text(json.dumps(dict(schema=1,parent_commit='1bc66dbd24de1786078fa4eefc3528d72f3249b1',parent_readback='76a5135188112487776bc99d417d4e83b871ab91',source=fp(parent),audit=fp(parent_audit),arguments=names(gp),whole_parent_source_conclusion=cp,whole_parent_literal_conclusion=ca,appendix=appendix,literal_appendix=literal_appendix,new_ports_definition=ports,literal_substitutions=substitutions,ancestor_source=fp(ancestor),future_source=fp(future)),indent=2)+'\n')
dep=json.loads((P/'INPUT_OBJECT_BINDINGS.json').read_text());dep[str(P/'NormalSixteenZeroReturnRecurrence.olean')]='5242c56b3eb7d4f2a30944e5f64eecc65c6adf529375018024f3c8539f0028a5'
(B/'INPUT_OBJECT_BINDINGS.json').write_text(json.dumps(dep,indent=2)+'\n')
(B/'PREEXECUTION.json').write_text(json.dumps(dict(schema=1,status='READY_NEW_COMPONENT_ONLY',source=fp(source),audit=fp(audit),dependencies=len(dep),actual_arguments=51,new_actual_public_assumptions=[],old_stage_reruns=0,whole_original196_chain_compiled=False,finite_enumeration_runs=1,finite_enumeration=fp((B/'CURRENT_ENUMERATION.json').read_bytes()),scope='Owned normal Q16/U29nine branch. Two of five Q34 rows are excluded, four exact U35/P35/base35 ports remain. SAME ancestor transfer yields V>=37/L>=39 and permits the checked zero-return recurrence at36. Q34=18 remains. No realizability or indefinite iteration is asserted.',stage_metrics='Each new stage records separate child user/system CPU deltas and monotonic/Unix launch, wait, timeout-cleanup timestamps; old reports remain unchanged.'),indent=2)+'\n')
print(json.dumps(dict(source=fp(source),audit=fp(audit),actual_arguments=51,dependencies=len(dep),exact_private_copies=len(copies),declarations=len(re.findall(r'(?m)^(?:private )?(?:theorem|def) ',source)))))
