from pathlib import Path
import json,re,hashlib

B=Path(__file__).resolve().parent
P=Path('/workspace/scratch/cap-normal-sixteen-eighteen-five-exclusion-0001')
O=Path('/workspace/scratch/cap-normal-sixteen-lower-wrap-successor-0002')
M='NormalSixteenTwelveMatchedReturn'
E='same_u26_nine_one_nine_twelve_returns_matched'
parent=(P/'NormalSixteenEighteenFiveExclusion.lean').read_text()
parent_audit=(P/'NormalSixteenEighteenFiveExclusionAudit.lean').read_text()
old=(O/'NormalSixteenLowerWrapSuccessor.lean').read_text()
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
  begin=i;i+=1;depth=1
  while depth:depth+=(h[i]=='(')-(h[i]==')');i+=1
  groups.append(h[begin:i])
 raise ValueError('interface')
gp,cp,_=interface(parent,'same_u26_nine_one_nine_eighteen_excludes_five')
ga,ca,_=interface(parent_audit,'literal_same_u26_nine_one_nine_eighteen_excludes_five')
assert gp==ga
args=[n for g in gp for n in g[1:g.index(':')].split()]
assert len(args)==51
prefix=parent[:parent.index('private theorem row_bit')]
prefix=prefix.replace('import NormalSixteenEighteenFutureSupport','import NormalSixteenEighteenFiveExclusion').replace('namespace P196.Research.NormalSixteenEighteenFiveExclusion','namespace P196.Research.'+M)
prefix+='open P196.Research.NormalSixteenEighteenFiveExclusion\n\n'
copies=[];pieces=[]
for n in ['row_bit','row_high','row_low','row_ng','row_grow']:
 t=span(parent,n);pieces.append(t);copies.append(dict(name=n,supplier_commit='6e4b2fdc9a7cf042c0351600e133b8e9ef570cfd',supplier='NormalSixteenEighteenFiveExclusion',span=fp(t)))
for n in ['lower_mismatch_scalar','successor_polarity_support']:
 t=span(old,n);pieces.append(t);copies.append(dict(name=n,supplier_commit='366a333c9a8dfec8e3758ccd39ec591064d694cf',supplier='NormalSixteenLowerWrapSuccessor',span=fp(t)))
helpers=(B/'NEW_HELPERS.lean.txt').read_text()
proof=(B/'PUBLIC_PROOF.lean.txt').read_text()
appendix='''(Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      (U 34 = 4 ∨ U 34 = 5 ∨ U 34 = 6 ∨ U 34 = 9) ∧
      A 34 + 3 = U 34 ∧ P 34 = A 34 + 10 ∧ Matched A V 34 (A 34) ∧
      36 ≤ V ∧ 38 ≤ L ∧ carry U 34 = 1 ∧ carry (T U L) 34 = 0 ∧
      carry (R U L) 34 = 1 ∧ carry P (W - 34) = 1 ∧ carry A 35 = 0 ∧ carry P 35 = 1)'''
literal_appendix=appendix.replace('Matched A V 34 (A 34)','(A 34 = A 34 + 9 * carry A (V - 34) ∧ carry A 35 = carry A (V - 34))')
head='theorem '+E+'\n    '+' '.join(gp)+' :\n    ('+cp+') ∧\n    '+appendix+' := by\n'
source=prefix+''.join(pieces)+helpers+head+proof+'#print axioms '+E+'\nend P196.Research.'+M+'\n'
audit_prefix=prefix.replace('import NormalSixteenEighteenFiveExclusion','import '+M).replace('namespace P196.Research.'+M,'namespace P196.Research.'+M+'Audit')
audit=audit_prefix+'theorem literal_'+E+'\n    '+' '.join(ga)+' :\n    ('+ca+') ∧\n    '+literal_appendix+' :=\n  P196.Research.'+M+'.'+E+' '+' '.join(args)+'\n\n#print axioms literal_'+E+'\nend P196.Research.'+M+'Audit\n'
for n,t in [(M+'.lean',source),(M+'Audit.lean',audit)]:
 assert not (B/n).exists();(B/n).write_text(t)
(B/'EXACT_PRIVATE_COPIES.json').write_text(json.dumps(copies,indent=2)+'\n')
(B/'PARENT_BOUNDARY_BINDING.json').write_text(json.dumps(dict(schema=1,parent_commit='6e4b2fdc9a7cf042c0351600e133b8e9ef570cfd',parent_readback='51d9e9d63c338a7fdaa55e46240e90c44883f0fe',source=fp(parent),audit=fp(parent_audit),arguments=args,whole_parent_source_conclusion=cp,whole_parent_literal_conclusion=ca,appendix=appendix,literal_appendix=literal_appendix),indent=2)+'\n')
dep=json.loads((P/'INPUT_OBJECT_BINDINGS.json').read_text());dep[str(P/'NormalSixteenEighteenFiveExclusion.olean')]='e357741ff7779d0a61a92c99f2d026367f1b30b61bae0932fe4cef36161eedf6'
(B/'INPUT_OBJECT_BINDINGS.json').write_text(json.dumps(dep,indent=2)+'\n')
driver=(P/'verify_three_stages.py').read_text().replace('NormalSixteenEighteenFiveExclusion',M).replace('same_u26_nine_one_nine_eighteen_excludes_five',E)
(B/'verify_three_stages.py').write_text(driver)
(B/'PREEXECUTION.json').write_text(json.dumps(dict(schema=1,status='READY_NEW_COMPONENT_ONLY',source=fp(source),audit=fp(audit),dependencies=len(dep),actual_arguments=51,new_public_assumptions=[],old_stage_reruns=0,whole_original196_chain_compiled=False,finite_enumeration_runs=0,scope='Owned normal Q16 / U29nine branch; use the SAME lower-wrap A33=9/P33=2 to derive the next matched ancestor and its terminal room, using two exact already-checked arithmetic copies.'),indent=2)+'\n')
print(json.dumps(dict(source=fp(source),audit=fp(audit),actual_arguments=len(args),dependencies=len(dep),new_private=1,exact_private_copies=len(copies))))
