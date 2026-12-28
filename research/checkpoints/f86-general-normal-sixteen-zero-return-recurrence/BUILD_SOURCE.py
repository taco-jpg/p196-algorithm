from pathlib import Path
import hashlib,json,re
B=Path(__file__).resolve().parent
P=Path('/workspace/scratch/cap-normal-sixteen-zero-future-return-0001')
O=Path('/workspace/scratch/cap-normal-sixteen-eighteen-future-support-0002')
F=Path('/workspace/scratch/uniform-future-nine-frame-0001')
M='NormalSixteenZeroReturnRecurrence'
E='same_u26_nine_one_nine_zero_return_recurrence'
GENERICS=['zero_return_frame_not_standard','zero_return_frame_next_support']
parent=(P/'NormalSixteenZeroFutureReturn.lean').read_text()
parent_audit=(P/'NormalSixteenZeroFutureReturnAudit.lean').read_text()
older=(O/'NormalSixteenEighteenFutureSupport.lean').read_text()
standard=(F/'FutureNineFrame.lean').read_text()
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
gp,cp,_=interface(parent,'same_u26_nine_one_nine_zero_future_return')
ga,ca,_=interface(parent_audit,'literal_same_u26_nine_one_nine_zero_future_return')
assert gp==ga and len(names(gp))==51
prefix=parent[:parent.index('private theorem row_bit')]
prefix=prefix.replace('import NormalSixteenTwelveMatchedReturn','import NormalSixteenZeroFutureReturn').replace('namespace P196.Research.NormalSixteenZeroFutureReturn','namespace P196.Research.'+M)
prefix+='open P196.Research.NormalSixteenZeroFutureReturn\n\n'
pieces=[];copies=[]
for n in ['row_bit','row_high','row_low','row_ng','row_grow']:
 t=span(parent,n);pieces.append(t);copies.append(dict(name=n,supplier_commit='3e27a4f576d04e4f4381d269b56fc3e857dd5136',supplier='NormalSixteenZeroFutureReturn',span=fp(t)))
for n in ['high_small_successor','growing_eighteen_support']:
 t=span(older,n);pieces.append(t);copies.append(dict(name=n,supplier_commit='46981b757278e5ff93c91e85c31f596ea9ebc63e',supplier='NormalSixteenEighteenFutureSupport',span=fp(t)))
helpers=(B/'NEW_HELPERS.lean.txt').read_text();proof=(B/'PUBLIC_PROOF.lean.txt').read_text()
frame=span(helpers,'ZeroReturnFrame').split(':=',1)[1].strip()
oldframe=span(standard,'Frame').split(':=',1)[1].strip()
def expanded(body,q,i):
 return '('+re.sub(r'\b(q|i)\b',lambda m:{'q':q,'i':i}[m.group()],body)+')'
substitutions=[
 ('ZeroReturnFrame q L (i + 2)',expanded(frame,'q','(i + 2)')),
 ('ZeroReturnFrame q L i',expanded(frame,'q','i')),
 ('P196.Research.FutureNineFrame.Frame q L i',expanded(oldframe,'q','i')),
 ('ZeroReturnFrame (Q U L) L 34',expanded(frame,'(Q U L)','34')),
 ('ZeroReturnFrame (Q U L) L 36',expanded(frame,'(Q U L)','36')),
 ('P196.Research.FutureNineFrame.Frame (Q U L) L 34',expanded(oldframe,'(Q U L)','34'))]
def expand(text):
 for a,b in substitutions:text=text.replace(a,b)
 return text
appendix='''(Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      ZeroReturnFrame (Q U L) L 34 ∧
      ¬ P196.Research.FutureNineFrame.Frame (Q U L) L 34 ∧
      (Q U L 34 = 9 → Q U L 35 = 0 ∨ (5 ≤ Q U L 35 ∧ Q U L 35 ≤ 8)) ∧
      (Q U L 34 = 18 → Q U L 35 = 0 ∨ (5 ≤ Q U L 35 ∧ Q U L 35 ≤ 9) ∨
        (14 ≤ Q U L 35 ∧ Q U L 35 ≤ 17)) ∧
      (Q U L 35 = 0 → ZeroReturnFrame (Q U L) L 36 ∧
        (Q U L 36 = 9 ∨ Q U L 36 = 18)))'''
literal_appendix=expand(appendix)
source=prefix+''.join(pieces)+helpers+'theorem '+E+'\n    '+' '.join(gp)+' :\n    ('+cp+') ∧\n    '+appendix+' := by\n'+proof
source+=''.join('#print axioms '+n+'\n' for n in GENERICS+[E])+'end P196.Research.'+M+'\n'
audit_prefix=prefix.replace('import NormalSixteenZeroFutureReturn','import '+M).replace('namespace P196.Research.'+M,'namespace P196.Research.'+M+'Audit')
audit=audit_prefix;gapi=[]
for n in GENERICS:
 gg,cg,hg=interface(source,n);agn=names(gg)
 audit+='theorem literal_'+n+'\n    '+' '.join(expand(x) for x in gg)+' :\n    '+expand(cg)+' :=\n  P196.Research.'+M+'.'+n+' '+' '.join(agn)+'\n\n'
 gapi.append(dict(endpoint=n,argument_names=agn,argument_count=len(agn),source_binders=gg,literal_binders=[expand(x) for x in gg],source_conclusion=cg,literal_conclusion=expand(cg)))
audit+='theorem literal_'+E+'\n    '+' '.join(ga)+' :\n    ('+ca+') ∧\n    '+literal_appendix+' :=\n  P196.Research.'+M+'.'+E+' '+' '.join(names(gp))+'\n\n'
audit+=''.join('#print axioms literal_'+n+'\n' for n in GENERICS+[E])+'end P196.Research.'+M+'Audit\n'
for n,t in [(M+'.lean',source),(M+'Audit.lean',audit)]:
 assert not (B/n).exists();(B/n).write_text(t)
(B/'EXACT_PRIVATE_COPIES.json').write_text(json.dumps(copies,indent=2)+'\n')
(B/'PARENT_BOUNDARY_BINDING.json').write_text(json.dumps(dict(schema=1,parent_commit='3e27a4f576d04e4f4381d269b56fc3e857dd5136',parent_readback='67043d96c7f8b0a78c1ea9cd2f8028f28138e91f',source=fp(parent),audit=fp(parent_audit),arguments=names(gp),whole_parent_source_conclusion=cp,whole_parent_literal_conclusion=ca,appendix=appendix,literal_appendix=literal_appendix,new_frame_definition=frame,old_frame_definition=oldframe,literal_substitutions=substitutions,generic_interfaces=gapi,standard_frame_source=fp(standard),standard_frame_publication=json.loads((F/'PUBLICATION.json').read_text())),indent=2)+'\n')
dep=json.loads((P/'INPUT_OBJECT_BINDINGS.json').read_text());dep[str(P/'NormalSixteenZeroFutureReturn.olean')]='fb1caf26c2260482958254fbed31e353fbb8368e5492d06f08490dcf80310bc5'
(B/'INPUT_OBJECT_BINDINGS.json').write_text(json.dumps(dep,indent=2)+'\n')
driver=(P/'verify_three_stages.py').read_text().replace('NormalSixteenZeroFutureReturn',M).replace('same_u26_nine_one_nine_zero_future_return',E)
driver=driver.replace("names=['future_zero_with_nine_double_high','"+E+"']","names="+repr(GENERICS+[E]))
(B/'verify_three_stages.py').write_text(driver)
(B/'PREEXECUTION.json').write_text(json.dumps(dict(schema=1,status='READY_NEW_COMPONENT_ONLY',source=fp(source),audit=fp(audit),dependencies=len(dep),generic_arguments=[x['argument_count'] for x in gapi],actual_arguments=51,new_actual_public_assumptions=[],old_stage_reruns=0,whole_original196_chain_compiled=False,finite_enumeration_runs=0,scope='Owned normal Q16/U29nine branch. The actual five Q34 rows cannot satisfy the standard low-Q-zero frame. The distinct double-high, low-B/C-zero frame yields separate next-column support and a two-column recurrence only when the intervening q column is zero. The actual room 36<L follows from retained L>=38. No indefinite recurrence or Q34=18 exclusion is asserted.'),indent=2)+'\n')
print(json.dumps(dict(source=fp(source),audit=fp(audit),generic_arguments=[x['argument_count'] for x in gapi],actual_arguments=51,dependencies=len(dep),exact_private_copies=len(copies))))
