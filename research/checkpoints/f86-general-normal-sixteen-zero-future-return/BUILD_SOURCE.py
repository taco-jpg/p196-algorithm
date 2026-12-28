from pathlib import Path
import json,re,hashlib
B=Path(__file__).resolve().parent
P=Path('/workspace/scratch/cap-normal-sixteen-twelve-matched-return-0001')
O=Path('/workspace/scratch/cap-normal-sixteen-eighteen-future-support-0002')
M='NormalSixteenZeroFutureReturn';E='same_u26_nine_one_nine_zero_future_return';G='future_zero_with_nine_double_high'
parent=(P/'NormalSixteenTwelveMatchedReturn.lean').read_text()
parent_audit=(P/'NormalSixteenTwelveMatchedReturnAudit.lean').read_text()
older=(O/'NormalSixteenEighteenFutureSupport.lean').read_text()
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
gp,cp,_=interface(parent,'same_u26_nine_one_nine_twelve_returns_matched')
ga,ca,_=interface(parent_audit,'literal_same_u26_nine_one_nine_twelve_returns_matched')
assert gp==ga
args=[n for g in gp for n in g[1:g.index(':')].split()];assert len(args)==51
prefix=parent[:parent.index('private theorem row_bit')]
prefix=prefix.replace('import NormalSixteenEighteenFiveExclusion','import NormalSixteenTwelveMatchedReturn').replace('namespace P196.Research.NormalSixteenTwelveMatchedReturn','namespace P196.Research.'+M)
prefix+='open P196.Research.NormalSixteenTwelveMatchedReturn\n\n'
copies=[];pieces=[]
for n in ['row_bit','row_high','row_low','row_ng','row_grow','twelve_zero_row']:
 t=span(parent,n);pieces.append(t);copies.append(dict(name=n,supplier_commit='f8711866139f29a7476edb3999931b182150a981',supplier='NormalSixteenTwelveMatchedReturn',span=fp(t)))
t=span(older,'bit_cases');pieces.append(t);copies.append(dict(name='bit_cases',supplier_commit='46981b757278e5ff93c91e85c31f596ea9ebc63e',supplier='NormalSixteenEighteenFutureSupport',span=fp(t)))
helpers=(B/'NEW_HELPERS.lean.txt').read_text();proof=(B/'PUBLIC_PROOF.lean.txt').read_text()
appendix='''(Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      (Q U L 34 = 9 ∨ Q U L 34 = 18) ∧ carry (Q U L) 34 = 0 ∧
      nextColumns (Q U L) L 34 = 9 ∧
      nextColumns (nextColumns (Q U L) L) (L + 1) 34 = 9 ∧
      carry (nextColumns (Q U L) L) ((L + 1) - 35) = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - 35) = 1 ∧
      carry (nextColumns (Q U L) L) 34 = 0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 34 = 0 ∧
      ZeroFutureReturnRows (U 34) (T U L 34) (R U L 34) (Q U L 34)
        (carry U (L - 35)) (carry (T U L) (L - 35)) (carry (R U L) (L - 35)) ∧
      (Q U L 34 = 9 → carry (Q U L) (L - 34) = 0 ∧ carry (Q U L) (L - 35) = 0) ∧
      (Q U L 34 = 18 → carry (Q U L) (L - 34) = 1))'''
rowdef=span(helpers,'ZeroFutureReturnRows').split(':=',1)[1].strip()
terms=dict(u='(U 34)',t='(T U L 34)',r='(R U L 34)',q='(Q U L 34)',a='(carry U (L - 35))',b='(carry (T U L) (L - 35))',c='(carry (R U L) (L - 35))')
expanded='('+re.sub(r'\b(u|t|r|q|a|b|c)\b',lambda m:terms[m.group()],rowdef)+')'
alias='ZeroFutureReturnRows (U 34) (T U L 34) (R U L 34) (Q U L 34)\n        (carry U (L - 35)) (carry (T U L) (L - 35)) (carry (R U L) (L - 35))'
assert appendix.count(alias)==1
literal_appendix=appendix.replace(alias,expanded)
head='theorem '+E+'\n    '+' '.join(gp)+' :\n    ('+cp+') ∧\n    '+appendix+' := by\n'
source=prefix+''.join(pieces)+helpers+head+proof+'#print axioms '+G+'\n#print axioms '+E+'\nend P196.Research.'+M+'\n'
gg,cg,_=interface(source,G);gn=[n for g in gg for n in g[1:g.index(':')].split()]
audit_prefix=prefix.replace('import NormalSixteenTwelveMatchedReturn','import '+M).replace('namespace P196.Research.'+M,'namespace P196.Research.'+M+'Audit')
audit=audit_prefix+'theorem literal_'+G+'\n    '+' '.join(gg)+' :\n    '+cg+' :=\n  P196.Research.'+M+'.'+G+' '+' '.join(gn)+'\n\n'
audit+='theorem literal_'+E+'\n    '+' '.join(ga)+' :\n    ('+ca+') ∧\n    '+literal_appendix+' :=\n  P196.Research.'+M+'.'+E+' '+' '.join(args)+'\n\n#print axioms literal_'+G+'\n#print axioms literal_'+E+'\nend P196.Research.'+M+'Audit\n'
for n,t in [(M+'.lean',source),(M+'Audit.lean',audit)]:
 assert not (B/n).exists();(B/n).write_text(t)
(B/'EXACT_PRIVATE_COPIES.json').write_text(json.dumps(copies,indent=2)+'\n')
(B/'PARENT_BOUNDARY_BINDING.json').write_text(json.dumps(dict(schema=1,parent_commit='f8711866139f29a7476edb3999931b182150a981',parent_readback='f7fb53e51dbbdf053447af59908545da00c84771',source=fp(parent),audit=fp(parent_audit),arguments=args,whole_parent_source_conclusion=cp,whole_parent_literal_conclusion=ca,appendix=appendix,literal_appendix=literal_appendix,new_row_definition=rowdef,new_row_application=alias,new_row_expansion=expanded),indent=2)+'\n')
dep=json.loads((P/'INPUT_OBJECT_BINDINGS.json').read_text());dep[str(P/'NormalSixteenTwelveMatchedReturn.olean')]='a6a11eb23661c42d7b6d216b24be12c2af8ef60b16a355d3d2d964d7e079d7af'
(B/'INPUT_OBJECT_BINDINGS.json').write_text(json.dumps(dep,indent=2)+'\n')
driver=(P/'verify_three_stages.py').read_text().replace('NormalSixteenTwelveMatchedReturn',M).replace('same_u26_nine_one_nine_twelve_returns_matched',E)
driver=driver.replace("names=['"+E+"']","names=['"+G+"','"+E+"']")
(B/'verify_three_stages.py').write_text(driver)
(B/'PREEXECUTION.json').write_text(json.dumps(dict(schema=1,status='READY_NEW_COMPONENT_ONLY',source=fp(source),audit=fp(audit),dependencies=len(dep),generic_arguments=len(gn),actual_arguments=51,new_actual_public_assumptions=[],old_stage_reruns=0,whole_original196_chain_compiled=False,finite_enumeration_runs=0,scope='Owned normal Q16 / U29nine branch. Generic current q=0,B=9 with double high B/C cuts forces next q in {9,18}; the actual lower-wrap state yields five correlated U/T/R/Q rows. No assumed FutureNineFrame or unconditional nine propagation.'),indent=2)+'\n')
print(json.dumps(dict(source=fp(source),audit=fp(audit),generic_arguments=len(gn),actual_arguments=len(args),dependencies=len(dep),new_private=3,new_public=2,new_definition=1,exact_private_copies=len(copies))))
