from pathlib import Path
import hashlib,json,re
B=Path(__file__).resolve().parent
P=Path('/workspace/scratch/cap-normal-sixteen-five-upper-four-0001')
M='NormalSixteenUpperFourSuccessor';E='same_u26_nine_one_nine_upper_four_successor'
PE='same_u26_nine_one_nine_five_upper_four'
parent=(P/'NormalSixteenFiveUpperFour.lean').read_text()
parent_audit=(P/'NormalSixteenFiveUpperFourAudit.lean').read_text()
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
gp,cp,_=interface(parent,PE)
ga,ca,_=interface(parent_audit,'literal_'+PE)
assert gp==ga and len(names(gp))==51
prefix=parent[:parent.index('private theorem row_bit')].replace('import NormalSixteenFiveNextPorts','import NormalSixteenFiveUpperFour').replace('namespace P196.Research.NormalSixteenFiveUpperFour','namespace P196.Research.'+M)
prefix+='open P196.Research.NormalSixteenFiveUpperFour\n\n'
pieces=[];copies=[]
for n in ['row_bit','row_high','row_low','row_ng','row_grow','bit_cases','nine_cut_scalar','four_selected_row']:
 s=span(parent,n);pieces.append(s);copies.append(dict(name=n,supplier_commit='acebaf87da9f71c9973b98e4e0caa7c9a3f01c28',supplier='NormalSixteenFiveUpperFour',span=fp(s)))
helpers=(B/'NEW_HELPERS.lean.txt').read_text();proof=(B/'PUBLIC_PROOF.lean.txt').read_text()
appendix='''(Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 → U 37 = 4 →
      UpperFourNextRows (U 39) (T U L 39) (R U L 39) (Q U L 39)
        (carry U (L - 40)) (carry (T U L) (L - 40)) (carry (R U L) (L - 40)) ∧
      (U 39 = 9 ∨ U 39 = 10 ∨ U 39 = 11 ∨ U 39 = 12 ∨ U 39 = 14) ∧
      (P 39 = 9 ∨ P 39 = 0 ∨ P 39 = 1 ∨ P 39 = 2 ∨ P 39 = 4) ∧
      carry U 39 = 0 ∧ carry (T U L) 39 = 1 ∧ carry (R U L) 39 = 1 ∧
      (U 39 = 9 → A 39 = 9 ∧ P 39 = 9 ∧ carry A 40 = 0 ∧
        carry A (V - 40) = 1 ∧ carry P 40 = 1 ∧ carry P (W - 40) = 0) ∧
      (U 39 ≠ 9 → A 39 = U 39 ∧ P 39 + 10 = U 39 ∧
        Matched A V 39 (U 39 - 9) ∧ carry P 40 = 0) ∧
      41 ≤ V ∧ 43 ≤ L ∧ carry (nextColumns (Q U L) L) 39 = 1 ∧
      (Q U L 39 = 9 → carry (Q U L) (L - 39) = 1 ∧
        nextColumns (Q U L) L 39 = 9 ∧
        (carry (nextColumns (Q U L) L) ((L + 1) - 40) = 1 →
          P196.Research.FutureNineFrame.Frame (Q U L) L 39)))'''
row_args=['(U 39)','(T U L 39)','(R U L 39)','(Q U L 39)','(carry U (L - 40))','(carry (T U L) (L - 40))','(carry (R U L) (L - 40))']
row_def=span(helpers,'UpperFourNextRows').split(':=',1)[1].strip()
row_expanded=re.sub(r'\b(u|t|r|q|a|b|c)\b',lambda m:row_args[['u','t','r','q','a','b','c'].index(m.group())],row_def)
literal=appendix.replace('UpperFourNextRows (U 39) (T U L 39) (R U L 39) (Q U L 39)\n        (carry U (L - 40)) (carry (T U L) (L - 40)) (carry (R U L) (L - 40))','('+row_expanded+')')
literal=literal.replace('Matched A V 39 (U 39 - 9)','(A 39 = (U 39 - 9) + 9 * carry A (V - 39) ∧ carry A 40 = carry A (V - 39))')
literal=literal.replace('P196.Research.FutureNineFrame.Frame (Q U L) L 39','''(Q U L 39 = 9 ∧ carry (Q U L) 39 = 0 ∧ carry (Q U L) (L - 39) = 1 ∧
            nextColumns (Q U L) L 39 = 9 ∧ carry (nextColumns (Q U L) L) 39 = 1 ∧
            carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 39 = 0)''')
assert all(x not in literal for x in ['UpperFourNextRows','Matched ','FutureNineFrame.Frame'])
source=prefix+''.join(pieces)+helpers+'theorem '+E+'\n    '+' '.join(gp)+' :\n    ('+cp+') ∧\n    '+appendix+' := by\n  have current := '+PE+'\n    '+' '.join(names(gp))+'\n'+proof+'\n#print axioms '+E+'\nend P196.Research.'+M+'\n'
ap=prefix.replace('import NormalSixteenFiveUpperFour','import '+M).replace('namespace P196.Research.'+M,'namespace P196.Research.'+M+'Audit')
audit=ap+'theorem literal_'+E+'\n    '+' '.join(ga)+' :\n    ('+ca+') ∧\n    '+literal+' :=\n  P196.Research.'+M+'.'+E+' '+' '.join(names(gp))+'\n\n#print axioms literal_'+E+'\nend P196.Research.'+M+'Audit\n'
for n,t in [(M+'.lean',source),(M+'Audit.lean',audit)]:assert not (B/n).exists();(B/n).write_text(t)
(B/'EXACT_PRIVATE_COPIES.json').write_text(json.dumps(copies,indent=2)+'\n')
(B/'PARENT_BOUNDARY_BINDING.json').write_text(json.dumps(dict(schema=1,parent_commit='acebaf87da9f71c9973b98e4e0caa7c9a3f01c28',parent_readback='db0840da1a703f04b79859ffaf4c73dc4aecdeca',source=fp(parent),audit=fp(parent_audit),arguments=names(gp),whole_parent_source_conclusion=cp,whole_parent_literal_conclusion=ca,appendix=appendix,literal_appendix=literal,row_definition=row_def,row_expansion=row_expanded),indent=2)+'\n')
deps=json.loads((P/'INPUT_OBJECT_BINDINGS.json').read_text());deps[str(P/'NormalSixteenFiveUpperFour.olean')]='da46f9bfd4dbe4fcb2eebf12fffcb7f4fc844fa8dcf9fc54f6cc9a48ccdc2f7e'
(B/'INPUT_OBJECT_BINDINGS.json').write_text(json.dumps(deps,indent=2)+'\n')
(B/'PREEXECUTION.json').write_text(json.dumps(dict(schema=1,status='READY_NEW_COMPONENT_ONLY',source=fp(source),audit=fp(audit),dependencies=len(deps),actual_arguments=51,new_actual_public_assumptions=[],whole_original196_chain_compiled=False,old_stage_reruns=0,scope='Refine only the retained U37=4 branch through its actual row38 and next row39. Keep the entire parent conclusion and all other alternatives. Derive nine correlated row39 ports, SAME A/P bounds and strict room V>=41,L>=43.',supplier_applicability='UpperMismatchOneSuccessor and FutureNineFourTransition have different incoming low/reflected cuts and are not applied. Existing lowC-one and lowC-zero future suppliers are reused after splitting the actual B reflected cut, with no future theorem reproved.',strict_room='Inherited V>=40,L>=42 supplies every row39 equation. In U39=9, lowA40=0 excludes V=40; otherwise existing matched_terminal_room at39 gives V>=41. The public argument list is unchanged.',future_frame_qualification='Q39=9 gives reflectedQ39=1,B39=9. Entry into existing FutureNineFrame39 remains conditional on reflectedB40=1; no unconditional Frame or iterative recurrence is claimed.',cpu_selection='Prefer CPU2 when actually allowed; exactly oneCPU/60CPUwall/8GiB/64MiB.'),indent=2)+'\n')
driver=(P/'verify_three_stages.py').read_text().replace("module='NormalSixteenFiveUpperFour'","module='"+M+"'").replace("endpoint='same_u26_nine_one_nine_five_upper_four'","endpoint='"+E+"'").replace("for name in ['nine_with_next_carry_one_support',endpoint]:","for name in [endpoint]:")
assert "module='"+M+"'" in driver and "for name in [endpoint]:" in driver
(B/'verify_three_stages.py').write_text(driver)
print(json.dumps(dict(source=fp(source),audit=fp(audit),actual_arguments=51,dependencies=len(deps),exact_copies=len(copies),declarations=len(re.findall(r'(?m)^(?:private )?(?:theorem|def) ',source)))))
