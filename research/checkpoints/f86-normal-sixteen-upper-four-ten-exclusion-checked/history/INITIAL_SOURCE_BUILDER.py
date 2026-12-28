from pathlib import Path
import re,json,hashlib
parent=Path('/workspace/scratch/cap-row39-object-overlay-0001/source')
root=Path('/workspace/scratch/cap-normal-sixteen-upper-four-ten-exclusion-0001');assert not root.exists();root.mkdir()
old=(parent/'NormalSixteenUpperFourSuccessor.lean').read_text();old_audit=(parent/'NormalSixteenUpperFourSuccessorAudit.lean').read_text()
module='NormalSixteenUpperFourTenExclusion';endpoint='same_u26_nine_one_nine_upper_four_excludes_ten'
def fp(s):
 b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
prefix=old[:old.index('private theorem row_bit')].replace('import NormalSixteenFiveUpperFour','import NormalSixteenUpperFourSuccessor',1).replace('namespace P196.Research.NormalSixteenUpperFourSuccessor','namespace P196.Research.'+module,1)+'open P196.Research.NormalSixteenUpperFourSuccessor\n\n'
copy_names=['row_bit','row_high','row_low','row_ng','row_grow','bit_cases'];copies=[];copytext=''
for name in copy_names:
 start=old.index('private theorem '+name+' ');m=re.search(r'(?m)^(?:private )?(?:theorem|def) ',old[start+1:]);end=start+1+m.start() if m else len(old)
 text=old[start:end];copies.append({'name':name,'from_source':fp(old),'span':fp(text),'text':text});copytext+=text
helpers=r'''private theorem small_double_high_impossible (u t a b : Nat)
    (hu : u ≤ 10) (ha : a ≤ 1) (hb : b ≤ 1)
    (hU : (u + a) / 10 = 1) (hT : (t + b) / 10 = 1)
    (ht : t = (u + 1) % 10 + (u + a) % 10) : False := by
  have choices : u = 9 ∨ u = 10 := by
    clear hb hT ht
    omega
  rcases choices with rfl | rfl <;>
    rcases bit_cases a ha with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hU ht <;>
    omega

theorem same_zero_predecessor_double_high_impossible
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L))
    (hLW : L = W + 1) (hi : i + 1 < W)
    (hGrowP : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hcU : carry U L = 0)
    (hPi : P i = 0) (hPl : carry P (i + 1) = 0)
    (hUl : carry U (i + 1) = 1)
    (hUh : carry U (L - (i + 1)) = 1)
    (hTh : carry (T U L) (L - (i + 1)) = 1) : False := by
  have hiL : i + 1 < L := by omega
  have pb := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  have pb10 : carry P (W - (i + 1)) < 10 := by omega
  have emit : U (i + 1) = P (i + 1) % 10 + carry P (W - (i + 1)) := by
    simpa only [hPU (i + 1) (by omega),hPi,hPl,Nat.zero_add,Nat.add_zero,
      Nat.mod_eq_of_lt pb10] using row_grow P W i hP hi hGrowP
  have upper : U (i + 1) ≤ 10 := by
    have modulus : P (i + 1) % 10 < 10 := Nat.mod_lt _ (by decide)
    clear hPU hPi hPl hUl hUh hTh
    omega
  have ub := row_bit U L (L - (i + 2)) hU (Nat.sub_le _ _)
  have tb := row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le _ _)
  have highU : (U (i + 1) + carry U (L - (i + 2))) / 10 = 1 := by
    simpa only [hUh,Nat.add_assoc,Nat.reduceAdd] using
      (row_high U L (i + 1) hU hiL).symm
  have highT : (T U L (i + 1) + carry (T U L) (L - (i + 2))) / 10 = 1 := by
    simpa only [hTh,Nat.add_assoc,Nat.reduceAdd] using
      (row_high (T U L) L (i + 1) hT hiL).symm
  have equation : T U L (i + 1) = (U (i + 1) + 1) % 10 +
      (U (i + 1) + carry U (L - (i + 2))) % 10 := by
    simpa only [hUl,Nat.add_assoc,Nat.reduceAdd] using
      row_ng U L (i + 1) hU hiL hcU
  exact small_double_high_impossible _ _ _ _ upper ub tb highU highT equation

def UpperFourSevenRows (u t r q a b c : Nat) : Prop :=
  (u = 9 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
  (u = 11 ∧ t = 2 ∧ r = 5 ∧ q = 11 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
  (u = 11 ∧ t = 2 ∧ r = 6 ∧ q = 14 ∧ a = 0 ∧ b = 1 ∧ c = 1) ∨
  (u = 11 ∧ t = 3 ∧ r = 7 ∧ q = 15 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
  (u = 11 ∧ t = 3 ∧ r = 7 ∧ q = 16 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
  (u = 12 ∧ t = 4 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
  (u = 14 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 1 ∧ b = 0 ∧ c = 0)

private theorem ten_row_cuts (u t r q a b c : Nat)
    (rows : UpperFourNextRows u t r q a b c) (hu : u = 10) : a = 1 ∧ b = 1 := by
  rcases rows with h | h | h | h | h | h | h | h | h
  all_goals obtain ⟨urow,trow,rrow,qrow,arow,brow,crow⟩ := h
  all_goals first | omega | exact ⟨arow,brow⟩

private theorem remove_ten_rows (u t r q a b c : Nat)
    (rows : UpperFourNextRows u t r q a b c) (hne : u ≠ 10) :
    UpperFourSevenRows u t r q a b c ∧
    (u = 9 ∨ u = 11 ∨ u = 12 ∨ u = 14) ∧ q ≠ 10 := by
  rcases rows with h | h | h | h | h | h | h | h | h
  all_goals obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
  all_goals first | exact False.elim (hne rfl) | decide

'''
start=old.index('theorem same_u26_nine_one_nine_upper_four_successor');end=old.index(':= by',start);header=old[start:end];k=header.index(' :\n')
binders=header[:k].replace('same_u26_nine_one_nine_upper_four_successor',endpoint,1);parent_result=header[k+3:]
appendix='''Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 → U 37 = 4 →
      U 39 ≠ 10 ∧ P 39 ≠ 0 ∧ Q U L 39 ≠ 10 ∧
      (U 39 = 9 ∨ U 39 = 11 ∨ U 39 = 12 ∨ U 39 = 14) ∧
      (P 39 = 9 ∨ P 39 = 1 ∨ P 39 = 2 ∨ P 39 = 4) ∧
      UpperFourSevenRows (U 39) (T U L 39) (R U L 39) (Q U L 39)
        (carry U (L - 40)) (carry (T U L) (L - 40)) (carry (R U L) (L - 40))'''
args='A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hNine'
assert len(args.split())==51
proof='''  have current := same_u26_nine_one_nine_upper_four_successor
    '''+args+'''
  refine ⟨current, ?_⟩
  intro q30nine u31nine q32eighteen u33twelve q3418 q355 u374
  obtain ⟨rows,valuesU,valuesP,ul390,tl391,rl391,nine,other,v41,l43,bl391,future39⟩ :=
    current.2 q30nine u31nine q32eighteen u33twelve q3418 q355 u374
  clear current
  have roomW : 40 < W := by
    rw [hWV]
    exact Nat.lt_succ_of_le (Nat.le_trans (by decide : 40 ≤ 41) v41)
  have noTen : U 39 ≠ 10 := by
    intro ten
    have notNine : U 39 ≠ 9 := by
      intro nineEq
      exact (by decide : (10 : Nat) ≠ 9) (ten.symm.trans nineEq)
    obtain ⟨_a39,p39,_match39,pl400⟩ := other notNine
    have p390 : P 39 = 0 := by
      rw [ten] at p39
      omega
    obtain ⟨uh401,th401⟩ := ten_row_cuts _ _ _ _ _ _ _ rows ten
    have ul401 : carry U 40 = 1 := by rw [row_low U 39,ten,ul390]
    exact same_zero_predecessor_double_high_impossible P U W L 39
      hP hU hT hLW roomW hGrowP hPU hcU p390 pl400 ul401 uh401 th401
  have noZeroP : P 39 ≠ 0 := by
    intro zero
    by_cases u399 : U 39 = 9
    · have p399 := (nine u399).2.1
      exact (by decide : (0 : Nat) ≠ 9) (zero.symm.trans p399)
    · have equality := (other u399).2.1
      have u3910 : U 39 = 10 := by simpa only [zero,Nat.zero_add] using equality.symm
      exact noTen u3910
  obtain ⟨seven,values,noTenQ⟩ := remove_ten_rows _ _ _ _ _ _ _ rows noTen
  have valuesP' : P 39 = 9 ∨ P 39 = 1 ∨ P 39 = 2 ∨ P 39 = 4 := by
    rcases valuesP with h9 | h0 | h1 | h2 | h4
    · exact Or.inl h9
    · exact False.elim (noZeroP h0)
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr h4))
  exact ⟨noTen,noZeroP,noTenQ,values,valuesP',seven⟩
'''
source=prefix+copytext+helpers+binders+' :\n  (\n'+parent_result+'\n  ) ∧ ('+appendix+') := by\n'+proof+'\n#print axioms same_zero_predecessor_double_high_impossible\n#print axioms '+endpoint+'\nend P196.Research.'+module+'\n'
(root/(module+'.lean')).write_text(source)
# Preserve the entire expanded parent literal result verbatim, then append only the new literal rows.
a=old_audit.index('theorem literal_same_u26_nine_one_nine_upper_four_successor');b=old_audit.index(' :=\n',a);literal=old_audit[a:b];c=literal.index(' :\n');literal_parent=literal[c+3:]
alit=literal[:c].replace('literal_same_u26_nine_one_nine_upper_four_successor','literal_'+endpoint,1)
rowdef=helpers[helpers.index('def UpperFourSevenRows'):helpers.index('private theorem ten_row_cuts')];rowbody=rowdef.split(':=\n',1)[1].rstrip()
vals={'u':'(U 39)','t':'(T U L 39)','r':'(R U L 39)','q':'(Q U L 39)','a':'(carry U (L - 40))','b':'(carry (T U L) (L - 40))','c':'(carry (R U L) (L - 40))'}
expanded_rows=re.sub(r'\b[u t r q a b c]\b',lambda m:vals[m.group()],rowbody)
call='UpperFourSevenRows (U 39) (T U L 39) (R U L 39) (Q U L 39)\n        (carry U (L - 40)) (carry (T U L) (L - 40)) (carry (R U L) (L - 40))'
assert appendix.count(call)==1;expanded_appendix=appendix.replace(call,'('+expanded_rows+')')
gstart=helpers.index('theorem same_zero_predecessor_double_high_impossible');gend=helpers.index(':= by',gstart);generic=helpers[gstart:gend]
gaudit=generic.replace('theorem same_zero','theorem literal_same_zero',1)+' :=\n  P196.Research.'+module+'.same_zero_predecessor_double_high_impossible P U W L i hP hU hT hLW hi hGrowP hPU hcU hPi hPl hUl hUh hTh\n\n'
audprefix=prefix[:prefix.index('private theorem')] if 'private theorem' in prefix else prefix
audprefix=audprefix.replace('import NormalSixteenUpperFourSuccessor','import '+module,1).replace('namespace P196.Research.'+module,'namespace P196.Research.'+module+'Audit',1)+'open P196.Research.'+module+'\n\n'
audit=audprefix+gaudit+alit+' :\n  (\n'+literal_parent+'\n  ) ∧ ('+expanded_appendix+') :=\n  P196.Research.'+module+'.'+endpoint+' '+args+'\n\n#print axioms literal_same_zero_predecessor_double_high_impossible\n#print axioms literal_'+endpoint+'\nend P196.Research.'+module+'Audit\n'
(root/(module+'Audit.lean')).write_text(audit)
(root/'EXACT_PRIVATE_COPIES.json').write_text(json.dumps({'schema':1,'count':len(copies),'copies':copies},indent=2)+'\n')
(root/'PARENT_AND_INTERFACE_BINDINGS.json').write_text(json.dumps({'schema':1,'status':'SOURCE_ONLY_PREPARED_UNCOMPILED','parent_commit':'379b79a466697d45aa1c802cdaf6daf07e935d08','parent_readback':'b224ccb6275abeeff368dacbdd9eedd6f3b5cb75','parent_source':fp(old),'parent_audit':fp(old_audit),'source':fp(source),'audit':fp(audit),'actual51_arguments':args.split(),'generic18_arguments':'P U W L i hP hU hT hLW hi hGrowP hPU hcU hPi hPl hUl hUh hTh'.split(),'parent_source_result_verbatim':parent_result,'parent_expanded_literal_result_verbatim':literal_parent,'appended_source':appendix,'appended_expanded_literal':expanded_appendix,'whole_parent_source_exact':parent_result in source,'whole_parent_literal_exact':literal_parent in audit,'new_public_premises':0,'native_processes':0,'parent_reruns':0,'width_qualification':'Generic i+1<W and L=W+1; actual39 application derives40<W from inherited41<=V and W=V+1. No extra public room assumption.','new_consequence':'Eliminate U39=10/P39=0 and hence Q39=10; retain all seven remaining correlated rows.'},indent=2)+'\n')
print(json.dumps({'root':str(root),'source':fp(source),'audit':fp(audit),'private_copies':len(copies),'actual_arguments':len(args.split()),'generic_arguments':19,'source_only':True}))
