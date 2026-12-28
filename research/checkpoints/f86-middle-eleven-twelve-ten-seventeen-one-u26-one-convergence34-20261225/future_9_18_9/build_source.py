from pathlib import Path
import json,re
P=Path(__file__).resolve().parent;m='ComplementaryFutureNineEighteenNine';name='future_nine_eighteen_nine_forces_eighteen'
old=Path('/workspace/scratch/audit-complementary-future-nine-sixteen-bound-0001/ComplementaryFutureNineSixteenBound.lean').read_text()
helpers=old[old.index('private theorem row_bit'):old.index('private theorem nine_high_one')]
header='''theorem future_nine_eighteen_nine_forces_eighteen (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hi : i+3<L) (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hqi : q i=9) (hqn : q (i+1)=18) (hqnn : q (i+2)=9)
    (hql : carry q i=1) (hBi : nextColumns q L i=0)
    (hBl : carry (nextColumns q L) i=0) : q (i+3)=18'''
scalar='''private theorem bit_cases (b : Nat) (hb : b≤1) : b=0 ∨ b=1 := by omega
private theorem eighteen_high (a : Nat) (ha : a≤1) : (18+a)/10=1 := by omega
private theorem nine_high_one (a : Nat) (ha : a≤1) (hh : 1=(9+a)/10) : a=1 := by omega
private theorem two_bits_small (a b : Nat) (ha : a≤1) (hb : b≤1) : a+b<10 := by omega

private theorem nine_small_forces_both (b c z : Nat) (hb : b≤1) (hc : c≤1)
    (hz : z=9+(9+b)%10) (hd : z%10+(z+c)%10≤9) : b=1 ∧ c=1 ∧ z=9 := by
  rcases bit_cases b hb with rfl | rfl <;> rcases bit_cases c hc with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at hz <;> subst z <;>
    simp_all only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceLe,Nat.reduceEq, and_self,not_false_eq_true]

private theorem eighteen_growth_forces_one (a b y : Nat) (ha : a≤1) (hb : b≤1)
    (hy : y=(18+a)%10) (hh : 1=(y+b)/10) : a=1 ∧ y=9 := by
  rcases bit_cases a ha with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at hy <;> subst y <;> omega

private theorem finite_eighteen : ∀ (q : Fin 19) (a b : Fin 2),
    (q.val+a.val)/10=1 → ((q.val+1)%10+b.val)/10=1 → q.val=18 := by decide

private theorem last_eighteen (q a b : Nat) (hq : q≤18) (ha : a≤1) (hb : b≤1)
    (hh : 1=(q+a)/10) (hy : 1=((q+1)%10+b)/10) : q=18 :=
  finite_eighteen ⟨q,Nat.lt_succ_of_le hq⟩ ⟨a,Nat.lt_succ_of_le ha⟩
    ⟨b,Nat.lt_succ_of_le hb⟩ hh.symm hy.symm

'''
proof=''' := by
  let B := nextColumns q L
  let C := nextColumns B (L+1)
  change Admissible (L+1) B at hB
  change carry B (L+1)=0 at hB0
  change carry C (L+1)=0 at hC0
  change ∀ j, j<L+1 → nextColumns C (L+1) j≤9 at hsmall
  change B i=0 at hBi
  change carry B i=0 at hBl
  have hC : Admissible (L+1) C := by
    simpa only [C,nextWidth,hB0,if_true] using NormalizationBridge.admissible_next B (L+1) hB
  have hi0 : i<L := by omega
  have hi1 : i+1<L := by omega
  have hi2 : i+2<L := by omega
  have hiB : i<L+1 := Nat.lt.step hi0
  have hi1B : i+1<L+1 := Nat.lt.step hi1
  have hi2B : i+2<L+1 := Nat.lt.step hi2
  have hi3B : i+3<L+1 := Nat.lt.step hi
  have qb2 := row_bit q L (L-(i+2)) hq (Nat.sub_le _ _)
  have qh1 : carry q (L-(i+1))=1 := by
    have he := row_high q L (i+1) hq hi1
    change carry q (L-(i+1))=(q (i+1)+carry q (L-(i+2)))/10 at he
    rw [hqn] at he
    exact he.trans (eighteen_high _ qb2)
  have ql1 : carry q (i+1)=1 := by rw [row_low q i,hqi,hql]
  have ql2 : carry q (i+2)=1 := by
    simpa only [Nat.add_assoc,hqn,ql1] using row_low q (i+1)
  have ql3 : carry q (i+3)=1 := by
    simpa only [Nat.add_assoc,hqnn,ql2] using row_low q (i+2)
  have b1 : B (i+1)=9 := by
    simpa only [hqn,ql1,hqi,qh1,Nat.reduceAdd,Nat.reduceMod] using row_grow q L i hq hi1 hg
  have bl1 : carry B (i+1)=0 := by rw [row_low B i,hBi,hBl]
  have bl2 : carry B (i+2)=0 := by
    simpa only [Nat.add_assoc,b1,bl1] using row_low B (i+1)
  have bb1 := row_bit B (L+1) ((L+1)-(i+1)) hB (Nat.sub_le _ _)
  have ci : C i=carry B ((L+1)-(i+1))%10 := by
    simpa only [hBi,hBl,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using row_ng B (L+1) i hB hiB hB0
  have cib : C i≤1 := calc
    C i = carry B ((L+1)-(i+1))%10 := ci
    _ ≤ carry B ((L+1)-(i+1)) := Nat.mod_le _ _
    _ ≤ 1 := bb1
  have clb := row_bit C (L+1) i hC (Nat.le_of_lt hiB)
  have cl1 : carry C (i+1)=0 := by
    rw [row_low C i]
    exact Nat.div_eq_of_lt (two_bits_small _ _ cib clb)
  have bb2 := row_bit B (L+1) ((L+1)-(i+2)) hB (Nat.sub_le _ _)
  have cb2 := row_bit C (L+1) ((L+1)-(i+2)) hC (Nat.sub_le _ _)
  have c1 : C (i+1)=9+(9+carry B ((L+1)-(i+2)))%10 := by
    simpa only [Nat.add_assoc,b1,bl1,Nat.reduceAdd,Nat.reduceMod] using row_ng B (L+1) (i+1) hB hi1B hB0
  have d1 : C (i+1)%10+(C (i+1)+carry C ((L+1)-(i+2)))%10≤9 := by
    have he := row_ng C (L+1) (i+1) hC hi1B hC0
    simp only [Nat.add_assoc,cl1,Nat.add_zero] at he
    rw [←he]
    exact hsmall (i+1) hi1B
  obtain ⟨bh2,_ch2,cn1⟩ := nine_small_forces_both _ _ _ bb2 cb2 c1 d1
  have cl2 : carry C (i+2)=0 := by
    simpa only [Nat.add_assoc,cn1,cl1] using row_low C (i+1)
  have b2 : B (i+2)=(18+carry q (L-(i+2)))%10 := by
    simpa only [Nat.add_assoc,hqnn,ql2,hqn,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using row_grow q L (i+1) hq hi2 hg
  have bb3 := row_bit B (L+1) ((L+1)-(i+3)) hB (Nat.sub_le _ _)
  have hb2 : 1=(B (i+2)+carry B ((L+1)-(i+3)))/10 := by
    simpa only [Nat.add_assoc,bh2] using row_high B (L+1) (i+2) hB hi2B
  obtain ⟨qh2,bn2⟩ := eighteen_growth_forces_one _ _ _ qb2 bb3 b2 hb2
  have qb3 := row_bit q L (L-(i+3)) hq (Nat.sub_le _ _)
  have qh3 : carry q (L-(i+3))=1 := by
    have he : 1=(9+carry q (L-(i+3)))/10 := by
      simpa only [Nat.add_assoc,qh2,hqnn] using row_high q L (i+2) hq hi2
    exact nine_high_one _ qb3 he
  have cb3 := row_bit C (L+1) ((L+1)-(i+3)) hC (Nat.sub_le _ _)
  have c2 : C (i+2)=9+(9+carry B ((L+1)-(i+3)))%10 := by
    simpa only [Nat.add_assoc,bn2,bl2,Nat.reduceAdd,Nat.reduceMod] using row_ng B (L+1) (i+2) hB hi2B hB0
  have d2 : C (i+2)%10+(C (i+2)+carry C ((L+1)-(i+3)))%10≤9 := by
    have he := row_ng C (L+1) (i+2) hC hi2B hC0
    simp only [Nat.add_assoc,cl2,Nat.add_zero] at he
    rw [←he]
    exact hsmall (i+2) hi2B
  obtain ⟨bh3,_ch3,_cn2⟩ := nine_small_forces_both _ _ _ bb3 cb3 c2 d2
  have b3 : B (i+3)=(q (i+3)+1)%10 := by
    simpa only [Nat.add_assoc,hqnn,ql3,qh3,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using row_grow q L (i+2) hq hi hg
  have hb3 : 1=((q (i+3)+1)%10+carry B ((L+1)-(i+4)))/10 := by
    simpa only [Nat.add_assoc,bh3,b3] using row_high B (L+1) (i+3) hB hi3B
  have hq3 : 1=(q (i+3)+carry q (L-(i+4)))/10 := by
    simpa only [Nat.add_assoc,qh3] using row_high q L (i+3) hq hi
  exact last_eighteen _ _ _ (hq.2.2.1 (i+3) hi)
    (row_bit q L (L-(i+4)) hq (Nat.sub_le _ _))
    (row_bit B (L+1) ((L+1)-(i+4)) hB (Nat.sub_le _ _)) hq3 hb3
'''
s='import P196.Foundations.LychrelDigitSums\n\nnamespace P196.Research.'+m+'\nopen DecimalDigits FoldedDecimal Lychrel196\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 2048\nset_option maxHeartbeats 8000000\n\n'+helpers+scalar+header+proof+'\n#print axioms '+name+'\nend P196.Research.'+m+'\n'
P.joinpath(m+'.lean').write_text(s)
ah=header.replace('theorem '+name,'theorem audit_'+name,1)
args='q L i hq hB hi hg hB0 hC0 hsmall hqi hqn hqnn hql hBi hBl'
a='import '+m+'\nnamespace P196.Research.'+m+'Audit\nopen DecimalDigits FoldedDecimal Lychrel196\nset_option autoImplicit false\nset_option Elab.async false\n'+ah+' :=\n  P196.Research.'+m+'.'+name+' '+args+'\n#print axioms audit_'+name+'\nend P196.Research.'+m+'Audit\n';P.joinpath(m+'Audit.lean').write_text(a)
r=Path('/workspace/scratch/audit-complementary-future-nine-sixteen-bound-0001/verify_three_stages.py').read_text().replace("module = 'ComplementaryFutureNineSixteenBound'","module = '"+m+"'")
P.joinpath('verify_three_stages.py').write_text(r)
P.joinpath('PUBLIC_TYPES.json').write_text(json.dumps({'complete_source_header':header,'complete_literal_audit_header':ah},indent=2)+'\n')
P.joinpath('SOURCE_SCOPE.json').write_text(json.dumps({'schema':1,'status':'UNCOMPILED_PREPARATION','scope':'SAME growing q, two nongrowing future rows and actual small D. q_i=9,q_next=18,q_nextnext=9 with lowq_i=1,B_i=0,lowB_i=0 force q_i+3=18. Generic necessary consequence only.','originals':0,'whole_branch_exclusion':False,'prior_stages_repeated':0},indent=2)+'\n')
print(json.dumps({'source_bytes':len(s.encode()),'audit_bytes':len(a.encode())}))
