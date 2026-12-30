import P196.MovingWallRegeneration.CoefficientNineRefill.Entry
import P196.MovingWallRegeneration.NeutralPrefix.TenSpliceCompatibility

/-! Actual carry gates for the positive nine-entry family. -/
namespace V3NineRefill
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail V3NeutralChannel
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem nine_entry_phase2_high (t a : Nat) (ht : t%6=0) (ha : a≤7) :
    highCarry (t+2) [2*a,2*a+4,9,2,9,10] =
      if a≤4 then 0 else 1 := by
  have ht2 : (t+2)%6=2 := by omega
  have hr : rightCarry (t+2)=1 := by simp [rightCarry,ht2]
  simp only [highCarry,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.cons_append,norm_cons,norm_nil,hr,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero]
  by_cases h : a≤4
  · rw [if_pos h]
    omega
  · rw [if_neg h]
    omega

private theorem prefix_carry_le (t : Nat) (A S : List Nat)
    (hJ : ∀ v ∈ A++S, v≤18) : (norm 10 A (mwcU 10 (B t) (U t))).2≤1 := by
  apply norm_carry_le_one 10 (by decide) A _
  · intro v hv
    exact hJ v (by simp [hv])
  · exact (background_hyp t (A++S) hJ).cU_le

theorem nine_entry_ten_splices_lower_bound (t a : Nat) (J : Nat → List Nat)
    (D : List Nat) (ht : t%6=1) (ha : a≤7)
    (hstart : J 0=D++nineEntryTarget a)
    (hb : ∀ i<10, ∀ v ∈ J i, v≤18)
    (hs : ∀ i<10,
      mwNextJ 10 (B (t+i)) (U (t+i)) (J i) (V (t+i)) (C (t+i))=
        U (t+i+1) ++ (J (i+1) ++ V (t+i+1))) : 4≤a := by
  have hD : ∀ v ∈ D, v≤18 := by
    intro v hv
    exact hb 0 (by decide) v (by simp [hstart,hv])
  have hcD := norm_carry_le_one 10 (by decide) D _ hD (background_hyp t D hD).cU_le
  have he0 : (norm 10 (D++[a+10]) (mwcU 10 (B t) (U t))).2=1 := by
    have h : (a+10+(norm 10 D (mwcU 10 (B t) (U t))).2)/10=1 := by omega
    simpa [norm_append,norm_cons] using h
  have hin0 := nine_entry_actual_inlet t a D ha hD
  have hin : (norm 10 ((D++[a+10])++[a+1,9]) (mwcU 10 (B t) (U t))).2=0 := by
    have hshape : (D++[a+10])++[a+1,9]=(D++[a+10,a+1])++[9] := by simp
    rw [hshape,norm_append,hin0]
    rfl
  obtain ⟨A1,A2,A3,A4,A5,A6,A7,h1,h2,h3,h4,h5,h6,h7,ha',hout0,hout1,hout2,hout4,hbranches⟩ :=
    V3NeutralPrefix.neutral_ten_splice_compatibility t J (D++[a+10]) (a+1) 9 ht
      (by simpa [nineEntryTarget] using hstart) hin hb hs
  let b1 := (a+1+(norm 10 (D++[a+10]) (mwcU 10 (B t) (U t))).2)%10+(a+1+9/9)%10
  let r := b1%10
  let e1 := (norm 10 A1 (mwcU 10 (B (t+1)) (U (t+1)))).2
  let e2 := (norm 10 A2 (mwcU 10 (B (t+2)) (U (t+2)))).2
  let r2 := (r+e2)%10+(r+1)%10
  let e3 := (norm 10 A3 (mwcU 10 (B (t+3)) (U (t+3)))).2
  let s := 5+(r2+e3)/10+r2%10
  let e4 := (norm 10 A4 (mwcU 10 (B (t+4)) (U (t+4)))).2
  change J 1=A1++[b1,9,2,9,10] at h1
  change J 2=A2++[r,12,12,0] at h2
  change J 3=A3++[r2,5,5,1] at h3
  change J 4=A4++[s,10,6] at h4
  change (b1+e1)/10=1 at hout1
  change (s+e4)/10=1 at hout4
  have he1 : e1≤1 := prefix_carry_le (t+1) A1 [b1,9,2,9,10]
    (by simpa only [h1] using hb 1 (by decide))
  have he2 : e2≤1 := prefix_carry_le (t+2) A2 [r,12,12,0]
    (by simpa only [h2] using hb 2 (by decide))
  have he3 : e3≤1 := prefix_carry_le (t+3) A3 [r2,5,5,1]
    (by simpa only [h3] using hb 3 (by decide))
  have he4 : e4≤1 := prefix_carry_le (t+4) A4 [s,10,6]
    (by simpa only [h4] using hb 4 (by decide))
  have hb1 : b1=2*a+4 := by dsimp [b1]; rw [he0]; omega
  have ha3 : 3≤a := by omega
  by_cases hlow : 4≤a
  · exact hlow
  · have haeq : a=3 := by omega
    have hr : r=0 := by dsimp [r]; rw [hb1,haeq]
    have hr2 : r2=1+e2 := by change (r+e2)%10+(r+1)%10=1+e2; rw [hr]; omega
    have hs7 : s≤7 := by change 5+(r2+e3)/10+r2%10≤7; rw [hr2]; omega
    omega

theorem nine_entry_phase2_selects_four (t a : Nat) (J : Nat → List Nat)
    (D : List Nat) (ht : t%6=0) (ha : a≤7)
    (hstart : J 0=D++nineEntryTarget a)
    (hb : ∀ i<10, ∀ v ∈ J i, v≤18)
    (hs : ∀ i<10,
      mwNextJ 10 (B (t+1+i)) (U (t+1+i)) (J i) (V (t+1+i)) (C (t+1+i))=
        U (t+1+i+1) ++ (J (i+1) ++ V (t+1+i+1)))
    (hphase2 : highCarry (t+2) [2*a,2*a+4,9,2,9,10]=0) : a=4 := by
  have hlo := nine_entry_ten_splices_lower_bound (t+1) a J D (by omega) ha hstart hb hs
  have hhi := nine_entry_phase2_high t a ht ha
  by_cases h : a≤4
  · omega
  · rw [if_neg h] at hhi
    omega

/-- The uniquely selected entry parameter has actual high carry1 at phase4.
These are cap identities; LEFT coupling and a whole trajectory are not asserted. -/
theorem nine_entry_four_phase4_high (t : Nat) (ht : t%6=0) :
    capNext (t+2) [8,12,9,2,9,10]=[18,11,2,12,12,0] ∧
    capNext (t+3) [18,11,2,12,12,0]=[17,3,6,5,5,1] ∧
    highCarry (t+4) [17,3,6,5,5,1]=1 := by
  have ht2 : (t+2)%6=2 := by omega
  have ht3 : (t+3)%6=3 := by omega
  have ht4 : (t+4)%6=4 := by omega
  have h2 : ¬(t+2)%2=1 := by omega
  have h3 : (t+3)%2=1 := by omega
  have he : t%2=0 := by omega
  simp [capNext,h2,h3,he,capIn,highCarry,capEven,capOdd,rightCarry,ht2,ht3,ht4,norm_cons]

theorem nine_entry_mirror_phase4_high (t a : Nat) (ht : t%6=0)
    (ha : 5≤a) (ha7 : a≤7) :
    highCarry (t+4) (capNext (t+3) (capNext (t+2) [2*a,2*a+4,9,2,9,10]))=
      if a=7 then 1 else 0 := by
  have ht2 : (t+2)%6=2 := by omega
  have ht3 : (t+3)%6=3 := by omega
  have ht4 : (t+4)%6=4 := by omega
  have h2 : ¬(t+2)%2=1 := by omega
  have h3 : (t+3)%2=1 := by omega
  have he : t%2=0 := by omega
  have hcases : a=5 ∨ a=6 ∨ a=7 := by omega
  rcases hcases with rfl | rfl | rfl
  all_goals simp [capNext,h2,h3,he,capIn,highCarry,capEven,capOdd,rightCarry,
    ht2,ht3,ht4,norm_cons]

#print axioms nine_entry_phase2_high
#print axioms nine_entry_ten_splices_lower_bound
#print axioms nine_entry_phase2_selects_four
#print axioms nine_entry_four_phase4_high
#print axioms nine_entry_mirror_phase4_high
end V3NineRefill
