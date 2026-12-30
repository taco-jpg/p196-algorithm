import P196.Boundaries.V3Junctions.BackwardCompatibility.FirstBackwardCoefficient
import P196.Boundaries.V3Junctions.BackwardCompatibility.FivePrefixBackward

/-! actual-source predecessor conditions before the derived fifteen cap. -/
namespace V3BackwardCompatibility
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem prefix_carry_le (t : Nat) (A S : List Nat)
    (hJ : ∀ v∈A++S, v≤18) : (norm 10 A (mwcU 10 (B t) (U t))).2≤1 := by
  apply norm_carry_le_one 10 (by decide) A _
  · intro v hv
    exact hJ v (by simp [hv])
  · exact (background_hyp t (A++S) hJ).cU_le

theorem odd_suffix (t : Nat) (A S K : List Nat) (ht : t%2=1)
    (hJ : ∀ v∈A++S, v≤18)
    (h : mwNextJ 10 (B t) (U t) (A++S) (V t) (C t)=U (t+1)++(K++V (t+1))) :
    ∃ D, K=D++List.zipWith (·+·)
      (norm 10 S (norm 10 A (mwcU 10 (B t) (U t))).2).1
      (norm 10 S.reverse (rightCarry t)).1.reverse := by
  have hm := ((odd_splice_iff t (A++S) K ht hJ).mp h).2.2
  unfold oddMiddle at hm
  rw [norm_append,List.reverse_append,norm_append,List.reverse_append] at hm
  rw [List.zipWith_append (by simp [norm_length])] at hm
  exact ⟨_,hm.symm⟩

theorem odd_d15641145 (t : Nat) (A K : List Nat) (d : Nat) (ht : t%6=1)
    (hJ : ∀ v∈A++[d,15,6,4,11,4,5], v≤18)
    (hout : (d+(norm 10 A (mwcU 10 (B t) (U t))).2)/10=0)
    (h : mwNextJ 10 (B t) (U t) (A++[d,15,6,4,11,4,5]) (V t) (C t)=U (t+1)++(K++V (t+1))) :
    ∃ D, K=D++[(d+(norm 10 A (mwcU 10 (B t) (U t))).2)%10+(d+1)%10,10,13,9,2,9,10] := by
  obtain ⟨D,hD⟩ := odd_suffix t A [d,15,6,4,11,4,5] K (by omega) hJ h
  have hr : rightCarry t=0 := by simp [rightCarry,ht]
  exact ⟨D,by simpa [norm_cons,hr,hout] using hD⟩

theorem even_d101392910 (t : Nat) (A K : List Nat) (d : Nat) (ht : t%6=2)
    (hJ : ∀ v∈A++[d,10,13,9,2,9,10], v≤18)
    (h : mwNextJ 10 (B t) (U t) (A++[d,10,13,9,2,9,10]) (V t) (C t)=U (t+1)++(K++V (t+1))) :
    ∃ D, K=D++[(d+(norm 10 A (mwcU 10 (B t) (U t))).2)/10+(d+1)%10,5,3,12,12,0] := by
  have hb : ∀ v∈(A++[d,10,13,9,2,9])++[10], v≤18 := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hJ
  have hm := ((even_splice_iff t (A++[d,10,13,9,2,9]) K 10 (by omega) hb).mp
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h)).2
  have hr : rightCarry t=1 := by simp [rightCarry,ht]
  have he := prefix_carry_le t A [d,10,13,9,2,9,10] hJ
  have hd : d≤18 := hJ d (by simp)
  have hout : (d+(norm 10 A (mwcU 10 (B t) (U t))).2)/10≤1 := by omega
  let z := (norm 10 (U t).reverse
    (mweJb 10 (B t) (U t) ((A++[d,10,13,9,2,9])++[10]) (V t) (C t))).1.headD 0
  have hs := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁ := (norm 10 A (mwcU 10 (B t) (U t))).1++[(d+(norm 10 A (mwcU 10 (B t) (U t))).2)%10])
    (l₂ := z::(norm 10 A.reverse ((d+1)/10)).1.reverse)
    (l₁' := [(d+(norm 10 A (mwcU 10 (B t) (U t))).2)/10,4,0,3,9,0])
    (l₂' := [(d+1)%10,1,3,9,3,0]) (by simp [norm_length])
  refine ⟨List.zipWith (·+·) ((norm 10 A (mwcU 10 (B t) (U t))).1++[(d+(norm 10 A (mwcU 10 (B t) (U t))).2)%10])
    (z::(norm 10 A.reverse ((d+1)/10)).1.reverse),?_⟩
  rw [←hm]
  rcases (by omega : (d+(norm 10 A (mwcU 10 (B t) (U t))).2)/10=0 ∨
    (d+(norm 10 A (mwcU 10 (B t) (U t))).2)/10=1) with he0 | he0
  all_goals simpa [evenMiddle,norm_append,norm_cons,hr,he0,z,List.append_assoc] using hs

private theorem odd_d5312120 (t : Nat) (A K : List Nat) (d : Nat) (ht : t%6=3)
    (hJ : ∀ v∈A++[d,5,3,12,12,0], v≤18)
    (hout : (d+(norm 10 A (mwcU 10 (B t) (U t))).2)/10=0)
    (h : mwNextJ 10 (B t) (U t) (A++[d,5,3,12,12,0]) (V t) (C t)=U (t+1)++(K++V (t+1))) :
    ∃ D, K=D++[2*d+(norm 10 A (mwcU 10 (B t) (U t))).2,10,7,5,5,1] := by
  obtain ⟨D,hD⟩ := odd_suffix t A [d,5,3,12,12,0] K (by omega) hJ h
  have hr : rightCarry t=0 := by simp [rightCarry,ht]
  have hdl : d+(norm 10 A (mwcU 10 (B t) (U t))).2<10 := by omega
  have hd : d<10 := by omega
  exact ⟨D,by simpa [norm_cons,hr,hout,Nat.mod_eq_of_lt hdl,Nat.mod_eq_of_lt hd,
    Nat.two_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hD⟩

private theorem even_d107551 (t : Nat) (A K : List Nat) (d : Nat) (ht : t%6=4)
    (hJ : ∀ v∈A++[d,10,7,5,5,1], v≤18)
    (h : mwNextJ 10 (B t) (U t) (A++[d,10,7,5,5,1]) (V t) (C t)=U (t+1)++(K++V (t+1))) :
    ∃ D, K=D++[(d+(norm 10 A (mwcU 10 (B t) (U t))).2)/10+(d+1)%10,8,12,10,6] := by
  have hb : ∀ v∈(A++[d,10,7,5,5])++[1], v≤18 := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hJ
  have hm := ((even_splice_iff t (A++[d,10,7,5,5]) K 1 (by omega) hb).mp
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h)).2
  have hr : rightCarry t=0 := by simp [rightCarry,ht]
  have he := prefix_carry_le t A [d,10,7,5,5,1] hJ
  have hd : d≤18 := hJ d (by simp)
  have hout : (d+(norm 10 A (mwcU 10 (B t) (U t))).2)/10≤1 := by omega
  let z := (norm 10 (U t).reverse
    (mweJb 10 (B t) (U t) ((A++[d,10,7,5,5])++[1]) (V t) (C t))).1.headD 0
  have hs := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁ := (norm 10 A (mwcU 10 (B t) (U t))).1++[(d+(norm 10 A (mwcU 10 (B t) (U t))).2)%10])
    (l₂ := z::(norm 10 A.reverse ((d+1)/10)).1.reverse)
    (l₁' := [(d+(norm 10 A (mwcU 10 (B t) (U t))).2)/10,8,5,5,1])
    (l₂' := [(d+1)%10,0,7,5,5]) (by simp [norm_length])
  refine ⟨List.zipWith (·+·) ((norm 10 A (mwcU 10 (B t) (U t))).1++[(d+(norm 10 A (mwcU 10 (B t) (U t))).2)%10])
    (z::(norm 10 A.reverse ((d+1)/10)).1.reverse),?_⟩
  rw [←hm]
  rcases (by omega : (d+(norm 10 A (mwcU 10 (B t) (U t))).2)/10=0 ∨
    (d+(norm 10 A (mwcU 10 (B t) (U t))).2)/10=1) with he0 | he0
  all_goals simpa [evenMiddle,norm_append,norm_cons,hr,he0,z,List.append_assoc] using hs

private theorem before_fifteen_arithmetic (d a b f g h : Nat)
    (hd : d≤9) (ha : a≤1) (hb : b≤1) (hf : f≤1) (hg : g≤1) (hh : h≤1)
    (hin : d+a<10)
    (hmid : (((d+a)%10+(d+1)%10+b)/10+((d+a)%10+(d+1)%10+1)%10+f)/10=0)
    (hout :
      let d1 := (d+a)%10+(d+1)%10
      let d2 := (d1+b)/10+(d1+1)%10
      let d3 := 2*d2+f
      ((d3+g)/10+(d3+1)%10+h)/10=1) :
    (d=1 ∧ a=0) ∨ d=3 ∨ (d=5 ∧ a=1) ∨ (d=7 ∧ a=1) ∨ (d=8 ∧ a=0) := by
  have hc : ∀ d : Fin 10, ∀ a b f g h : Fin 2,
      d.val+a.val<10 →
      (((d.val+a.val)%10+(d.val+1)%10+b.val)/10+
        ((d.val+a.val)%10+(d.val+1)%10+1)%10+f.val)/10=0 →
      (let d1 := (d.val+a.val)%10+(d.val+1)%10
       let d2 := (d1+b.val)/10+(d1+1)%10
       let d3 := 2*d2+f.val
       ((d3+g.val)/10+(d3+1)%10+h.val)/10=1) →
      (d.val=1 ∧ a.val=0) ∨ d.val=3 ∨ (d.val=5 ∧ a.val=1) ∨
        (d.val=7 ∧ a.val=1) ∨ (d.val=8 ∧ a.val=0) := by decide +kernel
  exact hc ⟨d,by omega⟩ ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨f,by omega⟩ ⟨g,by omega⟩ ⟨h,by omega⟩ hin hmid hout

/-- Necessary predecessor choices in the explicitly stated phase3 inlet0
branch. The phase3 prefix R is part of the actual row, not an independent port. -/
theorem predecessor_before_fifteen_zero_branch (t : Nat) (J : Nat → List Nat)
    (A R : List Nat) (d : Nat) (ht : t%6=1)
    (hstart : J 0=A++[d,15,6,4,11,4,5])
    (hmid : J 2=R++[5,3,12,12,0])
    (hmidcarry : (norm 10 R (mwcU 10 (B (t+2)) (U (t+2)))).2=0)
    (hb : ∀ i<10, ∀ x∈J i, x≤18)
    (hs : ∀ i<10,
      mwNextJ 10 (B (t+i)) (U (t+i)) (J i) (V (t+i)) (C (t+i)) =
        U (t+i+1) ++ (J (i+1) ++ V (t+i+1))) :
    (d=1 ∧ (norm 10 A (mwcU 10 (B t) (U t))).2=0) ∨ d=3 ∨
    (d=5 ∧ (norm 10 A (mwcU 10 (B t) (U t))).2=1) ∨
    (d=7 ∧ (norm 10 A (mwcU 10 (B t) (U t))).2=1) ∨
    (d=8 ∧ (norm 10 A (mwcU 10 (B t) (U t))).2=0) := by
  have hstart' : J 0=(A++[d])++[15,6,4,11,4,5] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hstart
  have hp := high_predecessor_ten_splices t J (A++[d]) 15 ht (by decide) hstart' hb hs
  have hdout : (norm 10 (A++[d]) (mwcU 10 (B t) (U t))).2=0 := by omega
  have hb0 : ∀ x∈A++[d,15,6,4,11,4,5], x≤18 := by simpa only [hstart] using hb 0 (by decide)
  let a := (norm 10 A (mwcU 10 (B t) (U t))).2
  have ha : a≤1 := prefix_carry_le t A [d,15,6,4,11,4,5] hb0
  have hout0 : (d+a)/10=0 := by simpa [a,norm_append,norm_cons] using hdout
  have hdal : d+a<10 := by omega
  have hs0 : mwNextJ 10 (B t) (U t) (A++[d,15,6,4,11,4,5]) (V t) (C t)=U (t+1)++(J 1++V (t+1)) := by
    simpa only [hstart,Nat.add_zero] using hs 0 (by decide)
  let d1 := (d+a)%10+(d+1)%10
  obtain ⟨A1,h1⟩ := odd_d15641145 t A (J 1) d ht hb0 hout0 hs0
  change J 1=A1++[d1,10,13,9,2,9,10] at h1
  have hb1 : ∀ x∈A1++[d1,10,13,9,2,9,10], x≤18 := by simpa only [h1] using hb 1 (by decide)
  let b := (norm 10 A1 (mwcU 10 (B (t+1)) (U (t+1)))).2
  have hbb : b≤1 := prefix_carry_le (t+1) A1 [d1,10,13,9,2,9,10] hb1
  have hs1 := hs 1 (by decide)
  rw [h1] at hs1
  let d2 := (d1+b)/10+(d1+1)%10
  obtain ⟨A2,h2⟩ := even_d101392910 (t+1) A1 (J 2) d1 (by omega) hb1 hs1
  change J 2=A2++[d2,5,3,12,12,0] at h2
  have er : R=A2++[d2] := (List.append_left_inj [5,3,12,12,0]).mp (by
    rw [←hmid,h2]
    simp only [List.append_assoc,List.cons_append,List.nil_append])
  have hmidcarry' := hmidcarry
  rw [er] at hmidcarry'
  let f := (norm 10 A2 (mwcU 10 (B (t+2)) (U (t+2)))).2
  have hout2 : (d2+f)/10=0 := by simpa [f,norm_append,norm_cons] using hmidcarry'
  have hb2 : ∀ x∈A2++[d2,5,3,12,12,0], x≤18 := by simpa only [h2] using hb 2 (by decide)
  have hf : f≤1 := prefix_carry_le (t+2) A2 [d2,5,3,12,12,0] hb2
  have hs2 := hs 2 (by decide)
  rw [h2] at hs2
  let d3 := 2*d2+f
  obtain ⟨A3,h3⟩ := odd_d5312120 (t+2) A2 (J 3) d2 (by omega) hb2 hout2 hs2
  change J 3=A3++[d3,10,7,5,5,1] at h3
  have hb3 : ∀ x∈A3++[d3,10,7,5,5,1], x≤18 := by simpa only [h3] using hb 3 (by decide)
  let g := (norm 10 A3 (mwcU 10 (B (t+3)) (U (t+3)))).2
  have hg : g≤1 := prefix_carry_le (t+3) A3 [d3,10,7,5,5,1] hb3
  have hs3 := hs 3 (by decide)
  rw [h3] at hs3
  let d4 := (d3+g)/10+(d3+1)%10
  obtain ⟨A4,h4⟩ := even_d107551 (t+3) A3 (J 4) d3 (by omega) hb3 hs3
  change J 4=A4++[d4,8,12,10,6] at h4
  let k := (norm 10 A4 (mwcU 10 (B (t+4)) (U (t+4)))).2
  have hk : k≤1 := prefix_carry_le (t+4) A4 [d4,8,12,10,6]
    (by simpa only [h4] using hb 4 (by decide))
  obtain ⟨S1,S2,S3,S4,S5,hs1',hs2',hs3',hs4',hs5',hc2,hc4⟩ :=
    five_prefix_eight_splices (t+2) (fun i => J (2+i)) R (by omega)
      (by simpa only [Nat.add_zero] using hmid) hmidcarry
      (fun i hi => hb (2+i) (by omega))
      (fun i hi => by simpa only [Nat.add_assoc] using hs (2+i) (by omega))
  simp only [Nat.reduceAdd] at hs2'
  have es : S2=A4++[d4] := (List.append_left_inj [8,12,10,6]).mp (by
    rw [←hs2',h4]
    simp only [List.append_assoc,List.cons_append,List.nil_append])
  rw [es] at hc2
  have hout4 : (d4+k)/10=1 := by
    simpa [k,norm_append,norm_cons,Nat.add_assoc] using hc2
  exact before_fifteen_arithmetic d a b f g k (by omega) ha hbb hf hg hk hdal hout2 hout4

#print axioms predecessor_before_fifteen_zero_branch
end V3BackwardCompatibility


