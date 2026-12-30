import P196.Boundaries.V3Junctions.NeutralPrefix.SixFourBranch

/-! backward realization condition for the coefficient before [6,4]. -/
namespace V3BackwardCompatibility
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem prefix_carry_le (t : Nat) (A S : List Nat)
    (hJ : ∀ v ∈ A ++ S, v ≤ 18) :
    (norm 10 A (mwcU 10 (B t) (U t))).2 ≤ 1 := by
  apply norm_carry_le_one 10 (by decide) A _
  · intro v hv
    exact hJ v (by simp [hv])
  · exact (background_hyp t (A ++ S) hJ).cU_le

private theorem odd_suffix_formula (t : Nat) (A S K : List Nat) (ht : t % 2 = 1)
    (hJ : ∀ v ∈ A ++ S, v ≤ 18)
    (h : mwNextJ 10 (B t) (U t) (A ++ S) (V t) (C t) =
      U (t+1) ++ (K ++ V (t+1))) :
    ∃ D, K = D ++ List.zipWith (·+·)
      (norm 10 S (norm 10 A (mwcU 10 (B t) (U t))).2).1
      (norm 10 S.reverse (rightCarry t)).1.reverse := by
  have hm := ((odd_splice_iff t (A ++ S) K ht hJ).mp h).2.2
  unfold oddMiddle at hm
  rw [norm_append,List.reverse_append,norm_append,List.reverse_append] at hm
  rw [List.zipWith_append (by simp [norm_length])] at hm
  exact ⟨_,hm.symm⟩

private theorem odd_c641145_prefix (t : Nat) (A K : List Nat) (c : Nat)
    (ht : t%6=1) (hc : 10≤c) (hJ : ∀ v∈A++[c,6,4,11,4,5], v≤18)
    (h : mwNextJ 10 (B t) (U t) (A++[c,6,4,11,4,5]) (V t) (C t) =
      U (t+1) ++ (K ++ V (t+1))) :
    ∃ D, K=D++[(c+(norm 10 A (mwcU 10 (B t) (U t))).2)%10+c%10,13,9,2,9,10] := by
  obtain ⟨D,hD⟩ := odd_suffix_formula t A [c,6,4,11,4,5] K (by omega) hJ h
  have hr : rightCarry t=0 := by simp [rightCarry,ht]
  have he := prefix_carry_le t A [c,6,4,11,4,5] hJ
  have hcb : c≤18 := hJ c (by simp)
  have hout : (c+(norm 10 A (mwcU 10 (B t) (U t))).2)/10=1 := by omega
  exact ⟨D,by simpa [norm_cons,hr,hout] using hD⟩

private theorem even_c1392910_prefix (t : Nat) (A K : List Nat) (c : Nat)
    (ht : t%6=2) (hJ : ∀ v∈A++[c,13,9,2,9,10], v≤18)
    (h : mwNextJ 10 (B t) (U t) (A++[c,13,9,2,9,10]) (V t) (C t) =
      U (t+1) ++ (K ++ V (t+1))) :
    ∃ D, K=D++[3+(c+(norm 10 A (mwcU 10 (B t) (U t))).2)/10+(c+1)%10,3,12,12,0] := by
  have hb : ∀ v∈(A++[c,13,9,2,9])++[10], v≤18 := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hJ
  have hm := ((even_splice_iff t (A++[c,13,9,2,9]) K 10 (by omega) hb).mp
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h)).2
  have hr : rightCarry t=1 := by simp [rightCarry,ht]
  have he := prefix_carry_le t A [c,13,9,2,9,10] hJ
  have hcb : c≤18 := hJ c (by simp)
  have hout : (c+(norm 10 A (mwcU 10 (B t) (U t))).2)/10≤1 := by omega
  let z := (norm 10 (U t).reverse
    (mweJb 10 (B t) (U t) ((A++[c,13,9,2,9])++[10]) (V t) (C t))).1.headD 0
  have hs := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁ := (norm 10 A (mwcU 10 (B t) (U t))).1 ++
      [(c+(norm 10 A (mwcU 10 (B t) (U t))).2)%10])
    (l₂ := z :: (norm 10 A.reverse ((c+1)/10)).1.reverse)
    (l₁' := [3+(c+(norm 10 A (mwcU 10 (B t) (U t))).2)/10,0,3,9,0])
    (l₂' := [(c+1)%10,3,9,3,0]) (by simp [norm_length])
  refine ⟨List.zipWith (·+·) ((norm 10 A (mwcU 10 (B t) (U t))).1 ++
    [(c+(norm 10 A (mwcU 10 (B t) (U t))).2)%10])
    (z :: (norm 10 A.reverse ((c+1)/10)).1.reverse),?_⟩
  rw [←hm]
  rcases (by omega : (c+(norm 10 A (mwcU 10 (B t) (U t))).2)/10=0 ∨
    (c+(norm 10 A (mwcU 10 (B t) (U t))).2)/10=1) with hc0 | hc0
  all_goals simpa [evenMiddle,norm_append,norm_cons,hr,hc0,z,List.append_assoc] using hs

private theorem odd_c2312120_prefix (t : Nat) (A K : List Nat) (c : Nat)
    (ht : t%6=3) (hJ : ∀ v∈A++[c,3,12,12,0], v≤18)
    (hout : (c+(norm 10 A (mwcU 10 (B t) (U t))).2)/10=0)
    (h : mwNextJ 10 (B t) (U t) (A++[c,3,12,12,0]) (V t) (C t) =
      U (t+1) ++ (K ++ V (t+1))) :
    ∃ D, K=D++[2*c+(norm 10 A (mwcU 10 (B t) (U t))).2,7,5,5,1] := by
  obtain ⟨D,hD⟩ := odd_suffix_formula t A [c,3,12,12,0] K (by omega) hJ h
  have hr : rightCarry t=0 := by simp [rightCarry,ht]
  have hcl : c+(norm 10 A (mwcU 10 (B t) (U t))).2<10 := by omega
  have hcc : c<10 := by omega
  refine ⟨D,?_⟩
  simpa [norm_cons,hr,hout,Nat.mod_eq_of_lt hcl,Nat.mod_eq_of_lt hcc,
    Nat.two_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hD

private theorem even_c37551_prefix (t : Nat) (A K : List Nat) (c : Nat)
    (ht : t%6=4) (hJ : ∀ v∈A++[c,7,5,5,1], v≤18)
    (h : mwNextJ 10 (B t) (U t) (A++[c,7,5,5,1]) (V t) (C t) =
      U (t+1) ++ (K ++ V (t+1))) :
    ∃ D, K=D++[7+(c+(norm 10 A (mwcU 10 (B t) (U t))).2)/10+c%10,12,10,6] := by
  have hb : ∀ v∈(A++[c,7,5,5])++[1], v≤18 := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hJ
  have hm := ((even_splice_iff t (A++[c,7,5,5]) K 1 (by omega) hb).mp
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h)).2
  have hr : rightCarry t=0 := by simp [rightCarry,ht]
  have he := prefix_carry_le t A [c,7,5,5,1] hJ
  have hcb : c≤18 := hJ c (by simp)
  have hout : (c+(norm 10 A (mwcU 10 (B t) (U t))).2)/10≤1 := by omega
  let z := (norm 10 (U t).reverse
    (mweJb 10 (B t) (U t) ((A++[c,7,5,5])++[1]) (V t) (C t))).1.headD 0
  have hs := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁ := (norm 10 A (mwcU 10 (B t) (U t))).1 ++
      [(c+(norm 10 A (mwcU 10 (B t) (U t))).2)%10])
    (l₂ := z :: (norm 10 A.reverse (c/10)).1.reverse)
    (l₁' := [7+(c+(norm 10 A (mwcU 10 (B t) (U t))).2)/10,5,5,1])
    (l₂' := [c%10,7,5,5]) (by simp [norm_length])
  refine ⟨List.zipWith (·+·) ((norm 10 A (mwcU 10 (B t) (U t))).1 ++
    [(c+(norm 10 A (mwcU 10 (B t) (U t))).2)%10])
    (z :: (norm 10 A.reverse (c/10)).1.reverse),?_⟩
  rw [←hm]
  rcases (by omega : (c+(norm 10 A (mwcU 10 (B t) (U t))).2)/10=0 ∨
    (c+(norm 10 A (mwcU 10 (B t) (U t))).2)/10=1) with hc0 | hc0
  all_goals simpa [evenMiddle,norm_append,norm_cons,hr,hc0,z,List.append_assoc] using hs

private theorem predecessor_five (c f g h : Nat) (hc : 3≤c) (hcb : c≤18)
    (hf : f≤1) (hg : g≤1) (hh : h≤1) (hout : (c+f)/10=0)
    (hnext : (7+(2*c+f+g)/10+(2*c+f)%10+h)/10=0) : c=5 := by
  have hx : ∀ c : Fin 19, ∀ f g h : Fin 2, 3≤c.val → (c.val+f.val)/10=0 →
    (7+(2*c.val+f.val+g.val)/10+(2*c.val+f.val)%10+h.val)/10=0 → c.val=5 := by decide +kernel
  exact hx ⟨c,by omega⟩ ⟨f,by omega⟩ ⟨g,by omega⟩ ⟨h,by omega⟩ hc hout hnext

private theorem initial_predecessor (c d e : Nat) (hc : 10≤c) (hcb : c≤18)
    (hd : d≤1) (he : e≤1)
    (h : 3+((c+d)%10+c%10+e)/10+((c+d)%10+c%10+1)%10=5) :
    (c=10 ∧ d=1) ∨ (c=15 ∧ d=0) := by
  have hx : ∀ c : Fin 19, ∀ d e : Fin 2, 10≤c.val →
    3+((c.val+d.val)%10+c.val%10+e.val)/10+((c.val+d.val)%10+c.val%10+1)%10=5 →
    (c.val=10 ∧ d.val=1) ∨ (c.val=15 ∧ d.val=0) := by decide +kernel
  exact hx ⟨c,by omega⟩ ⟨d,by omega⟩ ⟨e,by omega⟩ hc h

/-- On the high predecessor branch, ten complete original splices force the
coefficient and its actual incoming carry together. -/
theorem high_predecessor_ten_splices (t : Nat) (J : Nat → List Nat)
    (A : List Nat) (c : Nat) (ht : t%6=1) (hc : 10≤c)
    (hstart : J 0=A++[c,6,4,11,4,5])
    (hb : ∀ i<10, ∀ x∈J i, x≤18)
    (hs : ∀ i<10,
      mwNextJ 10 (B (t+i)) (U (t+i)) (J i) (V (t+i)) (C (t+i)) =
        U (t+i+1) ++ (J (i+1) ++ V (t+i+1))) :
    (c=10 ∧ (norm 10 A (mwcU 10 (B t) (U t))).2=1) ∨
    (c=15 ∧ (norm 10 A (mwcU 10 (B t) (U t))).2=0) := by
  have hb0 : ∀ x∈A++[c,6,4,11,4,5], x≤18 := by simpa only [hstart] using hb 0 (by decide)
  have hcb : c≤18 := hb0 c (by simp)
  let d := (norm 10 A (mwcU 10 (B t) (U t))).2
  have hd : d≤1 := prefix_carry_le t A [c,6,4,11,4,5] hb0
  have hc1 : (c+d)/10=1 := by omega
  have hcA : (norm 10 (A++[c]) (mwcU 10 (B t) (U t))).2=1 := by
    simpa [d,norm_append,norm_cons] using hc1
  have hstart' : J 0=(A++[c])++[6,4,11,4,5] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hstart
  have hin : (norm 10 ((A++[c])++[6,4]) (mwcU 10 (B t) (U t))).2=0 := by
    rw [norm_append,hcA]
    rfl
  obtain ⟨R2,R4,R6,R7,hr2,hr4,hr6,hr7,hcarry4,hsum,hcarry6,hcarry7⟩ :=
    V3NeutralPrefix.six_four_coupled_carries t J (A++[c]) ht hstart' hin hb hs
  have hcarry2 : (norm 10 R2 (mwcU 10 (B (t+2)) (U (t+2)))).2=0 := by
    rw [hcA] at hsum
    omega
  rw [hcA] at hr2 hr4
  rw [hcarry2] at hr4
  change J 2=R2++[3,12,12,0] at hr2
  change J 4=R4++[12,10,6] at hr4
  have hs0 : mwNextJ 10 (B t) (U t) (A++[c,6,4,11,4,5]) (V t) (C t) =
      U (t+1) ++ (J 1 ++ V (t+1)) := by
    simpa only [hstart,Nat.add_zero] using hs 0 (by decide)
  let c1 := (c+d)%10+c%10
  obtain ⟨A1,h1⟩ := odd_c641145_prefix t A (J 1) c ht hc hb0 hs0
  change J 1=A1++[c1,13,9,2,9,10] at h1
  have hb1 : ∀ x∈A1++[c1,13,9,2,9,10], x≤18 := by simpa only [h1] using hb 1 (by decide)
  let e := (norm 10 A1 (mwcU 10 (B (t+1)) (U (t+1)))).2
  have he : e≤1 := prefix_carry_le (t+1) A1 [c1,13,9,2,9,10] hb1
  let c2 := 3+(c1+e)/10+(c1+1)%10
  have hs1 := hs 1 (by decide)
  rw [h1] at hs1
  obtain ⟨A2,h2⟩ := even_c1392910_prefix (t+1) A1 (J 2) c1 (by omega) hb1 hs1
  change J 2=A2++[c2,3,12,12,0] at h2
  have er2 : R2=A2++[c2] := (List.append_left_inj [3,12,12,0]).mp (by
    rw [←hr2,h2]
    simp only [List.append_assoc,List.cons_append,List.nil_append])
  rw [er2] at hcarry2
  let f := (norm 10 A2 (mwcU 10 (B (t+2)) (U (t+2)))).2
  have hout2 : (c2+f)/10=0 := by simpa [f,norm_append,norm_cons] using hcarry2
  have hb2 : ∀ x∈A2++[c2,3,12,12,0], x≤18 := by simpa only [h2] using hb 2 (by decide)
  have hf : f≤1 := prefix_carry_le (t+2) A2 [c2,3,12,12,0] hb2
  have hc2b : c2≤18 := hb2 c2 (by simp)
  have hs2 := hs 2 (by decide)
  rw [h2] at hs2
  let c3 := 2*c2+f
  obtain ⟨A3,h3⟩ := odd_c2312120_prefix (t+2) A2 (J 3) c2 (by omega) hb2 hout2 hs2
  change J 3=A3++[c3,7,5,5,1] at h3
  have hb3 : ∀ x∈A3++[c3,7,5,5,1], x≤18 := by simpa only [h3] using hb 3 (by decide)
  let g := (norm 10 A3 (mwcU 10 (B (t+3)) (U (t+3)))).2
  have hg : g≤1 := prefix_carry_le (t+3) A3 [c3,7,5,5,1] hb3
  let c4 := 7+(c3+g)/10+c3%10
  have hs3 := hs 3 (by decide)
  rw [h3] at hs3
  obtain ⟨A4,h4⟩ := even_c37551_prefix (t+3) A3 (J 4) c3 (by omega) hb3 hs3
  change J 4=A4++[c4,12,10,6] at h4
  have er4 : R4=A4++[c4] := (List.append_left_inj [12,10,6]).mp (by
    rw [←hr4,h4]
    simp only [List.append_assoc,List.cons_append,List.nil_append])
  rw [er4] at hcarry4
  let k := (norm 10 A4 (mwcU 10 (B (t+4)) (U (t+4)))).2
  have hout4 : (c4+k)/10=0 := by simpa [k,norm_append,norm_cons] using hcarry4
  have hk : k≤1 := prefix_carry_le (t+4) A4 [c4,12,10,6]
    (by simpa only [h4] using hb 4 (by decide))
  have hc2lo : 3≤c2 := by dsimp [c2]; omega
  have hc2five := predecessor_five c2 f g k hc2lo hc2b hf hg hk hout2 hout4
  exact initial_predecessor c d e hc hcb hd he hc2five

#print axioms high_predecessor_ten_splices
end V3BackwardCompatibility


