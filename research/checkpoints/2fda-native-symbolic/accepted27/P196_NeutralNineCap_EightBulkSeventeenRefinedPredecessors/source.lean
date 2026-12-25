import P196.NeutralNineCap.EightBulkSeventeenBranches

/-! The surviving phase3 seven-seven branch is pulled back through
the complete opening windows. The actual preceding prefix is retained
at every row; no independent carry is substituted. -/
namespace NeutralNineCap.EightBulkSeventeenRefinedPredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

private theorem quotient_bit (a c : Nat) (ha : a≤18) (hc : c≤1) :
    (a+c)/10≤1 := by omega

private theorem even_zero_double (z a c : Nat)
    (hz : z≤18) (ha : a≤18) (hc : c≤1) :
    evenTail [z,a,17,9,0,1,1,4] c 1 0=
      [(a+(z+c)/10)%10+(z+(a+1)/10)%10,
       7+(a+(z+c)/10)/10+(a+1)%10,7,10,1,2,5,5] := by
  have hg : (z+c)/10≤1 := quotient_bit z c hz hc
  have hq : (a+(z+c)/10)/10≤1 := quotient_bit a _ ha hg
  have hm : (17+(a+(z+c)/10)/10)%10=7+(a+(z+c)/10)/10 := by omega
  have hd : (17+(a+(z+c)/10)/10)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hm,hd]

private theorem odd_one_double (B s c : Nat)
    (hq : (s+(B+c)/10)/10=1) :
    oddTail [B,s,7,10,1,2,5] c 5=
      [(B+c)%10+(B+s/10)%10,
       (s+(B+c)/10)%10+s%10,16,0,3,4,10,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem even_two_nine (W c : Nat) (hq : (W+c)/10=1) :
    evenTail [W,9,16,0,3,4,10] c 1 0=
      [(W+1)%10,7,7,3,7,5,2] := by
  simp [evenTail,digits,exitCarry,hq]

private theorem phase_two_inverse (t c L : Nat) (ht : t≤18) (hc : c≤1)
    (hL : L=6+(t+c)/10+(t+1)%10) (h7 : L=7) :
    t=0 ∨ (t=9 ∧ c=1) := by
  by_cases h9 : t=9
  · have hq : (t+c)/10=c := by omega
    have hm : (t+1)%10=0 := by omega
    right
    exact ⟨h9,by omega⟩
  · by_cases hl : t<9
    · have hq : (t+c)/10=0 := Nat.div_eq_of_lt (by omega)
      have hm : (t+1)%10=t+1 := Nat.mod_eq_of_lt (by omega)
      left
      omega
    · have hq : (t+c)/10=1 := by omega
      have hm : (t+1)%10=t-9 := by omega
      omega

private theorem phase_one_zero_inverse (s c t : Nat)
    (_hs : s≤18) (hc : c≤1) (hq : (s+c)/10=1)
    (ht : t=(s+c)%10+s%10) (hz : t=0) : s=10 ∧ c=0 := by
  by_cases h9 : s=9
  · have hc1 : c=1 := by omega
    have hm : (s+c)%10=0 := by omega
    have hm' : s%10=9 := by omega
    omega
  · have hs10 : 10≤s := by omega
    have hm : (s+c)%10=s+c-10 := by omega
    have hm' : s%10=s-10 := by omega
    omega

private theorem phase_one_nine_inverse (s c t : Nat)
    (_hs : s≤18) (hc : c≤1) (hq : (s+c)/10=1)
    (ht : t=(s+c)%10+s%10) (h9 : t=9) :
    (s=9 ∨ s=14) ∧ c=1 := by
  by_cases hs9 : s=9
  · exact ⟨Or.inl hs9,by omega⟩
  · have hs10 : 10≤s := by omega
    have hm : (s+c)%10=s+c-10 := by omega
    have hm' : s%10=s-10 := by omega
    have hs14 : s=14 := by omega
    exact ⟨Or.inr hs14,by omega⟩

private theorem root_zero_inverse (a g s : Nat) (ha : a≤18) (hg : g≤1)
    (hs : s=7+(a+g)/10+(a+1)%10) (hs10 : s=10) :
    a=2 ∨ a=11 := by
  by_cases h9 : a=9
  · have hq : (a+g)/10≤1 := quotient_bit a g ha hg
    have hm : (a+1)%10=0 := by omega
    omega
  · by_cases hl : a<9
    · have hq : (a+g)/10=0 := Nat.div_eq_of_lt (by omega)
      have hm : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
      left
      omega
    · have hq : (a+g)/10=1 := by omega
      have hm : (a+1)%10=a-9 := by omega
      right
      omega

private theorem dangerous_root_digit (a g s : Nat) (ha : a≤18) (hg : g≤1)
    (hs : s=7+(a+g)/10+(a+1)%10) (hopts : s=9 ∨ s=14) :
    (a+g)%10≤7 := by
  by_cases h9 : a=9
  · have hq : (a+g)/10≤1 := quotient_bit a g ha hg
    have hm : (a+1)%10=0 := by omega
    omega
  · by_cases hl : a<9
    · have hq : (a+g)/10=0 := Nat.div_eq_of_lt (by omega)
      have hm : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
      have hm' : (a+g)%10=a+g := Nat.mod_eq_of_lt (by omega)
      omega
    · have hq : (a+g)/10=1 := by omega
      have hm : (a+1)%10=a-9 := by omega
      have hm' : (a+g)%10=a+g-10 := by omega
      omega

private theorem summed_digit_bound (a g z h B : Nat)
    (hlo : (a+g)%10≤7) (hB : B=(a+g)%10+(z+h)%10) : B≤16 := by
  have hm : (z+h)%10≤9 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
  omega

private theorem odd_prefix_image_bound (B c h W : Nat)
    (hB : B≤17) (hc : c≤1) (hh : h≤1)
    (hq : (B+c)/10=1)
    (hW : W=(B+c)%10+(B+h)%10) : W≤16 := by
  by_cases h9 : B=9
  · have hc1 : c=1 := by omega
    have hm : (B+c)%10=0 := by omega
    have hm' : (B+h)%10≤9 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
    omega
  · have hB10 : 10≤B := by omega
    have hm : (B+c)%10=B+c-10 := by omega
    have hm' : (B+h)%10=B+h-10 := by omega
    omega

private theorem small_next_digit (W c : Nat)
    (hW : W≤16) (hc : c≤1) (hq : (W+c)/10=1) :
    (W+1)%10≤7 := by
  by_cases h9 : W=9
  · have hm : (W+1)%10=0 := by omega
    omega
  · have hW10 : 10≤W := by omega
    have hm : (W+1)%10=W-9 := by omega
    omega

private theorem small_exit_contradiction (V c : Nat)
    (hV : V≤7) (hc : c≤1) (h : (V+c)/10=1) : False := by
  have hz : (V+c)/10=0 := Nat.div_eq_of_lt (by omega)
  omega

/-- The surviving phase3 branch forces exactly two immediate root
predecessors, with the original complete positive304*k return retained. -/
theorem returning_full_seventeen_predecessor_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a : Nat)
    (hroot : word 0++R 0=P++[a,17,9,0,1,1,4]) : a=2 ∨ a=11 := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hPne : P≠[] := by
    intro hz
    have hl := congrArg List.length hroot
    have hlen : (word 0).length=8 := by decide
    simp only [hz,List.length_append,List.length_cons,List.length_nil,hlen] at hl
    omega
  obtain ⟨Q,z,hP⟩ : ∃ Q z, P=Q++[z] := by
    rcases List.eq_nil_or_concat P with hz|⟨Q,z,hQ⟩
    · exact False.elim (hPne hz)
    · exact ⟨Q,z,by simpa only [List.concat_eq_append] using hQ⟩
  have hs0 : X 0=Q++[z,a,17,9,0,1,1,4] := by
    simpa only [hP,List.append_assoc,List.singleton_append] using hroot
  have prefix_bound : ∀ t, t<5 → ∀ U S,
      X t=U++S → exitCarry U (C t)≤1 := by
    intro t ht U S hs
    exact exit_bound U (C t) (hW.low_binary t (by omega)) (by
      intro d hd
      apply hW.source_bounded t (by omega) d
      rw [hs]
      exact List.mem_append_left S hd)
  have hz18 : z≤18 := hW.source_bounded 0 (by decide) z (by rw [hs0]; simp)
  have ha18 : a≤18 := hW.source_bounded 0 (by decide) a (by rw [hs0]; simp)
  let c0 := exitCarry Q (C 0)
  have hc0 : c0≤1 := prefix_bound 0 (by decide) Q _ hs0
  let g := (z+c0)/10
  have hg : g≤1 := quotient_bit z c0 hz18 hc0
  let B := (a+g)%10+(z+(a+1)/10)%10
  let s := 7+(a+g)/10+(a+1)%10
  have hw0 := hW.window0
  rw [hs0] at hw0
  obtain ⟨P1,hP1⟩ := even_window_split Q [a,17,9,0,1,1,4] z (C 0) 1 0 9
  have hs1 : X 1=P1++[B,s,7,10,1,2,5] := by
    have he := hP1.symm.trans (by simpa only [Nat.zero_add] using hw0)
    change P1++evenTail [z,a,17,9,0,1,1,4] c0 1 0=X 1++[5] at he
    rw [even_zero_double z a c0 hz18 ha18 hc0] at he
    have hh : (P1++[B,s,7,10,1,2,5])++[5]=X 1++[5] := by
      simpa only [B,s,g,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hs18 : s≤18 := hW.source_bounded 1 (by decide) s (by rw [hs1]; simp)
  have hs1short : X 1=(P1++[B])++[s,7,10,1,2,5] := by
    simpa only [List.append_assoc,List.singleton_append] using hs1
  let c1 := exitCarry (P1++[B]) (C 1)
  have hc1 : c1≤1 := prefix_bound 1 (by decide) (P1++[B]) _ hs1short
  let e1 := exitCarry P1 (C 1)
  have he1 : e1≤1 := prefix_bound 1 (by decide) P1 _ hs1
  have hc1eq : c1=(B+e1)/10 := by
    dsimp only [c1]
    rw [exit_append]
    rfl
  have hs1base : word 1++R 1=((P1++[B])++[s])++[7,10,1,2,5] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hs1
  obtain ⟨hcBase,_,_,_⟩ :=
    existingSeventeenBranchesPhaseOne k R hk h ((P1++[B])++[s]) hs1base
  have hqs : (s+c1)/10=1 := by
    rw [exit_append] at hcBase
    simpa only [exitCarry,c1,C] using hcBase
  let t := (s+c1)%10+s%10
  let W := (B+e1)%10+(B+s/10)%10
  have hw1 := hW.window1
  rw [hs1] at hw1
  obtain ⟨P2,hP2⟩ := odd_window_split P1 [B,s,7,10,1,2,5] (C 1) 5
  have hs2 : X 2=P2++[W,t,16,0,3,4,10] := by
    have he := hP2.symm.trans hw1
    change P2++oddTail [B,s,7,10,1,2,5] e1 5=X 2++[10] at he
    have hq : (s+(B+e1)/10)/10=1 := by simpa only [←hc1eq] using hqs
    rw [odd_one_double B s e1 hq] at he
    have hh : (P2++[W,t,16,0,3,4,10])++[10]=X 2++[10] := by
      simpa only [W,t,←hc1eq,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have ht18 : t≤18 := hW.source_bounded 2 (by decide) t (by rw [hs2]; simp)
  have hs2short : X 2=(P2++[W])++[t,16,0,3,4,10] := by
    simpa only [List.append_assoc,List.singleton_append] using hs2
  let c2 := exitCarry (P2++[W]) (C 2)
  have hc2 : c2≤1 := prefix_bound 2 (by decide) (P2++[W]) _ hs2short
  let L := 6+(t+c2)/10+(t+1)%10
  have hw2 := hW.window2
  rw [hs2short] at hw2
  obtain ⟨P3,hP3⟩ := even_window_split (P2++[W]) [16,0,3,4,10] t (C 2) 1 0 9
  have hs3 : X 3=P3++[L,7,3,7,5] := by
    have he := hP3.symm.trans (by simpa only [Nat.zero_add] using hw2)
    change P3++evenTail [t,16,0,3,4,10] c2 1 0=X 3++[2] at he
    rw [existingSeventeenBranchesEvenTwo t c2 ht18 hc2] at he
    have hh : (P3++[L,7,3,7,5])++[2]=X 3++[2] := by
      simpa only [L,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hroot17 : word 0++R 0=(P++[a])++[17,9,0,1,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  obtain ⟨Q3,hQ3,hcQ3⟩ :=
    EightBulkSeventeenBranches.returning_full_seventeen_seven_phase3
      k R hk h (P++[a]) hroot17
  have hL7 : L=7 := by
    have he : (P3++[L])++[7,3,7,5]=(Q3++[7])++[7,3,7,5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hs3.symm.trans hQ3
    have hh := congrArg (fun A : List Nat => A.getLastD 0) (List.append_cancel_right he)
    simpa only [List.getLastD_concat] using hh
  have htcase := phase_two_inverse t c2 L ht18 hc2 rfl hL7
  rcases htcase with ht0|⟨ht9,hc21⟩
  · obtain ⟨hs10,_⟩ := phase_one_zero_inverse s c1 t hs18 hc1 hqs rfl ht0
    exact root_zero_inverse a g s ha18 hg rfl hs10
  · obtain ⟨hsopts,hc11⟩ := phase_one_nine_inverse s c1 t hs18 hc1 hqs rfl ht9
    have hlo := dangerous_root_digit a g s ha18 hg rfl hsopts
    have hB16 : B≤16 := summed_digit_bound a g z ((a+1)/10) B hlo rfl
    have hBq : (B+e1)/10=1 := hc1eq.symm.trans hc11
    have hW16 : W≤16 := odd_prefix_image_bound B e1 (s/10) W
      (Nat.le_trans hB16 (by decide)) he1 (quotient_bit s 0 hs18 (by decide)) hBq rfl
    let e2 := exitCarry P2 (C 2)
    have he2 : e2≤1 := prefix_bound 2 (by decide) P2 _ hs2
    have hWq : (W+e2)/10=1 := by
      change exitCarry (P2++[W]) (C 2)=1 at hc21
      rw [exit_append] at hc21
      simpa only [exitCarry,e2] using hc21
    let V := (W+1)%10
    have hV7 : V≤7 := small_next_digit W e2 hW16 he2 hWq
    have hs2nine : X 2=P2++[W,9,16,0,3,4,10] := by
      simpa only [ht9] using hs2
    have hw2nine := hW.window2
    rw [hs2nine] at hw2nine
    obtain ⟨P3a,hP3a⟩ := even_window_split P2 [9,16,0,3,4,10] W (C 2) 1 0 9
    have hs3nine : X 3=P3a++[V,7,7,3,7,5] := by
      have he := hP3a.symm.trans (by simpa only [Nat.zero_add] using hw2nine)
      change P3a++evenTail [W,9,16,0,3,4,10] e2 1 0=X 3++[2] at he
      rw [even_two_nine W e2 hWq] at he
      have hh : (P3a++[V,7,7,3,7,5])++[2]=X 3++[2] := by
        simpa only [V,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hpref3 : Q3=P3a++[V] := by
      have he : Q3++[7,7,3,7,5]=(P3a++[V])++[7,7,3,7,5] := by
        simpa only [List.append_assoc,List.singleton_append] using hQ3.symm.trans hs3nine
      exact List.append_cancel_right he
    let e3 := exitCarry P3a (C 3)
    have he3 : e3≤1 := prefix_bound 3 (by decide) P3a _ hs3nine
    have hVq : (V+e3)/10=1 := by
      rw [hpref3,exit_append] at hcQ3
      simpa only [exitCarry,e3,C] using hcQ3
    exact False.elim (small_exit_contradiction V e3 hV7 he3 hVq)

/-- Free-cap form; the complete collar is preserved in the root premise. -/
theorem returning_cap_seventeen_predecessor_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a : Nat)
    (hroot : R 0=P++[a,17,9,0,1,1,4]) : a=2 ∨ a=11 := by
  apply returning_full_seventeen_predecessor_options k R hk h (word 0++P) a
  simp only [hroot,List.append_assoc]

#print axioms returning_full_seventeen_predecessor_options
#print axioms returning_cap_seventeen_predecessor_options
end NeutralNineCap.EightBulkSeventeenRefinedPredecessors
