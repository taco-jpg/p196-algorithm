import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_6.Phase74HeadOne

namespace N228ClosingPrefix86
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge MovingWall N76CycleLift
open N228ClosingPrefix856FourEdges
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase72_head10_inverse (a g : Nat)
    (ha : a≤18) (hg : g≤1)
    (h : (a+1)%10+(8+(a+g)/10)=10) : a=1 ∨ a=10 := by
  have hg_cases : g=0 ∨ g=1 := by omega
  rcases hg_cases with rfl | rfl
  · simp only [Nat.add_zero] at h
    have hq_cases : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
    have hr_cases : a/10=0 ∨ a/10=1 := by omega
    have hdec := Nat.mod_add_div (a+1) 10
    rcases hq_cases with hq | hq
    · rcases hr_cases with hr | hr
      · rw [hr] at h
        rw [hq] at hdec
        exact Or.inl (by omega)
      · rw [hr] at h
        rw [hq] at hdec
        have ha0 : a=0 := by omega
        subst a
        simp at hr
    · rcases hr_cases with hr | hr
      · rw [hr] at h
        rw [hq] at hdec
        have ha11 : a=11 := by omega
        subst a
        simp at hr
      · rw [hr] at h
        rw [hq] at hdec
        exact Or.inr (by omega)
  · omega

private theorem phase72_10514_inverse (a b c k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (h0 : (a+1)%10+(8+(a+(b+(c+k)/10)/10)/10)=10)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10=5)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10=14) :
    (a=1 ∨ a=10) ∧ b=4 ∧ c=9 ∧ k=1 := by
  have he : (c+k)/10≤1 := by omega
  have hg : (b+(c+k)/10)/10≤1 := by omega
  have hg_cases : (b+(c+k)/10)/10=0 ∨
      (b+(c+k)/10)/10=1 := by omega
  have ha_cases : a=1 ∨ a=10 :=
    phase72_head10_inverse a _ ha hg h0
  have hb_cases : b=4 ∨ b=13 := by
    rcases ha_cases with ha1 | ha10
    all_goals subst a
    all_goals omega
  have hb4 : b=4 := by
    rcases hb_cases with hb4 | hb13
    · exact hb4
    · subst b
      rcases ha_cases with ha1 | ha10
      all_goals subst a
      all_goals have hm : (c+1)%10<10 := Nat.mod_lt _ (by decide)
      all_goals omega
  subst b
  have hc9 : c=9 := by
    rcases ha_cases with ha1 | ha10
    all_goals subst a
    all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] at h2
    all_goals
      have hsmall : 4+(c+k)/10<10 := by omega
      rw [Nat.mod_eq_of_lt hsmall] at h2
      have hmod : c%10<10 := Nat.mod_lt _ (by decide)
      have he_cases : (c+k)/10=0 ∨ (c+k)/10=1 := by omega
      rcases he_cases with he0 | he1
      · rw [he0] at h2
        omega
      · rw [he1] at h2
        have hrem : c%10=9 := by omega
        have hq_cases : c/10=0 ∨ c/10=1 := by omega
        have hdec := Nat.mod_add_div c 10
        rcases hq_cases with hq0 | hq1
        · rw [hrem,hq0] at hdec
          omega
        · rw [hrem,hq1] at hdec
          omega
  subst c
  have hk1 : k=1 := by
    rcases ha_cases with ha1 | ha10
    all_goals subst a
    all_goals omega
  exact ⟨ha_cases,rfl,rfl,hk1⟩

/-- The complete phase72 edge fixes two source cells and the actual suffix carry. -/
theorem phase72_prefix10514_source (P T : List Nat)
    (h : Accept closing72 P (10::5::14::T)) :
    ∃ a A, P=a::4::9::A ∧ (a=1 ∨ a=10) ∧
      exitCarry A.reverse 1=1 := by
  have hs : ∃ a b c A, P=a::b::c::A := by
    have hn := accepted_length closing72 P (10::5::14::T) (by decide) h
    cases P with
    | nil => simp at hn
    | cons a P =>
      cases P with
      | nil => simp at hn
      | cons b P =>
        cases P with
        | nil => simp at hn
        | cons c A => exact ⟨a,b,c,A,rfl⟩
  obtain ⟨a,b,c,A,rfl⟩ := hs
  have ha := h.1 a (by simp)
  have hb := h.1 b (by simp)
  have hc := h.1 c (by simp)
  have hk : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun z hz => h.1 z (by simp [List.mem_reverse.mp hz]))
  have hp := take_window_prefix closing72 [a,b,c] A
  have hw := h.2.2.1
  change frameWindow closing72 ([a,b,c]++A) =
    []++(10::5::14::T)++[5] at hw
  rw [hw] at hp
  have hp' : prefixFrame closing72 [a,b,c] (exitCarry A.reverse 1)=[10,5,14] := by
    simpa [closing72] using hp.symm
  have hf : prefixFrame closing72 [a,b,c] (exitCarry A.reverse 1) =
      [(a+1)%10+(8+(a+(b+(c+exitCarry A.reverse 1)/10)/10)/10),
       (b+(a+1)/10)%10+(a+(b+(c+exitCarry A.reverse 1)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+exitCarry A.reverse 1)/10)%10] := by
    have he : (c+exitCarry A.reverse 1)/10≤1 := by omega
    have hg : (b+(c+exitCarry A.reverse 1)/10)/10≤1 := by omega
    have hh : (a+(b+(c+exitCarry A.reverse 1)/10)/10)/10=0 ∨
        (a+(b+(c+exitCarry A.reverse 1)/10)/10)/10=1 := by omega
    rcases hh with hh | hh <;>
      simp [prefixFrame,closing72,digits,exitCarry,hh]
  rw [hf] at hp'
  simp only [List.cons.injEq] at hp'
  obtain ⟨hac,rfl,rfl,hk1⟩ := phase72_10514_inverse a b c _
    ha hb hc hk hp'.1 hp'.2.1 hp'.2.2.1
  exact ⟨a,A,rfl,hac,hk1⟩

/-- The accepted dual-nine latch excludes the same target's high-zero-input carry. -/
theorem phase72_no_prefix10514_high (P T : List Nat)
    (hT : exitCarry T.reverse 0=1)
    (h : Accept closing72 P (10::5::14::T)) : False := by
  obtain ⟨a,A,rfl,hac,hk1⟩ := phase72_prefix10514_source P T h
  let L : Nat := if exitCarry (a::4::9::A) 1=0 then 0 else 1
  let B : Nat := if exitCarry (a::4::9::A).reverse 1=0 then 8 else 9
  have hwin : window (a::4::9::A) 1 1 [L] [B] [] =
      (10::5::14::T)++[5] := by
    have hw := h.2.2.1
    by_cases hl : exitCarry (a::4::9::A) 1=0 <;>
      by_cases hg : exitCarry (a::4::9::A).reverse 1=0
    all_goals simpa only [L,B,frameWindow,closing72,hl,hg,
      if_pos,if_neg,List.nil_append] using hw
  have hdrop : window A 0 1 [L] [0] []=T++[5] := by
    have hd := congrArg (fun W : List Nat => W.drop 3) hwin
    rcases hac with rfl | rfl
    all_goals simpa only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
      List.cons_append,List.drop_succ_cons,List.drop_zero,hk1,
      Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hd
  apply N228ClosingPrefix174.dual_nine_latch_impossible A L
    (by dsimp [L]; split <;> omega)
    (fun x hx => h.1 x (by simp [hx])) hk1
  rw [hdrop]
  simpa [List.reverse_append,exit_append,exitCarry] using hT

/-- Keeping the same actual incoming edge removes the14 branch of the preimage. -/
theorem phases72_73_prefix1129_preimage (U V T : List Nat)
    (h72 : Accept closing72 U V)
    (h73 : Accept f1 V (1::12::9::T)) :
    ∃ A, V=10::5::9::A ∧ exitCarry A.reverse 0=1 := by
  obtain ⟨c,A,hV,hc,hcarry⟩ := phase73_prefix1129_preimage V T h73
  rcases hc with hc9 | hc14
  · exact ⟨A,by simpa only [hc9] using hV,hcarry⟩
  · have h72' : Accept closing72 U (10::5::14::A) := by
      simpa only [hV,hc14] using h72
    exact False.elim (phase72_no_prefix10514_high U A hcarry h72')

/-- All surviving phase73 sources have head10 and one of three exact prefixes. -/
theorem literal_closing_prefix86_phase73_sharp (U V W Z T : List Nat)
    (h72 : Accept closing72 U V)
    (h73 : Accept f1 V W)
    (h74 : Accept closingEven W Z)
    (h75 : Accept closingOdd Z (8::6::T)) :
    ∃ b c A, V=10::b::c::A ∧
      ((b=1 ∧ c=0 ∧ exitCarry A.reverse 0=0) ∨
       (b=5 ∧ c=10 ∧ exitCarry A.reverse 0=0) ∨
       (b=5 ∧ c=9 ∧ exitCarry A.reverse 0=1)) := by
  obtain ⟨b,d,A,hW,hb,hd⟩ :=
    literal_closing_prefix86_phase74_head_one U V W Z T h72 h73 h74 h75
  have h73' : Accept f1 V (1::b::d::A) := by
    simpa only [hW] using h73
  rcases hd with hd0 | ⟨hb12,hd9,_⟩
  · subst d
    rcases hb with hb3 | hb12
    · subst b
      obtain ⟨B,hV,hcarry⟩ := phase73_prefix130_preimage V A h73'
      exact ⟨1,0,B,hV,Or.inl ⟨rfl,rfl,hcarry⟩⟩
    · subst b
      obtain ⟨B,hV,hcarry⟩ := phase73_prefix1120_preimage V A h73'
      exact ⟨5,10,B,hV,Or.inr (Or.inl ⟨rfl,rfl,hcarry⟩)⟩
  · subst b
    subst d
    obtain ⟨B,hV,hcarry⟩ := phases72_73_prefix1129_preimage U V A h72 h73'
    exact ⟨5,9,B,hV,Or.inr (Or.inr ⟨rfl,rfl,hcarry⟩)⟩

/-- The same restriction holds at each independently indexed actual lap root. -/
theorem first228_prefix86_phase73_sharp (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=8::6::T) :
    ∃ b c B, Q ((76*k.val+225)%228)=10::b::c::B ∧
      ((b=1 ∧ c=0 ∧ exitCarry B.reverse 0=0) ∨
       (b=5 ∧ c=10 ∧ exitCarry B.reverse 0=0) ∨
       (b=5 ∧ c=9 ∧ exitCarry B.reverse 0=1)) := by
  have hl := (literal_first228_iff_original Q).mpr h
  let s : Nat := (76*k.val+224)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hs3 : s+3<228 := by dsimp [s]; omega
  have hm0 : s%76=72 := by dsimp [s]; omega
  have hm1 : (s+1)%76=73 := by dsimp [s]; omega
  have hm2 : (s+2)%76=74 := by dsimp [s]; omega
  have hm3 : (s+3)%76=75 := by dsimp [s]; omega
  have ha1 : s+1+1=s+2 := by omega
  have ha2 : s+2+1=s+3 := by omega
  have ha3 : s+3+1=s+4 := by omega
  have hz : (s+4)%228=76*k.val := by dsimp [s]; omega
  have hr1 : (76*k.val+225)%228=s+1 := by dsimp [s]; omega
  have he0 := hl s hs
  have he1 := hl (s+1) hs1
  have he2 := hl (s+2) hs2
  have he3 := hl (s+3) hs3
  have h72 : Accept N228ClosingPrefix856FourEdges.closing72 (Q s) (Q (s+1)) := by
    simpa only [hm0,N228ClosingPrefix856FourEdges.table72,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using he0
  have h73 : Accept f1 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,N228ClosingPrefix856FourEdges.table73,Nat.mod_eq_of_lt hs1,ha1,Nat.mod_eq_of_lt hs2] using he1
  have h74 : Accept closingEven (Q (s+2)) (Q (s+3)) := by
    simpa only [hm2,table74,Nat.mod_eq_of_lt hs2,ha2,Nat.mod_eq_of_lt hs3] using he2
  have h75 : Accept closingOdd (Q (s+3)) (8::6::T) := by
    simpa only [hm3,table75,Nat.mod_eq_of_lt hs3,ha3,hz,hroot] using he3
  obtain ⟨b,c,B,hB,hcases⟩ := literal_closing_prefix86_phase73_sharp
    (Q s) (Q (s+1)) (Q (s+2)) (Q (s+3)) T h72 h73 h74 h75
  refine ⟨b,c,B,?_,hcases⟩
  rw [hr1]
  exact hB

#print axioms phase72_prefix10514_source
#print axioms phase72_no_prefix10514_high
#print axioms phases72_73_prefix1129_preimage
#print axioms literal_closing_prefix86_phase73_sharp
#print axioms first228_prefix86_phase73_sharp
end N228ClosingPrefix86
