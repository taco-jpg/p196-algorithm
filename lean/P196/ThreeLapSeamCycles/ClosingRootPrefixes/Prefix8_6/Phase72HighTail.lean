import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5_6.FourEdges.Core
import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix17_4.OddStrict

namespace N228ClosingPrefix86
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
open N228ClosingPrefix856FourEdges

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase72_three_formula (a b c k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1) :
    prefixFrame closing72 [a,b,c] k =
      [(a+1)%10+(8+(a+(b+(c+k)/10)/10)/10),
       (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10] := by
  have he : (c+k)/10≤1 := by omega
  have hg : (b+(c+k)/10)/10≤1 := by omega
  have hh : (a+(b+(c+k)/10)/10)/10=0 ∨
      (a+(b+(c+k)/10)/10)/10=1 := by omega
  rcases hh with hh|hh <;>
    simp [prefixFrame,closing72,digits,exitCarry,hh]

private theorem phase72_head14_inverse (a g : Nat)
    (ha : a≤18) (hg : g≤1)
    (h : (a+1)%10+(8+(a+g)/10)=14) : a=5 ∨ a=14 := by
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
        have ha4 : a=4 := by omega
        subst a
        simp at hr
    · rcases hr_cases with hr | hr
      · rw [hr] at h
        rw [hq] at hdec
        have ha15 : a=15 := by omega
        subst a
        simp at hr
      · rw [hr] at h
        rw [hq] at hdec
        exact Or.inr (by omega)
  · omega

private theorem phase72_14159_inverse (a b c k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (h0 : (a+1)%10+(8+(a+(b+(c+k)/10)/10)/10)=14)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10=15)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10=9) :
    a=5 ∧ b=9 ∧ c=9 ∧ k=1 := by
  have he : (c+k)/10≤1 := by omega
  have hg : (b+(c+k)/10)/10≤1 := by omega
  have hg_cases : (b+(c+k)/10)/10=0 ∨
      (b+(c+k)/10)/10=1 := by omega
  have ha_cases : a=5 ∨ a=14 :=
    phase72_head14_inverse a _ ha hg h0
  rcases ha_cases with ha5 | ha14
  · subst a
    have hg1 : (b+(c+k)/10)/10=1 := by omega
    have hb9 : b=9 := by omega
    subst b
    have he1 : (c+k)/10=1 := by omega
    have hc9 : c=9 := by omega
    subst c
    have hk1 : k=1 := by omega
    exact ⟨rfl,rfl,rfl,hk1⟩
  · subst a
    rcases hg_cases with hz | hz
    all_goals rw [hz] at h1
    all_goals omega

/-- A complete actual phase72 edge with prefix14,15,9 has the indicated
physical source and its actual suffix carry. No free carry or fixed width is used. -/
theorem phase72_prefix14159_source (P T : List Nat)
    (h : Accept closing72 P (14::15::9::T)) :
    ∃ A, P=5::9::9::A ∧ exitCarry A.reverse 1=1 := by
  have hs : ∃ a b c A, P=a::b::c::A := by
    have hn := accepted_length closing72 P (14::15::9::T) (by decide) h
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
    []++(14::15::9::T)++[5] at hw
  rw [hw] at hp
  have hp' : prefixFrame closing72 [a,b,c] (exitCarry A.reverse 1)=[14,15,9] := by
    simpa [closing72] using hp.symm
  rw [phase72_three_formula a b c _ ha hb hc hk] at hp'
  simp only [List.cons.injEq] at hp'
  obtain ⟨rfl,rfl,rfl,hk1⟩ := phase72_14159_inverse a b c _
    ha hb hc hk hp'.1 hp'.2.1 hp'.2.2.1
  exact ⟨A,rfl,hk1⟩

/-- The same actual phase72 edge cannot also leave a high-zero-input
suffix carry1. The accepted dual-nine latch theorem closes the arbitrary
finite tail, including the empty tail and the exact right border5. -/
theorem phase72_no_prefix14159_high (P T : List Nat)
    (hT : exitCarry T.reverse 0=1)
    (h : Accept closing72 P (14::15::9::T)) : False := by
  obtain ⟨A,rfl,hk1⟩ := phase72_prefix14159_source P T h
  let L : Nat := if exitCarry (5::9::9::A) 1=0 then 0 else 1
  let B : Nat := if exitCarry (5::9::9::A).reverse 1=0 then 8 else 9
  have hwin : window (5::9::9::A) 1 1 [L] [B] [] =
      (14::15::9::T)++[5] := by
    have hw := h.2.2.1
    by_cases hl : exitCarry (5::9::9::A) 1=0 <;>
      by_cases hg : exitCarry (5::9::9::A).reverse 1=0
    all_goals simpa only [L,B,frameWindow,closing72,hl,hg,
      if_pos,if_neg,List.nil_append] using hw
  have hdrop : window A 0 1 [L] [0] []=T++[5] := by
    have hd := congrArg (fun W : List Nat => W.drop 3) hwin
    simpa only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
      List.cons_append,List.drop_succ_cons,List.drop_zero,hk1,
      Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hd
  apply N228ClosingPrefix174.dual_nine_latch_impossible A L
    (by dsimp [L]; split <;> omega)
    (fun x hx => h.1 x (by simp [hx])) hk1
  rw [hdrop]
  simpa [List.reverse_append,exit_append,exitCarry] using hT

#print axioms phase72_prefix14159_source
#print axioms phase72_no_prefix14159_high
end N228ClosingPrefix86
