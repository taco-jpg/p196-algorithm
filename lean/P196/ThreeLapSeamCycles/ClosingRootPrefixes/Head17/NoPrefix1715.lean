import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix17_4.OddStrict
import Lean

/-!
The original First228 goal cannot return a word beginning 17,15. The same
actual incoming pair supplies the two suffix exits needed by the already
accepted finite dual-nine latch. Arbitrary finite tails and all three roots
are retained; no isolated LEFT-cap exclusion is asserted.
-/
namespace N228ClosingHead17
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge

set_option autoImplicit false
set_option Elab.async false

-- Reuse the accepted symbolic three-cell normalization formula verbatim.
private theorem no1715_prefix_formula :
    ∀ (a b c k : Nat), a≤18 → b≤18 → c≤18 → k≤1 →
      prefixFrame closingEven [a,b,c] k =
        [a%10+(5+(a+(b+(c+k)/10)/10)/10),
         (b+a/10)%10+(a+(b+(c+k)/10)/10)%10,
         (c+(b+a/10)/10)%10+(b+(c+k)/10)%10] := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.ThreeLapSeamCycles.ClosingRootPrefixes.ClosingPair.Core
      `N228ClosingPrefix.prefix74_formula
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))


private theorem source6817 (a b d k : Nat)
    (ha : a≤18) (hb : b≤18) (hd : d≤18) (hk : k≤1)
    (h0 : a%10+(5+(a+(b+(d+k)/10)/10)/10)=6)
    (h1 : (b+a/10)%10+(a+(b+(d+k)/10)/10)%10=8)
    (h2 : (d+(b+a/10)/10)%10+(b+(d+k)/10)%10=17) :
    b=7 ∧ d=9 ∧ k=1 := by
  -- Keep each actual quotient equation while exposing only unnested arithmetic.
  generalize hq_def : (d+k)/10=q at *
  have hq : q≤1 := by omega
  generalize he_def : (b+q)/10=e at *
  have he : e≤1 := by omega
  generalize hr_def : (a+e)/10=r at *
  have hr : r≤1 := by omega
  generalize hi_def : a/10=i at *
  have hi : i≤1 := by omega
  generalize hj_def : (b+i)/10=j at *
  have hj : j≤1 := by omega
  have ha' : a=1 ∨ a=10 := by omega
  -- Split only the already bounded actual quotients; retain every defining equation.
  have hq_cases : q=0 ∨ q=1 := by omega
  have he_cases : e=0 ∨ e=1 := by omega
  have hr_cases : r=0 ∨ r=1 := by omega
  have hi_cases : i=0 ∨ i=1 := by omega
  have hj_cases : j=0 ∨ j=1 := by omega
  rcases ha' with ha1|ha10 <;>
    rcases hq_cases with hq0|hq1 <;>
    rcases he_cases with he0|he1 <;>
    rcases hr_cases with hr0|hr1 <;>
    rcases hi_cases with hi0|hi1 <;>
    rcases hj_cases with hj0|hj1 <;> omega

private theorem no1715_drop_three (a b d L B : Nat) (A : List Nat) :
    (window (a::b::d::A) 0 1 [L] [B] []).drop 3 =
      window A ((d+(b+a/10)/10)/10) 1 [L]
        [(d+exitCarry A.reverse 1)%10] [] := by
  simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
    List.drop_succ_cons,List.drop_zero,Nat.add_zero]

/-- The actual suffix high exit is incompatible with the same phase74
window. The finite dual latch is imported unchanged. -/
theorem phase74_no_prefix6817_high (P C : List Nat)
    (hC : exitCarry C.reverse 0=1)
    (h : Accept closingEven P (6::8::17::C)) : False := by
  have hlen := accepted_length closingEven P (6::8::17::C) (by decide) h
  cases P with
  | nil => simp at hlen
  | cons a P =>
    cases P with
    | nil => simp at hlen
    | cons b P =>
      cases P with
      | nil => simp at hlen
      | cons d A =>
        have ha := h.1 a (by simp)
        have hb := h.1 b (by simp)
        have hd := h.1 d (by simp)
        have hk : exitCarry A.reverse 1≤1 :=
          exit_bound A.reverse 1 (by decide)
            (fun z hz => h.1 z (by simp [List.mem_reverse.mp hz]))
        have hp := take_window_prefix closingEven [a,b,d] A
        have hw := h.2.2.1
        change frameWindow closingEven ([a,b,d]++A) =
          []++(6::8::17::C)++[2] at hw
        rw [hw] at hp
        have hp' : prefixFrame closingEven [a,b,d] (exitCarry A.reverse 1) =
            [6,8,17] := by simpa [closingEven] using hp.symm
        rw [no1715_prefix_formula a b d _ ha hb hd hk] at hp'
        have hparts0 := List.cons.inj hp'
        have hparts1 := List.cons.inj hparts0.2
        have hparts2 := List.cons.inj hparts1.2
        obtain ⟨hb7,hd9,hk1⟩ := source6817 a b d _ ha hb hd hk
          hparts0.1 hparts1.1 hparts2.1
        subst b
        subst d
        have hlow : (9+(7+a/10)/10)/10=0 := by omega
        let L : Nat := if exitCarry (a::7::9::A) 0=0 then 0 else 1
        let B : Nat := if exitCarry (a::7::9::A).reverse 1=0 then 5 else 6
        have hwin : window (a::7::9::A) 0 1 [L] [B] [] =
            (6::8::17::C)++[2] := by
          have hw := h.2.2.1
          by_cases hl : exitCarry (a::7::9::A) 0=0 <;>
            by_cases hg : exitCarry (a::7::9::A).reverse 1=0
          all_goals simpa only [L,B,frameWindow,closingEven,hl,hg,
            if_pos,if_neg,List.nil_append] using hw
        have hdrop := congrArg (fun W : List Nat => W.drop 3) hwin
        change (window (a::7::9::A) 0 1 [L] [B] []).drop 3 =
          ((6::8::17::C)++[2]).drop 3 at hdrop
        rw [no1715_drop_three] at hdrop
        simp only [List.cons_append,List.drop_succ_cons,List.drop_zero] at hdrop
        rw [hlow,hk1] at hdrop
        simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hdrop
        apply N228ClosingPrefix174.dual_nine_latch_impossible A L
          (by dsimp [L]; split <;> omega)
          (fun x hx => h.1 x (by simp [hx])) hk1
        rw [hdrop]
        simpa [List.reverse_append,exit_append,exitCarry] using hC

/-- The same closing pair cannot return the original prefix 17,15. -/
theorem literal_closing_no_prefix1715 (P Z T : List Nat)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::15::T)) : False := by
  obtain ⟨A,rfl,b,g,w⟩ := phase75_exact_cut Z (17::15::T) h75
  cases A with
  | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at w
  | cons a A =>
    have ba := b a (by simp)
    have bA : bounded A := fun x hx => b x (by simp [hx])
    have hA := exit_bound A.reverse 0 (by decide) (by simpa [bounded] using bA)
    rw [high_cons] at g
    rw [aligned_cons] at w
    simp only [List.cons_append,List.cons.injEq] at w
    have ha : a=8 := by omega
    have hg : exitCarry A.reverse 0=1 := by omega
    subst a
    have wt : 15::T=NeutralRunInverse.aligned A 0 0++[4+exitCarry A 0] := by
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using w.2
    cases A with
    | nil => simp [exitCarry] at hg
    | cons c C =>
      have bc := bA c (by simp)
      have bC : bounded C := fun x hx => bA x (by simp [hx])
      have hC := exit_bound C.reverse 0 (by decide) (by simpa [bounded] using bC)
      rw [high_cons] at hg
      rw [aligned_cons] at wt
      simp only [List.cons_append,List.cons.injEq] at wt
      have hc : c=17 := by omega
      have hgC : exitCarry C.reverse 0=1 := by omega
      subst c
      exact phase74_no_prefix6817_high P C hgC h74

/-- The original final edge is retained separately at roots0,76,152. -/
theorem first228_no_prefix1715 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat) :
    Q (76*k.val)≠[17,15]++T := by
  intro hroot
  have hl := (literal_first228_iff_original Q).mpr h
  let s : Nat := (76*k.val+226)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=74 := by dsimp [s]; omega
  have hm1 : (s+1)%76=75 := by dsimp [s]; omega
  have hz : (s+2)%228=76*k.val := by dsimp [s]; omega
  have he0 := hl s hs
  have he1 := hl (s+1) hs1
  have h74 : Accept closingEven (Q s) (Q (s+1)) := by
    simpa only [hm,table74,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using he0
  have h75 : Accept closingOdd (Q (s+1)) (Q (76*k.val)) := by
    have ha : s+1+1=s+2 := by omega
    simpa only [hm1,table75,Nat.mod_eq_of_lt hs1,ha,hz] using he1
  rw [hroot] at h75
  exact literal_closing_no_prefix1715 (Q s) (Q (s+1)) T h74 h75

#print axioms phase74_no_prefix6817_high
#print axioms literal_closing_no_prefix1715
#print axioms first228_no_prefix1715
end N228ClosingHead17
