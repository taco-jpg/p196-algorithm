import P196.N228ClosingPrefix.Core
import P196.N76LiteralBridge.PeriodicAdapter

namespace N228ClosingHead18
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge N228ClosingPrefix
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem short74_window_checked : ∀ a b : Fin 19,
    frameWindow closingEven [a.val,b.val] ≠ [6,9,2] := by
  decide +kernel

/-- The complete short window retains the actual final border. -/
theorem phase74_not_six_nine (P : List Nat)
    (h : Accept closingEven P [6,9]) : False := by
  have hlen := accepted_length closingEven P [6,9] (by decide) h
  cases P with
  | nil => simp at hlen
  | cons a P =>
    cases P with
    | nil => simp at hlen
    | cons b P =>
      cases P with
      | nil =>
        have ha : a≤18 := h.1 a (by simp)
        have hb : b≤18 := h.1 b (by simp)
        have hw := h.2.2.1
        change frameWindow closingEven [a,b] = [6,9,2] at hw
        exact short74_window_checked ⟨a,by omega⟩ ⟨b,by omega⟩ hw
      | cons c P => simp at hlen

/-- An actual closing pair returning head18 has a physical third cell. -/
theorem literal_closing_head18_minimum_width (P Z T : List Nat)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (18::T)) :
    3≤(18::T).length := by
  obtain ⟨A,rfl,b,g,w⟩ := phase75_exact_cut Z (18::T) h75
  have hlen := accepted_length closingOdd (6::A) (18::T) (by decide) h75
  cases A with
  | nil =>
    simp [NeutralRunInverse.aligned,digits,exitCarry] at w
  | cons a A =>
    cases A with
    | nil =>
      have hg : a/10=0 := by simpa [exitCarry] using g
      have hw : 18::T = [a%10+a%10,4+a/10] := by
        simpa [NeutralRunInverse.aligned,digits,exitCarry] using w
      simp only [List.cons.injEq] at hw
      have ha : a=9 := by omega
      subst a
      exact False.elim (phase74_not_six_nine P h74)
    | cons d D =>
      simp only [List.length_cons] at hlen ⊢
      omega

theorem first228_head18_minimum_width (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=18::T) :
    3≤(Q (76*k.val)).length := by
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
  have h75 : Accept closingOdd (Q (s+1)) (18::T) := by
    have ha : s+1+1=s+2 := by omega
    simpa only [hm1,table75,Nat.mod_eq_of_lt hs1,ha,hz,hroot] using he1
  have hw := literal_closing_head18_minimum_width (Q s) (Q (s+1)) T h74 h75
  simpa only [hroot,List.cons_append,List.nil_append] using hw

#print axioms phase74_not_six_nine
#print axioms literal_closing_head18_minimum_width
#print axioms first228_head18_minimum_width
end N228ClosingHead18
