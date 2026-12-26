import P196.UniformCapGluing.RightPeriodSplit
import P196.UniformCapPrefixGraph.Orbit
import P196.UniformCapGluing.RightInteriorCoherence

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Backward use of the original stationary54--59 edges and moving60 collar
restricts the actual phase54 head to seven values. The same proof fixes
the phase59 and phase60 heads to10 and2. It makes no free-port or
whole-cap assertion. Four exact accepted support copies receive zero
repeated mathematical credit.
-/
namespace N76RightPhaseFiftyFourHeadSelection
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

private theorem high_arithmetic (u a b y z : Nat)
    (h : LocalEdge true false u a b y z) :
    ∃ k : Nat, k≤1 ∧
      y=(a+u/10)%10+(u+(a+(b+k)/10)/10)%10 ∧
      z=(b+(a+u/10)/10)%10+(a+(b+k)/10)%10 := by
  rcases h with ⟨e,k,_he,hk,_hm,hs⟩
  change some ((a+u/10)%10+(u+(a+(b+k)/10)/10)%10,
    (b+(a+u/10)/10)%10+(a+(b+k)/10)%10)=some (y,z) at hs
  have hp := Option.some.inj hs
  exact ⟨k,hk,(congrArg Prod.fst hp).symm,(congrArg Prod.snd hp).symm⟩

private theorem low_arithmetic_with_collar (u a b y z : Nat)
    (h : LocalEdge false false u a b y z) :
    ∃ k : Nat, k≤1 ∧
      y=(a+u/10)%10+(a+(b+k)/10)%10 ∧
      z=(b+(a+u/10)/10)%10+(b+k)%10 ∧
      (u+(a+(b+k)/10)/10)%10=(u+u/10)%10 := by
  rcases h with ⟨e,k,_he,hk,_hm,hs⟩
  by_cases hc : (u+(a+(b+k)/10)/10)%10=(u+u/10)%10
  · have hp :
        (a+u/10)%10+(a+(b+k)/10)%10=y ∧
        (b+(a+u/10)/10)%10+(b+k)%10=z := by
      simpa [localStep,hc] using hs
    exact ⟨k,hk,hp.1.symm,hp.2.symm,hc⟩
  · simp [localStep,hc] at hs

private theorem moving60_head_options (a b y z : Nat)
    (ha : a≤18) (hb : b≤18)
    (h : LocalEdge true true 2 a b y z) : a=2 ∨ a=11 := by
  rcases h with ⟨e,k,he,hk,_hm,hs⟩
  have inner : (e+k)/10≤1 := by omega
  have middle : (b+(e+k)/10)/10≤1 := by omega
  have outer : (a+(b+(e+k)/10)/10)/10≤1 := by omega
  have first : a%10+(2+(a+(b+(e+k)/10)/10)/10)%10=4 := by
    by_cases hf : a%10+(2+(a+(b+(e+k)/10)/10)/10)%10=4
    · exact hf
    · simp [localStep,hf] at hs
  have choices : (a+(b+(e+k)/10)/10)/10=0 ∨
      (a+(b+(e+k)/10)/10)/10=1 := by omega
  rcases choices with zero | one
  · simp only [zero,Nat.reduceAdd,Nat.reduceMod] at first
    omega
  · simp only [one,Nat.reduceAdd,Nat.reduceMod] at first
    omega

/-- Original phase54 heads and the closing phase59/60 heads. -/
theorem prefix_orbit_phase54_head_selection
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B) :
    ((A (54 : Fin 228) : Nat)=0 ∨ (A 54 : Nat)=2 ∨
      (A 54 : Nat)=4 ∨ (A 54 : Nat)=6 ∨ (A 54 : Nat)=11 ∨
      (A 54 : Nat)=13 ∨ (A 54 : Nat)=15) ∧
    ((A (55 : Fin 228) : Nat)=2 ∨ (A 55 : Nat)=4 ∨
      (A 55 : Nat)=6 ∨ (A 55 : Nat)=8) ∧
    (A (59 : Fin 228) : Nat)=10 ∧ (A (60 : Fin 228) : Nat)=2 := by
  have boundA (t : Fin 228) : (A t : Nat)≤18 :=
    Nat.le_of_lt_succ (A t).isLt
  have boundB (t : Fin 228) : (B t : Nat)≤18 :=
    Nat.le_of_lt_succ (B t).isLt
  have e60 := h (60 : Fin 228)
  change LocalEdge true true 2 (A 60) (B 60) (A 61) (B 61) at e60
  have options60 := moving60_head_options _ _ _ _ (boundA 60) (boundB 60) e60
  clear e60

  have e59 := h (59 : Fin 228)
  change LocalEdge false false 10 (A 59) (B 59) (A 60) (B 60) at e59
  obtain ⟨k59,hk59,first59,_second59,collar59⟩ :=
    low_arithmetic_with_collar 10 _ _ _ _ e59
  clear e59 _second59
  have q59 : ((B 59 : Nat)+k59)/10≤1 := by
    have bb := boundB 59
    omega
  have outer59bound : ((A 59 : Nat)+((B 59 : Nat)+k59)/10)/10≤1 := by
    have aa := boundA 59
    omega
  have outer59 : ((A 59 : Nat)+((B 59 : Nat)+k59)/10)/10=1 := by
    change (10+((A 59 : Nat)+((B 59 : Nat)+k59)/10)/10)%10=1 at collar59
    omega
  have options59 : (A 59 : Nat)=10 ∨ (A 59 : Nat)=15 := by
    have aa := boundA 59
    simp only [Nat.reduceDiv] at first59
    rcases options60 with two | eleven <;> omega
  clear collar59

  have e58 := h (58 : Fin 228)
  change LocalEdge true false 14 (A 58) (B 58) (A 59) (B 59) at e58
  obtain ⟨k58,hk58,first58,_second58⟩ := high_arithmetic 14 _ _ _ _ e58
  clear e58 _second58
  have q58 : ((B 58 : Nat)+k58)/10≤1 := by
    have bb := boundB 58
    omega
  have outer58bound : ((A 58 : Nat)+((B 58 : Nat)+k58)/10)/10≤1 := by
    have aa := boundA 58
    omega
  have selected58 : (A 59 : Nat)=10 ∧
      ((A 58 : Nat)=5 ∨ (A 58 : Nat)=14) := by
    have aa := boundA 58
    have cases58 : ((A 58 : Nat)+((B 58 : Nat)+k58)/10)/10=0 ∨
        ((A 58 : Nat)+((B 58 : Nat)+k58)/10)/10=1 := by omega
    rcases cases58 with q | q <;>
      simp only [q,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod]
        at first58 <;> omega
  have a59 : (A 59 : Nat)=10 := selected58.1
  have a60 : (A 60 : Nat)=2 := by
    simp only [a59,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first59
    rcases options60 with two | eleven <;> omega
  clear first58 first59 options59 options60

  have e57 := h (57 : Fin 228)
  change LocalEdge false false 16 (A 57) (B 57) (A 58) (B 58) at e57
  obtain ⟨k57,hk57,first57,_second57,collar57⟩ :=
    low_arithmetic_with_collar 16 _ _ _ _ e57
  clear e57 _second57
  have q57 : ((B 57 : Nat)+k57)/10≤1 := by
    have bb := boundB 57
    omega
  have outer57bound : ((A 57 : Nat)+((B 57 : Nat)+k57)/10)/10≤1 := by
    have aa := boundA 57
    omega
  have outer57 : ((A 57 : Nat)+((B 57 : Nat)+k57)/10)/10=1 := by
    change (16+((A 57 : Nat)+((B 57 : Nat)+k57)/10)/10)%10=7 at collar57
    omega
  have options57 : (A 57 : Nat)=12 ∨ (A 57 : Nat)=16 := by
    have aa := boundA 57
    simp only [Nat.reduceDiv] at first57
    rcases selected58.2 with five | fourteen <;> omega
  clear first57 collar57 selected58

  have e56 := h (56 : Fin 228)
  change LocalEdge true false 8 (A 56) (B 56) (A 57) (B 57) at e56
  obtain ⟨k56,hk56,first56,_second56⟩ := high_arithmetic 8 _ _ _ _ e56
  clear e56 _second56
  have q56 : ((B 56 : Nat)+k56)/10≤1 := by
    have bb := boundB 56
    omega
  have outer56bound : ((A 56 : Nat)+((B 56 : Nat)+k56)/10)/10≤1 := by
    have aa := boundA 56
    omega
  have options56 : (A 56 : Nat)=4 ∨ (A 56 : Nat)=8 ∨
      (A 56 : Nat)=13 ∨ (A 56 : Nat)=17 := by
    have aa := boundA 56
    have cases56 : ((A 56 : Nat)+((B 56 : Nat)+k56)/10)/10=0 ∨
        ((A 56 : Nat)+((B 56 : Nat)+k56)/10)/10=1 := by omega
    rcases cases56 with q | q <;>
      simp only [q,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,
        Nat.add_zero] at first56 <;> omega
  clear first56 options57

  have e55 := h (55 : Fin 228)
  change LocalEdge false false 4 (A 55) (B 55) (A 56) (B 56) at e55
  obtain ⟨k55,hk55,first55,_second55,collar55⟩ :=
    low_arithmetic_with_collar 4 _ _ _ _ e55
  clear e55 _second55
  have q55 : ((B 55 : Nat)+k55)/10≤1 := by
    have bb := boundB 55
    omega
  have outer55bound : ((A 55 : Nat)+((B 55 : Nat)+k55)/10)/10≤1 := by
    have aa := boundA 55
    omega
  have outer55 : ((A 55 : Nat)+((B 55 : Nat)+k55)/10)/10=0 := by
    change (4+((A 55 : Nat)+((B 55 : Nat)+k55)/10)/10)%10=4 at collar55
    omega
  have options55 : (A 55 : Nat)=2 ∨ (A 55 : Nat)=4 ∨
      (A 55 : Nat)=6 ∨ (A 55 : Nat)=8 := by
    simp only [Nat.reduceDiv,Nat.add_zero] at first55
    rcases options56 with four | eight | thirteen | seventeen <;> omega
  clear first55 collar55 options56

  have e54 := h (54 : Fin 228)
  change LocalEdge true false 2 (A 54) (B 54) (A 55) (B 55) at e54
  obtain ⟨k54,hk54,first54,_second54⟩ := high_arithmetic 2 _ _ _ _ e54
  clear e54 _second54
  have q54 : ((B 54 : Nat)+k54)/10≤1 := by
    have bb := boundB 54
    omega
  have outer54bound : ((A 54 : Nat)+((B 54 : Nat)+k54)/10)/10≤1 := by
    have aa := boundA 54
    omega
  have options54 : (A 54 : Nat)=0 ∨ (A 54 : Nat)=2 ∨
      (A 54 : Nat)=4 ∨ (A 54 : Nat)=6 ∨ (A 54 : Nat)=11 ∨
      (A 54 : Nat)=13 ∨ (A 54 : Nat)=15 := by
    have aa := boundA 54
    have cases54 : ((A 54 : Nat)+((B 54 : Nat)+k54)/10)/10=0 ∨
        ((A 54 : Nat)+((B 54 : Nat)+k54)/10)/10=1 := by omega
    rcases cases54 with q | q <;>
      simp only [q,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,
        Nat.add_zero] at first54 <;> omega
  exact ⟨options54,options55,a59,a60⟩

/-- The same restriction holds for original physical rows with variable widths. -/
theorem right228_phase54_head_selection
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length) :
    (coeff (R 54) 0=0 ∨ coeff (R 54) 0=2 ∨
      coeff (R 54) 0=4 ∨ coeff (R 54) 0=6 ∨ coeff (R 54) 0=11 ∨
      coeff (R 54) 0=13 ∨ coeff (R 54) 0=15) ∧
    (coeff (R 55) 0=2 ∨ coeff (R 55) 0=4 ∨
      coeff (R 55) 0=6 ∨ coeff (R 55) 0=8) ∧
    coeff (R 59) 0=10 ∧ coeff (R 60) 0=2 := by
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have chosen := prefix_orbit_phase54_head_selection
    (capA 0 R ret) (capB 0 R ret) orbit
  change ((R 54).headD 0=0 ∨ (R 54).headD 0=2 ∨
      (R 54).headD 0=4 ∨ (R 54).headD 0=6 ∨ (R 54).headD 0=11 ∨
      (R 54).headD 0=13 ∨ (R 54).headD 0=15) ∧
    ((R 55).headD 0=2 ∨ (R 55).headD 0=4 ∨
      (R 55).headD 0=6 ∨ (R 55).headD 0=8) ∧
    (R 59).headD 0=10 ∧ (R 60).headD 0=2 at chosen
  simpa only [coeff_zero] using chosen

#print axioms prefix_orbit_phase54_head_selection
#print axioms right228_phase54_head_selection
end N76RightPhaseFiftyFourHeadSelection
