import P196.UniformCapPrefixGraph.Orbit
import P196.UniformCapGluing.RightInteriorCoherence
import P196.UniformCapGluing.RightPeriodSplit

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
A reusable original80 head8 obstruction for second6,7,10,11,15,16.
The original80--83 proof tail is retained from the original78 pair cut;
only the initial second-coefficient case list is extended by15 and16.
All retained tail reasoning and five routine supports receive zero
repeated mathematical credit. The final guard is original moving83.
-/
namespace N76RightPhaseEightyHead8SecondCut
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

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

private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

theorem prefix_orbit_phase80_head8_second_obstruction
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a80 : (A (80 : Fin 228) : Nat)=8)
    (b80 : (B (80 : Fin 228) : Nat)=6 ∨ (B 80 : Nat)=7 ∨
      (B 80 : Nat)=10 ∨ (B 80 : Nat)=11 ∨
      (B 80 : Nat)=15 ∨ (B 80 : Nat)=16) : False := by
  have e80 := h (80 : Fin 228)
  change LocalEdge true false 8 (A 80) (B 80) (A 81) (B 81) at e80
  obtain ⟨k80,hk80,first80,second80⟩ := high_arithmetic 8 _ _ _ _ e80
  have b80bound : (B (80 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 80).isLt
  have q80bound : ((B 80 : Nat)+k80)/10≤1 := by omega
  have inner80 : (8+((B 80 : Nat)+k80)/10)/10=0 := by omega
  have a81 : (A (81 : Fin 228) : Nat)=16 := by
    rw [a80,inner80] at first80
    simpa only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using first80
  have b81 : (B (81 : Fin 228) : Nat)=9 ∨ (B 81 : Nat)=10 ∨
      (B 81 : Nat)=14 ∨ (B 81 : Nat)=15 := by
    have ks : k80=0 ∨ k80=1 := by omega
    rcases b80 with hb|hb|hb|hb|hb|hb <;> rcases ks with hk|hk <;>
      rw [a80,hb,hk] at second80 <;>
      simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at second80 <;> omega
  clear e80 first80 second80

  have e81 := h (81 : Fin 228)
  change LocalEdge false false 16 (A 81) (B 81) (A 82) (B 82) at e81
  obtain ⟨k81,hk81,first81,second81,_collar81⟩ :=
    low_arithmetic_with_collar 16 _ _ _ _ e81
  have cases82 :
      ((A (82 : Fin 228) : Nat)=13 ∧ (B (82 : Fin 228) : Nat)=9) ∨
      ((A (82 : Fin 228) : Nat)=14 ∧
        ((B 82 : Nat)=0 ∨ (B 82 : Nat)=1 ∨ (B 82 : Nat)=2 ∨
         (B 82 : Nat)=9 ∨ (B 82 : Nat)=10 ∨ (B 82 : Nat)=11 ∨
         (B 82 : Nat)=12)) := by
    have ks : k81=0 ∨ k81=1 := by omega
    rcases b81 with hb|hb|hb|hb <;> rcases ks with hk|hk <;>
      rw [a81,hb,hk] at first81 second81 <;>
      simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first81 second81 <;>
      omega
  clear e81 first81 second81 _collar81

  have e82 := h (82 : Fin 228)
  change LocalEdge true false 14 (A 82) (B 82) (A 83) (B 83) at e82
  obtain ⟨k82,hk82,first82,second82⟩ := high_arithmetic 14 _ _ _ _ e82
  have cases83 : (A (83 : Fin 228) : Nat)=9 ∨
      ((A (83 : Fin 228) : Nat)=10 ∧ (B (83 : Fin 228) : Nat)≤8) := by
    have ks : k82=0 ∨ k82=1 := by omega
    rcases cases82 with ⟨ha,hb⟩|⟨ha,hb⟩
    · rcases ks with hk|hk <;> rw [ha,hb,hk] at first82 <;>
        simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first82 <;> omega
    · rcases hb with hb|hb|hb|hb|hb|hb|hb <;> rcases ks with hk|hk <;>
        rw [ha,hb,hk] at first82 second82 <;>
        simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first82 second82 <;>
        omega
  clear e82 first82 second82

  have e83 := h (83 : Fin 228)
  change LocalEdge false true 10 (A 83) (B 83) (A 84) (B 84) at e83
  rcases e83 with ⟨e,k,he,hk,_hm,hs⟩
  have b83bound : (B (83 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 83).isLt
  have inner83 : (e+k)/10≤1 := by omega
  have middle83 : ((B 83 : Nat)+(e+k)/10)/10≤1 := by omega
  rcases cases83 with ha|⟨ha,hb⟩
  · have qs : ((B 83 : Nat)+(e+k)/10)/10=0 ∨
        ((B 83 : Nat)+(e+k)/10)/10=1 := by omega
    rcases qs with hq|hq <;> simp [localStep,ha,hq] at hs
  · have hq : ((B 83 : Nat)+(e+k)/10)/10=0 := by omega
    simp [localStep,ha,hq] at hs

theorem right228_phase80_head8_second_obstruction
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ t : Fin 228,3≤(R t).length)
    (a80 : coeff (R 80) 0=8)
    (b80 : coeff (R 80) 1=6 ∨ coeff (R 80) 1=7 ∨
      coeff (R 80) 1=10 ∨ coeff (R 80) 1=11 ∨
      coeff (R 80) 1=15 ∨ coeff (R 80) 1=16) : False := by
  have hr := returning_right R h
  have hp := returning_right_prefix_orbit (0 : Fin 2) R hr hw
  exact prefix_orbit_phase80_head8_second_obstruction (capA 0 R hr) (capB 0 R hr) hp
    (by simpa only [capA,coeff_zero] using a80)
    (by simpa only [capB,coeff_one] using b80)

#print axioms prefix_orbit_phase80_head8_second_obstruction
#print axioms right228_phase80_head8_second_obstruction
end N76RightPhaseEightyHead8SecondCut
