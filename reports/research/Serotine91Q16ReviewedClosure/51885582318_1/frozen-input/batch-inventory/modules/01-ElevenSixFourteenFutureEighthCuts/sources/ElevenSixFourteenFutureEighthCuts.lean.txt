import P196.Direct196Nongrowth.ElevenSixFourteenIncomingEighth
import P196.Direct196Nongrowth.ElevenSixFourteenFutureSeventhCuts

/-!
The SAME incoming corridor propagates the Q5=16/17 reflected cuts through
index7. A generic actual-column lemma is used immediately in the canonical
wrapper. The entire FutureSeventhCuts conclusion remains the first conjunct.
The public actual premises are unchanged. All new modules remain contingent
on their original strict compilation, replay, and full-type/axiom audits.
-/
namespace P196.Direct196Nongrowth.ElevenSixFourteenFutureEighthCuts
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem back_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) :
    carry q (L-i) = (q i + carry q (L-(i+1))) / 10 := by
  have h := (folded_carry_transition q L i hi hq.2.2.2.1).2
  have he : L-1-i = L-(i+1) := by omega
  simpa only [he] using h

theorem physical_reflected_nine_transport
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i < L)
    (hU0 : carry u L = 0)
    (hT0 : carry (nextColumns u L) L = 0)
    (hUL : carry u i = 1) (hUB : carry u (L-i) = 0)
    (hTL : carry (nextColumns u L) i = 0)
    (hTB : carry (nextColumns u L) (L-i) = 1)
    (hui : u i ≤ 3 ∨ u i = 9) :
    let T := nextColumns u L
    let R := nextColumns T L
    u i = 9 ∧ carry u (L-(i+1)) = 0 ∧ T i = 9 ∧
    carry T (L-(i+1)) = 1 ∧ R i = 9 ∧
    carry R (L-i) = carry R (L-(i+1)) ∧
    carry u (i+1) = 1 ∧ carry T (i+1) = 0 := by
  let T := nextColumns u L
  let R := nextColumns T L
  change carry T L = 0 at hT0
  change carry T i = 0 at hTL
  change carry T (L-i) = 1 at hTB
  have wU : nextWidth u L = L := by simp [nextWidth,hU0]
  have wT : nextWidth T L = L := by simp [nextWidth,hT0]
  have hT : Admissible L T := by
    have h := NormalizationBridge.admissible_next u L hu
    simpa only [wU] using h
  have hR : Admissible L R := by
    have h := NormalizationBridge.admissible_next T L hT
    simpa only [wT] using h
  have ubNext := carry_bounded u L hu.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  have tbNext := carry_bounded T L hT.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  have rbNext := carry_bounded R L hR.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  have uBack := back_equation u L i hu (by omega)
  change carry u (L-i) = (u i + carry u (L-(i+1))) / 10 at uBack
  have tBack := back_equation T L i hT (by omega)
  change carry T (L-i) = (T i + carry T (L-(i+1))) / 10 at tBack
  have rBack := back_equation R L i hR (by omega)
  change carry R (L-i) = (R i + carry R (L-(i+1))) / 10 at rBack
  have hind : L-1-i = L-(i+1) := by omega
  have uEmit := folded_emission_no_overflow u L i (by omega) hu.2.2.2.1 hU0
  rw [hind] at uEmit
  change T i = (u i + carry u i) % 10 + (u i + carry u (L-(i+1))) % 10 at uEmit
  have tEmit := folded_emission_no_overflow T L i (by omega) hT.2.2.2.1 hT0
  rw [hind] at tEmit
  change R i = (T i + carry T i) % 10 + (T i + carry T (L-(i+1))) % 10 at tEmit
  have huNine : u i = 9 := by
    rcases hui with hsmall | hnine
    · have hLowBound : u i + carry u i < 10 := by omega
      have hBackBound : u i + carry u (L-(i+1)) < 10 := by omega
      rw [Nat.mod_eq_of_lt hLowBound, Nat.mod_eq_of_lt hBackBound] at uEmit
      have htSmall : T i ≤ 8 := by omega
      omega
    · exact hnine
  have huBackZero : carry u (L-(i+1)) = 0 := by omega
  have htNine : T i = 9 := by omega
  have htBackOne : carry T (L-(i+1)) = 1 := by omega
  have hrNine : R i = 9 := by omega
  have hrBackEq : carry R (L-i) = carry R (L-(i+1)) := by omega
  have huLowNext : carry u (i+1) = 1 := by
    change (u i + carry u i) / 10 = 1
    omega
  have htLowNext : carry T (i+1) = 0 := by
    change (T i + carry T i) / 10 = 0
    omega
  exact ⟨huNine,huBackZero,htNine,htBackOne,hrNine,hrBackEq,huLowNext,htLowNext⟩

theorem actual196_future_eighth_cuts
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (hp : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = [1,7,15,11,6,14])
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (nextColumns (columnSum d L) L) L = 0)
    (hcR : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (hcQ : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L = 1)
    (hcS : carry (nextColumns (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L) (L+1) = 0)
    (hcZ : carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L) (L+1)) (L+1) = 0)
    (hpal : Palindrome (orbit 196 (t+7))) :
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    (10 ≤ L ∧ (Q 5 = 15 ∨ Q 5 = 16 ∨ Q 5 = 17) ∧
    (u 6 = 1 ∨ u 6 = 2 ∨ u 6 = 3 ∨ u 6 = 9) ∧
    (Q 5 = 16 →
      u 6 = 9 ∧ carry u (L-7) = 0 ∧ T 6 = 9 ∧
      carry T (L-7) = 1 ∧ R 6 = 9 ∧ carry R (L-7) = 0) ∧
    (Q 5 = 17 →
      u 6 = 9 ∧ carry u (L-7) = 0 ∧ T 6 = 9 ∧
      carry T (L-7) = 1 ∧ R 6 = 9 ∧ carry R (L-7) = 1)) ∧
    (Q 5 = 16 ∨ Q 5 = 17 →
      11 ≤ L ∧ u 7 = 9 ∧ T 7 = 9 ∧ R 7 = 9 ∧
      carry u (L-8) = 0 ∧ carry T (L-8) = 1 ∧
      carry R (L-8) = Q 5 - 16 ∧
      carry u 8 = 1 ∧ carry T 8 = 0) := by
  have hparent := ElevenSixFourteenFutureSeventhCuts.actual196_future_seventh_cuts
    t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal
  have hsix := ElevenSixFourteenSixthCoupling.actual196_six_fourteen_future_sixth
    t d L hd hL hp hcU hcT hcR
  let u := columnSum d L
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hu : Admissible L u := NormalizationBridge.canonical_admissible (orbit 196 t) d L hd
  have hTL6 : carry T 6 = 0 := hsix.2.2.2.2.1
  refine ⟨hparent,?_⟩
  intro hhigh
  have hc : u 6 = 9 ∧ carry u (L-7) = 0 ∧ T 6 = 9 ∧
      carry T (L-7) = 1 ∧ R 6 = 9 ∧ carry R (L-7) = Q 5 - 16 := by
    rcases hhigh with h16 | h17
    · obtain ⟨hu6,hUB7,hT6,hTB7,hR6,hRB7⟩ := hparent.2.2.2.1 h16
      refine ⟨hu6,hUB7,hT6,hTB7,hR6,?_⟩
      change carry R (L-7) = 0 at hRB7
      change Q 5 = 16 at h16
      omega
    · obtain ⟨hu6,hUB7,hT6,hTB7,hR6,hRB7⟩ := hparent.2.2.2.2 h17
      refine ⟨hu6,hUB7,hT6,hTB7,hR6,?_⟩
      change carry R (L-7) = 1 at hRB7
      change Q 5 = 17 at h17
      omega
  obtain ⟨hu6,hUB7,hT6,hTB7,_hR6,hRB7⟩ := hc
  obtain ⟨hL11,hIncoming⟩ :=
    ElevenSixFourteenIncomingEighth.actual196_eighth_restriction t d L hd hL hp hu6
  change u 7 ≤ 2 ∨ u 7 = 9 at hIncoming
  have hu5 := congrArg (fun w : List Nat => w.getD 5 0) hp
  change u 5 = 14 at hu5
  have hUL5 := carry_bounded u L hu.2.2.1 5 (by omega)
  have hUL6 : carry u 6 = 1 := by
    change (u 5 + carry u 5) / 10 = 1
    omega
  have hUL7 : carry u 7 = 1 := by
    change (u 6 + carry u 6) / 10 = 1
    omega
  have hTL7 : carry T 7 = 0 := by
    change (T 6 + carry T 6) / 10 = 0
    omega
  have hTransport := physical_reflected_nine_transport u L 7 hu (by omega)
    hcU hcT hUL7 hUB7 hTL7 hTB7 (by omega)
  obtain ⟨hu7,hUB8,hT7,hTB8,hR7,hRBEq,hUL8,hTL8⟩ := hTransport
  change carry u (L-8) = 0 at hUB8
  change carry T (L-8) = 1 at hTB8
  change carry R (L-7) = carry R (L-8) at hRBEq
  exact ⟨hL11,hu7,hT7,hR7,hUB8,hTB8,hRBEq.symm.trans hRB7,hUL8,hTL8⟩

#print axioms physical_reflected_nine_transport
#print axioms actual196_future_eighth_cuts
end P196.Direct196Nongrowth.ElevenSixFourteenFutureEighthCuts
