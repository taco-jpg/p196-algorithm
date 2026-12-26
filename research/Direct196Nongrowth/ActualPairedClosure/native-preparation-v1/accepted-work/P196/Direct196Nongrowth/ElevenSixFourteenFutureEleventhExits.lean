import P196.Direct196Nongrowth.ElevenSixFourteenIncomingEleventh
import P196.Direct196Nongrowth.ElevenSixFourteenFutureTenthCuts
import P196.Direct196Nongrowth.ElevenSixFourteenReflectedExitTransport

/-! SAME canonical index10 exits; actual reflection excludes widths16/17.
The whole parent and complete generic carry correlations are retained.
No original public premise is added; new source claims await native verification. -/
namespace P196.Direct196Nongrowth.ElevenSixFourteenFutureEleventhExits
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem reflected_exit_width
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 16 ≤ L)
    (hu5 : u 5 = 14) (hu8 : u 8 = 9) (h10 : u 10 ≤ 5 ∨ u 10 = 9) :
    18 ≤ L := by
  by_cases hwide : 18 ≤ L
  · exact hwide
  have hcases : L = 16 ∨ L = 17 := by omega
  rcases hcases with h16 | h17
  · have h := hu.2.2.2.1 10 (by omega)
    have hi : L-1-10 = 5 := by omega
    rw [hi,hu5] at h
    omega
  · have h := hu.2.2.2.2 8 (by omega) (by omega)
    rw [hu8] at h
    omega

theorem actual196_future_eleventh_exits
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
    let eta := carry u (L-11)
    let theta := carry T (L-11)
    let phi := carry R (L-11)
    ((((10 ≤ L ∧ (Q 5 = 15 ∨ Q 5 = 16 ∨ Q 5 = 17) ∧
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
      carry u 8 = 1 ∧ carry T 8 = 0)) ∧
    (Q 5 = 16 ∨ Q 5 = 17 →
      12 ≤ L ∧ u 8 = 9 ∧ T 8 = 9 ∧ R 8 = 9 ∧
      carry u (L-9) = 0 ∧ carry T (L-9) = 1 ∧
      carry R (L-9) = Q 5 - 16 ∧
      carry u 9 = 1 ∧ carry T 9 = 0)) ∧
    (Q 5 = 16 ∨ Q 5 = 17 →
      16 ≤ L ∧ u 9 = 9 ∧ T 9 = 9 ∧ R 9 = 9 ∧
      carry u (L-10) = 0 ∧ carry T (L-10) = 1 ∧
      carry R (L-10) = Q 5 - 16 ∧
      carry u 10 = 1 ∧ carry T 10 = 0)) ∧
    (Q 5 = 16 ∨ Q 5 = 17 →
      18 ≤ L ∧ (eta ≤ 1 ∧ theta ≤ 1 ∧ phi ≤ 1 ∧
    (u 10 = 4 ∨ u 10 = 5 ∨ u 10 = 9) ∧
    (u 10 = 9 →
      eta = 0 ∧ T 10 = 9 ∧ theta = 1 ∧ R 10 = 9 ∧
      carry R (L-10) = phi ∧ carry u 11 = 1 ∧ carry T 11 = 0) ∧
    (u 10 = 4 → eta = 0 →
      T 10 = 9 ∧ R 10 = 9 ∧ theta = 1 ∧ carry R (L-10) = phi ∧
      carry u 11 = 0 ∧ carry T 11 = 0) ∧
    (u 10 = 4 → eta = 1 →
      T 10 = 10 ∧ R 10 = theta ∧ carry R (L-10) = 0 ∧
      carry u 11 = 0 ∧ carry T 11 = 1) ∧
    (u 10 = 5 →
      T 10 = 11+eta ∧ R 10 = 2+2*eta+theta ∧ R 10 ≤ 5 ∧
      carry R (L-10) = 0 ∧ carry u 11 = 0 ∧ carry T 11 = 1)) ∧
      carry R (L-10) = Q 5 - 16 ∧
      (u 10 = 5 → Q 5 = 16) ∧
      (u 10 = 4 → eta = 1 → Q 5 = 16) ∧
      (Q 5 = 17 →
        eta = 0 ∧ theta = 1 ∧ phi = 1 ∧ T 10 = 9 ∧ R 10 = 9 ∧
        carry T 11 = 0 ∧
        ((u 10 = 4 ∧ carry u 11 = 0) ∨ (u 10 = 9 ∧ carry u 11 = 1)))) := by
  have hparent := ElevenSixFourteenFutureTenthCuts.actual196_future_tenth_cuts
    t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal
  let u := columnSum d L
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-11)
  let theta := carry T (L-11)
  let phi := carry R (L-11)
  have hu : Admissible L u := NormalizationBridge.canonical_admissible (orbit 196 t) d L hd
  refine ⟨hparent,?_⟩
  intro hhigh
  change Q 5 = 16 ∨ Q 5 = 17 at hhigh
  have hu6 : u 6 = 9 := by
    rcases hhigh with h16 | h17
    · exact (hparent.1.1.1.2.2.2.1 h16).1
    · exact (hparent.1.1.1.2.2.2.2 h17).1
  have hu7 : u 7 = 9 := (hparent.1.1.2 hhigh).2.1
  have hu8 : u 8 = 9 := (hparent.1.2 hhigh).2.1
  obtain ⟨hL16,hu9,_hT9,_hR9,hUB10,hTB10,hRB10,hUL10,hTL10⟩ := hparent.2 hhigh
  obtain ⟨_hL14,hIncoming⟩ :=
    ElevenSixFourteenIncomingEleventh.actual196_eleventh_restriction
      t d L hd hL hp hu6 hu7 hu8 hu9
  change u 10 ≤ 5 ∨ u 10 = 9 at hIncoming
  change carry R (L-10) = Q 5 - 16 at hRB10
  have hu5 := congrArg (fun w : List Nat => w.getD 5 0) hp
  change u 5 = 14 at hu5
  have hL18 := reflected_exit_width u L hu hL16 hu5 hu8 hIncoming
  have hGeneric := ElevenSixFourteenReflectedExitTransport.physical_reflected_five_nine_transport
    u L 10 hu (by omega) hcU hcT hUL10 hUB10 hTL10 hTB10 hIncoming
  have hGenericFull := hGeneric
  obtain ⟨hEta,hTheta,hPhi,hCases,hNine,hFour0,hFour1,hFive⟩ := hGeneric
  change eta ≤ 1 at hEta
  change theta ≤ 1 at hTheta
  change phi ≤ 1 at hPhi
  change u 10 = 4 ∨ u 10 = 5 ∨ u 10 = 9 at hCases
  refine ⟨hL18,hGenericFull,hRB10,?_,?_,?_⟩
  · intro hfive
    have hz := (hFive hfive).2.2.2.1
    change carry R (L-10) = 0 at hz
    rcases hhigh with h16 | h17
    · exact h16
    · omega
  · intro hfour heta
    have hz := (hFour1 hfour heta).2.2.1
    change carry R (L-10) = 0 at hz
    rcases hhigh with h16 | h17
    · exact h16
    · omega
  · intro h17
    change Q 5 = 17 at h17
    have hRB17 : carry R (L-10) = 1 := by omega
    rcases hCases with hfour | hfive | hnine
    · have heta0 : eta = 0 := by
        by_cases hz : eta = 0
        · exact hz
        · have ho : eta = 1 := by omega
          have hrZero := (hFour1 hfour ho).2.2.1
          change carry R (L-10) = 0 at hrZero
          omega
      obtain ⟨ht,hr,htheta,hEq,hUL,hTL⟩ := hFour0 hfour heta0
      change carry R (L-10) = phi at hEq
      exact ⟨heta0,htheta,hEq.symm.trans hRB17,ht,hr,hTL,Or.inl ⟨hfour,hUL⟩⟩
    · have hz := (hFive hfive).2.2.2.1
      change carry R (L-10) = 0 at hz
      omega
    · obtain ⟨heta0,ht,htheta,hr,hEq,hUL,hTL⟩ := hNine hnine
      change carry R (L-10) = phi at hEq
      exact ⟨heta0,htheta,hEq.symm.trans hRB17,ht,hr,hTL,Or.inr ⟨hnine,hUL⟩⟩

theorem actual196_future_eleventh_width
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
    Q 5 = 16 ∨ Q 5 = 17 → 21 ≤ L ∧ (Q 5 = 17 → 23 ≤ L) := by
  have h := actual196_future_eleventh_exits
    t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal
  let u := columnSum d L
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  change Q 5 = 16 ∨ Q 5 = 17 → 21 ≤ L ∧ (Q 5 = 17 → 23 ≤ L)
  intro hhigh
  obtain ⟨hL18,_hGeneric,_hRB,_hFive,_hFour,hSeventeen⟩ := h.2 hhigh
  obtain ⟨_hL11,_hu7,_hT7,_hR7,_hUB8,_hTB8,_hRB8,hUL8,_hTL8⟩ :=
    h.1.1.1.2 hhigh
  obtain ⟨_hL12,_hu8,_hT8,_hR8,_hUB9,_hTB9,_hRB9,hUL9,_hTL9⟩ :=
    h.1.1.2 hhigh
  obtain ⟨_hL16,_hu9,_hT9,_hR9,hUB10,_hTB10,_hRB10,hUL10,_hTL10⟩ :=
    h.1.2 hhigh
  change carry u 8 = 1 at hUL8
  change carry u 9 = 1 at hUL9
  change carry u 10 = 1 at hUL10
  change carry u (L-10) = 0 at hUB10
  have hL21 : 21 ≤ L := by
    by_cases hwide : 21 ≤ L
    · exact hwide
    have hcases : L = 18 ∨ L = 19 ∨ L = 20 := by omega
    rcases hcases with h18 | h19 | h20
    · have hi : L-10 = 8 := by omega
      rw [hi,hUL8] at hUB10
      omega
    · have hi : L-10 = 9 := by omega
      rw [hi,hUL9] at hUB10
      omega
    · have hi : L-10 = 10 := by omega
      rw [hi,hUL10] at hUB10
      omega
  refine ⟨hL21,?_⟩
  intro h17
  obtain ⟨hEta0,hTheta1,_hPhi1,_hT10,_hR10,hTL11,_hCases⟩ := hSeventeen h17
  change carry u (L-11) = 0 at hEta0
  change carry T (L-11) = 1 at hTheta1
  change carry T 11 = 0 at hTL11
  by_cases hwide : 23 ≤ L
  · exact hwide
  have hcases : L = 21 ∨ L = 22 := by omega
  rcases hcases with h21 | h22
  · have hi : L-11 = 10 := by omega
    rw [hi,hUL10] at hEta0
    omega
  · have hi : L-11 = 11 := by omega
    rw [hi,hTL11] at hTheta1
    omega


#print axioms reflected_exit_width
#print axioms actual196_future_eleventh_exits
#print axioms actual196_future_eleventh_width
end P196.Direct196Nongrowth.ElevenSixFourteenFutureEleventhExits
