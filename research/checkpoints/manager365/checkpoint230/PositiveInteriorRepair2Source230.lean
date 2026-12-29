import P196.Direct196Nongrowth.KFourUnitFourThirdHistory
import P196.Direct196Nongrowth.KFourUnitFourPositiveInteriorCore
import P196.Direct196Nongrowth.KFourPositiveExitResetCore

/-! The selected E1=1 branch has an actual first departure before a later
high E coefficient. Its SAME X/Y/Z ancestry satisfies the following
uniform incoming balance and exact drop/terminal-guard restriction.
All three initial Y/Z alternatives remain explicit. SOURCE_ONLY_UNCOMPILED.
No new actual row or finite-width control is selected. -/
namespace Direct196Nongrowth.KFourUnitFourPositiveInterior

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.FourEntryStrong
open Direct196Nongrowth.FullProfiledFrontier
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourPositiveInteriorCore

set_option autoImplicit false
set_option Elab.async false

/-- Literal result type of the frozen three-incoming supplier, renamed
only in its width variables. No field or alternative is removed. -/
def RetainedIncomingPorts (U V R M : Nat) (b x z y : Nat → Nat) : Prop :=
    ((U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
    (M = V ∧ carry (columnSum y M) M = 0 ∧
    x 0 = 7 ∧ x (V - 1) = 7 ∧ x 1 = 4 ∧ x (V - 2) = 5 ∧
    columnSum y M 0 = 7 ∧ columnSum y M 1 = 4 ∧
    carry (columnSum y M) 1 = 0 ∧ carry (columnSum y M) 2 = 0 ∧
    carry (columnSum y M) (M - 1) = 0 ∧
    carry (columnSum y M) (M - 2) = 1 ∧
    carry (columnSum y M) (M - 3) = 1 ∧
    ((columnSum y M 2 = 9 ∧ carry (columnSum y M) 3 = 0 ∧
      x 2 = 9 ∧ x (V - 3) = 0) ∨
     (columnSum y M 2 = 14 ∧ carry (columnSum y M) 3 = 1 ∧
      x 2 = 4 ∧ x (V - 3) = 5)))) ∧
    (R = M ∧ carry (columnSum z R) R = 0 ∧
    y 0 = 3 ∧ y (M - 1) = 4 ∧ y 1 = 2 ∧ y (M - 2) = 2 ∧
    columnSum z R 0 = 3 ∧ columnSum z R 1 = 12 ∧
    carry (columnSum z R) 1 = 0 ∧ carry (columnSum z R) 2 = 1 ∧
    carry (columnSum z R) (R - 1) = 1 ∧
    carry (columnSum z R) (R - 2) = 0 ∧
    ¬ (y 0 = 6 ∧ y (M - 1) = 1) ∧
    ((columnSum y M 2 = 9 ∧ columnSum z R 2 = 4 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 5 ∧ y (M - 3) = 4) ∨
     (columnSum y M 2 = 9 ∧ columnSum z R 2 = 9 ∧
      carry (columnSum z R) 3 = 1 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 0 ∧ y (M - 3) = 9) ∨
     (columnSum y M 2 = 14 ∧ columnSum z R 2 = 6 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 1 ∧
      y 2 = 7 ∧ y (M - 3) = 7)))

def InitialIncomingPorts (Y Z : Nat → Nat) (V : Nat) : Prop :=
  (Y 2 = 9 ∧ Z 2 = 4 ∧ carry Y 3 = 0 ∧ backCarry Y V 3 = 1 ∧
    carry Z 3 = 0 ∧ backCarry Z V 3 = 0) ∨
  (Y 2 = 9 ∧ Z 2 = 9 ∧ carry Y 3 = 0 ∧ backCarry Y V 3 = 1 ∧
    carry Z 3 = 1 ∧ backCarry Z V 3 = 0) ∨
  (Y 2 = 14 ∧ Z 2 = 6 ∧ carry Y 3 = 1 ∧ backCarry Y V 3 = 1 ∧
    carry Z 3 = 0 ∧ backCarry Z V 3 = 1)

def IncomingInteriorRestriction (A B G E Y Z : Nat → Nat) (V U : Nat) : Prop :=
  InitialIncomingPorts Y Z V ∧
  (∀ i, i < V →
    A i + 10 * (carry Y (i + 1) + backCarry Y V i) +
      20 * (carry Z (i + 1) + backCarry Z V i) =
      4 * Z i + carry Y i + backCarry Y V (i + 1) +
        2 * carry Z i + 2 * backCarry Z V (i + 1)) ∧
  ∃ j k, 3 ≤ j ∧ j < U ∧ 2 * j + 2 ≤ U ∧
    (∀ i, 2 ≤ i → i < j → B i = 9) ∧
    (∀ i, 2 ≤ i → i < j → E i = 0) ∧
    NineCut B G U j ∧ NineExit B G E U j ∧
    j + 1 ≤ k ∧ k < U + 1 ∧ 2 * k < U + 1 ∧ 10 ≤ E k ∧
    (∀ i, 3 ≤ i → i < j → A i = 9 ∧ IncomingNineCut A V i) ∧
    IncomingNineCut A V j ∧
    4 ≤ A j ∧ A j ≤ 8 ∧ carry A (j + 1) = 0 ∧ B j = A j + 10 ∧
    E j + 9 = 2 * A j + backCarry B U (j + 1) ∧
    E j = 2 * A j + backCarry B U (j + 1) - 9 ∧
    TripleLowCut E (U + 1) j ∧
    (∀ i, 2 ≤ i → i < j → row1 E (U + 1) i ≤ 1 ∧ row2 E (U + 1) i ≤ 3) ∧
    Direct196Nongrowth.TripleLowGuard
      (2 * A j + backCarry B U (j + 1) - 9)
      (carry E (U - j)) (carry (row1 E (U + 1)) (U - j))
      (carry (row2 E (U + 1)) (U - j))

private theorem same_step_columns (n m N W : Nat) (d e : Nat → Nat)
    (hd : Canonical n d N) (he : Canonical m e W) (hs : step n = m) :
    nextWidth (columnSum d N) N = W ∧
      ∀ i, i < W → nextColumns (columnSum d N) N i = columnSum e W i := by
  obtain ⟨f, hf, hcolumns⟩ := representation_next n d (columnSum d N) N hd
    (by intro i hi; rfl)
  have hf' : Canonical m f (nextWidth (columnSum d N) N) := by
    simpa only [hs] using hf
  obtain ⟨hw, hdigits⟩ := SevenColumnKernel.PalindromeBridge.canonical_unique hf' he
  refine ⟨hw, ?_⟩
  intro i hi
  have hc := hcolumns i (by omega)
  rw [hw] at hc
  have hlow := hdigits i (by omega)
  have hhigh := hdigits (W - 1 - i) (by omega)
  simpa only [columnSum, reflected, hlow, hhigh] using hc.symm

private theorem initial_ports (U V R M : Nat) (b x z y : Nat → Nat)
    (hp : RetainedIncomingPorts U V R M b x z y) :
    R = V ∧ M = V ∧ InitialIncomingPorts (columnSum y M) (columnSum z R) V := by
  have hMV := hp.1.2.1
  have hRM := hp.2.1
  have hYback := hp.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hYcases := hp.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hZcases := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨by omega, hMV, ?_⟩
  change InitialIncomingPorts (columnSum y M) (columnSum z R) V
  unfold InitialIncomingPorts
  have hYb : backCarry (columnSum y M) V 3 = 1 := by
    simpa only [backCarry, hMV] using hYback
  rcases hZcases with h | h | h
  · have hy : carry (columnSum y M) 3 = 0 := by
      rcases hYcases with a | a
      · exact a.2.1
      · have ha := a.1; have hb := h.1; omega
    exact Or.inl ⟨h.1, h.2.1, hy, hYb, h.2.2.1, by
      simpa only [backCarry, hRM, hMV] using h.2.2.2.1⟩
  · have hy : carry (columnSum y M) 3 = 0 := by
      rcases hYcases with a | a
      · exact a.2.1
      · have ha := a.1; have hb := h.1; omega
    exact Or.inr (Or.inl ⟨h.1, h.2.1, hy, hYb, h.2.2.1, by
      simpa only [backCarry, hRM, hMV] using h.2.2.2.1⟩)
  · have hy : carry (columnSum y M) 3 = 1 := by
      rcases hYcases with a | a
      · have ha := a.1; have hb := h.1; omega
      · exact a.2.1
    exact Or.inr (Or.inr ⟨h.1, h.2.1, hy, hYb, h.2.2.1, by
      simpa only [backCarry, hRM, hMV] using h.2.2.2.1⟩)

/-- Consume the SAME supplied canonical ancestry and the whole first-hit
frame. E1=1 is a branch implication, not a new original-caller premise.
The true finite-word exit is obtained from earlier_high; final_low and
the literal terminal guard constrain its incoming coefficient. -/
theorem same_supplied_positive_interior
    (t L W U V R M : Nat) (d e g b x z y : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hb : Canonical (orbit 196 (t - 5)) b U)
    (hwidth : nextWidth (columnSum b U) U = W)
    (hcolumns : ∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i)
    (hmodes : PreviousDomain (columnSum b U) U)
    (hx : Canonical (orbit 196 (t - 6)) x V)
    (hz : Canonical (orbit 196 (t - 8)) z R)
    (hy : Canonical (orbit 196 (t - 7)) y M)
    (hZY : step (orbit 196 (t - 8)) = orbit 196 (t - 7))
    (hYX : step (orbit 196 (t - 7)) = orbit 196 (t - 6))
    (hXB : step (orbit 196 (t - 6)) = orbit 196 (t - 5))
    (h0 : columnSum b U 0 = 5) (h1 : columnSum b U 1 = 4)
    (h2 : columnSum b U 2 = 9)
    (hp : RetainedIncomingPorts U V R M b x z y) :
    columnSum e L 1 = 1 →
      IncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U := by
  intro hE1
  have hinit := initial_ports U V R M b x z y hp
  have hMV := hinit.2.1
  have hRV := hinit.1
  subst M
  subst R
  obtain ⟨hUV, hV3, hXgrow, _hA0, _hA1, hA2, _hAl1, _hAl2, hAl3,
    _hAb1, _hAb2, hAb3, _hbLast, _hb1, _hb2, _hbHigh1, _hbHigh2, _hbHigh3⟩ := hp.1.1
  have hYng := hp.1.2.2.1
  have hZng := hp.2.2.1
  have hBng : carry (columnSum b U) U = 0 := by
    rcases hmodes with h | h
    · exact h.1
    · have h9 := h.2.1; omega
  have hUW : U = W := by
    simpa only [nextWidth, hBng, if_true] using hwidth
  clear hwidth
  subst W
  have hUL := hF.incoming_width
  subst L
  let A := columnSum x V
  let B := columnSum b U
  let G := columnSum g U
  let E := columnSum e (U + 1)
  let Y := columnSum y V
  let Z := columnSum z V
  change B 0 = 5 at h0
  change B 1 = 4 at h1
  change B 2 = 9 at h2
  change E 1 = 1 at hE1
  have hU4 : 4 ≤ U := by omega
  have haA : Admissible V A := NormalizationBridge.canonical_admissible _ _ _ hx
  have haB : Admissible U B := NormalizationBridge.canonical_admissible _ _ _ hb
  have haG : Admissible U G := NormalizationBridge.canonical_admissible _ _ _ hF.incoming
  have haE : Admissible (U + 1) E :=
    NormalizationBridge.canonical_admissible _ _ _ hF.full.profiled.run.start
  have haY : Admissible V Y := NormalizationBridge.canonical_admissible _ _ _ hy
  have haZ : Admissible V Z := NormalizationBridge.canonical_admissible _ _ _ hz
  have hBback1 : backCarry B U 1 = 0 := by
    rcases hmodes with h | h
    · exact h.2.2.1
    · have h9 := h.2.1; omega
  have hBl1 : carry B 1 = 0 := by
    change (B 0 + 0) / 10 = 0
    simpa only [h0, Nat.reduceAdd, Nat.reduceDiv]
  have hBl2 : carry B 2 = 0 := by
    change (B 1 + carry B 1) / 10 = 0
    simpa only [h1, hBl1, Nat.reduceAdd, Nat.reduceDiv]
  have hbal := next_column_no_overflow B U 1 (by omega) haB.2.2.2.1 hBng
  simp only [Nat.reduceAdd] at hbal
  have hbidx : U - 1 - 1 = U - 2 := by omega
  have hb1 : carry B (U - 1) = 0 := hBback1
  have hbal' : G 1 = 8 + backCarry B U 2 := by
    rw [hcolumns 1 (by omega), hBl2, hb1, h1, hBl1, hbidx] at hbal
    change G 1 = 8 + carry B (U - 2)
    omega
  have bbit := backCarry_bounded B U 2 haB.2.2.1
  have hsix := hF.incoming_second
  change G 1 = 0 ∨ G 1 = 1 ∨ G 1 = 2 ∨ G 1 = 9 ∨ G 1 = 10 ∨ G 1 = 11 at hsix
  have hG1 : G 1 = 9 := by omega
  have hBback2 : backCarry B U 2 = 1 := by omega
  have hin := positive_second_incoming G U 1 (by omega) haG hF.incoming_outer
    hF.incoming_carry hF.incoming_second (by omega) (by omega) (by
      rw [hF.incoming_columns 1 (by omega)]; exact hE1)
  have hGports : carry G 2 = 1 ∧ backCarry G U 2 = 1 := by
    rcases hin.2 with h | h
    · have hbad := h.1; omega
    · exact ⟨h.2.1, h.2.2.2 rfl⟩
  have hC : SameEdges B G E U :=
    ⟨haB, haG, hBng, hF.incoming_carry, hcolumns, hF.incoming_columns⟩
  have hstart : NineCut B G U 2 :=
    ⟨hBl2, hBback2, hGports.1, hGports.2, by
      simpa only [Nat.reduceSub] using hG1⟩
  have hhigh : ∃ i, i < U + 1 ∧ 10 ≤ E i := by
    have h := hF.full.profiled.earlier_high 0 (by omega)
    simpa only [OverflowCarryNormalization.iterPairs] using h
  obtain ⟨j, k, hj, hju, hleft, hBband, hEband, hcut, hexit, hjk, hk, hhalf, hlarge⟩ :=
    first_nine_departure_before_high B G E U hC (by omega) h0 h2 hstart
      haE hF.post_outer hE1 hhigh
  have hmapA := (same_step_columns (orbit 196 (t - 6)) (orbit 196 (t - 5))
    V U x b hx hb hXB).2
  have hmapY := (same_step_columns (orbit 196 (t - 7)) (orbit 196 (t - 6))
    V V y x hy hx hYX).2
  have hmapZ := (same_step_columns (orbit 196 (t - 8)) (orbit 196 (t - 7))
    V V z y hz hy hZY).2
  have hdrop := first_departure_incoming_drop A B G E V U j haA hXgrow hUV
    hmapA hA2 hAl3 hAb3 hj hleft hBband hexit
  have hbalance : ∀ i, i < V →
      A i + 10 * (carry Y (i + 1) + backCarry Y V i) +
        20 * (carry Z (i + 1) + backCarry Z V i) =
        4 * Z i + carry Y i + backCarry Y V (i + 1) +
          2 * carry Z i + 2 * backCarry Z V (i + 1) := by
    intro i hi
    exact two_nongrowing_port_balance Z Y A V i haZ haY hZng hYng hmapZ hmapY hi
  have hcar := hF.full.profiled.run.literal_carries t (U + 1) 4 d e
  have hz0 : carry E (U + 1) = 0 := hcar.1
  have hz1 : carry (row1 E (U + 1)) (U + 1) = 0 := hcar.2.1 (by omega)
  have hz2 : carry (row2 E (U + 1)) (U + 1) = 0 := hcar.2.2.1 (by omega)
  have hfinal : ∀ i, i < U + 1 → row3 E (U + 1) i ≤ 9 := by
    intro i hi
    have h := hF.full.profiled.final_low i hi
    have z1 : carry (nextColumns E (U + 1)) (U + 1) = 0 := hz1
    simpa only [row3, row2, row1, OverflowCarryNormalization.iterPairs, nextWidth,
      hz0, z1, if_true, Nat.reduceSub] using h
  have hd := positive_second_downstream E (U + 1) (by omega) haE hz0 hz1 hz2
    hF.post_outer (by omega) hF.post_second hfinal
  have hlH2 : carry (row2 E (U + 1)) 2 = 0 := by
    have h := hd.second_cases
    simp only [SecondPortCases, hE1] at h
    omega
  have hLow : LowWordContext E (U + 1) := ⟨haE, hz0, hz1, hz2, hfinal⟩
  have hzero := zero_band_low_cuts E (U + 1) 2 (j - 2) hLow
    ⟨hd.source_low2, hd.first_low2, hlH2⟩ (by omega) (by
      intro i hi hi'; exact hEband i hi (by omega))
  have idx : 2 + (j - 2) = j := by omega
  rw [idx] at hzero
  have hguard := hF.full.terminal_guard
  change ∀ i, i < U + 1 → Direct196Nongrowth.TripleLowGuard (E i)
    (carry E i + carry E (U + 1 - 1 - i))
    (carry (row1 E (U + 1)) i + carry (row1 E (U + 1)) (U + 1 - 1 - i))
    (carry (row2 E (U + 1)) i + carry (row2 E (U + 1)) (U + 1 - 1 - i)) at hguard
  have hguardJ := hguard j (by omega)
  have hemit := hdrop.2.2.2.2.2.2.2
  have hguardIncoming : Direct196Nongrowth.TripleLowGuard
      (2 * A j + backCarry B U (j + 1) - 9)
      (carry E (U - j)) (carry (row1 E (U + 1)) (U - j))
      (carry (row2 E (U + 1)) (U - j)) := by
    simpa only [hemit, hzero.1.1, hzero.1.2.1, hzero.1.2.2,
      Nat.add_sub_cancel, Nat.zero_add] using hguardJ
  refine ⟨hinit.2.2, hbalance, j, k, hj, hju, hleft, hBband, hEband, hcut,
    hexit, hjk, hk, hhalf, hlarge, hdrop.1, hdrop.2.1, hdrop.2.2.1,
    hdrop.2.2.2.1, hdrop.2.2.2.2.1, hdrop.2.2.2.2.2.1,
    hdrop.2.2.2.2.2.2.1, hemit, hzero.1, hzero.2, hguardIncoming⟩

#print axioms same_supplied_positive_interior

end Direct196Nongrowth.KFourUnitFourPositiveInterior
