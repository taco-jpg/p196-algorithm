import P196.Direct196Nongrowth.KFourUnitFourEarlierHighCore
import P196.Direct196Nongrowth.KFourUnitFourCoupledExitCore

/-!
Literal verification extraction from b8913cf5d9e887e20db035200ac84b03c8a174a2.
The single public statement retains all20 original inputs and true rows.
All eight local helper bodies and the public proof body are copied verbatim.
This file has no original29 existence or original196 branch-closure claim.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourFourteenNextCore

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourPositiveInteriorCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore
open Direct196Nongrowth.KFourUnitFourEarlierHighCore

set_option autoImplicit false
set_option Elab.async false

private theorem entry_backward (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) :
    backCarry q L i = (q i + backCarry q L (i + 1)) / 10 := by
  have h := (folded_carry_transition q L i hi hq.2.2.2.1).2
  have ix : L - (i + 1) = L - 1 - i := by omega
  simpa only [backCarry, ix] using h

private theorem entry_ng_balance (q r : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) (hNG : carry q L = 0)
    (hMap : ∀ k, k < L → nextColumns q L k = r k) :
    r i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have h := next_column_no_overflow q L i hi hq.2.2.2.1 hNG
  have ix : L - (i + 1) = L - 1 - i := by omega
  simpa only [hMap i hi, backCarry, ix] using h

private theorem entry_growing_balance (q r : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hG : carry q L = 1)
    (hMap : ∀ k, k < L + 1 → nextColumns q L k = r k) :
    r i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have h := next_column_overflow_interior q L i hi0 hi hq.2.2.2.1 hG
  have ix : L - (i - 1) = L - i + 1 := by omega
  simpa only [hMap i (by omega), backCarry, ix] using h

private theorem boundary_small_ports (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hq : q i ≤ 8) :
    carry q (i + 1) = 0 ∧ backCarry q L i = 0 := by
  have hl := carry_bounded q L ha.2.2.1 i (by omega)
  have hb := backCarry_bounded q L (i + 1) ha.2.2.1
  have hf : carry q (i + 1) = (q i + carry q i) / 10 := by rfl
  have hr := entry_backward q L i ha hi
  exact ⟨by omega, by omega⟩

private theorem boundary_large_ports (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hq : 10 ≤ q i) :
    carry q (i + 1) = 1 ∧ backCarry q L i = 1 := by
  have hu := ha.2.2.1 i hi
  have hl := carry_bounded q L ha.2.2.1 i (by omega)
  have hb := backCarry_bounded q L (i + 1) ha.2.2.1
  have hf : carry q (i + 1) = (q i + carry q i) / 10 := by rfl
  have hr := entry_backward q L i ha hi
  exact ⟨by omega, by omega⟩

private theorem next_boundary_prefix_ports
    (A B G E : Nat → Nat) (V U : Nat)
    (hC : CoupledRows A B G E V U) (hRoom : 5 < V)
    (hIncoming : IncomingNineCut A V 3) (hNine : NineCut B G U 3)
    (hA7 : A 3 = 7) (hBBack : backCarry B U 4 = 0) :
    carry A 4 = 0 ∧ carry B 4 = 1 ∧ G 3 = 14 ∧
      carry G 4 = 1 ∧ backCarry G U 3 = 1 := by
  have hUV := hC.width
  have a3 := boundary_small_ports A V 3 hC.incoming_admissible (by omega) (by omega)
  have aL3 : carry A 3 = 1 := hIncoming.low
  have aL4 : carry A 4 = 0 := a3.1
  have aB3 : backCarry A V 3 = 0 := hIncoming.back
  have hA2 : A 2 = 9 := by simpa only [Nat.reduceSub] using hIncoming.previous
  have ab2 := entry_backward A V 2 hC.incoming_admissible (by omega)
  simp only [Nat.reduceAdd] at ab2
  have aB2 : backCarry A V 2 = 0 := by omega
  have hMap : ∀ i, i < V + 1 → nextColumns A V i = B i := by
    intro i hi
    exact hC.incoming_columns i (by omega)
  have ab3 := entry_growing_balance A B V 3 hC.incoming_admissible
    (by decide) (by omega) hC.incoming_growing hMap
  simp only [Nat.reduceSub, Nat.reduceAdd] at ab3
  have hB3 : B 3 = 17 := by omega
  have b3 := boundary_large_ports B U 3 hC.outgoing.source_admissible
    (by omega) (by omega)
  have bL3 : carry B 3 = 0 := hNine.source_low
  have bB3 : backCarry B U 3 = 1 := hNine.source_back
  have bL4 : carry B 4 = 1 := b3.1
  have bg3 := entry_ng_balance B G U 3 hC.outgoing.source_admissible
    (by omega) hC.outgoing.source_nongrowing hC.outgoing.source_columns
  simp only [Nat.reduceAdd] at bg3
  have hG3 : G 3 = 14 := by omega
  have g3 := boundary_large_ports G U 3 hC.outgoing.middle_admissible
    (by omega) (by omega)
  exact ⟨aL4, bL4, hG3, g3.1, g3.2⟩

private theorem terminal_five_four_fourteen_back
    (E : Nat → Nat) (L : Nat)
    (hLow : LowWordContext E L) (hRoom : 5 < L)
    (hTriple : TripleLowCut E L 3)
    (hE3 : E 3 = 5) (hE4 : E 4 = 4) (hE5 : E 5 = 14) :
    backCarry E L 6 = 1 := by
  have haF : Admissible L (row1 E L) := by
    simpa only [row1, nextWidth, hLow.source_nongrowing, if_true] using
      NormalizationBridge.admissible_next E L hLow.admissible
  have haH : Admissible L (row2 E L) := by
    simpa only [row2, nextWidth, hLow.first_nongrowing, if_true] using
      NormalizationBridge.admissible_next (row1 E L) L haF
  have eL3 : carry E 3 = 0 := hTriple.1
  have fL3 : carry (row1 E L) 3 = 0 := hTriple.2.1
  have ep3 := boundary_small_ports E L 3 hLow.admissible (by omega) (by omega)
  have eL4 : carry E 4 = 0 := ep3.1
  have eB3 : backCarry E L 3 = 0 := ep3.2
  have ep4 := boundary_small_ports E L 4 hLow.admissible (by omega) (by omega)
  have eL5 : carry E 5 = 0 := ep4.1
  have eB4 : backCarry E L 4 = 0 := ep4.2
  have ep5 := boundary_large_ports E L 5 hLow.admissible hRoom (by omega)
  have eL6 : carry E 6 = 1 := ep5.1
  have eB5 : backCarry E L 5 = 1 := ep5.2
  have eB6bound := backCarry_bounded E L 6 hLow.admissible.2.2.1
  by_cases hn : backCarry E L 6 = 1
  · exact hn
  have eB6 : backCarry E L 6 = 0 := by omega
  have ef3 := entry_ng_balance E (row1 E L) L 3 hLow.admissible
    (by omega) hLow.source_nongrowing (by intro i _hi; rfl)
  have ef4 := entry_ng_balance E (row1 E L) L 4 hLow.admissible
    (by omega) hLow.source_nongrowing (by intro i _hi; rfl)
  have ef5 := entry_ng_balance E (row1 E L) L 5 hLow.admissible
    hRoom hLow.source_nongrowing (by intro i _hi; rfl)
  simp only [Nat.reduceAdd] at ef3 ef4 ef5
  have hF3 : row1 E L 3 = 10 := by omega
  have hF4 : row1 E L 4 = 9 := by omega
  have hF5 : row1 E L 5 = 8 := by omega
  have fp3 := boundary_large_ports (row1 E L) L 3 haF (by omega) (by omega)
  have fL4 : carry (row1 E L) 4 = 1 := fp3.1
  have fB3 : backCarry (row1 E L) L 3 = 1 := fp3.2
  have fL5 : carry (row1 E L) 5 = 1 := by
    have he : carry (row1 E L) 5 =
        (row1 E L 4 + carry (row1 E L) 4) / 10 := by rfl
    omega
  have fp5 := boundary_small_ports (row1 E L) L 5 haF hRoom (by omega)
  have fL6 : carry (row1 E L) 6 = 0 := fp5.1
  have fB5 : backCarry (row1 E L) L 5 = 0 := fp5.2
  have fb4 := entry_backward (row1 E L) L 4 haF (by omega)
  simp only [Nat.reduceAdd] at fb4
  have fB4 : backCarry (row1 E L) L 4 = 0 := by omega
  have fh3 := entry_ng_balance (row1 E L) (row2 E L) L 3 haF
    (by omega) hLow.first_nongrowing (by intro i _hi; rfl)
  have fh4 := entry_ng_balance (row1 E L) (row2 E L) L 4 haF
    (by omega) hLow.first_nongrowing (by intro i _hi; rfl)
  have fh5 := entry_ng_balance (row1 E L) (row2 E L) L 5 haF
    hRoom hLow.first_nongrowing (by intro i _hi; rfl)
  simp only [Nat.reduceAdd] at fh3 fh4 fh5
  have hH3 : row2 E L 3 = 0 := by omega
  have hH4 : row2 E L 4 = 9 := by omega
  have hp3 := boundary_small_ports (row2 E L) L 3 haH (by omega) (by omega)
  have hL4 : carry (row2 E L) 4 = 0 := hp3.1
  have hL5 : carry (row2 E L) 5 = 0 := by
    have he : carry (row2 E L) 5 =
        (row2 E L 4 + carry (row2 E L) 4) / 10 := by rfl
    omega
  have hH5 : 17 ≤ row2 E L 5 := by omega
  have hp5 := boundary_large_ports (row2 E L) L 5 haH hRoom (by omega)
  have hL6 : carry (row2 E L) 6 = 1 := hp5.1
  have hB5 : backCarry (row2 E L) L 5 = 1 := hp5.2
  have hd5 := entry_ng_balance (row2 E L) (row3 E L) L 5 haH
    hRoom hLow.second_nongrowing (by intro i _hi; rfl)
  simp only [Nat.reduceAdd] at hd5
  have hD5 := hLow.whole_low 5 hRoom
  omega

private theorem terminal_five_four_fourteen_next
    (E : Nat → Nat) (L : Nat)
    (hLow : LowWordContext E L) (hRoom : 6 < L)
    (hTriple : TripleLowCut E L 3)
    (hE3 : E 3 = 5) (hE4 : E 4 = 4) (hE5 : E 5 = 14)
    (hUpper : E 6 ≤ 14) :
    backCarry E L 6 = 1 ∧ (E 6 = 11 ∨ E 6 = 12 ∨ E 6 = 14) := by
  have eB6 := terminal_five_four_fourteen_back E L hLow (by omega)
    hTriple hE3 hE4 hE5
  have haF : Admissible L (row1 E L) := by
    simpa only [row1, nextWidth, hLow.source_nongrowing, if_true] using
      NormalizationBridge.admissible_next E L hLow.admissible
  have haH : Admissible L (row2 E L) := by
    simpa only [row2, nextWidth, hLow.first_nongrowing, if_true] using
      NormalizationBridge.admissible_next (row1 E L) L haF
  have eL3 : carry E 3 = 0 := hTriple.1
  have fL3 : carry (row1 E L) 3 = 0 := hTriple.2.1
  have ep3 := boundary_small_ports E L 3 hLow.admissible (by omega) (by omega)
  have eL4 : carry E 4 = 0 := ep3.1
  have eB3 : backCarry E L 3 = 0 := ep3.2
  have ep4 := boundary_small_ports E L 4 hLow.admissible (by omega) (by omega)
  have eL5 : carry E 5 = 0 := ep4.1
  have eB4 : backCarry E L 4 = 0 := ep4.2
  have ep5 := boundary_large_ports E L 5 hLow.admissible (by omega) (by omega)
  have eL6 : carry E 6 = 1 := ep5.1
  have eB5 : backCarry E L 5 = 1 := ep5.2
  have ef3 := entry_ng_balance E (row1 E L) L 3 hLow.admissible
    (by omega) hLow.source_nongrowing (by intro i _hi; rfl)
  have ef4 := entry_ng_balance E (row1 E L) L 4 hLow.admissible
    (by omega) hLow.source_nongrowing (by intro i _hi; rfl)
  have ef5 := entry_ng_balance E (row1 E L) L 5 hLow.admissible
    (by omega) hLow.source_nongrowing (by intro i _hi; rfl)
  simp only [Nat.reduceAdd] at ef3 ef4 ef5
  have hF3 : row1 E L 3 = 10 := by omega
  have hF4 : row1 E L 4 = 9 := by omega
  have hF5 : row1 E L 5 = 9 := by omega
  have fp3 := boundary_large_ports (row1 E L) L 3 haF (by omega) (by omega)
  have fL4 : carry (row1 E L) 4 = 1 := fp3.1
  have fB3 : backCarry (row1 E L) L 3 = 1 := fp3.2
  have fL5 : carry (row1 E L) 5 = 1 := by
    have he : carry (row1 E L) 5 =
        (row1 E L 4 + carry (row1 E L) 4) / 10 := by rfl
    omega
  have fL6 : carry (row1 E L) 6 = 1 := by
    have he : carry (row1 E L) 6 =
        (row1 E L 5 + carry (row1 E L) 5) / 10 := by rfl
    omega
  have fB6bound := backCarry_bounded (row1 E L) L 6 haF.2.2.1
  have fb5 := entry_backward (row1 E L) L 5 haF (by omega)
  simp only [Nat.reduceAdd] at fb5
  have fBack5 : backCarry (row1 E L) L 5 = backCarry (row1 E L) L 6 := by omega
  have fb4 := entry_backward (row1 E L) L 4 haF (by omega)
  simp only [Nat.reduceAdd] at fb4
  have fBack4 : backCarry (row1 E L) L 4 = backCarry (row1 E L) L 5 := by omega
  have fh3 := entry_ng_balance (row1 E L) (row2 E L) L 3 haF
    (by omega) hLow.first_nongrowing (by intro i _hi; rfl)
  have fh4 := entry_ng_balance (row1 E L) (row2 E L) L 4 haF
    (by omega) hLow.first_nongrowing (by intro i _hi; rfl)
  have fh5 := entry_ng_balance (row1 E L) (row2 E L) L 5 haF
    (by omega) hLow.first_nongrowing (by intro i _hi; rfl)
  simp only [Nat.reduceAdd] at fh3 fh4 fh5
  have hH3small : row2 E L 3 ≤ 1 := by omega
  have hp3 := boundary_small_ports (row2 E L) L 3 haH (by omega) (by omega)
  have hL4 : carry (row2 E L) 4 = 0 := hp3.1
  have hH4small : row2 E L 4 ≤ 9 := by omega
  have hL5 : carry (row2 E L) 5 = 0 := by
    have he : carry (row2 E L) 5 =
        (row2 E L 4 + carry (row2 E L) 4) / 10 := by rfl
    omega
  have hH5 : row2 E L 5 + 9 * backCarry (row1 E L) L 6 = 9 := by omega
  have hL6 : carry (row2 E L) 6 = 0 := by
    have he : carry (row2 E L) 6 =
        (row2 E L 5 + carry (row2 E L) 5) / 10 := by rfl
    omega
  have eB7bound := backCarry_bounded E L 7 hLow.admissible.2.2.1
  have eb6 := entry_backward E L 6 hLow.admissible hRoom
  simp only [Nat.reduceAdd] at eb6
  have hLower : 9 ≤ E 6 := by omega
  have eL7 : carry E 7 = 1 := by
    have he : carry E 7 = (E 6 + carry E 6) / 10 := by rfl
    omega
  have ef6 := entry_ng_balance E (row1 E L) L 6 hLow.admissible
    hRoom hLow.source_nongrowing (by intro i _hi; rfl)
  have fh6 := entry_ng_balance (row1 E L) (row2 E L) L 6 haF
    hRoom hLow.first_nongrowing (by intro i _hi; rfl)
  have hd5 := entry_ng_balance (row2 E L) (row3 E L) L 5 haH
    (by omega) hLow.second_nongrowing (by intro i _hi; rfl)
  have hd6 := entry_ng_balance (row2 E L) (row3 E L) L 6 haH
    hRoom hLow.second_nongrowing (by intro i _hi; rfl)
  simp only [Nat.reduceAdd] at ef6 fh6 hd5 hd6
  have fB7bound := backCarry_bounded (row1 E L) L 7 haF.2.2.1
  have fb6 := entry_backward (row1 E L) L 6 haF hRoom
  simp only [Nat.reduceAdd] at fb6
  have fL7eq : carry (row1 E L) 7 =
      (row1 E L 6 + carry (row1 E L) 6) / 10 := by rfl
  have hB6bound := backCarry_bounded (row2 E L) L 6 haH.2.2.1
  have hb5 := entry_backward (row2 E L) L 5 haH (by omega)
  simp only [Nat.reduceAdd] at hb5
  have hb6 := entry_backward (row2 E L) L 6 haH hRoom
  simp only [Nat.reduceAdd] at hb6
  have hB7bound := backCarry_bounded (row2 E L) L 7 haH.2.2.1
  have hD5 := hLow.whole_low 5 (by omega)
  have hD6 := hLow.whole_low 6 hRoom
  refine ⟨eB6, ?_⟩
  by_cases hf : backCarry (row1 E L) L 6 = 1
  · have hFLarge : 9 ≤ row1 E L 6 := by omega
    have hFourteen : E 6 = 14 := by omega
    exact Or.inr (Or.inr hFourteen)
  · have fB6 : backCarry (row1 E L) L 6 = 0 := by omega
    have hHNine : row2 E L 5 = 9 := by omega
    have hBack5 : backCarry (row2 E L) L 5 =
        backCarry (row2 E L) L 6 := by omega
    have hB6 : backCarry (row2 E L) L 6 = 1 := by omega
    have hHLarge : 9 ≤ row2 E L 6 := by omega
    have hEleven : 11 ≤ E 6 := by
      by_cases hn : 11 ≤ E 6
      · exact hn
      have hFSmall : row1 E L 6 ≤ 2 := by omega
      have fL7 : carry (row1 E L) 7 = 0 := by omega
      omega
    have hNotThirteen : E 6 ≠ 13 := by
      intro hThirteen
      have hFSmall : row1 E L 6 ≤ 8 := by omega
      have fL7 : carry (row1 E L) 7 = 0 := by omega
      have hHLarge : 15 ≤ row2 E L 6 := by omega
      have hp6 := boundary_large_ports (row2 E L) L 6 haH hRoom (by omega)
      have hL7 : carry (row2 E L) 7 = 1 := hp6.1
      omega
    omega

theorem zero_third_eleven_fourteen_next
    (P A B G E : Nat → Nat) (K V U : Nat)
    (hFirst : FirstHighCut P K 3 4) (hVK : V = K + 1)
    (hC : CoupledRows A B G E V U)
    (hIncoming : IncomingNineCut A V 3) (hNine : NineCut B G U 3)
    (hA7 : A 3 = 7) (hBBack : backCarry B U 4 = 0)
    (hTriple : TripleLowCut E (U + 1) 3) (hE3 : E 3 = 5)
    (hG9 : G 4 = 9) (hE4 : E 4 = 4) (hE5 : E 5 = 14) :
    backCarry E (U + 1) 6 = 1 ∧ (E 6 = 11 ∨ E 6 = 12 ∨ E 6 = 14) := by
  have hHalf := hFirst.half
  have hUV := hC.width
  have hPorts := next_boundary_prefix_ports A B G E V U
    hC (by omega) hIncoming hNine hA7 hBBack
  have hG3 : G 3 = 14 := hPorts.2.2.1
  have gL4 : carry G 4 = 1 := hPorts.2.2.2.1
  have gB3 : backCarry G U 3 = 1 := hPorts.2.2.2.2
  have gL5 : carry G 5 = 1 := by
    have h : carry G 5 = (G 4 + carry G 4) / 10 := by rfl
    omega
  have ge4 := entry_growing_balance G E U 4 hC.outgoing.middle_admissible
    (by decide) (by omega) hC.outgoing.middle_growing hC.outgoing.middle_columns
  simp only [Nat.reduceSub, Nat.reduceAdd] at ge4
  have gB4 : backCarry G U 4 = 0 := by omega
  have gb4 := entry_backward G U 4 hC.outgoing.middle_admissible (by omega)
  simp only [Nat.reduceAdd] at gb4
  have gB5bound := backCarry_bounded G U 5 hC.outgoing.middle_admissible.2.2.1
  have gB5 : backCarry G U 5 = 0 := by omega
  have gb5 := entry_backward G U 5 hC.outgoing.middle_admissible (by omega)
  simp only [Nat.reduceAdd] at gb5
  have hG5small : G 5 ≤ 9 := by omega
  have gL6eq : carry G 6 = (G 5 + carry G 5) / 10 := by rfl
  have ge5 := entry_growing_balance G E U 5 hC.outgoing.middle_admissible
    (by decide) (by omega) hC.outgoing.middle_growing hC.outgoing.middle_columns
  simp only [Nat.reduceSub, Nat.reduceAdd] at ge5
  have hG5eight : G 5 ≤ 8 := by
    by_cases hn : G 5 ≤ 8
    · exact hn
    have hNine : G 5 = 9 := by omega
    have gl : carry G 6 = 1 := by omega
    omega
  have gL6 : carry G 6 = 0 := by omega
  have hG5 : G 5 = 4 := by omega
  have hRoom : 6 < U := by omega
  have ge6 := entry_growing_balance G E U 6 hC.outgoing.middle_admissible
    (by decide) hRoom hC.outgoing.middle_growing hC.outgoing.middle_columns
  simp only [Nat.reduceSub, Nat.reduceAdd] at ge6
  have gB6bound := backCarry_bounded G U 6 hC.outgoing.middle_admissible.2.2.1
  have hG6bound := hC.outgoing.middle_admissible.2.2.1 6 hRoom
  have gL7eq : carry G 7 = (G 6 + carry G 6) / 10 := by rfl
  have hUpper : E 6 ≤ 14 := by
    by_cases hs : G 6 ≤ 8
    · have hp := boundary_small_ports G U 6 hC.outgoing.middle_admissible hRoom hs
      have gl := hp.1
      have gb := hp.2
      omega
    · by_cases hn : G 6 = 9
      · have gl : carry G 7 = 0 := by omega
        omega
      · have hp := boundary_large_ports G U 6 hC.outgoing.middle_admissible
          hRoom (by omega)
        have gl := hp.1
        have gb := hp.2
        omega
  exact terminal_five_four_fourteen_next E (U + 1)
    hC.final_low (by omega) hTriple hE3 hE4 hE5 hUpper

#print axioms zero_third_eleven_fourteen_next

end Direct196Nongrowth.KFourUnitFourFourteenNextCore
