import P196.NeutralNineLeftOpening.Transfer
import P196.N228RootPrefix818.Exclusion

/-! Actual-neutral-LEFT20 consumer of the existing twenty-three-edge 818
certificates. The phase7 and phase15 refreshes use the next coefficient of
the SAME padded source word. Original-frame acceptance is never substituted
for the actual synthetic LEFT acceptance. No finite certificate is rebuilt. -/
namespace NeutralNineLeftOpening
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge NeutralNineLeftCharge N228RootPrefix818

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private theorem no_twenty_three818 (W : Nat → List Nat) (C : Nat → Nat)
    (T : List Nat) (hroot : W 0=[8,18]++T)
    (hw0 : 4≤(W 0).length) (hw7 : 4≤(W 7).length)
    (hw15 : 4≤(W 15).length)
    (hE : ∀ t, t<23 → Accept (leftFrameAt t (C t)) (W t) (W (t+1))) :
    False := by
  have h0 : HasPrefix prefixes0 (W 0) := by
    cases T with
    | nil => simp [hroot] at hw0
    | cons a T =>
      have ha : a≤18 := (hE 0 (by decide)).1 a (by rw [hroot]; simp)
      refine ⟨[8,18,a],initial_mem ⟨a,by omega⟩,T,?_⟩
      simpa using hroot
  have h1 := transfer_left 0 (C 0) prefixes0 prefixes1 (W 0) (W 1)
    (by decide) (by decide) check0 h0 (hE 0 (by decide))
  have h2 := transfer_left 1 (C 1) prefixes1 prefixes2 (W 1) (W 2)
    (by decide) (by decide) check1 h1 (hE 1 (by decide))
  have h3 := transfer_left 2 (C 2) prefixes2 prefixes3 (W 2) (W 3)
    (by decide) (by decide) check2 h2 (hE 2 (by decide))
  have h4 := transfer_left 3 (C 3) prefixes3 prefixes4 (W 3) (W 4)
    (by decide) (by decide) check3 h3 (hE 3 (by decide))
  have h5 := transfer_left 4 (C 4) prefixes4 prefixes5 (W 4) (W 5)
    (by decide) (by decide) check4 h4 (hE 4 (by decide))
  have h6 := transfer_left 5 (C 5) prefixes5 prefixes6 (W 5) (W 6)
    (by decide) (by decide) check5 h5 (hE 5 (by decide))
  have h7 := transfer_left 6 (C 6) prefixes6 prefixes7 (W 6) (W 7)
    (by decide) (by decide) check6 h6 (hE 6 (by decide))
  have h8 := transfer_left 7 (C 7) (N228RootPrefix1817.extendOne prefixes7) prefixes8 (W 7) (W 8)
    (by decide) (by decide) check7 
    (N228RootPrefix1817.refresh prefixes7 (W 7) 4 h7 (by decide)
      hw7 (hE 7 (by decide)).1) (hE 7 (by decide))
  have h9 := transfer_left 8 (C 8) prefixes8 prefixes9 (W 8) (W 9)
    (by decide) (by decide) check8 h8 (hE 8 (by decide))
  have h10 := transfer_left 9 (C 9) prefixes9 prefixes10 (W 9) (W 10)
    (by decide) (by decide) check9 h9 (hE 9 (by decide))
  have h11 := transfer_left 10 (C 10) prefixes10 prefixes11 (W 10) (W 11)
    (by decide) (by decide) check10 h10 (hE 10 (by decide))
  have h12 := transfer_left 11 (C 11) prefixes11 prefixes12 (W 11) (W 12)
    (by decide) (by decide) check11 h11 (hE 11 (by decide))
  have h13 := transfer_left 12 (C 12) prefixes12 prefixes13 (W 12) (W 13)
    (by decide) (by decide) check12 h12 (hE 12 (by decide))
  have h14 := transfer_left 13 (C 13) prefixes13 prefixes14 (W 13) (W 14)
    (by decide) (by decide) check13 h13 (hE 13 (by decide))
  have h15 := transfer_left 14 (C 14) prefixes14 prefixes15 (W 14) (W 15)
    (by decide) (by decide) check14 h14 (hE 14 (by decide))
  have h16 := transfer_left 15 (C 15) (N228RootPrefix1817.extendOne prefixes15) prefixes16 (W 15) (W 16)
    (by decide) (by decide) check15 
    (N228RootPrefix1817.refresh prefixes15 (W 15) 4 h15 (by decide)
      hw15 (hE 15 (by decide)).1) (hE 15 (by decide))
  have h17 := transfer_left 16 (C 16) prefixes16 prefixes17 (W 16) (W 17)
    (by decide) (by decide) check16 h16 (hE 16 (by decide))
  have h18 := transfer_left 17 (C 17) prefixes17 prefixes18 (W 17) (W 18)
    (by decide) (by decide) check17 h17 (hE 17 (by decide))
  have h19 := transfer_left 18 (C 18) prefixes18 prefixes19 (W 18) (W 19)
    (by decide) (by decide) check18 h18 (hE 18 (by decide))
  have h20 := transfer_left 19 (C 19) prefixes19 prefixes20 (W 19) (W 20)
    (by decide) (by decide) check19 h19 (hE 19 (by decide))
  have h21 := transfer_left 20 (C 20) prefixes20 prefixes21 (W 20) (W 21)
    (by decide) (by decide) check20 h20 (hE 20 (by decide))
  have h22 := transfer_left 21 (C 21) prefixes21 prefixes22 (W 21) (W 22)
    (by decide) (by decide) check21 h21 (hE 21 (by decide))
  have h23 := transfer_left 22 (C 22) prefixes22 prefixes23 (W 22) (W 23)
    (by decide) (by decide) check22 h22 (hE 22 (by decide))
  obtain ⟨S,hS,_,_⟩ := h23
  exact List.not_mem_nil hS

/-- The free root of each independent actual LEFT20 lap avoids818. The padded
words have width22 at the opening and both moving refreshes. No incoming
RIGHT cap or equality among the three independent laps is assumed. -/
theorem left20_no_prefix818 (P : Nat → List Nat) (hL : LeftCaps228 P)
    (hwidth : ∀ t, t<228 → (P t).length=20) (k : Fin 3) (T : List Nat) :
    P (76*k.val) ≠ [8,18]++T := by
  intro hroot
  have hw : ∀ i, i<23 → (lapWord P k i).length=22 := by
    intro i hi
    have hk := k.isLt
    have ht : 76*k.val+i<228 := by omega
    simp only [lapWord,List.length_append,List.length_cons,List.length_nil,
      hwidth _ ht]
  apply no_twenty_three818 (lapWord P k) (lapCarry P k) (T++[9,9])
  · simpa only [lapWord,Nat.add_zero,List.append_assoc] using
      congrArg (fun Q => Q++[9,9]) hroot
  · rw [hw 0 (by decide)]
    decide
  · rw [hw 7 (by decide)]
    decide
  · rw [hw 15 (by decide)]
    decide
  · intro t ht
    exact lap_accept P hL k t (by omega)

theorem left20_take2_ne_prefix818 (P : Nat → List Nat) (hL : LeftCaps228 P)
    (hwidth : ∀ t, t<228 → (P t).length=20) (k : Fin 3) :
    (P (76*k.val)).take 2 ≠ [8,18] := by
  intro he
  apply left20_no_prefix818 P hL hwidth k ((P (76*k.val)).drop 2)
  simpa only [he] using (List.take_append_drop 2 (P (76*k.val))).symm

#print axioms left20_no_prefix818
#print axioms left20_take2_ne_prefix818
end NeutralNineLeftOpening
