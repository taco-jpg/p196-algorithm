import P196.NeutralNineLeftOpening.Transfer
import P196.N228RootPrefix1817.Exclusion

/-! Actual-neutral-LEFT20 consumer of the existing ten-edge1817 certificates.
The phase7 refresh uses the next coefficient of the SAME padded source word.
No original First228 hypothesis is substituted for synthetic acceptance. -/
namespace NeutralNineLeftOpening
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge NeutralNineLeftCharge N228RootPrefix1817

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private theorem moving_seven (Q Z : List Nat) (c : Nat)
    (hE : Accept (leftFrameAt 7 c) Q Z)
    (hp : HasPrefix prefixes7 Q) (hw : 4≤Q.length) :
    HasPrefix prefixes8 Z := by
  obtain ⟨P,hP,T,hQ⟩ := hp
  simp only [prefixes7,List.mem_append] at hP
  rcases hP with ((hP | hP) | hP) | hP
  · exact transfer_left 7 c (extendOne source7_0) prefixes8 Q Z
      (by decide) (by decide) check7_0
      (refresh source7_0 Q 4 ⟨P,hP,T,hQ⟩ (by decide) hw hE.1) hE
  · exact transfer_left 7 c (extendOne source7_1) prefixes8 Q Z
      (by decide) (by decide) check7_1
      (refresh source7_1 Q 4 ⟨P,hP,T,hQ⟩ (by decide) hw hE.1) hE
  · exact transfer_left 7 c (extendOne source7_2) prefixes8 Q Z
      (by decide) (by decide) check7_2
      (refresh source7_2 Q 4 ⟨P,hP,T,hQ⟩ (by decide) hw hE.1) hE
  · exact transfer_left 7 c (extendOne source7_3) prefixes8 Q Z
      (by decide) (by decide) check7_3
      (refresh source7_3 Q 4 ⟨P,hP,T,hQ⟩ (by decide) hw hE.1) hE

private theorem no_ten (W : Nat → List Nat) (C : Nat → Nat)
    (T : List Nat) (hroot : W 0=[18,17]++T)
    (hw0 : 4≤(W 0).length) (hw7 : 4≤(W 7).length)
    (hE : ∀ t, t<10 → Accept (leftFrameAt t (C t)) (W t) (W (t+1))) :
    False := by
  have h0 : HasPrefix prefixes0 (W 0) := by
    cases T with
    | nil => simp [hroot] at hw0
    | cons a T =>
      have ha : a≤18 := (hE 0 (by decide)).1 a (by rw [hroot]; simp)
      refine ⟨[18,17,a],initial_mem ⟨a,by omega⟩,T,?_⟩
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
  have h8 := moving_seven (W 7) (W 8) (C 7) (hE 7 (by decide)) h7 hw7
  have h9 := transfer_left 8 (C 8) prefixes8 prefixes9 (W 8) (W 9)
    (by decide) (by decide) check8 h8 (hE 8 (by decide))
  have h10 := transfer_left 9 (C 9) prefixes9 prefixes10 (W 9) (W 10)
    (by decide) (by decide) check9 h9 (hE 9 (by decide))
  obtain ⟨S,hS,_,_⟩ := h10
  exact List.not_mem_nil hS

/-- Each actual free LEFT20 lap root avoids1817. The padded words have width22
at both the opening and moving phase7; no incoming RIGHT-border width argument
or equality between the three independent laps is used. -/
theorem left20_no_prefix1817 (P : Nat → List Nat) (hL : LeftCaps228 P)
    (hwidth : ∀ t, t<228 → (P t).length=20) (k : Fin 3) (T : List Nat) :
    P (76*k.val) ≠ [18,17]++T := by
  intro hroot
  have hw : ∀ i, i<10 → (lapWord P k i).length=22 := by
    intro i hi
    have hk := k.isLt
    have ht : 76*k.val+i<228 := by omega
    simp only [lapWord,List.length_append,List.length_cons,List.length_nil,
      hwidth _ ht]
  apply no_ten (lapWord P k) (lapCarry P k) (T++[9,9])
  · simpa only [lapWord,Nat.add_zero,List.append_assoc] using
      congrArg (fun Q => Q++[9,9]) hroot
  · rw [hw 0 (by decide)]
    decide
  · rw [hw 7 (by decide)]
    decide
  · intro t ht
    exact lap_accept P hL k t (by omega)

theorem left20_take2_ne_prefix1817 (P : Nat → List Nat) (hL : LeftCaps228 P)
    (hwidth : ∀ t, t<228 → (P t).length=20) (k : Fin 3) :
    (P (76*k.val)).take 2 ≠ [18,17] := by
  intro he
  apply left20_no_prefix1817 P hL hwidth k ((P (76*k.val)).drop 2)
  simpa only [he] using (List.take_append_drop 2 (P (76*k.val))).symm

#print axioms left20_no_prefix1817
#print axioms left20_take2_ne_prefix1817
end NeutralNineLeftOpening
