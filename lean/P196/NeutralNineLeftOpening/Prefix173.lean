import P196.NeutralNineLeftOpening.Transfer
import P196.NeutralNineLeftPrefix1730.Core
import P196.N228RootPrefix173Third.Basic
import P196.N228RootPrefix173117.First228

/-! Forward-certificate consumers for actual synthetic LEFT roots173.
All293 rejection tables and the existing173117 twelve-edge family are
imported unchanged. No incoming original RIGHT-border condition is used. -/
namespace NeutralNineLeftOpening
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge NeutralNineLeftCharge
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private theorem no_left173_rejected (W : Nat → List Nat) (C : Nat → Nat)
    (c d : Nat) (T : List Nat) (hc : (c,d) ∈ N228RootPrefix173Third.rejectedPairs)
    (hroot : W 0=[17,3,c,d]++T)
    (hE : ∀ t, t<23 → Accept (leftFrameAt t (C t)) (W t) (W (t+1))) :
    False := by
  have h0 : HasPrefix N228RootPrefix173Third.prefixes0 (W 0) :=
    ⟨[17,3,c,d],N228RootPrefix173Third.rejected_initial_member c d hc,T,hroot⟩
  have h1 := transfer_left 0 (C 0)
    N228RootPrefix173Third.prefixes0 N228RootPrefix173Third.prefixes1
    (W 0) (W 1) (by decide) (by decide)
    N228RootPrefix173Third.check0 h0 (hE 0 (by decide))
  have h2 := transfer_left 1 (C 1)
    N228RootPrefix173Third.prefixes1 N228RootPrefix173Third.prefixes2
    (W 1) (W 2) (by decide) (by decide)
    N228RootPrefix173Third.check1 h1 (hE 1 (by decide))
  have h3 := transfer_left 2 (C 2)
    N228RootPrefix173Third.prefixes2 N228RootPrefix173Third.prefixes3
    (W 2) (W 3) (by decide) (by decide)
    N228RootPrefix173Third.check2 h2 (hE 2 (by decide))
  have h4 := transfer_left 3 (C 3)
    N228RootPrefix173Third.prefixes3 N228RootPrefix173Third.prefixes4
    (W 3) (W 4) (by decide) (by decide)
    N228RootPrefix173Third.check3 h3 (hE 3 (by decide))
  have h5 := transfer_left 4 (C 4)
    N228RootPrefix173Third.prefixes4 N228RootPrefix173Third.prefixes5
    (W 4) (W 5) (by decide) (by decide)
    N228RootPrefix173Third.check4 h4 (hE 4 (by decide))
  have h6 := transfer_left 5 (C 5)
    N228RootPrefix173Third.prefixes5 N228RootPrefix173Third.prefixes6
    (W 5) (W 6) (by decide) (by decide)
    N228RootPrefix173Third.check5 h5 (hE 5 (by decide))
  have h7 := transfer_left 6 (C 6)
    N228RootPrefix173Third.prefixes6 N228RootPrefix173Third.prefixes7
    (W 6) (W 7) (by decide) (by decide)
    N228RootPrefix173Third.check6 h6 (hE 6 (by decide))
  have h8 := transfer_left 7 (C 7)
    N228RootPrefix173Third.prefixes7 N228RootPrefix173Third.prefixes8
    (W 7) (W 8) (by decide) (by decide)
    N228RootPrefix173Third.check7 h7 (hE 7 (by decide))
  have h9 := transfer_left 8 (C 8)
    N228RootPrefix173Third.prefixes8 N228RootPrefix173Third.prefixes9
    (W 8) (W 9) (by decide) (by decide)
    N228RootPrefix173Third.check8 h8 (hE 8 (by decide))
  have h10 := transfer_left 9 (C 9)
    N228RootPrefix173Third.prefixes9 N228RootPrefix173Third.prefixes10
    (W 9) (W 10) (by decide) (by decide)
    N228RootPrefix173Third.check9 h9 (hE 9 (by decide))
  have h11 := transfer_left 10 (C 10)
    N228RootPrefix173Third.prefixes10 N228RootPrefix173Third.prefixes11
    (W 10) (W 11) (by decide) (by decide)
    N228RootPrefix173Third.check10 h10 (hE 10 (by decide))
  have h12 := transfer_left 11 (C 11)
    N228RootPrefix173Third.prefixes11 N228RootPrefix173Third.prefixes12
    (W 11) (W 12) (by decide) (by decide)
    N228RootPrefix173Third.check11 h11 (hE 11 (by decide))
  have h13 := transfer_left 12 (C 12)
    N228RootPrefix173Third.prefixes12 N228RootPrefix173Third.prefixes13
    (W 12) (W 13) (by decide) (by decide)
    N228RootPrefix173Third.check12 h12 (hE 12 (by decide))
  have h14 := transfer_left 13 (C 13)
    N228RootPrefix173Third.prefixes13 N228RootPrefix173Third.prefixes14
    (W 13) (W 14) (by decide) (by decide)
    N228RootPrefix173Third.check13 h13 (hE 13 (by decide))
  have h15 := transfer_left 14 (C 14)
    N228RootPrefix173Third.prefixes14 N228RootPrefix173Third.prefixes15
    (W 14) (W 15) (by decide) (by decide)
    N228RootPrefix173Third.check14 h14 (hE 14 (by decide))
  have h16 := transfer_left 15 (C 15)
    N228RootPrefix173Third.prefixes15 N228RootPrefix173Third.prefixes16
    (W 15) (W 16) (by decide) (by decide)
    N228RootPrefix173Third.check15 h15 (hE 15 (by decide))
  have h17 := transfer_left 16 (C 16)
    N228RootPrefix173Third.prefixes16 N228RootPrefix173Third.prefixes17
    (W 16) (W 17) (by decide) (by decide)
    N228RootPrefix173Third.check16 h16 (hE 16 (by decide))
  have h18 := transfer_left 17 (C 17)
    N228RootPrefix173Third.prefixes17 N228RootPrefix173Third.prefixes18
    (W 17) (W 18) (by decide) (by decide)
    N228RootPrefix173Third.check17 h17 (hE 17 (by decide))
  have h19 := transfer_left 18 (C 18)
    N228RootPrefix173Third.prefixes18 N228RootPrefix173Third.prefixes19
    (W 18) (W 19) (by decide) (by decide)
    N228RootPrefix173Third.check18 h18 (hE 18 (by decide))
  have h20 := transfer_left 19 (C 19)
    N228RootPrefix173Third.prefixes19 N228RootPrefix173Third.prefixes20
    (W 19) (W 20) (by decide) (by decide)
    N228RootPrefix173Third.check19 h19 (hE 19 (by decide))
  have h21 := transfer_left 20 (C 20)
    N228RootPrefix173Third.prefixes20 N228RootPrefix173Third.prefixes21
    (W 20) (W 21) (by decide) (by decide)
    N228RootPrefix173Third.check20 h20 (hE 20 (by decide))
  rw [N228RootPrefix173Third.prefixes21_eq_old] at h21
  have h22 := transfer_left 21 (C 21)
    N228RootPrefix17307.prefixes21 N228RootPrefix17307.prefixes22
    (W 21) (W 22) (by decide) (by decide)
    N228RootPrefix17307.check21 h21 (hE 21 (by decide))
  have h23 := transfer_left 22 (C 22)
    N228RootPrefix17307.prefixes22 N228RootPrefix17307.prefixes23
    (W 22) (W 23) (by decide) (by decide)
    N228RootPrefix17307.check22 h22 (hE 22 (by decide))
  obtain ⟨S,hS,_,_⟩ := h23
  exact List.not_mem_nil hS

/-- A necessary third/fourth pair for an actual LEFT root beginning173.
The c=0 branch uses the previously checked actual1730 exclusion. -/
theorem leftCaps228_pair173_allowed (P : Nat → List Nat) (hL : LeftCaps228 P)
    (k : Fin 3) (c d : Nat) (T : List Nat)
    (hroot : P (76*k.val)=[17,3,c,d]++T) :
    (c,d) ∈ N228RootPrefix173Third.allowedPairs := by
  have hc : c≠0 := by
    intro hz
    subst c
    exact NeutralNineLeftPrefix1730.leftCaps228_no_prefix1730 P hL k (d::T) hroot
  by_cases hp : (c,d) ∈ N228RootPrefix173Third.allowedPairs
  · exact hp
  · have ht : 76*k.val<228 := by have hk := k.isLt; omega
    have hb := (hL (76*k.val) ht).1
    have hcb : c≤18 := hb c (by simp [hroot])
    have hdb : d≤18 := hb d (by simp [hroot])
    have hbad := N228RootPrefix173Third.pair_partition_checked
      ⟨c,by omega⟩ ⟨d,by omega⟩ hc hp
    apply False.elim
    apply no_left173_rejected (lapWord P k) (lapCarry P k) c d (T++[9,9]) hbad
    · simpa only [lapWord,Nat.add_zero,List.append_assoc] using
        congrArg (fun Q => Q++[9,9]) hroot
    · intro t ht
      exact lap_accept P hL k t (by omega)

private theorem no_left173117_fifth (W : Nat → List Nat) (C : Nat → Nat)
    (e : Fin 19) (T : List Nat) (hroot : W 0=[17,3,1,17,e.val]++T)
    (hE : ∀ t, t<12 → Accept (leftFrameAt t (C t)) (W t) (W (t+1))) :
    False := by
  have h0 : HasPrefix N228RootPrefix173117.prefixes0 (W 0) :=
    ⟨[17,3,1,17,e.val],N228RootPrefix173117.seed_member e,T,hroot⟩
  have h1 := transfer_left 0 (C 0)
    N228RootPrefix173117.prefixes0 N228RootPrefix173117.prefixes1
    (W 0) (W 1) (by decide) (by decide)
    N228RootPrefix173117.check0 h0 (hE 0 (by decide))
  have h2 := transfer_left 1 (C 1)
    N228RootPrefix173117.prefixes1 N228RootPrefix173117.prefixes2
    (W 1) (W 2) (by decide) (by decide)
    N228RootPrefix173117.check1 h1 (hE 1 (by decide))
  have h3 := transfer_left 2 (C 2)
    N228RootPrefix173117.prefixes2 N228RootPrefix173117.prefixes3
    (W 2) (W 3) (by decide) (by decide)
    N228RootPrefix173117.check2 h2 (hE 2 (by decide))
  have h4 := transfer_left 3 (C 3)
    N228RootPrefix173117.prefixes3 N228RootPrefix173117.prefixes4
    (W 3) (W 4) (by decide) (by decide)
    N228RootPrefix173117.check3 h3 (hE 3 (by decide))
  have h5 := transfer_left 4 (C 4)
    N228RootPrefix173117.prefixes4 N228RootPrefix173117.prefixes5
    (W 4) (W 5) (by decide) (by decide)
    N228RootPrefix173117.check4 h4 (hE 4 (by decide))
  have h6 := transfer_left 5 (C 5)
    N228RootPrefix173117.prefixes5 N228RootPrefix173117.prefixes6
    (W 5) (W 6) (by decide) (by decide)
    N228RootPrefix173117.check5 h5 (hE 5 (by decide))
  have h7 := transfer_left 6 (C 6)
    N228RootPrefix173117.prefixes6 N228RootPrefix173117.prefixes7
    (W 6) (W 7) (by decide) (by decide)
    N228RootPrefix173117.check6 h6 (hE 6 (by decide))
  have h8 := transfer_left 7 (C 7)
    N228RootPrefix173117.prefixes7 N228RootPrefix173117.prefixes8
    (W 7) (W 8) (by decide) (by decide)
    N228RootPrefix173117.check7 h7 (hE 7 (by decide))
  have h9 := transfer_left 8 (C 8)
    N228RootPrefix173117.prefixes8 N228RootPrefix173117.prefixes9
    (W 8) (W 9) (by decide) (by decide)
    N228RootPrefix173117.check8 h8 (hE 8 (by decide))
  have h10 := transfer_left 9 (C 9)
    N228RootPrefix173117.prefixes9 N228RootPrefix173117.prefixes10
    (W 9) (W 10) (by decide) (by decide)
    N228RootPrefix173117.check9 h9 (hE 9 (by decide))
  have h11 := transfer_left 10 (C 10)
    N228RootPrefix173117.prefixes10 N228RootPrefix173117.prefixes11
    (W 10) (W 11) (by decide) (by decide)
    N228RootPrefix173117.check10 h10 (hE 10 (by decide))
  have h12 := transfer_left 11 (C 11)
    N228RootPrefix173117.prefixes11 N228RootPrefix173117.prefixes12
    (W 11) (W 12) (by decide) (by decide)
    N228RootPrefix173117.check11 h11 (hE 11 (by decide))
  obtain ⟨S,hS,_,_⟩ := h12
  exact List.not_mem_nil hS

/-- Padding supplies the fifth cell even when the free suffix is empty.
No minimum-width theorem using the original opposite border is invoked. -/
theorem leftCaps228_no_prefix173117 (P : Nat → List Nat) (hL : LeftCaps228 P)
    (k : Fin 3) (T : List Nat) : P (76*k.val) ≠ [17,3,1,17]++T := by
  intro hroot
  have hE : ∀ t, t<12 → Accept (leftFrameAt t (lapCarry P k t))
      (lapWord P k t) (lapWord P k (t+1)) := by
    intro t ht
    exact lap_accept P hL k t (by omega)
  cases T with
  | nil =>
      apply no_left173117_fifth (lapWord P k) (lapCarry P k) ⟨9,by decide⟩ [9] ?_ hE
      simpa only [lapWord,Nat.add_zero,List.append_nil] using
        congrArg (fun Q => Q++[9,9]) hroot
  | cons e T =>
      have ht : 76*k.val<228 := by have hk := k.isLt; omega
      have hb : e≤18 := (hL (76*k.val) ht).1 e (by simp [hroot])
      apply no_left173117_fifth (lapWord P k) (lapCarry P k) ⟨e,by omega⟩ (T++[9,9]) ?_ hE
      simpa only [lapWord,Nat.add_zero,List.append_assoc,List.cons_append] using
        congrArg (fun Q => Q++[9,9]) hroot

/-- Exact constructor pair restriction: the old49 allowed pairs, with the
already certified173117 quartet removed. This is not the original nine-pair
closing theorem, whose opposite-border hypotheses are not assumed here. -/
theorem leftCaps228_pair173_restricted (P : Nat → List Nat) (hL : LeftCaps228 P)
    (k : Fin 3) (c d : Nat) (T : List Nat)
    (hroot : P (76*k.val)=[17,3,c,d]++T) :
    (c,d) ∈ N228RootPrefix173Third.allowedPairs ∧ (c,d)≠(1,17) := by
  refine ⟨leftCaps228_pair173_allowed P hL k c d T hroot,?_⟩
  intro he
  have hcd : c=1 ∧ d=17 := Prod.mk.inj he
  rcases hcd with ⟨rfl,rfl⟩
  exact leftCaps228_no_prefix173117 P hL k T hroot

#print axioms leftCaps228_pair173_allowed
#print axioms leftCaps228_no_prefix173117
#print axioms leftCaps228_pair173_restricted
end NeutralNineLeftOpening
