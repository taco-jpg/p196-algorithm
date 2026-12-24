import P196.NeutralNineCap.TransparentFourthLocal
import Lean.PrivateName
namespace NeutralNineCap.TransparentFourthBinding
open Agent120.Neutral MovingWall.NineWire NeutralNineCap.TransparentFour
open NeutralNineCap.TransparentCycle NeutralNineCap.TransparentHeadCycle NeutralNineCap.TransparentStripCycle
open NeutralNineCap.TransparentSecondHead NeutralNineCap.TransparentSecondCycle
open NeutralNineCap.TransparentThirdLocal NeutralNineCap.TransparentThirdCycle NeutralNineCap.TransparentFourthLocal
set_option Elab.async false
set_option maxHeartbeats 4000000
macro "fourthReverseBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.TransparentSecondHead
    `NeutralNineCap.TransparentSecondHead.reverse_exit_bound))
macro "fourthLengths" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.TransparentHeadCycle
    `NeutralNineCap.TransparentHeadCycle.all_lengths))

def fourth (W : List Nat) : Nat := W.tail.tail.tail.headD 0

def fourthTransition (a x w d z u R T : Nat) : Prop :=
  let r := fourthR w R
  let s := fourthS a x w R T
  let b := pairB a x r
  let y := pairY a x r
  b+(y+s)/10≤9 ∧ d=pairD a x r s ∧ z=pairZ a x r s ∧ u=fourthU a x w R T

theorem physical_fourth (a x w b y v d z u : Nat) (A B D : List Nat) (c k : Nat)
    (hA : ∀ q∈A, q≤18) (hB : ∀ q∈B, q≤18)
    (h0 : TransparentStep 1 1 c (0::a::x::w::A) (10::b::y::v::B))
    (h1 : TransparentStep 0 0 k (10::b::y::v::B) (0::d::z::u::D)) :
    ∃ R T : Nat, R≤1 ∧ T≤1 ∧ fourthTransition a x w d z u R T := by
  have H := fourth_pair a x w b y v d z u A B D c k h0 h1
  dsimp at H
  obtain ⟨hb,hy,hv,hg,hd,hz,hu⟩ := H
  have hR := fourthReverseBound A (1-c) (by omega) hA
  have hT := fourthReverseBound B (1-k) (by omega) hB
  refine ⟨_,_,hR,hT,?_⟩
  unfold fourthTransition
  dsimp only
  rw [←hb,←hy]
  exact ⟨hg,hd,hz,hu⟩
theorem cycle_fourth_transition (m : Nat) (Q : Nat → List Nat)
    (hm : 0<m) (h : Cycle m Q) (hw : 4≤(Q 0).length)
    (hr : (Q 0).headD 0=0) (hb : ∀ t, t<4*m → ∀ x∈Q t, x≤18)
    (i : Nat) (hi : i<2*m) :
    let W := Q (2*i)
    let Z := Q ((2*(i+1))%(4*m))
    ∃ R T : Nat, R≤1 ∧ T≤1 ∧ fourthTransition (second W) (third W) (fourth W)
      (second Z) (third Z) (fourth Z) R T := by
  have hn : Q 0 ≠ [] := by intro he; simp [he] at hw
  have hp : 0<4*m := by omega
  have ht : (2*(i+1))%(4*m)<4*m := Nat.mod_lt _ hp
  have he := (cycle_even_head_constant m Q hm h hn).2
  have h0head := (he i hi).trans hr
  have h1head : (Q (2*i+1)).headD 0=10 := by
    rw [cycle_odd_head m Q h hn i hi,h0head]
  have h2head : (Q ((2*(i+1))%(4*m))).headD 0=0 := by
    by_cases hlast : i+1<2*m
    · rw [Nat.mod_eq_of_lt (by omega : 2*(i+1)<4*m),he _ hlast,hr]
    · have eq : 2*(i+1)=4*m := by omega
      simpa [eq] using hr
  have l0 := fourthLengths m Q h (2*i) (by omega)
  have l1 := fourthLengths m Q h (2*i+1) (by omega)
  have l2 := fourthLengths m Q h ((2*(i+1))%(4*m)) ht
  have h0 := h (2*i) (by omega)
  have h1 := h (2*i+1) (by omega)
  have e0 : entryClock (2*i)=1 := by simp [entryClock,Nat.mul_mod]
  have e1 : entryClock (2*i+1)=0 := by simp [entryClock,Nat.add_mod,Nat.mul_mod]
  rw [e0,Nat.mod_eq_of_lt (by omega : 2*i+1<4*m)] at h0
  rw [e1,show 2*i+1+1=2*(i+1) by omega] at h1
  dsimp
  cases E0 : Q (2*i) with
  | nil => simp [E0] at l0; omega
  | cons a U =>
    cases U with
    | nil => simp [E0] at l0; omega
    | cons x T =>
      cases T with
      | nil => simp [E0] at l0; omega
      | cons p T =>
        cases T with
        | nil => simp [E0] at l0; omega
        | cons w A =>
          cases E1 : Q (2*i+1) with
          | nil => simp [E1] at l1; omega
          | cons b V =>
            cases V with
            | nil => simp [E1] at l1; omega
            | cons y T =>
              cases T with
              | nil => simp [E1] at l1; omega
              | cons q T =>
                cases T with
                | nil => simp [E1] at l1; omega
                | cons v B =>
                  cases E2 : Q ((2*(i+1))%(4*m)) with
                  | nil => simp [E2] at l2; omega
                  | cons d W =>
                    cases W with
                    | nil => simp [E2] at l2; omega
                    | cons z T =>
                      cases T with
                      | nil => simp [E2] at l2; omega
                      | cons u T =>
                        cases T with
                        | nil => simp [E2] at l2; omega
                        | cons f D =>
                          simp [E0] at h0head; simp [E1] at h1head; simp [E2] at h2head
                          subst a; subst b; subst d
                          rw [E0,E1] at h0
                          rw [E1,E2] at h1
                          have hb0 := hb (2*i) (by omega)
                          have hb1 := hb (2*i+1) (by omega)
                          rw [E0] at hb0; rw [E1] at hb1
                          simpa [second,third,fourth,E0,E2] using physical_fourth x p w y q v z u f A B D _ _
                            (fun q hq => hb0 q (by simp [hq])) (fun q hq => hb1 q (by simp [hq])) h0 h1

#print axioms physical_fourth
#print axioms cycle_fourth_transition
end NeutralNineCap.TransparentFourthBinding
