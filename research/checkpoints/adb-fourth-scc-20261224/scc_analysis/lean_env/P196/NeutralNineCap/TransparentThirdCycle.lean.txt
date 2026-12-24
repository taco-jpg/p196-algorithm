import P196.NeutralNineCap.TransparentThirdCertificate
import Lean.PrivateName

namespace NeutralNineCap.TransparentThirdCycle
open Agent120.Neutral MovingWall.NineWire NeutralNineCap.TransparentFour
open NeutralNineCap.TransparentCycle NeutralNineCap.TransparentHeadCycle NeutralNineCap.TransparentStripCycle
open NeutralNineCap.TransparentSecondHead NeutralNineCap.TransparentSecondCycle
open NeutralNineCap.TransparentSecondSeventeenCycle NeutralNineCap.TransparentThirdLocal NeutralNineCap.TransparentThirdCertificate
set_option Elab.async false
set_option maxHeartbeats 4000000

macro "thirdReverseBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.TransparentSecondHead
    `NeutralNineCap.TransparentSecondHead.reverse_exit_bound))

def third (W : List Nat) : Nat := W.tail.tail.headD 0

private theorem rank_to_alphabet (a : Nat) (ha : a≤18) (h : secondRank a=2) : rankTwo a=true := by
  unfold secondRank at h
  simp only [rankTwo,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  repeat' first | split at h | omega

private theorem physical_pair_support (a x b y d z : Nat) (A B D : List Nat) (c k : Nat)
    (ha : rankTwo a=true) (hd : rankTwo d=true) (hx : x≤18)
    (hA : ∀ x∈A, x≤18) (hB : ∀ x∈B, x≤18)
    (h0 : TransparentStep 1 1 c (0::a::x::A) (10::b::y::B))
    (h1 : TransparentStep 0 0 k (10::b::y::B) (0::d::z::D)) :
    hasOut a x=true ∧ hasIn d z=true ∧
      (keep0 a x=true → keep0 d z=true → hasOutAfter a x=true) := by
  have H := third_pair a x b y d z A B D c k h0 h1
  dsimp at H
  obtain ⟨hb,hy,hv,hd',hz⟩ := H
  let r := (hiDigits A (1-c)).2
  let s := (hiDigits B (1-k)).2
  have hr : r≤1 := thirdReverseBound A (1-c) (by omega) hA
  have hs : s≤1 := thirdReverseBound B (1-k) (by omega) hB
  have hda : rankTwo (pairD a x r s)=true := by rw [← hd']; exact hd
  have hva : pairB a x r+(pairY a x r+s)/10≤9 := by rw [← hb,← hy]; exact hv
  have H' := local_support a x r s ha hx hr hs hda hva
  rw [← hd',← hz] at H'
  exact H'

private theorem cycle_pair_support (m : Nat) (Q : Nat → List Nat)
    (hm : 0<m) (h : Cycle m Q) (hw : 3≤(Q 0).length)
    (hr : (Q 0).headD 0=0) (hb : ∀ t, t<4*m → ∀ x∈Q t, x≤18)
    (i : Nat) (hi : i<2*m) :
    let W := Q (2*i)
    let Z := Q ((2*(i+1))%(4*m))
    hasOut (second W) (third W)=true ∧ hasIn (second Z) (third Z)=true ∧
      (keep0 (second W) (third W)=true → keep0 (second Z) (third Z)=true →
        hasOutAfter (second W) (third W)=true) := by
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
  have R0 := cycle_second_rank_two m Q hm h (by omega) hr hb i hi
  have R2 : secondRank (second (Q ((2*(i+1))%(4*m))))=2 := by
    by_cases hlast : i+1<2*m
    · rw [Nat.mod_eq_of_lt (by omega : 2*(i+1)<4*m)]
      exact cycle_second_rank_two m Q hm h (by omega) hr hb (i+1) hlast
    · have eq : 2*(i+1)=4*m := by omega
      simpa [eq] using cycle_second_rank_two m Q hm h (by omega) hr hb 0 (by omega)
  have l0 := secondLengths m Q h (2*i) (by omega)
  have l1 := secondLengths m Q h (2*i+1) (by omega)
  have l2 := secondLengths m Q h ((2*(i+1))%(4*m)) ht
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
      | cons p A =>
        cases E1 : Q (2*i+1) with
        | nil => simp [E1] at l1; omega
        | cons b V =>
          cases V with
          | nil => simp [E1] at l1; omega
          | cons y T =>
            cases T with
            | nil => simp [E1] at l1; omega
            | cons q B =>
              cases E2 : Q ((2*(i+1))%(4*m)) with
              | nil => simp [E2] at l2; omega
              | cons d W =>
                cases W with
                | nil => simp [E2] at l2; omega
                | cons z T =>
                  cases T with
                  | nil => simp [E2] at l2; omega
                  | cons v D =>
                    simp [E0] at h0head; simp [E1] at h1head; simp [E2] at h2head
                    subst a; subst b; subst d
                    rw [E0,E1] at h0
                    rw [E1,E2] at h1
                    have hb0 := hb (2*i) (by omega)
                    have hb1 := hb (2*i+1) (by omega)
                    have hb2 := hb ((2*(i+1))%(4*m)) ht
                    rw [E0] at hb0
                    rw [E1] at hb1
                    rw [E2] at hb2
                    simp [E0,second] at R0
                    simp [E2,second] at R2
                    simpa [second,third,E0,E2] using physical_pair_support x p y q z v A B D _ _
                      (rank_to_alphabet x (hb0 x (by simp)) R0)
                      (rank_to_alphabet z (hb2 z (by simp)) R2) (hb0 p (by simp))
                      (fun q hq => hb0 q (by simp [hq])) (fun q hq => hb1 q (by simp [hq])) h0 h1

/-- Every even row belongs to the retained 121-pair domain, on the complete
original return, not a shorter assumed row period. -/
theorem cycle_third_support (m : Nat) (Q : Nat → List Nat)
    (hm : 0<m) (h : Cycle m Q) (hw : 3≤(Q 0).length)
    (hr : (Q 0).headD 0=0) (hb : ∀ t, t<4*m → ∀ x∈Q t, x≤18)
    (i : Nat) (hi : i<2*m) : keep1 (second (Q (2*i))) (third (Q (2*i)))=true := by
  let F : Nat → List Nat := fun j => Q ((2*j)%(4*m))
  have hF (j : Nat) (hj : j<2*m) :
      hasOut (second (F j)) (third (F j))=true ∧
      hasIn (second (F (j+1))) (third (F (j+1)))=true ∧
      (keep0 (second (F j)) (third (F j))=true →
        keep0 (second (F (j+1))) (third (F (j+1)))=true →
        hasOutAfter (second (F j)) (third (F j))=true) := by
    simpa only [F,Nat.mod_eq_of_lt (by omega : 2*j<4*m)] using cycle_pair_support m Q hm h hw hr hb j hj
  have hc : F (2*m)=F 0 := by simp [F,show 2*(2*m)=4*m by omega]
  have kept (j : Nat) (hj : j<2*m) : keep0 (second (F j)) (third (F j))=true := by
    have ho := (hF j hj).1
    have hin : hasIn (second (F j)) (third (F j))=true := by
      by_cases hz : j=0
      · subst j
        have H := (hF (2*m-1) (by omega)).2.1
        rw [show 2*m-1+1=2*m by omega,hc] at H
        exact H
      · have H := (hF (j-1) (by omega)).2.1
        rwa [show j-1+1=j by omega] at H
    simp [keep0,ho,hin]
  have knext : keep0 (second (F (i+1))) (third (F (i+1)))=true := by
    by_cases hh : i+1<2*m
    · exact kept _ hh
    · rw [show i+1=2*m by omega,hc]
      exact kept 0 (by omega)
  have hh := (hF i hi).2.2 (kept i hi) knext
  have H : keep1 (second (F i)) (third (F i))=true := by simp [keep1,kept i hi,hh]
  simpa only [F,Nat.mod_eq_of_lt (by omega : 2*i<4*m)] using H

#print axioms cycle_third_support
end NeutralNineCap.TransparentThirdCycle
