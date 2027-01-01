import ControlledCapRadix
namespace Fusion196.ControlledCapRadix.Canonical
open Agent107.FoldedTransducer
open Fusion196.ControlledCapRadix
set_option autoImplicit false
set_option warningAsError true

def Bounded (K:Nat) (xs:List Nat):Prop:=∀x,x∈xs→x≤K

theorem hi18 (xs:List Nat) (h:Bounded 18 xs):hiVal xs+2≤2*10^xs.length:=by
  induction xs with
  |nil=>simp [hiVal]
  |cons x xs ih=>
    have hx:=h x (by simp)
    have hT:=ih (fun y hy=>h y (by simp [hy]))
    have hm:=Nat.mul_le_mul_right (10^xs.length) hx
    simp only [hiVal,List.length_cons,Nat.pow_succ]
    omega

theorem pair_injective (xs ys:List Nat) (hL:xs.length=ys.length)
    (hb:Bounded 18 xs) (hc:Bounded 18 ys)
    (hA:loVal xs=loVal ys) (hC:hiVal xs=hiVal ys):xs=ys:=by
  induction xs generalizing ys with
  |nil=>exact (List.length_eq_zero_iff.mp (by simpa using hL.symm)).symm
  |cons x xs ih=>
    cases ys with
    |nil=>simp at hL
    |cons y ys=>
      have hl:xs.length=ys.length:=by simpa using hL
      have bx:=hb x (by simp)
      have byy:=hc y (by simp)
      have hx:Bounded 18 xs:=fun z hz=>hb z (by simp [hz])
      have hy:Bounded 18 ys:=fun z hz=>hc z (by simp [hz])
      have Hx:=hi18 xs hx
      have Hy:=hi18 ys hy
      simp only [hiVal,←hl] at hC Hy
      have hp:0<10^xs.length:=by exact Nat.pow_pos (by decide)
      have hxy:x≤y+1:=by
        by_cases h:x≤y+1
        · exact h
        · have hM:=Nat.mul_le_mul_right (10^xs.length) (show y+2≤x by omega)
          rw [Nat.add_mul] at hM
          omega
      have hyx:y≤x+1:=by
        by_cases h:y≤x+1
        · exact h
        · have hM:=Nat.mul_le_mul_right (10^xs.length) (show x+2≤y by omega)
          rw [Nat.add_mul] at hM
          omega
      simp only [loVal] at hA
      have hEq:x=y:=by omega
      subst y
      congr 1
      exact ih _ hl hx hy (by omega) (by omega)

theorem canonical_injective (xs ys:List Nat) (hL:xs.length=ys.length)
    (hb:Bounded 18 xs) (hc:Bounded 18 ys)
    (hA:signed xs=signed ys) (hC:mirror xs=mirror ys):xs=ys:=by
  unfold signed at hA
  rw [hL] at hA
  simp only [Int.ofNat_eq_coe] at hA
  unfold mirror at hC
  exact pair_injective _ _ hL hb hc (by omega) (by omega)

theorem lo9 (xs:List Nat) (h:Bounded 9 xs):loVal xs<10^xs.length:=by
  induction xs with
  |nil=>simp [loVal]
  |cons x xs ih=>
    have hx:=h x (by simp)
    have hT:=ih (fun y hy=>h y (by simp [hy]))
    simp only [loVal,List.length_cons,Nat.pow_succ]
    omega
theorem hi9 (xs:List Nat) (h:Bounded 9 xs):hiVal xs<10^xs.length:=by
  induction xs with
  |nil=>simp [hiVal]
  |cons x xs ih=>
    have hx:=h x (by simp)
    have hT:=ih (fun y hy=>h y (by simp [hy]))
    have hm:=Nat.mul_le_mul_right (10^xs.length) hx
    simp only [hiVal,List.length_cons,Nat.pow_succ]
    omega

theorem trace_digits {s t:State} {xs as bs ys:List Nat} (h:Trace s t xs as bs ys):
    Bounded 9 as∧Bounded 9 bs:=by
  induction h with
  |nil=>simp [Bounded]
  |@cons s t u x xs as bs ys hT hW ih=>
    obtain ⟨ha,hb⟩:=ih
    constructor
    · intro a hm
      rcases List.mem_cons.mp hm with rfl|hm
      · unfold lowDigit;omega
      · exact ha a hm
    · intro b hm
      rcases List.mem_cons.mp hm with rfl|hm
      · unfold highDigit;omega
      · exact hb b hm

/-- Signed 10-adic tail bit and both canonical digit values are
determined by the two cap scalars and the padded width. -/
theorem recover {s t:State} {xs as bs ys:List Nat} (h:Trace s t xs as bs ys)
    (hS:s.low=0) (hH:s.high≤1) (hT:t.low+t.high=1):
    (t.low=1↔0≤signed xs) ∧
    (s.high=1↔10^xs.length≤mirror xs-t.low) ∧
    Int.ofNat (loVal as)=signed xs+Int.ofNat ((1-t.low)*10^xs.length) ∧
    hiVal bs+t.low+10^xs.length*s.high=mirror xs:=by
  have hL:=radix_low h
  have hR:=radix_high h
  obtain ⟨hla,hlb,_⟩:=lens h
  obtain ⟨ha,hb⟩:=trace_digits h
  have hA:=lo9 as ha
  have hB:=hi9 bs hb
  rw [hla] at hA;rw [hlb] at hB
  rw [hS] at hL
  have hP:0<10^xs.length:=Nat.pow_pos (by decide)
  unfold signed mirror
  rcases (show t.low=0∨t.low=1 by omega) with h0|h1
  · simp only [h0,Nat.mul_zero,Nat.sub_zero,Nat.one_mul,Int.ofNat_eq_coe] at hL ⊢
    have ht:t.high=1:=by omega
    rw [ht] at hR
    rcases (show s.high=0∨s.high=1 by omega) with h2|h2
    · rw [h2,Nat.mul_zero] at hR ⊢
      simp at *
      omega
    · rw [h2,Nat.mul_one] at hR ⊢
      simp at *
      omega
  · simp only [h1,Nat.mul_one,Nat.sub_self,Nat.zero_mul,Int.ofNat_eq_coe] at hL ⊢
    have ht:t.high=0:=by omega
    rw [ht] at hR
    rcases (show s.high=0∨s.high=1 by omega) with h2|h2
    · rw [h2,Nat.mul_zero] at hR ⊢
      simp at *
      omega
    · rw [h2,Nat.mul_one] at hR ⊢
      simp at *
      omega

#print axioms pair_injective
#print axioms canonical_injective
#print axioms recover
end Fusion196.ControlledCapRadix.Canonical
