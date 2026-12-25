import P196.UniformCapLeftTailDynamics.RootEightPhaseTwelvePrefix

/-! The same phase12 word pulls its physical head alternatives back to
phase11, retaining the actual reverse-tail carry in every alternative. -/
namespace UniformCapLeftTailDynamics.PhaseTwelvePrefix
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem finite_head_cases :
    ∀ (s : Fin 19) (r b : Fin 2),
      (s.val+r.val)/10=1 →
      (let u := (s.val+1)%10+(s.val+r.val)%10
       u%10+(2+(u+b.val)/10)=2 ∨ u%10+(2+(u+b.val)/10)=6) →
      (s.val=9 ∧ r.val=1) ∨ (s.val=11 ∧ r.val=1) ∨
        (s.val=16 ∧ r.val=0) := by
  intro s r b
  have hsCases : s.val=0 ∨ s.val=1 ∨ s.val=2 ∨ s.val=3 ∨ s.val=4 ∨ s.val=5 ∨ s.val=6 ∨ s.val=7 ∨ s.val=8 ∨ s.val=9 ∨ s.val=10 ∨ s.val=11 ∨ s.val=12 ∨ s.val=13 ∨ s.val=14 ∨ s.val=15 ∨ s.val=16 ∨ s.val=17 ∨ s.val=18 := by
    have hh := s.isLt
    omega
  have hrCases : r.val=0 ∨ r.val=1 := by
    have hh := r.isLt
    omega
  have hbCases : b.val=0 ∨ b.val=1 := by
    have hh := b.isLt
    omega
  rcases hsCases with hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs <;>
  rcases hrCases with hr|hr <;>
  rcases hbCases with hb|hb <;>
  simp_all

theorem phase12_head_two_or_six_predecessor
    (S : List Nat) (hS : bounded S)
    (hSr : exitCarry S.reverse 1=1)
    (hU : bounded (N152CarrySeparation.NeutralRunInverse.aligned S 1 1))
    (hhead :
      (phase12Prefix (N152CarrySeparation.NeutralRunInverse.aligned S 1 1)).headD 0=2 ∨
      (phase12Prefix (N152CarrySeparation.NeutralRunInverse.aligned S 1 1)).headD 0=6) :
    ∃ A : List Nat, bounded A ∧
      ((S=9::A ∧ exitCarry A.reverse 1=1) ∨
       (S=11::A ∧ exitCarry A.reverse 1=1) ∨
       (S=16::A ∧ exitCarry A.reverse 1=0)) := by
  cases S with
  | nil =>
    simp [N152CarrySeparation.NeutralRunInverse.aligned,
      phase12Prefix,digits,exitCarry] at hhead
  | cons s A =>
    have hs : s≤18 := hS s (by simp)
    have hA : bounded A := by
      intro x hx
      exact hS x (List.mem_cons_of_mem _ hx)
    have hr : exitCarry A.reverse 1≤1 :=
      exit_bound A.reverse 1 (by decide) (by simpa [bounded] using hA)
    have hout : (s+exitCarry A.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hSr
    let u := (s+1)%10+(s+exitCarry A.reverse 1)%10
    let B := N152CarrySeparation.NeutralRunInverse.aligned A ((s+1)/10) 1
    have hUform : N152CarrySeparation.NeutralRunInverse.aligned (s::A) 1 1 =
        u::B := by
      rw [aligned_cons]
    rw [hUform] at hU hhead
    have hB : bounded B := by
      intro x hx
      exact hU x (List.mem_cons_of_mem _ hx)
    have hb : exitCarry B.reverse 0≤1 :=
      exit_bound B.reverse 0 (by decide) (by simpa [bounded] using hB)
    have hh :
        u%10+(2+(u+exitCarry B.reverse 0)/10)=2 ∨
        u%10+(2+(u+exitCarry B.reverse 0)/10)=6 := by
      simpa only [phase12Prefix,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,Nat.add_zero,
        List.reverse_cons,exit_append,exitCarry] using hhead
    have hc := finite_head_cases ⟨s,by omega⟩
      ⟨exitCarry A.reverse 1,by omega⟩ ⟨exitCarry B.reverse 0,by omega⟩
      hout hh
    change (s=9 ∧ exitCarry A.reverse 1=1) ∨
      (s=11 ∧ exitCarry A.reverse 1=1) ∨
      (s=16 ∧ exitCarry A.reverse 1=0) at hc
    refine ⟨A,hA,?_⟩
    rcases hc with ⟨hs9,hr1⟩|⟨hs11,hr1⟩|⟨hs16,hr0⟩
    · exact Or.inl ⟨by rw [hs9],hr1⟩
    · exact Or.inr (Or.inl ⟨by rw [hs11],hr1⟩)
    · exact Or.inr (Or.inr ⟨by rw [hs16],hr0⟩)

#print axioms phase12_head_two_or_six_predecessor
end UniformCapLeftTailDynamics.PhaseTwelvePrefix
