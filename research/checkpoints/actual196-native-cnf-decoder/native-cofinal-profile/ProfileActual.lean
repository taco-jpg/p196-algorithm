import ProfileCofinal
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
variable {K J : Nat}

def CofinalActual (R : DFA K) (a : FinalCell K) : Prop :=
  ∀ B, ∃ t, B≤(actualWord t).pairs.length ∧
    R.run R.start (actualWord t).pairs=a.1 ∧ (actualWord t).center=slotCenter a.2.val

theorem actual_profile_exists (R : DFA K) : ∃ a, CofinalActual R a := by
  let P (i : Fin K) (z : Fin 11) (B : Nat) : Prop := ∃ t,
    B≤(actualWord t).pairs.length ∧ R.run R.start (actualWord t).pairs=i ∧
    (actualWord t).center=slotCenter z.val
  have hm : ∀ i z l m, l≤m → P i z m → P i z l := by
    intro i z l m h hp
    obtain ⟨t,ht,hi,hz⟩ := hp
    exact ⟨t,Nat.le_trans h ht,hi,hz⟩
  have H : ∀ B, ∃ i∈List.finRange K, ∃ z∈List.finRange 11, P i z B := by
    intro B
    obtain ⟨t,ht⟩ := actual_long_pairs B
    have hc : CenterValid (actualWord t).center := fold_center_valid _ _ (actual_admissible t)
    let a := cellOf R (actualWord t) hc
    refine ⟨a.1,List.mem_ofFn.mpr ⟨_,rfl⟩,a.2,List.mem_ofFn.mpr ⟨_,rfl⟩,t,Nat.le_of_lt ht,rfl,?_⟩
    exact (slot_code _ hc).symm
  obtain ⟨i,_,hi⟩ := finite_cofinal_fiber (List.finRange K) (fun i B => ∃ z∈List.finRange 11, P i z B)
    (fun i l m h hp => by obtain ⟨z,hz,hp⟩ := hp; exact ⟨z,hz,hm i z l m h hp⟩) H
  obtain ⟨z,_,hz⟩ := finite_cofinal_fiber (List.finRange 11) (P i) (hm i) hi
  exact ⟨(i,z),hz⟩

theorem actual_profile_blocks (R : DFA K) (M : DFA J) (B : Nat)
    (hc : Closed M) (hs : M.accepts ⟨[7],some 18⟩)
    (hsub : Includes M R) (hobs : TailLanguageRefines R M B)
    (a : FinalCell K) (ha : CofinalActual R a) (hb : CofinalBad R a) : False := by
  obtain ⟨t,ht,hi,hz⟩ := ha B
  exact cofinal_bad_blocks R M B hc hs hsub hobs hb
    ⟨actualWord t,ht,hi,hz,actual_accepts_every M hc hs t⟩

/-- This iff is for the COFINAL terminal constraints, not the full
    original checkRepair. If its right side holds then no cofinal
    descending-rank certificate can refute the projected language alone. -/
theorem cofinal_actual_kernel_iff (R : DFA K) :
    (∃ P : FinalCell K → Prop,
      (∀ x, CofinalActual R x → P x) ∧
      (∀ x, P x → allowed R x=true) ∧
      (∀ x y, P x → CofinalLink R x y → P y)) ↔
    (∀ x, CofinalActual R x → ¬ CofinalBad R x) := by
  constructor
  · rintro ⟨P,ha,hallow,hclose⟩ x hx
    exact cofinal_kernel_greatest R P hallow hclose x (ha x hx)
  · intro h
    exact ⟨fun x => ¬ CofinalBad R x,h,cofinal_kernel_allowed R,cofinal_kernel_closed R⟩

/-- Any arbitrary finite-profile observation algebra can refute a repair
    via an actual cofinal cell and a finite descending chain into denial. -/
theorem no_cofinal_profile_repair (R : DFA K) (M : DFA J) (B : Nat)
    (hsub : Includes M R) (hobs : TailLanguageRefines R M B)
    (hbad : ∃ a, CofinalActual R a ∧ CofinalBad R a) : checkSparseRepair M=false := by
  cases h : checkSparseRepair M with
  | false => rfl
  | true =>
    rw [checkSparseRepair_eq,checkRepair_iff] at h
    obtain ⟨a,ha,hb⟩ := hbad
    exact False.elim (actual_profile_blocks R M B h.1 h.2.1 hsub hobs a ha hb)

#print axioms actual_profile_exists
#print axioms actual_profile_blocks
#print axioms cofinal_actual_kernel_iff
#print axioms no_cofinal_profile_repair
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
