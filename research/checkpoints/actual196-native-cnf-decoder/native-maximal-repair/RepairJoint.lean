import RepairParikh
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
open Agent107.FoldedDFA FinitePrefixCertificate ProductTest
set_option autoImplicit false
set_option Elab.async false
variable {N : Nat}
theorem five_mod_multiple (d : Nat → Nat) (k q : Nat) (h : (k+1)%d 5=0) :
    (fiveIn k).pairs.count q % d q = ([7] : List Nat).count q % d q := by
  rw [five_count]
  by_cases he : q=5
  · subst q
    simp only [if_pos rfl,if_true]
    rw [Nat.add_mod,h,Nat.add_zero,Nat.mod_mod]
  · simp [he]
/-- Simultaneous arbitrary modular length and per-letter counts together with
the exact base observer and head still fail, not just each refinement separately. -/
theorem no_joint_mod_repair (M : DFA N) (m : Nat) (d : Nat → Nat) (hm : 0<m) (hd : 0<d 5)
    (hobs : ∀ xs ys : List Nat,
      learner54.run learner54.start xs = learner54.run learner54.start ys →
      xs.head? = ys.head? → xs.length%m = ys.length%m →
      (∀ q, xs.count q % d q = ys.count q % d q) →
      M.run M.start xs = M.run M.start ys) : checkSparseRepair M = false := by
  let k := m*d 5-1
  have hp : 0<m*d 5 := Nat.mul_pos hm hd
  have hk : k+1=m*d 5 := by dsimp [k]; omega
  have hlen : (fiveIn k).pairs.length = k+2 := by simp [fiveIn]
  have hlenmod : (fiveIn k).pairs.length%m = ([7] : List Nat).length%m := by
    rw [hlen,show k+2=1+m*d 5 by omega,Nat.add_mod,Nat.mul_mod_right,Nat.add_zero,Nat.mod_mod]
    rfl
  have hm5 : (k+1)%d 5=0 := by rw [hk,Nat.mul_mod_left]
  cases h : checkSparseRepair M with
  | false => rfl
  | true =>
    rw [checkSparseRepair_eq,checkRepair_iff] at h
    exact False.elim (five_repair_conflict M h.1 h.2.2 h.2.1 k
      (hobs _ _ (five_input_state k) rfl hlenmod (fun q => five_mod_multiple d k q hm5)))
#print axioms five_mod_multiple
#print axioms no_joint_mod_repair
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
