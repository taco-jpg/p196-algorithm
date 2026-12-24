import P196.UniformCapLeftTailCompleteness.Countermodel

/-! An all-time scalar countermodel. The period is imposed on the constructed
projected trace only; no period of physical cap words is assumed or proved. -/
namespace UniformCapLeftTailCompleteness
open UniformCapLeftTailDomains UniformCapLeftTailDynamics
open N76UniformCapAccounting
set_option Elab.async false
set_option maxHeartbeats 2000000

def repeatLoop (p : Nat → Nat) (n : Nat) : Nat := p (n%228)

theorem uniform_value_mod228 (r n : Nat) :
    uniformValue (n%228) r=uniformValue n r := by
  simpa only [value_eq] using sixValue_mod228 r n

theorem phase_step_mod228 (r n x y : Nat) :
    phaseStep r (n%228) x y ↔ phaseStep r n x y := by
  have hm : (n%228)%76=n%76 := by omega
  unfold phaseStep
  rw [hm,uniform_value_mod228]

theorem repeat_loop_period (p : Nat → Nat) (n : Nat) :
    repeatLoop p (n+228)=repeatLoop p n := by
  unfold repeatLoop
  congr 1
  omega

theorem repeat_loop_bounded (r : Nat) (p : Nat → Nat)
    (hp : AnchoredScalarLoop r p) (n : Nat) : repeatLoop p n≤18 := by
  exact hp.2.2.1 (n%228) (Nat.le_of_lt (Nat.mod_lt _ (by decide)))

/-- The endpoint equality supplies every wrap, including infinitely many
copies of the original projected edge from phase227 to phasezero. -/
theorem repeat_loop_edge (r : Nat) (p : Nat → Nat)
    (hp : AnchoredScalarLoop r p) (n : Nat) :
    phaseStep r n (repeatLoop p n) (repeatLoop p (n+1)) := by
  let k := n%228
  have hk : k<228 := Nat.mod_lt _ (by decide)
  have hn : (n+1)%228=(k+1)%228 := by dsimp [k]; omega
  have he := hp.2.2.2 k hk
  have hclose : p 228=p 0 := hp.2.1.trans hp.1.symm
  apply (phase_step_mod228 r n _ _).mp
  change phaseStep r k (p k) (p ((n+1)%228))
  rw [hn]
  by_cases hlt : k+1<228
  · simpa only [Nat.mod_eq_of_lt hlt] using he
  · have hlast : k+1=228 := by omega
    simpa only [hlast,Nat.mod_self,hclose] using he

theorem repeat_extremal_bulk_iff (r : Fin 2) (n : Nat) :
    repeatLoop (extremalTrace r) n=uniformValue n r.val ↔
      n%228∈refinedPinPhases r.val := by
  have h := extremal_bulk_iff_pinned r ⟨n%228,Nat.mod_lt _ (by decide)⟩
  simpa only [repeatLoop,uniform_value_mod228] using h

/-- An infinite bounded scalar trace satisfies every indexed scalar edge
and differs from the bulk at exactly the190 nonpinned residues each period.
There is no assertion that its independently existential carries arise from
one compatible family of physical prefixes. -/
theorem exists_infinite_sharp_scalar_trace (r : Fin 2) :
    ∃ q : Nat → Nat,
      (∀ n, q n≤18) ∧
      (∀ n, phaseStep r.val n (q n) (q (n+1))) ∧
      (∀ n, q (n+228)=q n) ∧
      ∀ n, q n=uniformValue n r.val ↔ n%228∈refinedPinPhases r.val := by
  refine ⟨repeatLoop (extremalTrace r),?_,?_,?_,?_⟩
  · exact repeat_loop_bounded r.val _ (extremal_scalar_loop r)
  · exact repeat_loop_edge r.val _ (extremal_scalar_loop r)
  · exact repeat_loop_period _
  · exact repeat_extremal_bulk_iff r

#print axioms uniform_value_mod228
#print axioms phase_step_mod228
#print axioms repeat_loop_period
#print axioms repeat_loop_bounded
#print axioms repeat_loop_edge
#print axioms repeat_extremal_bulk_iff
#print axioms exists_infinite_sharp_scalar_trace
end UniformCapLeftTailCompleteness
