import P196.V3ProtectedFront.ReturnTiming

/-! Fixed-time consequences for the two captured original source families.
This module only consumes the verified ordinary return-timing theorem.
It neither changes the protected-front certificate nor asserts capture
for arbitrary caps or ancestry from the starting number 196. -/
namespace V3ProtectedFront.UniformPump
open Agent120.Neutral LatticeBand P8UniversalPump P8SharpShield
open V3ProtectedFront.ReturnTiming
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- A fixed-time return from any sufficiently large source has a unique
outer decrement. The actual source and target outer reserves are a+1
and b+1. Both neutral/inner reserves and the two suffix choices may change. -/
theorem original_large_return_decrement
    (neutral a inner neutral' b inner' T : Nat) (c d : Fin 2)
    (hlarge : T≤a)
    (hreturn :
      orbit 10 (SourceCapture.originalValue neutral (a+1) inner c) T=
        SourceCapture.originalValue neutral' (b+1) inner' d) :
    T%88=0 ∧ b+T/88=a := by
  have htime := original_return_time_before_contact
    neutral a inner neutral' b inner' T c d (by omega) hreturn
  constructor <;> omega

/-- No positive fixed time gives a nondecreasing-exterior return uniformly
over any tail of these original families. Every source and target stock
and either suffix choice may depend on the source outer index.

Taking cutoff=0 uses source index a=T. A positive cutoff uses a=cutoff+T.
A fixed nonnegative outer shift is the instance targetOuter a=a+gain. -/
theorem no_uniform_nondecreasing_original_pump
    (T cutoff : Nat) (hT : 0<T)
    (neutral inner targetNeutral targetOuter targetInner : Nat → Nat)
    (suffix targetSuffix : Nat → Fin 2)
    (houter : ∀ a, cutoff≤a → a≤targetOuter a) :
    ¬ (∀ a, cutoff≤a →
      orbit 10
        (SourceCapture.originalValue (neutral a) (a+1) (inner a) (suffix a)) T=
      SourceCapture.originalValue (targetNeutral a) (targetOuter a+1)
        (targetInner a) (targetSuffix a)) := by
  intro hreturn
  let a := cutoff+T
  have hcut : cutoff≤a := by
    dsimp [a]
    omega
  have hlarge : T≤a := by
    dsimp [a]
    omega
  exact original_no_nondecreasing_return
    (neutral a) a (inner a) (targetNeutral a) (targetOuter a)
    (targetInner a) T (suffix a) (targetSuffix a)
    hT (by omega) (houter a hcut) (hreturn a hcut)

#print axioms original_large_return_decrement
#print axioms no_uniform_nondecreasing_original_pump
end V3ProtectedFront.UniformPump
