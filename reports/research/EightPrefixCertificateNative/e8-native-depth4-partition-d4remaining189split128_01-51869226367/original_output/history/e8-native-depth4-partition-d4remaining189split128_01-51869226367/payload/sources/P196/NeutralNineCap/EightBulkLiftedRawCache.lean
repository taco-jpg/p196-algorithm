import P196.NeutralNineCap.EightBulkCanonicalDomain
import P196.NeutralNineCap.EightBulkRawSnoc
import P196.NeutralNineCap.EightBulkRawCachePilot

/-! Canonical cache extension from an exact parent cache. The appended
coefficient and deeper bit determine the SAME parent inlet through the
nineteen-fiber identity. Raw output needs only one new scalar; the low exit
and last source coefficient also advance by exact scalar recurrences.
Target geometry is inherited unchanged from the parent ExactCache. -/
namespace NeutralNineCap.EightBulkLiftedRawCache

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open RenewalPrefixBarrier NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkFiniteCertificate
open NeutralNineCap.EightBulkCanonicalDomain
open P196.FiniteRankCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 1000

/-- Both scalars belong to the actual full source word, including its
fixed eight-cell prefix. No independent boundary value is substituted. -/
structure SourcePorts {depth : Nat} (D : Domain depth) where
  lowExit : Fin D.count → Nat
  lastCoefficient : Fin D.count → Nat
  lowExit_eq : ∀ i, lowExit i=
    exitCarry (word (D.vertex i).phase.val++(D.vertex i).cells)
      (lowIn (D.vertex i).phase.val)
  lastCoefficient_eq : ∀ i, lastCoefficient i=
    (word (D.vertex i).phase.val++(D.vertex i).cells).reverse.headD 0

/-- A total initializer; no literal table or external evaluation is used. -/
def directPorts {depth : Nat} (D : Domain depth) : SourcePorts D where
  lowExit := fun i =>
    exitCarry (word (D.vertex i).phase.val++(D.vertex i).cells)
      (lowIn (D.vertex i).phase.val)
  lastCoefficient := fun i =>
    (word (D.vertex i).phase.val++(D.vertex i).cells).reverse.headD 0
  lowExit_eq := fun _ => rfl
  lastCoefficient_eq := fun _ => rfl

/-- The original schedule supplies the pad parity. Its already checked
identity is used in the proof, so this expression avoids tableFrame
normalization during every finite successor check. -/
def appendedScalar (p : Vertex) (low last z d : Nat) : Nat :=
  (z+low)%10+
    (if 1-phase p.phase.val%2=0 then (z+d)%10 else (last+p.bit)%10)

def liftedRaw {depth k : Nat} (D : Domain depth) (F : ExactCache D)
    (S : SourcePorts D) (kept : Fin k → Fin D.count)
    (i : Fin (19*k)) : List Nat :=
  let j := kept (parentIndex i)
  let p := D.vertex j
  let b := bitFin D j
  let e := fiberIndex i
  F.raw j++[appendedScalar p (S.lowExit j) (S.lastCoefficient j)
    (fiberCell b e) (fiberBit b e)]

/-- The child raw equality is symbolic for EVERY canonical child. It does
not assume any saved raw slot, representative map or normalization census. -/
theorem liftedRaw_eq {depth k : Nat} (D : Domain depth) (F : ExactCache D)
    (S : SourcePorts D) (kept : Fin k → Fin D.count)
    (i : Fin (19*k)) :
    liftedRaw D F S kept i=
      prefixFrame (rightFrameAt (liftVertex D kept i).phase.val)
        (word (liftVertex D kept i).phase.val++(liftVertex D kept i).cells)
        (liftVertex D kept i).bit := by
  let j := kept (parentIndex i)
  let p := D.vertex j
  let b := bitFin D j
  let e := fiberIndex i
  have hq : (fiberCell b e+fiberBit b e)/10=p.bit :=
    (carry_fiber_sound b e).2.2
  have hl : S.lowExit j=
      exitCarry (word p.phase.val++p.cells) (lowIn p.phase.val) :=
    S.lowExit_eq j
  have hh : S.lastCoefficient j=
      (word p.phase.val++p.cells).reverse.headD 0 :=
    S.lastCoefficient_eq j
  have h := EightBulkRawSnoc.raw_snoc p.phase.val p.cells
    (fiberCell b e) (fiberBit b e)
  rw [hq,(existingRawSchedule p.phase).2.2.1,←hl,←hh] at h
  change F.raw j++[appendedScalar p (S.lowExit j) (S.lastCoefficient j)
      (fiberCell b e) (fiberBit b e)]=
    prefixFrame (rightFrameAt p.phase.val)
      (word p.phase.val++(p.cells++[fiberCell b e])) (fiberBit b e)
  rw [F.raw_eq j]
  exact h.symm

/-- Extend the exact raw cache while preserving all original known target
coefficients and moving crops. Complete successor/rank checks remain an
independent obligation for this very cache. -/
def liftCache {depth k : Nat} (D : Domain depth) (F : ExactCache D)
    (S : SourcePorts D) (kept : Fin k → Fin D.count)
    (keptLookup : Fin D.count → Option (Fin k))
    (keep_inverse : ∀ j, keptLookup (kept j)=some j) :
    ExactCache (liftDomain D kept keptLookup keep_inverse) where
  raw := liftedRaw D F S kept
  known := F.known
  crop := F.crop
  raw_eq := liftedRaw_eq D F S kept
  known_eq := F.known_eq
  crop_eq := F.crop_eq
  crop_bound := F.crop_bound

/-- Exact scalar metadata for another extension. The low exit absorbs the
new coefficient once, and the actual last coefficient is the new cell. -/
def liftPorts {depth k : Nat} (D : Domain depth) (S : SourcePorts D)
    (kept : Fin k → Fin D.count)
    (keptLookup : Fin D.count → Option (Fin k))
    (keep_inverse : ∀ j, keptLookup (kept j)=some j) :
    SourcePorts (liftDomain D kept keptLookup keep_inverse) where
  lowExit := fun i =>
    (fiberCell (bitFin D (kept (parentIndex i))) (fiberIndex i)+
      S.lowExit (kept (parentIndex i)))/10
  lastCoefficient := fun i =>
    fiberCell (bitFin D (kept (parentIndex i))) (fiberIndex i)
  lowExit_eq := by
    intro i
    let j := kept (parentIndex i)
    let p := D.vertex j
    let z := fiberCell (bitFin D j) (fiberIndex i)
    have hl : S.lowExit j=
        exitCarry (word p.phase.val++p.cells) (lowIn p.phase.val) :=
      S.lowExit_eq j
    have h := exit_append (word p.phase.val++p.cells) [z] (lowIn p.phase.val)
    change exitCarry ((word p.phase.val++p.cells)++[z]) (lowIn p.phase.val)=
      (z+exitCarry (word p.phase.val++p.cells) (lowIn p.phase.val))/10 at h
    rw [←hl] at h
    change (z+S.lowExit j)/10=
      exitCarry (word p.phase.val++(p.cells++[z])) (lowIn p.phase.val)
    simpa only [List.append_assoc] using h.symm
  lastCoefficient_eq := by
    intro i
    change fiberCell (bitFin D (kept (parentIndex i))) (fiberIndex i)=
      (word (D.vertex (kept (parentIndex i))).phase.val++
        ((D.vertex (kept (parentIndex i))).cells++
          [fiberCell (bitFin D (kept (parentIndex i))) (fiberIndex i)])).reverse.headD 0
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,List.headD]

#print axioms liftedRaw_eq
#print axioms liftPorts
end NeutralNineCap.EightBulkLiftedRawCache
