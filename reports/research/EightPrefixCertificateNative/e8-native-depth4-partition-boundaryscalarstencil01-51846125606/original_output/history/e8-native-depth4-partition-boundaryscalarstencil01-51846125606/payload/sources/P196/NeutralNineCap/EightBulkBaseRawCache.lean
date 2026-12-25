import P196.NeutralNineCap.EightBulkRawSnoc
import P196.NeutralNineCap.EightBulkFrameCache

/-! Base-two raw responses from the already checked32 bulk responses.
The two appended coefficients determine both absorbed reverse inlets.
The low exit and last coefficient remain those of the SAME full source.
No new finite response table, vertex order, crop or successor relation is
introduced. Original base IDs remain t*722+38*x+2*y+b. -/
namespace NeutralNineCap.EightBulkBaseRawCache

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open RenewalPrefixBarrier NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkRawCachePilot

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 1000

/-- Only two scalar updates follow the shared eight-cell response.
No normalization of word t or of the displayed two-cell suffix occurs
inside this definition. -/
def baseRaw (t : Fin 304) (x y b : Nat) : List Nat :=
  let q := (y+b)/10
  let c := (x+q)/10
  let l := lowIn t.val
  let p := 1-phase t.val%2
  bulkResponse (phase t.val%2) (shift t.val) c ++
    [(x+l)%10+
       (if p=0 then (x+q)%10 else ((word t.val).reverse.headD 0+c)%10),
     (y+(x+l)/10)%10+
       (if p=0 then (y+b)%10 else (x+q)%10)]

def baseLowExit (t : Fin 304) (x y : Nat) : Nat :=
  (y+(x+lowIn t.val)/10)/10

private theorem word_low_exit (t : Nat) :
    exitCarry (word t) (lowIn t)=lowIn t :=
  ((existingRawPorts t).2.2.2.2.1
    ⟨lowIn t,by have h := low_in_le t; omega⟩).1

/-- Exact original raw response at every bounded base-two vertex.
The inlet c into the eight-cell word is computed from the SAME x,y,b.
The already accepted bulk_response theorem checks its only32 cases. -/
theorem base_raw_eq (t : Fin 304) (x y b : Nat)
    (hx : x≤18) (hy : y≤18) (hb : b≤1) :
    baseRaw t x y b=
      prefixFrame (rightFrameAt t.val) (word t.val++[x,y]) b := by
  have hq : (y+b)/10≤1 := by omega
  have hc : (x+(y+b)/10)/10≤1 := by omega
  have hl := word_low_exit t.val
  have hlx : exitCarry (word t.val++[x]) (lowIn t.val)=
      (x+lowIn t.val)/10 := by
    simp only [exit_append,exitCarry,hl]
  have hhx : (word t.val++[x]).reverse.headD 0=x := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,List.headD]
  have hfirst := EightBulkRawSnoc.raw_snoc t.val [] x ((y+b)/10)
  simp only [List.nil_append,List.append_nil] at hfirst
  rw [bulk_response t ((x+(y+b)/10)/10) hc,hl,
    (existingRawSchedule t).2.2.1] at hfirst
  have hsecond := EightBulkRawSnoc.raw_snoc t.val [x] y b
  rw [hfirst,hlx,hhx,(existingRawSchedule t).2.2.1] at hsecond
  simpa only [baseRaw,List.cons_append,List.nil_append,List.append_assoc]
    using hsecond.symm

/-- Scalar metadata for a later exact child-cache extension. These are
the actual full source low exit and last coefficient, with no new scan. -/
theorem base_ports (t : Fin 304) (x y : Nat) :
    baseLowExit t x y=
      exitCarry (word t.val++[x,y]) (lowIn t.val) ∧
    y=(word t.val++[x,y]).reverse.headD 0 := by
  have h := exit_append (word t.val) [x,y] (lowIn t.val)
  change exitCarry (word t.val++[x,y]) (lowIn t.val)=
    (y+(x+exitCarry (word t.val) (lowIn t.val))/10)/10 at h
  rw [word_low_exit t.val] at h
  refine ⟨h.symm,?_⟩
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.cons_append,List.headD]

#print axioms base_raw_eq
#print axioms base_ports
end NeutralNineCap.EightBulkBaseRawCache
