import P196.N228SpatialEightB.PrefixCertificates.IndexedCheck
import P196.N228SpatialEightB.PrefixCertificates.Compression

/-! A checked two-carry loop for zero-crop rows. Moving crops retain
the complete original nineteen-coefficient by two-carry loop. -/
namespace N228SpatialEightB.PrefixCertificates

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def priorLengthB (S : Labels) (k : Nat) : Bool :=
  S.prior.all (fun p => decide (p.length=k))

def shortIndexedEdgeB (r : Row) (k M : Nat) (S T : Labels)
    (I : PotentialTree) (A : List Nat) (c : Nat) : Bool :=
  match shortStep r (k+1) A c with
  | none => true
  | some B =>
      if I.get (code (B.take k))=1 then
        decide (potential T B ≤ potential S A ∧
          (potential S A=M ∨ potential T B<potential S A))
      else true

def shortIndexedNodeB (r : Row) (k M : Nat) (S T : Labels)
    (I : PotentialTree) (A : List Nat) : Bool :=
  decide (potential S A=M → A ∈ S.kept) &&
    (List.range 2).all (fun c => shortIndexedEdgeB r k M S T I A c)

def shortIndexedRowB (r : Row) (k M : Nat) (S T : Labels) (I : PotentialTree) : Bool :=
  S.prior.all (fun p =>
    (List.range 19).all (fun a => shortIndexedNodeB r k M S T I (p++[a])))

/-- Length is checked for every literal source prefix; it is not inferred
from a producer's keys or from the potential data representation. -/
theorem shortIndexedRowB_sound (r : Row) (k M : Nat) (S T : Labels)
    (I : PotentialTree) (hn : priorLengthB S k=true)
    (h0 : r.target.length=r.source.length)
    (h : shortIndexedRowB r k M S T I=true) :
    indexedRowB r k M S T I=true := by
  apply List.all_eq_true.mpr
  intro p hp
  have hpLen : p.length=k := of_decide_eq_true (List.all_eq_true.mp hn p hp)
  have h1 := List.all_eq_true.mp h p hp
  apply List.all_eq_true.mpr
  intro a ha
  have h2 := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h1 a ha)
  apply Bool.and_eq_true_iff.mpr
  refine ⟨h2.1,?_⟩
  apply List.all_eq_true.mpr
  intro z hz
  apply List.all_eq_true.mpr
  intro b hb
  have hc : (z+b)/10<2 := compressed_carry_lt_two
    ⟨z,List.mem_range.mp hz⟩ ⟨b,List.mem_range.mp hb⟩
  have h3 := List.all_eq_true.mp h2.2 ((z+b)/10) (List.mem_range.mpr hc)
  have hA : (p++[a]).length=k+1 := by
    simp only [List.length_append,List.length_cons,List.length_nil,hpLen,Nat.add_zero]
  have hs := step_eq_short r (k+1) (p++[a]) z b hA h0
  simpa only [indexedEdgeB,shortIndexedEdgeB,hs] using h3

def optimizedRowB (r : Row) (k M : Nat) (S T : Labels) (I : PotentialTree) : Bool :=
  if r.target.length=r.source.length then
    priorLengthB S k && shortIndexedRowB r k M S T I
  else indexedRowB r k M S T I

/-- Both finite-loop modes imply the original complete checker. The
independently checked target-index cover remains an explicit premise. -/
theorem optimizedRowB_sound (r : Row) (k M : Nat) (S T : Labels)
    (I : PotentialTree) (hc : priorCoverB T I=true)
    (h : optimizedRowB r k M S T I=true) : rowCheckB r k M S T=true := by
  apply indexedRowB_sound r k M S T I hc
  by_cases h0 : r.target.length=r.source.length
  · have hs : priorLengthB S k && shortIndexedRowB r k M S T I=true := by
      simpa only [optimizedRowB,h0,ite_true] using h
    have hs' := Bool.and_eq_true_iff.mp hs
    exact shortIndexedRowB_sound r k M S T I hs'.1 h0 hs'.2
  · simpa only [optimizedRowB,h0,ite_false] using h

#print axioms shortIndexedRowB_sound
#print axioms optimizedRowB_sound
end N228SpatialEightB.PrefixCertificates
