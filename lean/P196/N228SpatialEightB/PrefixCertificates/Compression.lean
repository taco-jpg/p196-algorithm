import P196.N228SpatialEightB.PrefixCertificates.Check
import P196.N152CarrySeparation.RenewalPrefixBarrier

/-! Exact two-carry compression when no target cell is cropped on the left.
The original finite checker remains the specification. The extra source
coefficient and hidden suffix carry enter the retained prefix only via
their outgoing binary carry. No graph edge is discarded heuristically. -/
namespace N228SpatialEightB.PrefixCertificates
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def shortRaw (r : Row) (A : List Nat) (c : Nat) : List Nat :=
  let P := r.source++A
  List.zipWith (·+·) (digits P r.lowIn)
    (r.highLeft++(digits P.reverse c).reverse)

def shortStep (r : Row) (d : Nat) (A : List Nat) (c : Nat) : Option (List Nat) :=
  let C := shortRaw r A c
  let B := C.drop r.target.length
  if C=r.target++B ∧ B.length=d then some B else none

/-- This frame is used only to instantiate the established generic
prefix-window identity. Its guard fields are never acceptance premises. -/
private def prefixOnlyFrame (r : Row) (b : Nat) :
    N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨r.lowIn,b,0,[],r.highLeft,[],false,false,
    [],r.highLeft,[],false,false,[],[]⟩

theorem raw_take_short (r : Row) (A : List Nat) (z b : Nat) :
    (raw r A z b).take (r.source.length+A.length)=
      shortRaw r A ((z+b)/10) := by
  have h := take_window_prefix (prefixOnlyFrame r b) (r.source++A) [z]
  simpa only [prefixOnlyFrame,frameWindow,window,prefixFrame,
    raw,shortRaw,ite_self,List.append_nil,List.reverse_cons,List.reverse_nil,
    List.nil_append,exitCarry,List.length_append] using h

/-- With equal source/target border lengths, all38 hidden witnesses
factor through the same two actual carry values. -/
theorem step_eq_short (r : Row) (d : Nat) (A : List Nat) (z b : Nat)
    (hA : A.length=d) (h0 : r.target.length=r.source.length) :
    step r d A z b=shortStep r d A ((z+b)/10) := by
  have hn : r.target.length+d=r.source.length+A.length := by rw [hA,h0]
  simp only [step,shortStep,hn,raw_take_short]

theorem compressed_carry_lt_two (z : Fin 19) (b : Fin 2) :
    (z.val+b.val)/10<2 := by
  have hz := z.isLt
  have hb := b.isLt
  omega

#print axioms raw_take_short
#print axioms step_eq_short
#print axioms compressed_carry_lt_two
end N228SpatialEightB.PrefixCertificates
