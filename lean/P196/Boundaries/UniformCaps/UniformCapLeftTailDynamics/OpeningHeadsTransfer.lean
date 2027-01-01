import P196.Boundaries.Seam228.ReturningRootPairs.OpeningHeads
import P196.Boundaries.UniformCaps.UniformCapAccounting.AutomaticWidth

/-! Transport the existing four opening-prefix certificates to the actual
uniform-six LEFT frames. The finite certificates are reused unchanged.
Every omitted suffix contributes its actual reverse-normalization carry;
the physical acceptance premises share the same successive whole words.
Only the literal frame clock is reduced modulo76, never the cap words. -/
namespace UniformCapOpeningHeads
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N228ReturningRootPairs N76LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem transfer_uniform_left (f : Frame) (c d v : Nat)
    (S D : List (List Nat)) (Q Z : List Nat)
    (geom : Geometry f) (hc : c≤1)
    (lens : S.all (fun P => decide (f.targetLeft.length≤P.length))=true)
    (cert : stepCheck f S D=true) (hp : HasPrefix S Q)
    (h : Accept (leftFrame f c d v) Q Z) : HasPrefix D Z := by
  have hg : Geometry (leftFrame f c d v) := by
    rcases geom with ⟨_,_,h0,_,h1,_,ht⟩
    refine ⟨rfl,rfl,?_,?_,?_,?_,?_⟩
    · simpa only [leftFrame,List.length_replicate] using h0
    · simpa only [leftFrame,List.length_replicate] using h0
    · simpa only [leftFrame,List.length_replicate] using h1
    · simpa only [leftFrame,List.length_replicate] using h1
    · simpa only [leftFrame,List.length_replicate] using ht
  apply transfer (leftFrame f c d v) S D Q Z hg hc lens ?_ hp h
  change stepCheck f S D=true
  exact cert

#print axioms transfer_uniform_left
end UniformCapOpeningHeads
