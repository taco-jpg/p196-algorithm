import P196.OriginalMotifScalarFlatRegenerationBoundary
open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifScalarFlatRegenerationBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

example : ∀ {a b c : Frame} (e0 : MotifEdge a b) (e1 : MotifEdge b c)
    (hm0 : a.motif = [6]) (hm1 : b.motif = [12])
    (hflat0 : e0.overflow = 0) (hflat1 : e1.overflow = 0)
    (hleft0 : e0.outLeft = b.left) (hleft1 : e1.outLeft = c.left)
    (A : List Nat) (k : Nat)
    (htail : c.left = (A ++ [8]) ++ motifPower [6] k),
    ∃ A0 A1 : List Nat,
      a.left = (A0 ++ [6]) ++ motifPower [6] k ∧
      b.left = (A1 ++ [13]) ++ motifPower [12] k ∧
      PairPath (initial 0) A0 A1 (⟨0,1,0,-1,true⟩ : State) ∧
      PairPath (initial 0) A1 A (⟨0,1,1,-1,true⟩ : State) :=
  @P196.OriginalMotifScalarFlatRegenerationBoundary.scalar_flat_history_before_six_eight

example : ∀ {a b c : Frame} (e0 : MotifEdge a b) (e1 : MotifEdge b c)
    (hm0 : a.motif = [12]) (hm1 : b.motif = [6])
    (hflat0 : e0.overflow = 0) (hflat1 : e1.overflow = 0)
    (hleft0 : e0.outLeft = b.left) (hleft1 : e1.outLeft = c.left)
    (A : List Nat) (k : Nat)
    (htail : c.left = (A ++ [10]) ++ motifPower [12] k),
    ∃ A0 A1 : List Nat,
      a.left = (A0 ++ [12]) ++ motifPower [12] k ∧
      b.left = (A1 ++ [5]) ++ motifPower [6] k ∧
      PairPath (initial 0) A0 A1 (⟨0,0,1,-1,true⟩ : State) ∧
      PairPath (initial 0) A1 A (⟨0,0,0,-1,true⟩ : State) :=
  @P196.OriginalMotifScalarFlatRegenerationBoundary.scalar_flat_history_before_twelve_ten

#print axioms P196.OriginalMotifScalarFlatRegenerationBoundary.scalar_flat_history_before_six_eight
#print axioms P196.OriginalMotifScalarFlatRegenerationBoundary.scalar_flat_history_before_twelve_ten
