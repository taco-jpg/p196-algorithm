import P196.Certificates.Returns.SignedPadding.Canonical
import P196.Certificates.Returns.ThresholdSynthesis.BoundSynthesis

/-! Literal signed links descend to ordinary nonnegative trims between
maximal cores. The signed gains differ by the derived reserve coboundary. -/

namespace PaperSignedPadding

open Agent109 Agent109.Cert Agent110.Accounting Agent208.CertificateBounds

def SignedLink (s t : State) (p q : Vector) : Prop := pad p (raw s)=pad q t

def trim (s : State) : Vector := reserve (raw (canonical s))

def trimLink (s : State) : Link :=
  ⟨(trim s).b,(trim s).a,(trim s).r,(trim s).k,0,0⟩

def outerReserve (s : State) : Nat := (reserve s).b+(reserve s).a
def innerReserve (s : State) : Nat := (reserve s).r+(reserve s).k

def signedG (s : State) (p q : Vector) : Int :=
  (gam s:Int)-2+(q.b:Int)+q.a-p.b-p.a
def signedH (s : State) (p q : Vector) : Int :=
  (gam s:Int)-2+(q.r:Int)+q.k-p.r-p.k

theorem raw_reserve (s : State) (hs : Legal s) :
    reserve (raw s)=add (reserve s) (trim s) := by
  have hc:=canonical_legal s hs
  have hn:=phase_complement_distinct (raw (canonical s)).c (raw_legal _ hc).1
  have he : raw s=pad (reserve s) (raw (canonical s)) :=
    (congrArg raw (canonical_decomposition s)).trans (padding_raw _ _ hc)
  exact (congrArg reserve he).trans (reserve_padding _ _ hn)

theorem signed_core_successor (s t : State) (p q : Vector)
    (hs : Legal s) (ht : Legal t) (he : SignedLink s t p q) :
    canonical (raw (canonical s))=canonical t := by
  have hh:=congrArg canonical he
  rw [canonical_padding p (raw s) (phase_complement_distinct _ (raw_legal s hs).1),
    canonical_padding q t (phase_complement_distinct _ ht.1)] at hh
  exact (canonical_raw s hs).symm.trans hh

theorem signed_core_equation (s t : State) (p q : Vector)
    (hs : Legal s) (ht : Legal t) (he : SignedLink s t p q) :
    raw (canonical s)=pad (trim s) (canonical t) := by
  have hh:=canonical_decomposition (raw (canonical s))
  rw [signed_core_successor s t p q hs ht he] at hh
  exact hh

theorem signed_padding_balance (s t : State) (p q : Vector)
    (hs : Legal s) (ht : Legal t) (he : SignedLink s t p q) :
    add p (add (reserve s) (trim s))=add q (reserve t) := by
  have hh:=congrArg reserve he
  rw [reserve_padding p (raw s) (phase_complement_distinct _ (raw_legal s hs).1),
    reserve_padding q t (phase_complement_distinct _ ht.1),raw_reserve s hs] at hh
  exact hh

theorem signed_gain_coboundary (s t : State) (p q : Vector)
    (hs : Legal s) (ht : Legal t) (he : SignedLink s t p q) :
    signedG s p q=dg (canonical s) (trimLink s)+(outerReserve s:Int)-outerReserve t ∧
    signedH s p q=dh (canonical s) (trimLink s)+(innerReserve s:Int)-innerReserve t := by
  have hh:=signed_padding_balance s t p q hs ht he
  have hb:=congrArg Vector.b hh
  have ha:=congrArg Vector.a hh
  have hr:=congrArg Vector.r hh
  have hk:=congrArg Vector.k hh
  have hg:=canonical_gamma s hs
  simp only [add] at hb ha hr hk
  unfold signedG signedH dg dh trimLink outerReserve innerReserve
  simp only [Int.natCast_add]
  constructor <;> omega

theorem signed_structural_local (s t : State) (p q : Vector)
    (hs : Legal s) (ht : Legal t) (he : SignedLink s t p q) :
    StructuralLocal (canonical s) (canonical t) (trimLink s) := by
  have hc:=canonical_legal s hs
  have hh:=signed_core_equation s t p q hs ht he
  have hphase:=congrArg State.c hh
  have hB:=congrArg State.B hh
  have hA:=congrArg State.A hh
  have hC:=congrArg State.C hh
  exact ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2,hphase,hB,hA,hC⟩

def linkVector (L : Link) : Vector := ⟨L.j,L.j1,L.j2,L.k⟩

theorem original_signed_link (s t : State) (L : Link) (h : StructuralLocal s t L) :
    SignedLink s t zero (linkVector L) := by
  have he : raw s=pad (linkVector L) t :=
    state_ext _ _ h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2
  simpa only [SignedLink,pad,zero,List.replicate_zero,List.append_nil,List.nil_append] using he

theorem original_signed_gains (s : State) (L : Link) :
    signedG s zero (linkVector L)=dg s L ∧ signedH s zero (linkVector L)=dh s L := by
  simp only [signedG,signedH,zero,linkVector,dg,dh]
  constructor <;> omega

end PaperSignedPadding

#print axioms PaperSignedPadding.signed_core_successor
#print axioms PaperSignedPadding.signed_core_equation
#print axioms PaperSignedPadding.signed_padding_balance
#print axioms PaperSignedPadding.signed_gain_coboundary
#print axioms PaperSignedPadding.signed_structural_local
#print axioms PaperSignedPadding.original_signed_link
#print axioms PaperSignedPadding.original_signed_gains
