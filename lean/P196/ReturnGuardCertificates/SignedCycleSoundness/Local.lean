import P196.ReturnGuardCertificates.SignedCycleSoundness.Model

/-! Every accepted local guard gives actual natural band lengths, the exact
ordinary next word, and the signed affine increment without truncation. -/

namespace PaperSignedCycleSoundness

open Agent109 Agent109.Cert PaperSignedPadding

def remainderG (s : State) (L : GuardedLink) (G : Nat) : Nat :=
  G-2+gam s-L.left.b-L.left.a
def remainderH (s : State) (L : GuardedLink) (H : Nat) : Nat :=
  H-2+gam s-L.left.r-L.left.k
def nextG (s : State) (L : GuardedLink) (G : Nat) : Nat :=
  remainderG s L G+L.right.b+L.right.a
def nextH (s : State) (L : GuardedLink) (H : Nat) : Nat :=
  remainderH s L H+L.right.r+L.right.k

theorem guarded_lengths (s t : State) (L L' : GuardedLink) (G H : Nat)
    (hl : GuardedLocal s t L L') (hG : L.lo≤G) (hH : L.lo'≤H) :
    2≤G ∧ 2≤H ∧
    G-2+gam s=remainderG s L G+L.left.b+L.left.a ∧
    H-2+gam s=remainderH s L H+L.left.r+L.left.k ∧
    L'.lo≤nextG s L G ∧ L'.lo'≤nextH s L H := by
  obtain ⟨_,_,_,h2,h2',hr,hr',hn,hn'⟩:=hl
  simp only [nextG,nextH,remainderG,remainderH]
  omega

theorem guarded_affine_increments (s t : State) (L L' : GuardedLink) (G H : Nat)
    (hl : GuardedLocal s t L L') (hG : L.lo≤G) (hH : L.lo'≤H) :
    (nextG s L G:Int)=(G:Int)+signedG s L.left L.right ∧
    (nextH s L H:Int)=(H:Int)+signedH s L.left L.right := by
  have hh:=guarded_lengths s t L L' G H hl hG hH
  simp only [nextG,nextH,Int.natCast_add,signedG,signedH]
  omega

theorem guarded_word_step (s t : State) (L L' : GuardedLink) (G H : Nat)
    (hl : GuardedLocal s t L L') (hG : L.lo≤G) (hH : L.lo'≤H) :
    stepWord (word s G H)=word t (nextG s L G) (nextH s L H) := by
  have hlen:=guarded_lengths s t L L' G H hl hG hH
  obtain ⟨hs,he,_⟩:=hl
  obtain ⟨hc,hB,hA,hC⟩:=(signed_link_iff s t L.left L.right).mp he
  rw [← hc] at hB hA hC
  have hh:=Agent218.CertificateAudit.stepWord_template_reframe s.c s.B s.A s.C
    t.B t.A t.C (G-2) (H-2) L.left.b L.left.a L.left.r L.left.k
    L.right.b L.right.a L.right.r L.right.k (remainderG s L G) (remainderH s L H)
    hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 hB hA hC hlen.2.2.1 hlen.2.2.2.1
  have eg : G-2+2=G := by omega
  have eh : H-2+2=H := by omega
  simpa only [eg,eh,hc,word,nextG,nextH] using hh

theorem guarded_actual_step (s t : State) (L L' : GuardedLink) (n G H : Nat)
    (hl : GuardedLocal s t L L') (hG : L.lo≤G) (hH : L.lo'≤H)
    (hn : pairWord n=word s G H) :
    pairWord (step n)=word t (nextG s L G) (nextH s L H) ∧
      L'.lo≤nextG s L G ∧ L'.lo'≤nextH s L H := by
  have hh:=guarded_lengths s t L L' G H hl hG hH
  refine ⟨?_,hh.2.2.2.2⟩
  rw [pairWord_step,hn,guarded_word_step s t L L' G H hl hG hH]

theorem guarded_successor_not_palindrome (s t : State) (L L' : GuardedLink)
    (n G H : Nat) (hl : GuardedLocal s t L L') (hG : L.lo≤G) (hH : L.lo'≤H)
    (hn : pairWord n=word s G H) : ¬ Palindrome (step n) := by
  have hlen:=guarded_lengths s t L L' G H hl hG hH
  have eg : G=G-2+2 := by omega
  have eh : H=H-2+2 := by omega
  have hs:=hl.1
  have ht : pairWord n=template s.c s.B s.A s.C ((G-2)+2) ((H-2)+2) := by
    simpa only [← eg,← eh,word] using hn
  exact fun hp=>hl.2.2.1 ((step_palindrome_template n s.c s.B s.A s.C
    (G-2) (H-2) hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 ht).mp hp)

end PaperSignedCycleSoundness

#print axioms PaperSignedCycleSoundness.guarded_lengths
#print axioms PaperSignedCycleSoundness.guarded_affine_increments
#print axioms PaperSignedCycleSoundness.guarded_word_step
#print axioms PaperSignedCycleSoundness.guarded_actual_step
#print axioms PaperSignedCycleSoundness.guarded_successor_not_palindrome
