import P196.ReturnGuardCertificates.SignedPadding.Padding

/-! Full four-coordinate raw padding covariance. The proof uses the
already verified actual template-step identity and exact segment lengths;
equal physical words identify all three raw blocks, with no assumed
padding law or realization/symmetry hypothesis. -/

namespace PaperSignedPadding

open Agent109 Agent109.Cert

theorem template_blocks_injective (c : Nat) (B A C B' A' C' : Word) (g h : Nat)
    (hB : B.length=B'.length) (hA : A.length=A'.length) (hC : C.length=C'.length)
    (he : template c B A C g h=template c B' A' C' g h) :
    B=B' ∧ A=A' ∧ C=C' := by
  simp only [template,List.append_assoc] at he
  obtain ⟨hb,he⟩:=List.append_inj he hB
  obtain ⟨_,he⟩:=List.append_inj he (by rfl)
  obtain ⟨ha,he⟩:=List.append_inj he hA
  obtain ⟨_,he⟩:=List.append_inj he (by rfl)
  obtain ⟨hc,_⟩:=List.append_inj he hC
  exact ⟨hb,ha,hc⟩

theorem padding_raw_word (z : Vector) (s : State) (hs : Legal s) :
    word (raw (pad z s)) (gam s) (gam s)=word (pad z (raw s)) (gam s) (gam s) := by
  have h0:=raw_step (pad z s) 0 0 (pad_legal z s hs)
  have h1:=raw_step s (z.b+z.a) (z.r+z.k) hs
  simp only [Nat.zero_add] at h0
  rw [word_padding] at h0
  rw [show 2+z.b+z.a=z.b+z.a+2 by omega,
    show 2+z.r+z.k=z.r+z.k+2 by omega,h1,padding_gamma z s hs.1] at h0
  rw [word_padding]
  simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h0.symm

theorem padding_raw (z : Vector) (s : State) (hs : Legal s) :
    raw (pad z s)=pad z (raw s) := by
  have hp:=pad_legal z s hs
  have hl0:=raw_lengths s hs.2.1
  have hl1:=raw_lengths (pad z s) hp.2.1
  rw [padding_gamma z s hs.1] at hl1
  have hl2:=padding_lengths z s
  have hl3:=padding_lengths z (raw s)
  have hb : (raw (pad z s)).B.length=(pad z (raw s)).B.length := by omega
  have ha : (raw (pad z s)).A.length=(pad z (raw s)).A.length := by omega
  have hc : (raw (pad z s)).C.length=(pad z (raw s)).C.length := by omega
  have he:=padding_raw_word z s hs
  have hblocks:=template_blocks_injective (raw s).c
    (raw (pad z s)).B (raw (pad z s)).A (raw (pad z s)).C
    (pad z (raw s)).B (pad z (raw s)).A (pad z (raw s)).C
    (gam s) (gam s) hb ha hc he
  exact state_ext _ _ rfl hblocks.1 hblocks.2.1 hblocks.2.2

/-- The source's complete conjunction: every raw block, terminal carry,
and original palindrome guard are preserved under the same padding vector. -/
theorem full_padding_covariance (z : Vector) (s : State) (hs : Legal s) :
    raw (pad z s)=pad z (raw s) ∧ gam (pad z s)=gam s ∧
      (StepPal (pad z s).c (pad z s).B (pad z s).A (pad z s).C ↔
        StepPal s.c s.B s.A s.C) :=
  ⟨padding_raw z s hs,padding_gamma z s hs.1,padding_safety z s hs⟩

end PaperSignedPadding

#print axioms PaperSignedPadding.template_blocks_injective
#print axioms PaperSignedPadding.padding_raw_word
#print axioms PaperSignedPadding.padding_raw
#print axioms PaperSignedPadding.full_padding_covariance
