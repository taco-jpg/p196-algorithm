import P196.ReturnGuardCertificates.SignedPadding.Strips
import P196.ReturnGuardCertificates.SignedPadding.Center

/-! A unique maximal four-coordinate padding decomposition of every legal
original state. No reflection symmetry or ordinary realization is needed. -/

namespace PaperSignedPadding

open Agent109 Agent109.Cert

theorem vector_ext (x y : Vector) (hb : x.b=y.b) (ha : x.a=y.a)
    (hr : x.r=y.r) (hk : x.k=y.k) : x=y := by
  cases x
  cases y
  simp_all

def canonical (s : State) : State :=
  ⟨s.c,(suffixStrip s.c s.B).2,(interfaceStrip s.c (18-s.c) s.A).core,
    centerCore (18-s.c) s.C⟩

def reserve (s : State) : Vector :=
  ⟨(suffixStrip s.c s.B).1,(interfaceStrip s.c (18-s.c) s.A).left,
    (interfaceStrip s.c (18-s.c) s.A).right,centerCount (18-s.c) s.C⟩

def Canonical (s : State) : Prop :=
  SuffixReduced s.c s.B ∧ InterfaceReduced s.c (18-s.c) s.A ∧ CenterReduced (18-s.c) s.C

theorem phase_complement_distinct (c : Nat) (hc : Phase c) : c≠18-c := by
  rcases hc with ⟨hl,hu,hn⟩
  omega

theorem canonical_reduced (s : State) : Canonical (canonical s) :=
  ⟨suffix_reduced s.c s.B,interface_reduced s.c (18-s.c) s.A,
    (center_strip_spec (18-s.c) s.C).2⟩

theorem canonical_decomposition (s : State) : s=pad (reserve s) (canonical s) := by
  apply state_ext
  · rfl
  · exact suffix_decomposition s.c s.B
  · exact interface_decomposition s.c (18-s.c) s.A
  · exact (center_strip_spec (18-s.c) s.C).1

theorem canonical_legal (s : State) (hs : Legal s) : Legal (canonical s) := by
  refine ⟨hs.1,?_,?_,center_core_bounded (18-s.c) s.C 18 hs.2.2.2⟩
  · intro a ha
    apply hs.2.1 a
    rw [suffix_decomposition s.c s.B]
    exact List.mem_append.mpr (Or.inl ha)
  · intro a ha
    apply hs.2.2.1 a
    rw [interface_decomposition s.c (18-s.c) s.A]
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr ha)))

theorem canonical_padding (z : Vector) (s : State) (hne : s.c≠18-s.c) :
    canonical (pad z s)=canonical s := by
  have hi:=interface_padding s.c (18-s.c) z.a z.r s.A hne
  have hb:=congrArg Prod.snd (suffix_padding s.c z.b s.B)
  have ha:=congrArg InterfaceStrip.core hi
  apply state_ext
  · rfl
  · exact hb
  · exact ha
  · exact centerCore_pad (18-s.c) z.k s.C

theorem reserve_padding (z : Vector) (s : State) (hne : s.c≠18-s.c) :
    reserve (pad z s)=add z (reserve s) := by
  have hi:=interface_padding s.c (18-s.c) z.a z.r s.A hne
  have hb:=congrArg Prod.fst (suffix_padding s.c z.b s.B)
  have ha:=congrArg InterfaceStrip.left hi
  have hr:=congrArg InterfaceStrip.right hi
  have hk:=centerCount_pad (18-s.c) z.k s.C
  exact vector_ext _ _ hb ha hr hk

theorem canonical_fixed (s : State) (hc : Canonical s) (hne : s.c≠18-s.c) :
    canonical s=s ∧ reserve s=zero := by
  have hb:=suffix_unique s.c 0 s.B hc.1
  have ha:=interface_unique s.c (18-s.c) 0 0 s.A hne hc.2.1
  have hk:=center_count_core_unique (18-s.c) s.C 0 s.C
    (centerPad_zero (18-s.c) s.C).symm hc.2.2
  simp only [List.replicate_zero,List.append_nil,List.nil_append] at hb ha
  constructor
  · exact state_ext _ _ rfl (congrArg Prod.snd hb) (congrArg InterfaceStrip.core ha) hk.2
  · change Vector.mk _ _ _ _=Vector.mk 0 0 0 0
    rw [congrArg Prod.fst hb,congrArg InterfaceStrip.left ha,
      congrArg InterfaceStrip.right ha,hk.1]

theorem canonical_unique (s u : State) (z : Vector) (hu : Canonical u)
    (hne : u.c≠18-u.c) (he : s=pad z u) : canonical s=u ∧ reserve s=z := by
  have hf:=canonical_fixed u hu hne
  rw [he,canonical_padding z u hne,reserve_padding z u hne,hf.1,hf.2]
  exact ⟨rfl,by cases z; simp [add,zero]⟩

theorem canonical_idempotent (s : State) (hs : Legal s) :
    canonical (canonical s)=canonical s ∧ reserve (canonical s)=zero :=
  canonical_fixed (canonical s) (canonical_reduced s) (phase_complement_distinct s.c hs.1)

theorem canonical_gamma (s : State) (hs : Legal s) : gam (canonical s)=gam s := by
  have hh:=padding_gamma (reserve s) (canonical s) hs.1
  exact hh.symm.trans (congrArg gam (canonical_decomposition s).symm)

theorem canonical_safety (s : State) (hs : Legal s) :
    StepPal (canonical s).c (canonical s).B (canonical s).A (canonical s).C ↔
      StepPal s.c s.B s.A s.C := by
  have hh:=padding_safety (reserve s) (canonical s) (canonical_legal s hs)
  have he:=canonical_decomposition s
  exact hh.symm.trans (by rw [←he])

theorem canonical_raw (s : State) (hs : Legal s) :
    canonical (raw s)=canonical (raw (canonical s)) := by
  have h:=padding_raw (reserve s) (canonical s) (canonical_legal s hs)
  have he:=canonical_decomposition s
  have hn:=phase_complement_distinct (raw (canonical s)).c (raw_legal _ (canonical_legal s hs)).1
  calc
    canonical (raw s)=canonical (raw (pad (reserve s) (canonical s))) := congrArg (canonical ∘ raw) he
    _=canonical (pad (reserve s) (raw (canonical s))) := congrArg canonical h
    _=canonical (raw (canonical s)) := canonical_padding _ _ hn

theorem canonical_word (s : State) (g h : Nat) :
    word s g h=word (canonical s) (g+(reserve s).b+(reserve s).a)
      (h+(reserve s).r+(reserve s).k) := by
  exact (congrArg (fun u=>word u g h) (canonical_decomposition s)).trans (word_padding _ _ _ _)

end PaperSignedPadding

#print axioms PaperSignedPadding.canonical_reduced
#print axioms PaperSignedPadding.canonical_decomposition
#print axioms PaperSignedPadding.canonical_legal
#print axioms PaperSignedPadding.canonical_padding
#print axioms PaperSignedPadding.reserve_padding
#print axioms PaperSignedPadding.canonical_unique
#print axioms PaperSignedPadding.canonical_idempotent
#print axioms PaperSignedPadding.canonical_gamma
#print axioms PaperSignedPadding.canonical_safety
#print axioms PaperSignedPadding.canonical_raw
#print axioms PaperSignedPadding.canonical_word
