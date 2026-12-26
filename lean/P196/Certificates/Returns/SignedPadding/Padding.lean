import P196.Certificates.Returns.SignedPadding.Carry
import P196.Bands.SaturatedEightCycle.CertificateAccounting
import P196.Bands.Complementary.TemplateStepSafety.NoPalStep

/-! Literal four-coordinate padding of the unchanged original certificate
state, plus actual terminal-carry and safety preservation. -/

namespace PaperSignedPadding

open Agent109 Agent109.Cert

structure Vector where
  b : Nat
  a : Nat
  r : Nat
  k : Nat
  deriving DecidableEq, Repr

def zero : Vector := ⟨0,0,0,0⟩
def add (x y : Vector) : Vector := ⟨x.b+y.b,x.a+y.a,x.r+y.r,x.k+y.k⟩

def pad (z : Vector) (s : State) : State :=
  ⟨s.c,s.B++List.replicate z.b s.c,
    List.replicate z.a s.c++s.A++List.replicate z.r (18-s.c),
    List.replicate z.k (18-s.c)++s.C++List.replicate z.k (18-s.c)⟩

def Legal (s : State) : Prop := Phase s.c ∧ Bounded s.B ∧ Bounded s.A ∧ Bounded s.C

def raw (s : State) : State :=
  ⟨tOf s.c+tOf s.c,Br s.c s.B s.A s.C,Ar s.c s.B s.A s.C,Cr s.c s.B s.A s.C⟩

def word (s : State) (g h : Nat) : Word := template s.c s.B s.A s.C g h

theorem state_ext (s t : State) (hc : s.c=t.c) (hB : s.B=t.B)
    (hA : s.A=t.A) (hC : s.C=t.C) : s=t := by
  cases s
  cases t
  simp_all

theorem bounded_append (X Y : Word) (hX : Bounded X) (hY : Bounded Y) : Bounded (X++Y) := by
  intro a ha
  rcases List.mem_append.mp ha with ha|ha
  · exact hX a ha
  · exact hY a ha

theorem bounded_repeat (c n : Nat) (hc : c≤18) : Bounded (List.replicate n c) := by
  intro a ha
  have he:=(List.mem_replicate.mp ha).2
  simpa only [he] using hc

theorem pad_legal (z : Vector) (s : State) (hs : Legal s) : Legal (pad z s) := by
  have hc : s.c≤18 := by have hh:=hs.1.2.1; omega
  have hd : 18-s.c≤18 := by omega
  exact ⟨hs.1,bounded_append _ _ hs.2.1 (bounded_repeat _ _ hc),
    bounded_append _ _ (bounded_append _ _ (bounded_repeat _ _ hc) hs.2.2.1)
      (bounded_repeat _ _ hd),
    bounded_append _ _ (bounded_append _ _ (bounded_repeat _ _ hd) hs.2.2.2)
      (bounded_repeat _ _ hd)⟩

theorem raw_legal (s : State) (hs : Legal s) : Legal (raw s) :=
  ⟨next_phase s.c hs.1,Agent109.Outer.succ_bounded s.c s.B s.A s.C
    hs.1 hs.2.1 hs.2.2.1 hs.2.2.2⟩

theorem padding_gamma (z : Vector) (s : State) (hc : Phase s.c) : gam (pad z s)=gam s := by
  change (norm (s.B++List.replicate z.b s.c).reverse (kOf s.c)).2=
    (norm s.B.reverse (kOf s.c)).2
  rw [List.reverse_append,List.reverse_replicate,stable_prefix s.c z.b s.B.reverse
    (by have hh:=hc.2.1; omega)]

theorem padding_safety (z : Vector) (s : State) (hs : Legal s) :
    StepPal (pad z s).c (pad z s).B (pad z s).A (pad z s).C ↔ StepPal s.c s.B s.A s.C := by
  have hp:=pad_legal z s hs
  have h0:=Agent109.NoPal.not_stepPal s.c s.B s.A s.C hs.1 hs.2.1 hs.2.2.1
  have h1:=Agent109.NoPal.not_stepPal (pad z s).c (pad z s).B (pad z s).A (pad z s).C
    hp.1 hp.2.1 hp.2.2.1
  exact ⟨fun h=>False.elim (h1 h),fun h=>False.elim (h0 h)⟩

theorem word_padding (z : Vector) (s : State) (g h : Nat) :
    word (pad z s) g h=word s (g+z.b+z.a) (h+z.r+z.k) :=
  template_trim s.c s.B s.A s.C z.b z.a z.r z.k g h

theorem raw_step (s : State) (g h : Nat) (hs : Legal s) :
    stepWord (word s (g+2) (h+2))=word (raw s) (g+gam s) (h+gam s) :=
  stepWord_template s.c s.B s.A s.C g h hs.1 hs.2.1 hs.2.2.1 hs.2.2.2

theorem padding_lengths (z : Vector) (s : State) :
    (pad z s).B.length=s.B.length+z.b ∧
      (pad z s).A.length=z.a+s.A.length+z.r ∧
      (pad z s).C.length=z.k+s.C.length+z.k := by
  simp only [pad,List.length_append,List.length_replicate,and_self]

theorem raw_lengths (s : State) (hB : Bounded s.B) :
    (raw s).B.length=s.B.length+1 ∧
      (raw s).A.length+gam s=s.A.length+2 ∧
      (raw s).C.length+gam s=s.C.length+2 :=
  ⟨Agent110.Accounting.Br_length s,Agent110.Accounting.Ar_length s hB,
    Agent110.Accounting.Cr_length s hB⟩

end PaperSignedPadding

#print axioms PaperSignedPadding.pad_legal
#print axioms PaperSignedPadding.raw_legal
#print axioms PaperSignedPadding.padding_gamma
#print axioms PaperSignedPadding.padding_safety
#print axioms PaperSignedPadding.word_padding
#print axioms PaperSignedPadding.raw_step
