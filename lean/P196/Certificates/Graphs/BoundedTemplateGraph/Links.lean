import P196.Certificates.Graphs.BoundedTemplateGraph.States
import P196.Certificates.Returns.ThresholdSynthesis.BoundSynthesis

/-! Exact literal edges, uniquely determined targets, and trim/gain
bounds derived from the original raw normalizer lengths. -/

namespace PaperBoundedTemplateGraph

open Agent109 Agent109.Cert Agent110.Accounting Agent208.CertificateBounds

structure Trims where
  j : Nat
  j1 : Nat
  j2 : Nat
  k : Nat
  deriving DecidableEq, Repr

def linkTrims (L : Link) : Trims := ⟨L.j,L.j1,L.j2,L.k⟩
def toLink (z : Trims) (lo hi : Nat) : Link := ⟨z.j,z.j1,z.j2,z.k,lo,hi⟩

theorem toLink_trims (L : Link) : toLink (linkTrims L) L.lo L.lo' = L := rfl

def RawLink (s t : State) (z : Trims) : Prop :=
  tOf s.c + tOf s.c = t.c ∧
  Br s.c s.B s.A s.C = t.B ++ List.replicate z.j t.c ∧
  Ar s.c s.B s.A s.C = List.replicate z.j1 t.c ++ t.A ++ List.replicate z.j2 (18-t.c) ∧
  Cr s.c s.B s.A s.C = List.replicate z.k (18-t.c) ++ t.C ++ List.replicate z.k (18-t.c)

def Edge (b : Nat) (s t : State) (z : Trims) : Prop :=
  Vertex b s ∧ Vertex b t ∧ RawLink s t z ∧ ¬StepPal s.c s.B s.A s.C

instance (s t : State) (z : Trims) : Decidable (RawLink s t z) := by
  unfold RawLink
  infer_instance

instance (b : Nat) (s t : State) (z : Trims) : Decidable (Edge b s t z) := by
  unfold Edge
  infer_instance

theorem raw_target_unique (s t u : State) (z : Trims)
    (ht : RawLink s t z) (hu : RawLink s u z) : t = u := by
  have hp : t.c = u.c := ht.1.symm.trans hu.1
  have hb := ht.2.1.symm.trans hu.2.1
  have ha := ht.2.2.1.symm.trans hu.2.2.1
  have hc := ht.2.2.2.symm.trans hu.2.2.2
  rw [hp] at hb ha hc
  have hB : t.B = u.B := List.append_cancel_right hb
  have hA : t.A = u.A := List.append_cancel_left (List.append_cancel_right ha)
  have hC : t.C = u.C := List.append_cancel_left (List.append_cancel_right hc)
  cases t
  cases u
  simp_all

theorem edge_target_unique (b : Nat) (s t u : State) (z : Trims)
    (ht : Edge b s t z) (hu : Edge b s u z) : t = u :=
  raw_target_unique s t u z ht.2.2.1 hu.2.2.1

theorem raw_lengths (s t : State) (z : Trims) (hB : Bounded s.B)
    (he : RawLink s t z) :
    t.B.length + z.j = s.B.length + 1 ∧
    z.j1 + t.A.length + z.j2 + gam s = s.A.length + 2 ∧
    z.k + t.C.length + z.k + gam s = s.C.length + 2 := by
  have hb := Br_length s
  have ha := Ar_length s hB
  have hc := Cr_length s hB
  rw [he.2.1] at hb
  rw [he.2.2.1] at ha
  rw [he.2.2.2] at hc
  simp only [List.length_append, List.length_replicate] at hb ha hc
  exact ⟨hb,ha,hc⟩

theorem trim_bounds (b : Nat) (s t : State) (z : Trims)
    (hs : Vertex b s) (he : RawLink s t z) :
    z.j ≤ b+1 ∧ z.j1+z.j2+gam s ≤ b+2 ∧ 2*z.k+gam s ≤ b+2 := by
  have hl := raw_lengths s t z hs.2.1 he
  have hb := hs.2.2.2.2
  unfold Capped at hb
  omega

theorem each_trim_bounded (b : Nat) (s t : State) (z : Trims)
    (hs : Vertex b s) (he : RawLink s t z) :
    z.j ≤ b+2 ∧ z.j1 ≤ b+2 ∧ z.j2 ≤ b+2 ∧ z.k ≤ b+2 := by
  have hh := trim_bounds b s t z hs he
  omega

def gainG (s : State) (z : Trims) : Int := (gam s : Int)+z.j+z.j1-2
def gainH (s : State) (z : Trims) : Int := (gam s : Int)+z.j2+z.k-2
def driftBound (b : Nat) : Nat := 2*b+2

theorem gainG_original (s : State) (L : Link) : gainG s (linkTrims L) = dg s L := rfl
theorem gainH_original (s : State) (L : Link) : gainH s (linkTrims L) = dh s L := rfl

theorem gain_bounds (b : Nat) (s t : State) (z : Trims)
    (hs : Vertex b s) (he : RawLink s t z) :
    -2 ≤ gainG s z ∧ gainG s z ≤ 2*(b : Int)+1 ∧
    -2 ≤ gainH s z ∧ gainH s z ≤ (b+(b+2)/2 : Nat) := by
  have ht := trim_bounds b s t z hs he
  unfold gainG gainH
  omega

private theorem natAbs_le_bound (a : Int) (D : Nat) (hl : -(D : Int) ≤ a)
    (hu : a ≤ (D : Int)) : a.natAbs ≤ D := by
  by_cases h : 0 ≤ a
  · have hh := Int.natAbs_of_nonneg h
    omega
  · have hh := Int.ofNat_natAbs_of_nonpos (show a ≤ 0 by omega)
    omega

theorem gain_absolute_bounds (b : Nat) (s t : State) (z : Trims)
    (hs : Vertex b s) (he : RawLink s t z) :
    (gainG s z).natAbs ≤ driftBound b ∧ (gainH s z).natAbs ≤ driftBound b := by
  have hh := gain_bounds b s t z hs he
  have hd : driftBound b = 2*b+2 := rfl
  constructor <;> apply natAbs_le_bound <;> omega

theorem raw_structural_iff (s t : State) (z : Trims) (lo hi : Nat) :
    StructuralLocal s t (toLink z lo hi) ↔
      Phase s.c ∧ Bounded s.B ∧ Bounded s.A ∧ Bounded s.C ∧ RawLink s t z := by
  rfl

theorem edge_structural (b : Nat) (s t : State) (z : Trims) (he : Edge b s t z)
    (lo hi : Nat) : StructuralLocal s t (toLink z lo hi) :=
  ⟨he.1.1,he.1.2.1,he.1.2.2.1,he.1.2.2.2.1,he.2.2.1⟩

theorem edge_iff_structural (b : Nat) (s t : State) (z : Trims)
    (hs : Vertex b s) (ht : Vertex b t) (lo hi : Nat) :
    Edge b s t z ↔ StructuralLocal s t (toLink z lo hi) := by
  constructor
  · exact fun he => edge_structural b s t z he lo hi
  · intro he
    exact ⟨hs,ht,he.2.2.2.2,
      Agent109.NoPal.not_stepPal _ _ _ _ hs.1 hs.2.1 hs.2.2.1⟩

/-- Graph edges supply exactly all LocalOK clauses except the displayed
lower bounds and their two integer difference inequalities. -/
theorem localOK_iff_edge_thresholds (b : Nat) (s t : State) (L L' : Link)
    (hs : Vertex b s) (ht : Vertex b t) :
    LocalOK s t L L' ↔ Edge b s t (linkTrims L) ∧
      2 ≤ L.lo ∧ 2 ≤ L.lo' ∧
      (L'.lo : Int) ≤ (L.lo : Int)+gainG s (linkTrims L) ∧
      (L'.lo' : Int) ≤ (L.lo' : Int)+gainH s (linkTrims L) := by
  constructor
  · rintro ⟨hp,hB,hA,hC,hphase,hBr,hAr,hCr,hpal,hlo,hhi,hg,hh⟩
    refine ⟨⟨hs,ht,⟨hphase,hBr,hAr,hCr⟩,hpal⟩,hlo,hhi,?_,?_⟩ <;>
      simp only [gainG,gainH,linkTrims] <;> omega
  · rintro ⟨he,hlo,hhi,hg,hh⟩
    obtain ⟨hp,hB,hA,hC,_⟩ := hs
    obtain ⟨hphase,hBr,hAr,hCr⟩ := he.2.2.1
    refine ⟨hp,hB,hA,hC,hphase,hBr,hAr,hCr,he.2.2.2,hlo,hhi,?_,?_⟩ <;>
      simp only [gainG,gainH,linkTrims] at hg hh <;> omega

theorem localOK_edge (b : Nat) (s t : State) (L L' : Link)
    (hs : Vertex b s) (ht : Vertex b t) (h : LocalOK s t L L') :
    Edge b s t (linkTrims L) :=
  ((localOK_iff_edge_thresholds b s t L L' hs ht).mp h).1

end PaperBoundedTemplateGraph
