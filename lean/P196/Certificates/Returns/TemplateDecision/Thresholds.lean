import P196.Certificates.Returns.TemplateDecision.Walks

/-! The source's explicit common initial threshold and complete uniform
threshold interval, reconstructed in the unchanged original checker. -/

namespace PaperTemplateDecision

open Agent109 Agent109.Cert Agent110.Accounting Agent208.CertificateBounds
open PaperBoundedTemplateGraph PaperClosedWalkBound

theorem prefix_bounds (f : Nat → Int) (D n : Nat)
    (h : ∀ i, i<n → (f i).natAbs≤D) :
    -((D*n:Nat):Int)≤sumPrefix f n ∧ sumPrefix f n≤((D*n:Nat):Int) := by
  induction n with
  | zero => simp [sumPrefix]
  | succ n ih =>
    have ht := ih (fun i hi => h i (by omega))
    have hl := h n (by omega)
    have ha := Int.natAbs_eq (f n)
    have hterm : -(D:Int)≤f n ∧ f n≤(D:Int) := by omega
    simp only [sumPrefix,Nat.mul_succ,Int.natCast_add]
    omega

theorem walk_gain_bounds (b : Nat) (W : Walk) (hw : ClosedWalk b W)
    (i : Nat) (hi : i<W.P) :
    (gainG (W.states i) (W.trims i)).natAbs≤gainBound b ∧
    (gainH (W.states i) (W.trims i)).natAbs≤gainBound b := by
  have hh := (mem_edges b _).mp (hw.2 i hi)
  exact gain_absolute_bounds b _ _ _ hh.1 hh.2.2.1

theorem walk_prefix_budget (b : Nat) (W : Walk) (hw : ClosedWalk b W)
    (hP : W.P≤lengthBound b) (i : Nat) (hi : i≤W.P) :
    (-(budget b:Int)≤sumPrefix (fun j => gainG (W.states j) (W.trims j)) i ∧
      sumPrefix (fun j => gainG (W.states j) (W.trims j)) i≤(budget b:Int)) ∧
    (-(budget b:Int)≤sumPrefix (fun j => gainH (W.states j) (W.trims j)) i ∧
      sumPrefix (fun j => gainH (W.states j) (W.trims j)) i≤(budget b:Int)) := by
  have hg := prefix_bounds (fun j => gainG (W.states j) (W.trims j)) (gainBound b) i
    (fun j hj => (walk_gain_bounds b W hw j (by omega)).1)
  have hh := prefix_bounds (fun j => gainH (W.states j) (W.trims j)) (gainBound b) i
    (fun j hj => (walk_gain_bounds b W hw j (by omega)).2)
  have hp : gainBound b*i≤budget b := Nat.mul_le_mul_left _ (by omega : i≤lengthBound b)
  omega

def thresholdAt (f : Nat → Int) (M i : Nat) : Nat := (2+(M:Int)+sumPrefix f i).toNat

theorem thresholdAt_cast (f : Nat → Int) (M i : Nat)
    (h : -(M:Int)≤sumPrefix f i) :
    (thresholdAt f M i:Int)=2+(M:Int)+sumPrefix f i :=
  Int.toNat_of_nonneg (by omega)

theorem thresholdAt_zero (f : Nat → Int) (M : Nat) : thresholdAt f M 0=2+M := by
  simp only [thresholdAt,sumPrefix,Int.add_zero]
  omega

theorem thresholdAt_bounds (f : Nat → Int) (M i : Nat)
    (h : -(M:Int)≤sumPrefix f i ∧ sumPrefix f i≤(M:Int)) :
    2≤thresholdAt f M i ∧ thresholdAt f M i≤2+2*M := by
  have hh := thresholdAt_cast f M i h.1
  omega

theorem thresholdAt_cyclic (f : Nat → Int) (M P : Nat) (hP : 0<P)
    (hb : ∀ i, i≤P → -(M:Int)≤sumPrefix f i)
    (ht : 0≤sumPrefix f P) (i : Nat) (hi : i<P) :
    (thresholdAt f M ((i+1)%P):Int)≤(thresholdAt f M i:Int)+f i := by
  rw [thresholdAt_cast f M i (hb i (by omega)),
    thresholdAt_cast f M ((i+1)%P) (hb _ (Nat.le_of_lt (Nat.mod_lt _ hP)))]
  by_cases hnext : i+1<P
  · rw [Nat.mod_eq_of_lt hnext,sumPrefix]
    omega
  · have he : i+1=P := by omega
    rw [he,Nat.mod_self,sumPrefix]
    have hs : sumPrefix f P=sumPrefix f i+f i := by rw [←he]; rfl
    omega

def outerThreshold (b : Nat) (W : Walk) : Nat → Nat :=
  thresholdAt (fun i => gainG (W.states i) (W.trims i)) (budget b)

def innerThreshold (b : Nat) (W : Walk) : Nat → Nat :=
  thresholdAt (fun i => gainH (W.states i) (W.trims i)) (budget b)

def uniformCertificate (b : Nat) (W : Walk) : Certificate :=
  withBounds (walkCertificate W) (outerThreshold b W) (innerThreshold b W)

theorem uniformCertificate_P (b : Nat) (W : Walk) : (uniformCertificate b W).P=W.P :=
  walkCertificate_P W

theorem uniformCertificate_st (b : Nat) (W : Walk) (i : Nat) (hi : i<W.P) :
    (uniformCertificate b W).st i=W.states i := walkCertificate_st W i hi

theorem uniformCertificate_lk (b : Nat) (W : Walk) (i : Nat) (hi : i<W.P) :
    (uniformCertificate b W).lk i=toLink (W.trims i) (outerThreshold b W i) (innerThreshold b W i) := by
  unfold uniformCertificate
  rw [withBounds_lk _ _ _ i (by rw [walkCertificate_P]; exact hi),walkCertificate_lk W i hi]
  rfl

theorem uniform_threshold_bounds (b : Nat) (W : Walk) (hw : ClosedWalk b W)
    (hP : W.P≤lengthBound b) (i : Nat) (hi : i≤W.P) :
    2≤outerThreshold b W i ∧ outerThreshold b W i≤2+2*budget b ∧
    2≤innerThreshold b W i ∧ innerThreshold b W i≤2+2*budget b := by
  have hp := walk_prefix_budget b W hw hP i hi
  have hg := thresholdAt_bounds _ (budget b) i hp.1
  have hh := thresholdAt_bounds _ (budget b) i hp.2
  exact ⟨hg.1,hg.2,hh.1,hh.2⟩

theorem uniform_threshold_initial (b : Nat) (W : Walk) :
    outerThreshold b W 0=2+budget b ∧ innerThreshold b W 0=2+budget b :=
  ⟨thresholdAt_zero _ _,thresholdAt_zero _ _⟩

theorem uniformCertificate_accepted (b : Nat) (W : Walk) (hw : ClosedWalk b W)
    (hP : W.P≤lengthBound b) (hg : 0≤PaperBoundedTemplateGraph.totalG W)
    (hh : 0≤PaperBoundedTemplateGraph.totalH W) : check (uniformCertificate b W)=true := by
  apply check_of_valid
  refine ⟨by rw [uniformCertificate_P]; exact hw.1,?_⟩
  intro i hi
  rw [uniformCertificate_P] at hi ⊢
  have hn : (i+1)%W.P<W.P := Nat.mod_lt _ hw.1
  rw [uniformCertificate_st b W i hi,uniformCertificate_st b W _ hn,
    uniformCertificate_lk b W i hi,uniformCertificate_lk b W _ hn]
  have he := (mem_edges b _).mp (hw.2 i hi)
  apply (localOK_iff_edge_thresholds b _ _ _ _ he.1 he.2.1).mpr
  have hb := uniform_threshold_bounds b W hw hP i (by omega)
  have hge := thresholdAt_cyclic (fun j => gainG (W.states j) (W.trims j)) (budget b) W.P hw.1
    (fun j hj => (walk_prefix_budget b W hw hP j hj).1.1) hg i hi
  have hhe := thresholdAt_cyclic (fun j => gainH (W.states j) (W.trims j)) (budget b) W.P hw.1
    (fun j hj => (walk_prefix_budget b W hw hP j hj).2.1) hh i hi
  exact ⟨he,hb.1,hb.2.2.1,hge,hhe⟩

theorem uniformCertificate_capped (b : Nat) (W : Walk) (hw : ClosedWalk b W) :
    CappedCertificate b (uniformCertificate b W) := by
  intro i hi
  rw [uniformCertificate_P] at hi
  rw [uniformCertificate_st b W i hi]
  exact ((mem_edges b _).mp (hw.2 i hi)).1.2.2.2.2

theorem source_threshold_certificate (b : Nat) (W : Walk) (hw : ClosedWalk b W)
    (hP : W.P≤lengthBound b) (hg : 0≤PaperBoundedTemplateGraph.totalG W)
    (hh : 0≤PaperBoundedTemplateGraph.totalH W) :
    ∃ cert : Certificate, check cert=true ∧ CappedCertificate b cert ∧ cert.P=W.P ∧
      (cert.lk 0).lo=2+budget b ∧ (cert.lk 0).lo'=2+budget b ∧
      ∀ i, i<cert.P → 2≤(cert.lk i).lo ∧ (cert.lk i).lo≤2+2*budget b ∧
        2≤(cert.lk i).lo' ∧ (cert.lk i).lo'≤2+2*budget b := by
  refine ⟨uniformCertificate b W,uniformCertificate_accepted b W hw hP hg hh,
    uniformCertificate_capped b W hw,uniformCertificate_P b W,?_,?_,?_⟩
  · rw [uniformCertificate_lk b W 0 hw.1]
    exact (uniform_threshold_initial b W).1
  · rw [uniformCertificate_lk b W 0 hw.1]
    exact (uniform_threshold_initial b W).2
  · intro i hi
    rw [uniformCertificate_P] at hi
    rw [uniformCertificate_lk b W i hi]
    exact uniform_threshold_bounds b W hw hP i (by omega)

end PaperTemplateDecision
