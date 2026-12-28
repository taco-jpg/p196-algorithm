import P196.W20ScalarT240.Terminal17PairProfileAlgebra

/-! Phase17 three-cell continuation. The accepted headDomain at phase25 is
the two-value domain [6,8], whose original proof uses the phase28 moving
anchor. No choice between those two heads is imposed here. -/
namespace W20ScalarT240.Terminal17ThreeFuture
open ExceptionalPrefix Terminal76Boundary Terminal17PairProfile
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row18 (k r : Fin 19) (a : Fin 2) : List Nat :=
  (step 17 [10,k.val,r.val] a.val).take 3
def row19 (k r : Fin 19) (a b : Fin 2) : List Nat :=
  (step 18 (row18 k r a) b.val).take 3
def row20 (k r : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 19 (row19 k r a b) c.val).take 3
def row21 (k r : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 20 (row20 k r a b c) d.val).take 2
def row22 (k r : Fin 19) (a b c d e : Fin 2) : List Nat :=
  (step 21 (row21 k r a b c d) e.val).take 2
def row23 (k r : Fin 19) (a b c d e f : Fin 2) : List Nat :=
  (step 22 (row22 k r a b c d e) f.val).take 2
def row24 (k r : Fin 19) (a b c d e f g : Fin 2) : List Nat :=
  (step 23 (row23 k r a b c d e f) g.val).take 2
def row25 (k r : Fin 19) (a b c d e f g h : Fin 2) : List Nat :=
  (step 24 (row24 k r a b c d e f g) h.val).take 1

def SevenProfile (r a : Nat) : Prop :=
  ((r=2 ∨ r=4 ∨ r=6 ∨ r=9) ∧ a=0) ∨ ((r=1 ∨ r=6 ∨ r=8) ∧ a=1)

def TripleProfile (k r a : Nat) : Prop :=
  (k=0 ∧ ((r=11 ∧ a=1) ∨ (r=16 ∧ a=0))) ∨
  (k=2 ∧ (((r=12 ∨ r=14 ∨ r=16) ∧ a=0) ∨
    ((r=9 ∨ r=11 ∨ r=14 ∨ r=16 ∨ r=18) ∧ a=1))) ∨
  (k=5 ∧ ((r=1 ∧ a=1) ∨ (r=6 ∧ a=0))) ∨
  (k=7 ∧ SevenProfile r a)

def FutureGate (k r : Fin 19) (a b c d e f g h : Fin 2) : Prop :=
  PairProfile k.val ((r.val+a.val)/10)
    (((row19 k r a b).getD 2 0+c.val)/10) →
  headDigit (row22 k r a b c d e)=18 →
  headDigit (row24 k r a b c d e f g)=14 →
  headDigit (row25 k r a b c d e f g h) ∈ [6,8] →
  TripleProfile k.val r.val a.val

private instance (r a : Nat) : Decidable (SevenProfile r a) := by
  unfold SevenProfile
  infer_instance

private instance (k r a : Nat) : Decidable (TripleProfile k r a) := by
  unfold TripleProfile
  infer_instance

private instance (k a c : Nat) : Decidable (PairProfile k a c) := by
  unfold PairProfile
  infer_instance

noncomputable instance (k r : Fin 19) (a b c d e f g h : Fin 2) :
    Decidable (FutureGate k r a b c d e f g h) := by
  unfold FutureGate
  infer_instance

theorem future_at_0 : ∀ r : Fin 19, ∀ a b c d e f g h : Fin 2,
    FutureGate 0 r a b c d e f g h := by
  intro r
  have bound : r.val<19 := r.isLt
  have values : r.val=0 ∨ r.val=1 ∨ r.val=2 ∨ r.val=3 ∨ r.val=4 ∨ r.val=5 ∨ r.val=6 ∨ r.val=7 ∨ r.val=8 ∨ r.val=9 ∨ r.val=10 ∨ r.val=11 ∨ r.val=12 ∨ r.val=13 ∨ r.val=14 ∨ r.val=15 ∨ r.val=16 ∨ r.val=17 ∨ r.val=18 := by omega
  have choices : r=(0 : Fin 19) ∨ r=(1 : Fin 19) ∨ r=(2 : Fin 19) ∨ r=(3 : Fin 19) ∨ r=(4 : Fin 19) ∨ r=(5 : Fin 19) ∨ r=(6 : Fin 19) ∨ r=(7 : Fin 19) ∨ r=(8 : Fin 19) ∨ r=(9 : Fin 19) ∨ r=(10 : Fin 19) ∨ r=(11 : Fin 19) ∨ r=(12 : Fin 19) ∨ r=(13 : Fin 19) ∨ r=(14 : Fin 19) ∨ r=(15 : Fin 19) ∨ r=(16 : Fin 19) ∨ r=(17 : Fin 19) ∨ r=(18 : Fin 19) := by
    rcases values with v0 | v1 | v2 | v3 | v4 | v5 | v6 | v7 | v8 | v9 | v10 | v11 | v12 | v13 | v14 | v15 | v16 | v17 | v18
    · exact (Or.inl (Fin.ext v0))
    · exact (Or.inr (Or.inl (Fin.ext v1)))
    · exact (Or.inr (Or.inr (Or.inl (Fin.ext v2))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v3)))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v4))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v5)))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v6))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v7)))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v8))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v9)))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v10))))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v11)))))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v12))))))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v13)))))))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v14))))))))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v15)))))))))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v16))))))))))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v17)))))))))))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext v18)))))))))))))))))))
  rcases choices with hr0 | hr1 | hr2 | hr3 | hr4 | hr5 | hr6 | hr7 | hr8 | hr9 | hr10 | hr11 | hr12 | hr13 | hr14 | hr15 | hr16 | hr17 | hr18
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      intro b c d e f g h _ _ _ _
      change TripleProfile 0 11 1
      unfold TripleProfile SevenProfile
      decide
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      intro b c d e f g h _ _ _ _
      change TripleProfile 0 16 0
      unfold TripleProfile SevenProfile
      decide
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
theorem future_at_2 : ∀ r : Fin 19, ∀ a b c d e f g h : Fin 2,
    FutureGate 2 r a b c d e f g h := by
  intro r
  have bound : r.val<19 := r.isLt
  have values : r.val=0 ∨ r.val=1 ∨ r.val=2 ∨ r.val=3 ∨ r.val=4 ∨ r.val=5 ∨ r.val=6 ∨ r.val=7 ∨ r.val=8 ∨ r.val=9 ∨ r.val=10 ∨ r.val=11 ∨ r.val=12 ∨ r.val=13 ∨ r.val=14 ∨ r.val=15 ∨ r.val=16 ∨ r.val=17 ∨ r.val=18 := by omega
  have choices : r=(0 : Fin 19) ∨ r=(1 : Fin 19) ∨ r=(2 : Fin 19) ∨ r=(3 : Fin 19) ∨ r=(4 : Fin 19) ∨ r=(5 : Fin 19) ∨ r=(6 : Fin 19) ∨ r=(7 : Fin 19) ∨ r=(8 : Fin 19) ∨ r=(9 : Fin 19) ∨ r=(10 : Fin 19) ∨ r=(11 : Fin 19) ∨ r=(12 : Fin 19) ∨ r=(13 : Fin 19) ∨ r=(14 : Fin 19) ∨ r=(15 : Fin 19) ∨ r=(16 : Fin 19) ∨ r=(17 : Fin 19) ∨ r=(18 : Fin 19) := by
    rcases values with v0 | v1 | v2 | v3 | v4 | v5 | v6 | v7 | v8 | v9 | v10 | v11 | v12 | v13 | v14 | v15 | v16 | v17 | v18
    · exact (Or.inl (Fin.ext v0))
    · exact (Or.inr (Or.inl (Fin.ext v1)))
    · exact (Or.inr (Or.inr (Or.inl (Fin.ext v2))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v3)))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v4))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v5)))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v6))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v7)))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v8))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v9)))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v10))))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v11)))))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v12))))))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v13)))))))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v14))))))))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v15)))))))))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v16))))))))))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v17)))))))))))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext v18)))))))))))))))))))
  rcases choices with hr0 | hr1 | hr2 | hr3 | hr4 | hr5 | hr6 | hr7 | hr8 | hr9 | hr10 | hr11 | hr12 | hr13 | hr14 | hr15 | hr16 | hr17 | hr18
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      intro b c d e f g h _ _ _ _
      change TripleProfile 2 9 1
      unfold TripleProfile SevenProfile
      decide
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      intro b c d e f g h _ _ _ _
      change TripleProfile 2 11 1
      unfold TripleProfile SevenProfile
      decide
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      intro b c d e f g h _ _ _ _
      change TripleProfile 2 12 0
      unfold TripleProfile SevenProfile
      decide
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      intro b c d e f g h _ _ _ _
      change TripleProfile 2 14 0
      unfold TripleProfile SevenProfile
      decide
    · subst a
      intro b c d e f g h _ _ _ _
      change TripleProfile 2 14 1
      unfold TripleProfile SevenProfile
      decide
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      intro b c d e f g h _ _ _ _
      change TripleProfile 2 16 0
      unfold TripleProfile SevenProfile
      decide
    · subst a
      intro b c d e f g h _ _ _ _
      change TripleProfile 2 16 1
      unfold TripleProfile SevenProfile
      decide
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      intro b c d e f g h _ _ _ _
      change TripleProfile 2 18 1
      unfold TripleProfile SevenProfile
      decide
theorem future_at_5 : ∀ r : Fin 19, ∀ a b c d e f g h : Fin 2,
    FutureGate 5 r a b c d e f g h := by
  intro r
  have bound : r.val<19 := r.isLt
  have values : r.val=0 ∨ r.val=1 ∨ r.val=2 ∨ r.val=3 ∨ r.val=4 ∨ r.val=5 ∨ r.val=6 ∨ r.val=7 ∨ r.val=8 ∨ r.val=9 ∨ r.val=10 ∨ r.val=11 ∨ r.val=12 ∨ r.val=13 ∨ r.val=14 ∨ r.val=15 ∨ r.val=16 ∨ r.val=17 ∨ r.val=18 := by omega
  have choices : r=(0 : Fin 19) ∨ r=(1 : Fin 19) ∨ r=(2 : Fin 19) ∨ r=(3 : Fin 19) ∨ r=(4 : Fin 19) ∨ r=(5 : Fin 19) ∨ r=(6 : Fin 19) ∨ r=(7 : Fin 19) ∨ r=(8 : Fin 19) ∨ r=(9 : Fin 19) ∨ r=(10 : Fin 19) ∨ r=(11 : Fin 19) ∨ r=(12 : Fin 19) ∨ r=(13 : Fin 19) ∨ r=(14 : Fin 19) ∨ r=(15 : Fin 19) ∨ r=(16 : Fin 19) ∨ r=(17 : Fin 19) ∨ r=(18 : Fin 19) := by
    rcases values with v0 | v1 | v2 | v3 | v4 | v5 | v6 | v7 | v8 | v9 | v10 | v11 | v12 | v13 | v14 | v15 | v16 | v17 | v18
    · exact (Or.inl (Fin.ext v0))
    · exact (Or.inr (Or.inl (Fin.ext v1)))
    · exact (Or.inr (Or.inr (Or.inl (Fin.ext v2))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v3)))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v4))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v5)))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v6))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v7)))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v8))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v9)))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v10))))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v11)))))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v12))))))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v13)))))))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v14))))))))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v15)))))))))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v16))))))))))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v17)))))))))))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext v18)))))))))))))))))))
  rcases choices with hr0 | hr1 | hr2 | hr3 | hr4 | hr5 | hr6 | hr7 | hr8 | hr9 | hr10 | hr11 | hr12 | hr13 | hr14 | hr15 | hr16 | hr17 | hr18
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      intro b c d e f g h _ _ _ _
      change TripleProfile 5 1 1
      unfold TripleProfile SevenProfile
      decide
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      intro b c d e f g h _ _ _ _
      change TripleProfile 5 6 0
      unfold TripleProfile SevenProfile
      decide
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
theorem future_at_7 : ∀ r : Fin 19, ∀ a b c d e f g h : Fin 2,
    FutureGate 7 r a b c d e f g h := by
  intro r
  have bound : r.val<19 := r.isLt
  have values : r.val=0 ∨ r.val=1 ∨ r.val=2 ∨ r.val=3 ∨ r.val=4 ∨ r.val=5 ∨ r.val=6 ∨ r.val=7 ∨ r.val=8 ∨ r.val=9 ∨ r.val=10 ∨ r.val=11 ∨ r.val=12 ∨ r.val=13 ∨ r.val=14 ∨ r.val=15 ∨ r.val=16 ∨ r.val=17 ∨ r.val=18 := by omega
  have choices : r=(0 : Fin 19) ∨ r=(1 : Fin 19) ∨ r=(2 : Fin 19) ∨ r=(3 : Fin 19) ∨ r=(4 : Fin 19) ∨ r=(5 : Fin 19) ∨ r=(6 : Fin 19) ∨ r=(7 : Fin 19) ∨ r=(8 : Fin 19) ∨ r=(9 : Fin 19) ∨ r=(10 : Fin 19) ∨ r=(11 : Fin 19) ∨ r=(12 : Fin 19) ∨ r=(13 : Fin 19) ∨ r=(14 : Fin 19) ∨ r=(15 : Fin 19) ∨ r=(16 : Fin 19) ∨ r=(17 : Fin 19) ∨ r=(18 : Fin 19) := by
    rcases values with v0 | v1 | v2 | v3 | v4 | v5 | v6 | v7 | v8 | v9 | v10 | v11 | v12 | v13 | v14 | v15 | v16 | v17 | v18
    · exact (Or.inl (Fin.ext v0))
    · exact (Or.inr (Or.inl (Fin.ext v1)))
    · exact (Or.inr (Or.inr (Or.inl (Fin.ext v2))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v3)))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v4))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v5)))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v6))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v7)))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v8))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v9)))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v10))))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v11)))))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v12))))))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v13)))))))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v14))))))))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v15)))))))))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v16))))))))))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v17)))))))))))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext v18)))))))))))))))))))
  rcases choices with hr0 | hr1 | hr2 | hr3 | hr4 | hr5 | hr6 | hr7 | hr8 | hr9 | hr10 | hr11 | hr12 | hr13 | hr14 | hr15 | hr16 | hr17 | hr18
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      intro b c d e f g h _ _ _ _
      change TripleProfile 7 1 1
      unfold TripleProfile SevenProfile
      decide
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      intro b c d e f g h _ _ _ _
      change TripleProfile 7 2 0
      unfold TripleProfile SevenProfile
      decide
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      intro b c d e f g h _ _ _ _
      change TripleProfile 7 4 0
      unfold TripleProfile SevenProfile
      decide
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      intro b c d e f g h _ _ _ _
      change TripleProfile 7 6 0
      unfold TripleProfile SevenProfile
      decide
    · subst a
      intro b c d e f g h _ _ _ _
      change TripleProfile 7 6 1
      unfold TripleProfile SevenProfile
      decide
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      intro b c d e f g h _ _ _ _
      change TripleProfile 7 8 1
      unfold TripleProfile SevenProfile
      decide
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      intro b c d e f g h _ _ _ _
      change TripleProfile 7 9 0
      unfold TripleProfile SevenProfile
      decide
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  · subst r
    intro a
    have hbound : a.val<2 := a.isLt
    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
      by_cases hz : a.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with ha | ha
    · subst a
      decide +kernel
    · subst a
      decide +kernel

theorem future_certificate (k r : Fin 19) (a b c d e f g h : Fin 2) :
    FutureGate k r a b c d e f g h := by
  intro pair h22 h24 h25
  have ks : k.val=0 ∨ k.val=2 ∨ k.val=5 ∨ k.val=7 := by
    rcases pair with low | two | five | seven
    · exact Or.inl low.1
    · exact Or.inr (Or.inl two.1)
    · exact Or.inr (Or.inr (Or.inl five.1))
    · exact Or.inr (Or.inr (Or.inr seven.1))
  rcases ks with hk | hk | hk | hk
  · have eq : k=(0 : Fin 19) := Fin.ext hk
    subst k
    exact future_at_0 r a b c d e f g h pair h22 h24 h25
  · have eq : k=(2 : Fin 19) := Fin.ext hk
    subst k
    exact future_at_2 r a b c d e f g h pair h22 h24 h25
  · have eq : k=(5 : Fin 19) := Fin.ext hk
    subst k
    exact future_at_5 r a b c d e f g h pair h22 h24 h25
  · have eq : k=(7 : Fin 19) := Fin.ext hk
    subst k
    exact future_at_7 r a b c d e f g h pair h22 h24 h25

theorem seven_projection (r a : Nat) (h : TripleProfile 7 r a) :
    SevenProfile r a := by
  rcases h with low | two | five | seven
  · omega
  · omega
  · omega
  · exact seven.2

#print axioms future_at_0
#print axioms future_at_2
#print axioms future_at_5
#print axioms future_at_7
#print axioms future_certificate
#print axioms seven_projection
end W20ScalarT240.Terminal17ThreeFuture
