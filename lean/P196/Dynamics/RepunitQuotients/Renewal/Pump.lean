import P196.Bands.MultiCounterJunction.Transducer

/-!
# Arbitrary-word pumping for the X07 two-ended carry calculation

The checker below checks a supplied list of upper incoming carries. Its soundness is proved
against the existing `MultiCounterJunction.TRun`, and the pumping theorem accepts an arbitrary
finite word in two block types. The `z` component is deliberately ignored at a cut when there
is no overflow: the published table writes zero there, while the transducer remembers the
last upper digit even when that digit will not be used.
-/

namespace PaperX07Renewal

open Agent120.Neutral MultiCounterJunction LatticeBand

def nextState (x r : Nat) (s : TState) (γ : Nat) : TState :=
  let dl := (x + s.a) % 10
  let dh := (x + r) % 10
  let u := if γ = 0 then dh else s.z
  ⟨(x + s.a) / 10, r, dh, s.e || decide (dl ≠ u)⟩

/-- A finite certificate records the upper incoming carry at every scanned position. -/
def runCheck (γ : Nat) : List Nat → List Nat → List Nat → TState → TState → Bool
  | [], [], [], s, t => decide (s = t)
  | x :: xs, y :: ys, r :: rs, s, t =>
      decide (r ≤ 1 ∧ (x + r) / 10 = s.h ∧
        y = (x + s.a) % 10 + (if γ = 0 then (x + r) % 10 else s.z)) &&
      runCheck γ xs ys rs (nextState x r s γ) t
  | _, _, _, _, _ => false

theorem runCheck_sound {γ : Nat} {xs ys rs : List Nat} {s t : TState}
    (h : runCheck γ xs ys rs s t = true) : TRun 10 γ xs ys s t := by
  induction xs generalizing ys rs s with
  | nil =>
      cases ys <;> cases rs <;> simp_all [runCheck, TRun]
  | cons x xs ih =>
      cases ys with
      | nil => simp [runCheck] at h
      | cons y ys =>
          cases rs with
          | nil => simp [runCheck] at h
          | cons r rs =>
              simp only [runCheck, Bool.and_eq_true, decide_eq_true_eq] at h
              refine ⟨nextState x r s γ, ?_, ih h.2⟩
              exact ⟨r, h.1.1, h.1.2.1, h.1.2.2, rfl⟩

/-- Equality of the information used at a cut. `z` matters exactly when overflow occurs. -/
def PortEq (γ : Nat) (s t : TState) : Prop :=
  s.a = t.a ∧ s.h = t.h ∧ s.e = t.e ∧ (γ = 0 ∨ s.z = t.z)

instance (γ : Nat) (s t : TState) : Decidable (PortEq γ s t) :=
  inferInstanceAs (Decidable (s.a = t.a ∧ s.h = t.h ∧ s.e = t.e ∧
    (γ = 0 ∨ s.z = t.z)))

theorem portEq_symm {γ : Nat} {s t : TState} (h : PortEq γ s t) : PortEq γ t s := by
  rcases h with ⟨ha, hh, he, hg | hz⟩
  · exact ⟨ha.symm, hh.symm, he.symm, Or.inl hg⟩
  · exact ⟨ha.symm, hh.symm, he.symm, Or.inr hz.symm⟩

theorem tstep_port {γ x y : Nat} {s t u : TState}
    (hp : PortEq γ s t) (hr : TStep 10 γ x y s u) : TStep 10 γ x y t u := by
  rcases hp with ⟨ha, hh, he, hz⟩
  rcases hr with ⟨r, hr, hc, hy, hu⟩
  refine ⟨r, hr, hc.trans hh, ?_, ?_⟩
  · rcases hz with hg | hz
    · simpa only [ha, hg, if_pos] using hy
    · simpa only [ha, hz] using hy
  · rcases hz with hg | hz
    · simpa only [ha, he, hg, if_pos] using hu
    · simpa only [ha, he, hz] using hu

theorem trun_port {γ : Nat} {xs ys : List Nat} {s t u : TState}
    (hne : xs ≠ []) (hp : PortEq γ s t) (hr : TRun 10 γ xs ys s u) :
    TRun 10 γ xs ys t u := by
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons x xs =>
      cases ys with
      | nil => exact False.elim hr
      | cons y ys =>
          obtain ⟨v, hv, hrest⟩ := hr
          exact ⟨v, tstep_port hp hv, hrest⟩

theorem trun_append {γ : Nat} {xs ys xs' ys' : List Nat} {s t u : TState}
    (h₁ : TRun 10 γ xs ys s t) (h₂ : TRun 10 γ xs' ys' t u) :
    TRun 10 γ (xs ++ xs') (ys ++ ys') s u := by
  induction xs generalizing ys s with
  | nil =>
      cases ys with
      | nil => cases h₁; exact h₂
      | cons y ys => exact False.elim h₁
  | cons x xs ih =>
      cases ys with
      | nil => exact False.elim h₁
      | cons y ys =>
          obtain ⟨v, hv, hrest⟩ := h₁
          exact ⟨v, hv, ih hrest⟩

structure Row where
  L : List Nat
  X : List Nat
  Y : List Nat
  R : List Nat
  mid : Option Nat
  gamma : Nat
  deriving DecidableEq, Repr

def blocks (r : Row) : List Bool → List Nat
  | [] => []
  | b :: bs => (if b then r.Y else r.X) ++ blocks r bs

def half (r : Row) (bs : List Bool) : List Nat := r.L ++ (blocks r bs ++ r.R)

def word (r : Row) (bs : List Bool) : List Nat :=
  half r bs ++ (optList r.mid ++ (half r bs).reverse)

/-- The four local runs in one table edge: exterior, two possible loops, and inner half. -/
structure Edge where
  port : TState
  prefixEnd : TState
  xEnd : TState
  yEnd : TState
  endState : TState
  prefixCarries : List Nat
  xCarries : List Nat
  yCarries : List Nat
  tailCarries : List Nat
  tailOut : List Nat
  centreOut : Option Nat
  deriving DecidableEq, Repr

def edgeCheck (r r' : Row) (c : Edge) : Bool :=
  decide (r.gamma ≤ 1 ∧ r.L ≠ [] ∧ r.L.head? ≠ some 0 ∧
    r.X ≠ [] ∧ r.Y ≠ [] ∧ r.R ≠ [] ∧
    PortEq r.gamma c.prefixEnd c.port ∧
    PortEq r.gamma c.xEnd c.port ∧ PortEq r.gamma c.yEnd c.port) &&
  runCheck r.gamma r.L r'.L c.prefixCarries ⟨0, r.gamma, r.gamma, false⟩ c.prefixEnd &&
  runCheck r.gamma r.X r'.X c.xCarries c.port c.xEnd &&
  runCheck r.gamma r.Y r'.Y c.yCarries c.port c.yEnd &&
  runCheck r.gamma r.R c.tailOut c.tailCarries c.port c.endState

/-- Local carry loops lift to a true transducer run on every finite block string. -/
theorem pump_run {r r' : Row} {c : Edge} (hc : edgeCheck r r' c = true)
    (bs : List Bool) :
    TRun 10 r.gamma (half r bs) (r'.L ++ (blocks r' bs ++ c.tailOut))
      ⟨0, r.gamma, r.gamma, false⟩ c.endState := by
  simp only [edgeCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨hf, hp⟩, hx⟩, hy⟩, ht⟩
  obtain ⟨_, _, _, hX, hY, hR, hP, hXP, hYP⟩ := hf
  have suffix : ∀ bs s, PortEq r.gamma s c.port →
      TRun 10 r.gamma (blocks r bs ++ r.R) (blocks r' bs ++ c.tailOut) s c.endState := by
    intro bs
    induction bs with
    | nil =>
        intro s hs
        exact trun_port hR (portEq_symm hs) (runCheck_sound ht)
    | cons b bs ih =>
        intro s hs
        cases b with
        | false =>
            simpa only [blocks, Bool.false_eq_true, if_false, List.append_assoc] using
              trun_append (trun_port hX (portEq_symm hs) (runCheck_sound hx)) (ih c.xEnd hXP)
        | true =>
            simpa only [blocks, if_true, List.append_assoc] using
              trun_append (trun_port hY (portEq_symm hs) (runCheck_sound hy)) (ih c.yEnd hYP)
  exact trun_append (runCheck_sound hp) (suffix bs c.prefixEnd hP)

/-- Pumping plus centre acceptance is an ordinary numeric reverse-and-add step. -/
theorem pump_numeric {r r' : Row} {c : Edge} (hc : edgeCheck r r' c = true)
    (ha : TAccept 10 r.gamma r.mid c.centreOut c.endState true)
    (ht : ∀ M, targetWord r.gamma r.mid c.centreOut (r'.L ++ (M ++ c.tailOut)) =
      (r'.L ++ (M ++ r'.R)) ++ (optList r'.mid ++ (r'.L ++ (M ++ r'.R)).reverse))
    (bs : List Bool) :
    ¬ IsPal 10 (val 10 (word r bs)) ∧
      step 10 (val 10 (word r bs)) = val 10 (word r' bs) := by
  have hcf := hc
  simp only [edgeCheck, Bool.and_eq_true, decide_eq_true_eq] at hcf
  obtain ⟨hg, hL, hhead, _⟩ := hcf.1.1.1.1
  have hne : half r bs ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp only [half, List.length_append, List.length_nil] at hlen
    have : r.L.length = 0 := by omega
    exact hL (List.length_eq_zero_iff.mp this)
  have hext : (half r bs).head? ≠ some 0 := by
    cases hLL : r.L with
    | nil => exact False.elim (hL hLL)
    | cons x xs => simpa [half, hLL] using hhead
  have h := transducer_sound (b := 10) (by omega) hg hne hext (pump_run hc bs) ha
  simpa only [word, ht (blocks r' bs)] using h

instance (γ : Nat) (ci co : Option Nat) (s : TState) :
    Decidable (TAccept 10 γ ci co s true) :=
  match ci with
  | none => inferInstanceAs (Decidable (s.a = s.h ∧
      (if γ = 0 then co = none else co = some (2 * s.z)) ∧ (true = true → s.e = true)))
  | some a => inferInstanceAs (Decidable ((a + s.a) / 10 = s.h ∧
      (if γ = 0 then co = some (2 * ((a + s.a) % 10)) else co = some ((a + s.a) % 10 + s.z)) ∧
      (true = true → (s.e = true ∨ (γ ≠ 0 ∧ (a + s.a) % 10 ≠ s.z)))))

/-- Exact target shape, including the extra half-word symbol on odd-to-even overflow edges. -/
def TargetShape (r r' : Row) (c : Edge) : Prop :=
  match r.mid, c.centreOut with
  | some _, some m =>
      if r.gamma = 0 then r'.mid = some m ∧ r'.R = c.tailOut
      else r'.mid = none ∧ r'.R = c.tailOut ++ [m]
  | _, _ => r'.mid = c.centreOut ∧ r'.R = c.tailOut

instance (r r' : Row) (c : Edge) : Decidable (TargetShape r r' c) := by
  unfold TargetShape
  split <;> infer_instance

theorem targetShape_sound {r r' : Row} {c : Edge} (hs : TargetShape r r' c) (M : List Nat) :
    targetWord r.gamma r.mid c.centreOut (r'.L ++ (M ++ c.tailOut)) =
      (r'.L ++ (M ++ r'.R)) ++ (optList r'.mid ++ (r'.L ++ (M ++ r'.R)).reverse) := by
  cases hi : r.mid with
  | none =>
      simp only [TargetShape, hi] at hs
      simp only [targetWord, hi, hs.1, hs.2]
  | some a =>
      cases ho : c.centreOut with
      | none =>
          simp only [TargetShape, hi, ho] at hs
          simp only [targetWord, hi, ho, hs.1, hs.2]
      | some b =>
          by_cases hg : r.gamma = 0
          · simp only [TargetShape, hi, ho, hg, if_pos] at hs
            simp only [targetWord, hi, ho, hg, if_pos, hs.1, hs.2, optList]
          · simp only [TargetShape, hi, ho, hg, if_false] at hs
            simp only [targetWord, hi, ho, hg, if_false, hs.1, hs.2, optList,
              List.nil_append, List.append_assoc]

end PaperX07Renewal
