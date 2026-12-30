import P196.Bands.SaturatedEightCycle.TemplateStep
import P196.Bands.SaturatedEightCycle.ExteriorCharge

/-! REPORT_215 §2: literal nested multi-band templates and raw interfaces.
Every source run has arbitrary length extra+2; all finite blocks may contain9.
The existing exact decimal normalization is reused without modification. -/

namespace PaperMultiBand

open Agent109

def wrap (B : Word) (s n : Nat) (C : Word) : Word :=
  B ++ List.replicate n s ++ C ++ List.replicate n s ++ B.reverse

def entrance (s e : Nat) : Nat := s + e - 10 * kOf s
def phase (s : Nat) : Nat := tOf s + tOf s

structure Layer where
  block : Word
  symbol : Nat
  extra : Nat
  deriving DecidableEq, Repr

def ValidLayer (l : Layer) : Prop := Bounded l.block ∧ l.symbol ≤ 18 ∧ l.symbol ≠ 9
def ValidLayers (ls : List Layer) : Prop := ∀ l ∈ ls, ValidLayer l

def source : List Layer → Word → Word
  | [], C => C
  | l :: ls, C => wrap l.block l.symbol (l.extra + 2) (source ls C)

def rawExterior (s : Nat) (B : Word) (g : Nat) : Word :=
  let D := norm B 0
  let E := norm B.reverse (kOf s)
  if g = 0 then
    zipAdd (D.1 ++ [entrance s D.2]) (E.1.reverse ++ [tOf s])
  else
    zipAdd (D.1 ++ [entrance s D.2]) ([1] ++ E.1.reverse)

def rawInterior (a b : Nat) (A : Word) (g : Nat) : Word :=
  let D := norm A (kOf a)
  let E := norm A.reverse (kOf b)
  if g = 0 then
    zipAdd ([tOf a] ++ D.1 ++ [entrance b D.2])
      ([entrance a E.2] ++ E.1.reverse ++ [tOf b])
  else
    zipAdd (D.1 ++ [entrance b D.2]) ([entrance a E.2] ++ E.1.reverse)

def coreDigits (a : Nat) (W : Word) (g : Nat) : Word :=
  (if g = 0 then [tOf a] else []) ++ (norm W (kOf a)).1 ++
    [entrance a (norm W (kOf a)).2]

def rawCenter (a : Nat) (C : Word) (g : Nat) : Word := pair (coreDigits a C g)

def rawCore (g a : Nat) : List Layer → Word → Word
  | [], C => rawCenter a C g
  | l :: ls, C => wrap (rawInterior a l.symbol l.block g)
      (phase l.symbol) (l.extra + g) (rawCore g l.symbol ls C)

theorem kOf_le_one (s : Nat) : kOf s ≤ 1 := by unfold kOf; split <;> omega

theorem kOf_eq_div (s : Nat) (hs : s ≤ 18) : kOf s = s / 10 := by
  unfold kOf
  split <;> omega

theorem phase_agrees (s : Nat) (hs : s ≤ 18) : phase s = Agent2Exterior.phase s := by
  simp only [phase, tOf, Agent2Exterior.phase, kOf_eq_div s hs]
  omega

theorem norm_agrees (W : Word) (e : Nat) : norm W e = Agent2Exterior.normalize W e := by
  induction W generalizing e with
  | nil => rfl
  | cons a as ih => simp only [norm, Agent2Exterior.normalize, ih]

theorem rawExterior_agrees (s : Nat) (B : Word) (hs : s ≤ 18) :
    rawExterior s B (Agent2Exterior.overflow s B) = Agent2Exterior.rawExterior s B := by
  simp only [rawExterior, Agent2Exterior.rawExterior, Agent2Exterior.overflow,
    entrance, tOf, norm_agrees, kOf_eq_div s hs, zipAdd_eq_zipWith,
    List.singleton_append]

theorem bounded_wrap (B C : Word) (s n : Nat) (hB : Bounded B)
    (hC : Bounded C) (hs : s ≤ 18) : Bounded (wrap B s n C) := by
  intro x hx
  simp only [wrap, List.mem_append, List.mem_reverse, List.mem_replicate] at hx
  rcases hx with (((hx | hx) | hx) | hx) | hx
  · exact hB x hx
  · exact hx.2 ▸ hs
  · exact hC x hx
  · exact hx.2 ▸ hs
  · exact hB x hx

theorem valid_tail (l : Layer) (ls : List Layer) (h : ValidLayers (l :: ls)) :
    ValidLayer l ∧ ValidLayers ls :=
  ⟨h l (by simp), fun t ht => h t (by simp [ht])⟩

theorem source_bounded (ls : List Layer) (C : Word) (hl : ValidLayers ls)
    (hC : Bounded C) : Bounded (source ls C) := by
  induction ls with
  | nil => exact hC
  | cons l ls ih =>
      have h := valid_tail l ls hl
      exact bounded_wrap l.block _ l.symbol _ h.1.1 (ih h.2) h.1.2.1

theorem wrap_length (B C : Word) (s n : Nat) :
    (wrap B s n C).length = 2 * B.length + 2 * n + C.length := by
  simp only [wrap, List.length_append, List.length_replicate, List.length_reverse]
  omega

theorem rawInterior_length (a b : Nat) (A : Word) (g : Nat) (hg : g ≤ 1) :
    (rawInterior a b A g).length = A.length + (2 - g) := by
  unfold rawInterior
  split
  · rw [zipAdd_length _ _ (by simp [norm_length])]
    simp only [List.length_append, List.length_cons, List.length_nil, norm_length]
    omega
  · rw [zipAdd_length _ _ (by simp [norm_length])]
    simp only [List.length_append, List.length_cons, List.length_nil, norm_length]
    omega

theorem rawCenter_length (a : Nat) (C : Word) (g : Nat) (hg : g ≤ 1) :
    (rawCenter a C g).length = C.length + (2 - g) := by
  rw [rawCenter, pair, zipAdd_length _ _ (by simp)]
  unfold coreDigits
  split <;> simp only [List.length_append, List.length_cons, List.length_nil, norm_length] <;> omega

end PaperMultiBand
