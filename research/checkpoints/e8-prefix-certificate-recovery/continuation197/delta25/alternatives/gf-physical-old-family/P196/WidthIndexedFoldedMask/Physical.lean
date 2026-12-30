import P196.WidthIndexedFoldedMask.RankStratifiedMask
import P196.Drafts.Agent1Agent104MonitorVerification.Agent107DFA

/-! A growing terminal-mask family on the unchanged folded decimal
update. Each exact width has its own (possibly larger) deterministic
transition table. The layer number is retained exactly: an abstract
edge cannot switch to a representative of a different width.
No passing mathematical certificate is asserted. -/
namespace P196.WidthIndexedFoldedMask

open DecimalDigits FoldedDecimal Agent107.FoldedTransducer Agent107.FoldedDFA
open P196.RankStratifiedMask
set_option autoImplicit false

abbrev Cell (N : Nat → Nat) := Sigma fun L => Fin (N L) × Option Nat

variable {N : Nat → Nat} (M : ∀ L, DFA (N L))

def cell (L : Nat) (w : Word) : Cell N :=
  ⟨L, (M L).run (M L).start w.pairs, w.center⟩

def seed : Cell N := cell M 3 ⟨[7], some 18⟩

def Edge (u v : Cell N) : Prop :=
  ∃ L q, Admissible L q ∧ u = cell M L (foldPrefix L q) ∧
    v = cell M (nextWidth q L) (foldPrefix (nextWidth q L) (nextColumns q L))

def Forbidden (u : Cell N) : Prop :=
  ∃ L q, Admissible L q ∧ BadWord L q ∧ u = cell M L (foldPrefix L q)

theorem edge_unit (u v : Cell N) (he : Edge M u v) :
    u.1 ≤ v.1 ∧ v.1 ≤ u.1 + 1 := by
  obtain ⟨L,q,_,hu,hv⟩ := he
  rw [hu,hv]
  change L ≤ nextWidth q L ∧ nextWidth q L ≤ L + 1
  unfold nextWidth
  split <;> omega

def setFinal (mask : Cell N → Bool) (L : Nat) : DFA (N L) :=
  { M L with final := fun a z => mask ⟨L,a,z⟩ }

theorem accepts_setFinal (mask : Cell N → Bool) (L : Nat) (w : Word) :
    (setFinal M mask L).accepts w ↔ mask (cell M L w) = true := Iff.rfl

def LayeredClosed (mask : Cell N → Bool) : Prop :=
  ∀ L q, Admissible L q →
    (setFinal M mask L).accepts (foldPrefix L q) →
    (setFinal M mask (nextWidth q L)).accepts
      (foldPrefix (nextWidth q L) (nextColumns q L))

def LayeredSafe (mask : Cell N → Bool) : Prop :=
  ∀ L q, Admissible L q →
    (setFinal M mask L).accepts (foldPrefix L q) → ¬ BadWord L q

def LayeredSeed (mask : Cell N → Bool) : Prop :=
  (setFinal M mask 3).accepts ⟨[7], some 18⟩

theorem completion_iff_layered (mask : Cell N → Bool) :
    Complete (seed M) (Edge M) (Forbidden M) mask ↔
      LayeredSeed M mask ∧ LayeredClosed M mask ∧ LayeredSafe M mask := by
  constructor
  · intro hc
    refine ⟨hc.1, ?_, ?_⟩
    · intro L q ha hm
      exact hc.2.1 _ _ ⟨L,q,ha,rfl,rfl⟩ hm
    · intro L q ha hm hb
      exact hc.2.2 _ ⟨L,q,ha,hb,rfl⟩ hm
  · rintro ⟨hs,hc,hf⟩
    refine ⟨hs, ?_, ?_⟩
    · intro u v he hm
      obtain ⟨L,q,ha,hu,hv⟩ := he
      rw [hu] at hm
      rw [hv]
      exact hc L q ha hm
    · intro u hb hm
      obtain ⟨L,q,ha,hbad,hu⟩ := hb
      rw [hu] at hm
      exact hf L q ha hm hbad

/-- Feasible masks for every finite physical-width cutoff suffice for a
single global family; there is no uniform state budget for all widths.
The transition family M is fixed by the hypothesis. -/
theorem layered_iff_every_width :
    (∃ mask, LayeredSeed M mask ∧ LayeredClosed M mask ∧ LayeredSafe M mask) ↔
      (∀ K, ∃ mask, CompleteBelow (seed M) (Edge M) Sigma.fst K (Forbidden M) mask) := by
  rw [← completion_iff_every_cutoff (seed M) (Edge M) Sigma.fst
    (fun u v he => (edge_unit M u v he).1) (Forbidden M)]
  constructor
  · rintro ⟨mask,h⟩
    exact ⟨mask,(completion_iff_layered M mask).mpr h⟩
  · rintro ⟨mask,h⟩
    exact ⟨mask,(completion_iff_layered M mask).mp h⟩

/-- A saturated exact-width layer may be carried into the next width
unchanged after all incoming edges from the preceding layer have been
included. -/
theorem layer_saturation (L : Nat) (u : Cell N) :
    AtLayer (seed M) (Edge M) Sigma.fst L u ↔
      Forced (seed M) (Edge M) u ∧ u.1 = L :=
  forced_iff_atLayer (seed M) (Edge M) Sigma.fst (edge_unit M) L u

theorem width_freeze (K K' : Nat) (hKK : K ≤ K') (u : Cell N) (hu : u.1 ≤ K) :
    ForcedBelow (seed M) (Edge M) Sigma.fst K u ↔
      ForcedBelow (seed M) (Edge M) Sigma.fst K' u :=
  freeze (seed M) (Edge M) Sigma.fst
    (fun a b h => (edge_unit M a b h).1) K K' hKK u hu

private def actual196Columns (i : Nat) : Nat := if i = 1 then 18 else 7

private theorem actual196Columns_admissible : Admissible 3 actual196Columns := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro i hi
    have hc : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hc with rfl | rfl | rfl <;> decide
  · intro i hi
    have hc : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hc with rfl | rfl | rfl <;> decide
  · intro i hi hc
    have hm : i = 1 := by omega
    subst i
    decide

private theorem actual196Columns_fold : foldPrefix 3 actual196Columns = ⟨[7], some 18⟩ := by
  decide +kernel

private theorem actual196Columns_value : value actual196Columns 3 = Lychrel196.step 196 := by
  decide +kernel

theorem decimal196_of_layered (mask : Cell N → Bool)
    (hs : LayeredSeed M mask) (hc : LayeredClosed M mask) (hf : LayeredSafe M mask) :
    Lychrel196.Decimal196Conjecture := by
  let A : Nat → (Nat → Nat) → Prop :=
    fun L q => Admissible L q ∧ (setFinal M mask L).accepts (foldPrefix L q)
  have hclosed : ∀ L q, A L q → A (nextWidth q L) (nextColumns q L) := by
    intro L q h
    exact ⟨NormalizationBridge.admissible_next q L h.1, hc L q h.1 h.2⟩
  have hsafe : ∀ L q, A L q → ¬ BadWord L q := by
    intro L q h
    exact hf L q h.1 h.2
  have hstart : A 3 actual196Columns := by
    refine ⟨actual196Columns_admissible, ?_⟩
    rw [actual196Columns_fold]
    exact hs
  have htail := symbolic_language_seed_sound A hclosed hsafe 3
    actual196Columns actual196Columns_admissible hstart
  rw [actual196Columns_value] at htail
  change Lychrel196.IsLychrel 196
  intro k
  cases k with
  | zero => decide +kernel
  | succ k => simpa only [Lychrel196.orbit_from_step] using htail k

/-- Unbounded finite memory per width is permitted, but the claim
requires all cutoffs, not arbitrarily large tested examples. -/
theorem decimal196_of_every_width
    (ht : ∀ K, ∃ mask, CompleteBelow (seed M) (Edge M) Sigma.fst K (Forbidden M) mask) :
    Lychrel196.Decimal196Conjecture := by
  obtain ⟨mask,hs,hc,hf⟩ := (layered_iff_every_width M).mpr ht
  exact decimal196_of_layered M mask hs hc hf

#print axioms layered_iff_every_width
#print axioms layer_saturation
#print axioms width_freeze
#print axioms decimal196_of_layered
#print axioms decimal196_of_every_width
end P196.WidthIndexedFoldedMask
