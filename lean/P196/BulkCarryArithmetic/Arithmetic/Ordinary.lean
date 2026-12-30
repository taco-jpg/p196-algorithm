import P196.BulkCarryArithmetic.Arithmetic.Local
import P196.BulkCarryArithmetic.Arithmetic.Existence
import P196.BoundaryProfiles.PureProfiles.Escape

/-! Iterated boundary reserve for an actual ordinary reverse-and-add orbit.
The scalar path is derived from a long initial constant column-sum interval,
including any later neutral encounter and either width alignment. -/

namespace PaperBulkArithmetic

open Agent422BaseDigits PaperPureProfiles

def bandValue (b : Nat) (q : Nat → Nat) (L lo t : Nat) : Nat :=
  (iterPairs b q L t).2 (lo+t)

theorem iter_width_lower (b : Nat) (q : Nat → Nat) (L t : Nat) :
    L≤(iterPairs b q L t).1 := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => change L≤(iterPairs b q L t).1+carry b (iterPairs b q L t).2 (iterPairs b q L t).1; omega

theorem ordinary_iter_admissible (b n L : Nat) (hb : 2≤b) (d q : Nat → Nat)
    (hcan : Canonical b n d L) (hrep : ∀ i, i<L → q i=columnSum d L i) (t : Nat) :
    Admissible b (iterPairs b q L t).1 (iterPairs b q L t).2 := by
  obtain ⟨e,hc,hr⟩ := iter_representation b (by omega) n d q L t hcan hrep
  exact admissible_congr b _ _ _ (canonical_admissible b _ e _ hc) hr

/-- Every actual stage retains a constant interval after trimming t columns
from each end. The endpoint reserve is quantitative: hi-lo>2*m. -/
theorem ordinary_run_evolution (b n L lo hi s m : Nat) (hb : 2≤b)
    (d q : Nat → Nat) (hcan : Canonical b n d L)
    (hrep : ∀ i, i<L → q i=columnSum d L i)
    (hhi : hi≤L) (hreserve : lo+2*m<hi) (hr : ConstantRun q lo hi s) :
    bandValue b q L lo 0=s ∧
      (∀ t, t≤m → ConstantRun (iterPairs b q L t).2 (lo+t) (hi-t) (bandValue b q L lo t)) ∧
      ∀ t, t<m → BulkStep b (bandValue b q L lo t) (bandValue b q L lo (t+1)) := by
  have h0 : bandValue b q L lo 0=s := by
    simpa only [bandValue,iterPairs,Nat.add_zero] using hr lo (by omega) (by omega)
  have hall (t : Nat) (ht : t≤m) :
      ConstantRun (iterPairs b q L t).2 (lo+t) (hi-t) (bandValue b q L lo t) := by
    induction t with
    | zero => simpa only [iterPairs,Nat.add_zero,Nat.sub_zero,h0] using hr
    | succ t ih =>
        have ha := ordinary_iter_admissible b n L hb d q hcan hrep t
        have hw := iter_width_lower b q L t
        have hspan : lo+t+2<hi-t := by omega
        have hstep := constant_run_step_value b (iterPairs b q L t).1
          (iterPairs b q L t).2 hb ha (lo+t) (hi-t) (bandValue b q L lo t)
          hspan (by omega) (ih (by omega))
        have he : hi-t-1=hi-(t+1) := by omega
        simpa only [iterPairs,bandValue,Nat.add_assoc,he] using hstep.2
  refine ⟨h0,hall,?_⟩
  intro t ht
  have ha := ordinary_iter_admissible b n L hb d q hcan hrep t
  have hw := iter_width_lower b q L t
  have hstep := constant_run_step_value b (iterPairs b q L t).1
    (iterPairs b q L t).2 hb ha (lo+t) (hi-t) (bandValue b q L lo t)
    (by omega) (by omega) (hall t (by omega))
  simpa only [bandValue,iterPairs,Nat.add_assoc] using hstep.1

theorem ordinary_band_path (b n L lo hi s m : Nat) (hb : 2≤b)
    (d q : Nat → Nat) (hcan : Canonical b n d L)
    (hrep : ∀ i, i<L → q i=columnSum d L i)
    (hhi : hi≤L) (hreserve : lo+2*m<hi) (hr : ConstantRun q lo hi s) :
    Path b s (bandValue b q L lo m) m := by
  have he := ordinary_run_evolution b n L lo hi s m hb d q hcan hrep hhi hreserve hr
  exact ⟨bandValue b q L lo,he.1,rfl,he.2.2⟩

/-- The retained band is part of the actual canonical numeral at time t.
This makes the ordinary integer meaning of bandValue explicit. -/
theorem ordinary_band_representation (b n L lo hi s m t : Nat) (hb : 2≤b)
    (d q : Nat → Nat) (hcan : Canonical b n d L)
    (hrep : ∀ i, i<L → q i=columnSum d L i)
    (hhi : hi≤L) (hreserve : lo+2*m<hi) (hr : ConstantRun q lo hi s) (ht : t≤m) :
    ∃ e, Canonical b (orbit b (by omega) n t) e (iterPairs b q L t).1 ∧
      ∀ i, lo+t≤i → i<hi-t → columnSum e (iterPairs b q L t).1 i=bandValue b q L lo t := by
  obtain ⟨e,he,heq⟩ := iter_representation b (by omega) n d q L t hcan hrep
  have hw := iter_width_lower b q L t
  have hc := (ordinary_run_evolution b n L lo hi s m hb d q hcan hrep hhi hreserve hr).2.1 t ht
  refine ⟨e,he,?_⟩
  intro i hlo hii
  rw [←heq i (by omega)]
  exact hc i hlo hii

theorem ordinary_labeled_band_return (b n L lo hi s m v u : Nat) (hb : 2≤b)
    (d q : Nat → Nat) (hcan : Canonical b n d L)
    (hrep : ∀ i, i<L → q i=columnSum d L i)
    (hhi : hi≤L) (hreserve : lo+2*m<hi) (hr : ConstantRun q lo hi s)
    (hs : Interior b s) (hm : 0<m) (hend : bandValue b q L lo m=s)
    (hM : modulus b=2^v*u) (hu : u%2=1) :
    2^v∣s ∧ orderTwo (denominator (modulus b) s)∣m := by
  have hp : Path b s s m := by
    simpa only [hend] using ordinary_band_path b n L lo hi s m hb d q hcan hrep hhi hreserve hr
  have hp' : Periodic b s := ⟨m,hm,hp⟩
  exact ⟨(periodic_iff_two_part b s v u hb hs hM hu).mp hp',
    (labeled_return_divisibility b s v u hb hs hM hu hp' m).mp hp⟩

theorem ordinary_pair_band_return (b n L lo hi s m : Nat) (hb : 2≤b)
    (d q : Nat → Nat) (hcan : Canonical b n d L)
    (hrep : ∀ i, i<L → q i=columnSum d L i)
    (hhi : hi≤L) (hreserve : lo+2*m<hi) (hr : ConstantRun q lo hi s)
    (hs : Interior b s) (hend : bandValue b q L lo m=s ∨ bandValue b q L lo m=modulus b-s) :
    2^m%denominator (modulus b) s=1 ∨
      2^m%denominator (modulus b) s=denominator (modulus b) s-1 := by
  have hp := ordinary_band_path b n L lo hi s m hb d q hcan hrep hhi hreserve hr
  apply (pair_return_congruence b s m hb hs).mp
  rcases hend with h|h
  · exact Or.inl (by simpa only [h] using hp)
  · exact Or.inr (by simpa only [h] using hp)

end PaperBulkArithmetic

#print axioms PaperBulkArithmetic.ordinary_run_evolution
#print axioms PaperBulkArithmetic.ordinary_band_representation
#print axioms PaperBulkArithmetic.ordinary_labeled_band_return
#print axioms PaperBulkArithmetic.ordinary_pair_band_return
