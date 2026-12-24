import P196.DigitCarry.RunDynamics.BandBudgets.Controls
import P196.DigitCarry.RunDynamics.BandBudgets.EvenBase

/-! Ordinary-integer endpoints for REPORT220. Supplied target digit
representations are identified with the actual iterated normalizer by
canonical uniqueness; no numerical return identity is supplied as an axiom. -/

namespace PaperBandBudgets

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns
open OverflowCarryNormalization CarryHistory

theorem ordinary_iter_columns (n : Nat) (d e : Nat → Nat) (L J m : Nat)
    (hd : Canonical n d L) (he : Canonical (Lychrel196.orbit n m) e J) :
    J=(iterPairs (columnSum d L) L m).1 ∧
      ∀ i, i<J → columnSum e J i=(iterPairs (columnSum d L) L m).2 i := by
  obtain ⟨f,hf,hr⟩ := iterPairs_representation n d (columnSum d L) L m hd (fun _ _ => rfl)
  obtain ⟨hw,heq⟩ := SevenColumnKernel.PalindromeBridge.canonical_unique he hf
  refine ⟨hw,?_⟩
  intro i hi
  rw [←hr i (by omega),←hw]
  simp only [columnSum,reflected,heq i hi,heq (J-1-i) (by omega)]

/-- A literal ordered-band return with bounded endpoint displacement has
the exact source period restrictions, even when the exterior contains nines. -/
theorem ordinary_ordered_return (n : Nat) (d e : Nat → Nat) (L J a b c f s m D : Nat)
    (hd : Canonical n d L) (he : Canonical (Lychrel196.orbit n m) e J)
    (hab : a<b) (hb : b≤L) (hr : Band (columnSum d L) a b s) (hn : s≠9)
    (hf : f≤J) (ht : Band (columnSum e J) c f s)
    (hl : c≤a+D) (hh : b≤f+D) (hsize : a+2*m+2*D<b) (hm : 0<m) :
    P196.Agent3.iterPhase m s=s ∧ s%2=0 ∧
      (s=0 ∨ s=18 ∨ ((s=6 ∨ s=12) ∧ 2∣m) ∨
        (s∈[2,4,8,10,14,16] ∧ 6∣m)) := by
  have ha := NormalizationBridge.canonical_admissible n d L hd
  obtain ⟨_,hcols⟩ := ordinary_iter_columns n d e L J m hd he
  have ht' : Band (iterPairs (columnSum d L) L m).2 c f s := by
    intro i hi hj
    rw [←hcols i (by omega)]
    exact ht i hi hj
  have hv := band_return_value (columnSum d L) L a b c f s s m D ha hab hb hr hn ht' hl hh hsize
  have hs : s≤18 := by simpa only [hr a (by omega) hab] using ha.2.2.1 a (by omega)
  exact ⟨hv,by have hp := iterPhase_even m s hm; omega,
    (regular_return_classification s m hs hn hm).mp hv⟩

theorem ordinary_unbounded_ordered_return (n L J a b c f : Nat → Nat)
    (d e : Nat → Nat → Nat) (s m D : Nat)
    (hd : ∀ j, Canonical (n j) (d j) (L j))
    (he : ∀ j, Canonical (Lychrel196.orbit (n j) m) (e j) (J j))
    (hb : ∀ j, b j≤L j) (hr : ∀ j, Band (columnSum (d j) (L j)) (a j) (b j) s) (hn : s≠9)
    (hf : ∀ j, f j≤J j) (ht : ∀ j, Band (columnSum (e j) (J j)) (c j) (f j) s)
    (hl : ∀ j, c j≤a j+D) (hh : ∀ j, b j≤f j+D)
    (hwide : ∀ B, ∃ j, a j+B<b j) (hm : 0<m) :
    P196.Agent3.iterPhase m s=s ∧ s%2=0 ∧
      (s=0 ∨ s=18 ∨ ((s=6 ∨ s=12) ∧ 2∣m) ∨
        (s∈[2,4,8,10,14,16] ∧ 6∣m)) := by
  obtain ⟨j,hj⟩ := hwide (2*m+2*D)
  exact ordinary_ordered_return (n j) (d j) (e j) (L j) (J j) (a j) (b j) (c j) (f j) s m D
    (hd j) (he j) (by omega) (hb j) (hr j) hn (hf j) (ht j) (hl j) (hh j) (by omega) hm

theorem ordinary_neutral_return_requires_opposite (n : Nat) (d e : Nat → Nat)
    (L J a b c f m D : Nat) (hd : Canonical n d L)
    (he : Canonical (Lychrel196.orbit n m) e J)
    (hab : a<b) (hb : b≤L) (hr : Band (columnSum d L) a b 9) (hm : 0<m)
    (hf : f≤J) (ht : Band (columnSum e J) c f 9)
    (hl : c≤a+D) (hh : b≤f+D) (hsize : a+2*m+2*D<b) :
    carry (columnSum d L) a+carry (columnSum d L) (L-b)=1 := by
  have ha := NormalizationBridge.canonical_admissible n d L hd
  obtain ⟨_,hcols⟩ := ordinary_iter_columns n d e L J m hd he
  apply nine_return_requires_opposite (columnSum d L) L a b c f m D ha hab hb hr hm
    (fun i hi hj => ?_) hl hh hsize
  rw [←hcols i (by omega)]
  exact ht i hi hj

theorem ordinary_no_central_nine_return (n : Nat) (d e : Nat → Nat)
    (L J a b c f m : Nat) (hd : Canonical n d L)
    (he : Canonical (Lychrel196.orbit n m) e J)
    (hab : a<b) (hb : b≤L) (hr : Band (columnSum d L) a b 9) (hc : a+b=L)
    (hcf : c<f) (hcent : c+f=J) (ht : Band (columnSum e J) c f 9)
    (hm : 0<m) (hsize : a+2*m<b) : False := by
  have ha := NormalizationBridge.canonical_admissible n d L hd
  obtain ⟨hw,hcols⟩ := ordinary_iter_columns n d e L J m hd he
  apply central_nine_fixed_time (columnSum d L) L a b m ha hab hb hr hc hm hsize
  refine ⟨c,f,hcf,hcent.trans hw,?_⟩
  intro i hi hj
  rw [←hcols i (by omega)]
  exact ht i hi hj

theorem ordinary_no_unbounded_central_nine_return (n L a b : Nat → Nat)
    (d : Nat → Nat → Nat) (m : Nat) (hm : 0<m)
    (hd : ∀ j, Canonical (n j) (d j) (L j))
    (hb : ∀ j, b j≤L j) (hr : ∀ j, Band (columnSum (d j) (L j)) (a j) (b j) 9)
    (hc : ∀ j, a j+b j=L j) (hwide : ∀ B, ∃ j, a j+B<b j)
    (hret : ∀ j, ∃ e J c f, Canonical (Lychrel196.orbit (n j) m) e J ∧
      c<f ∧ c+f=J ∧ Band (columnSum e J) c f 9) : False := by
  obtain ⟨j,hj⟩ := hwide (2*m)
  obtain ⟨e,J,c,f,he,hcf,hcent,ht⟩ := hret j
  exact ordinary_no_central_nine_return (n j) (d j) e (L j) J (a j) (b j) c f m
    (hd j) he (by omega) (hb j) (hr j) (hc j) hcf hcent ht hm hj

/-- All checked short rows are actual ordinary integer traces from the
source's explicit realizing digit assignment. -/
theorem wordSeed_orbit_trace (w : List Nat) (hw : WordValid w) (t : Nat) :
    ∃ e, Canonical (Lychrel196.orbit (wordSeed w) t) e (iterPairs (rowOf w) w.length t).1 ∧
      (List.range (iterPairs (rowOf w) w.length t).1).map
        (columnSum e (iterPairs (rowOf w) w.length t).1)=rowTrace w t := by
  have hc := (wordSeed_realization w hw).2
  obtain ⟨e,he,hr⟩ := iterPairs_representation (wordSeed w) (realizingDigit (rowOf w) w.length)
    (rowOf w) w.length t hc.1 hc.2
  refine ⟨e,he,?_⟩
  apply List.map_congr_left
  intro i hi
  exact hr i (List.mem_range.mp hi)

#print axioms PaperBandBudgets.ordinary_iter_columns
#print axioms PaperBandBudgets.ordinary_ordered_return
#print axioms PaperBandBudgets.ordinary_unbounded_ordered_return
#print axioms PaperBandBudgets.ordinary_neutral_return_requires_opposite
#print axioms PaperBandBudgets.ordinary_no_central_nine_return
#print axioms PaperBandBudgets.ordinary_no_unbounded_central_nine_return
#print axioms PaperBandBudgets.wordSeed_orbit_trace

end PaperBandBudgets
