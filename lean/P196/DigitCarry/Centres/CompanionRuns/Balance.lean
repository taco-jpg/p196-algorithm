import P196.DigitCarry.Centres.CompanionRuns.Overflow

namespace PaperCompanionRuns

open DecimalDigits FoldedDecimal PaperLowCenters RunAncestry
open OverflowCarryNormalization CarryHistory

theorem transition_balance (q : Nat → Nat) (L s p s' p' u : Nat)
    (ha : Admissible L q) (hr : Run q L s p) (hs0 : 1≤s) (hs : s≤17) (hn : s≠9)
    (hnext : Run (nextColumns q L) (nextWidth q L) s' p') (hF : s'=F s)
    (hcomp : carry q L=1 → MaxBlock q L (Companion (base s)) u)
    (hsize : 3≤L-2*p) :
    (nextWidth q L-2*p')+carry q L+
      2*(if carry q L=0 then if carry q p=kap s then 0 else 1 else 0) =
      (L-2*p)+2*(if carry q L=1 then p-u else 0) := by
  have hc := carry_bounded q L ha.2.2.1 L (by omega)
  have hlen : Length (nextColumns q L) (nextWidth q L) (F s)
      (nextWidth q L-2*p') := by rw [←hF]; exact run_length _ _ _ _ hnext
  by_cases hov : carry q L=0
  · have he := length_unique _ _ (F s) _ _ hlen (no_overflow_exact q L s p ha hr hn hov)
    simp only [hov,Nat.zero_ne_one,if_true,if_false,Nat.add_zero,Nat.mul_zero]
    by_cases hm : carry q p=kap s
    · simp only [hm,if_true] at he ⊢
      omega
    · simp only [hm,if_false] at he ⊢
      omega
  · have hc1 : carry q L=1 := by omega
    obtain ⟨hb0,hb8⟩ := base_range s hs0 hs hn
    have hb := hcomp hc1
    have he := length_unique _ _ (F s) _ _ hlen (overflow_exact q L (base s) u ha hb0 hb8 hb hc1)
    have hg := (companion_gain q L s p u ha hr hn hb).2
    simp only [hc1,Nat.one_ne_zero,if_false,if_true,Nat.mul_zero,Nat.add_zero]
    omega

def sizeAt (q : Nat → Nat) (L : Nat) (p : Nat → Nat) (t : Nat) : Nat :=
  (iterPairs q L t).1-2*p t

def clockAt (q : Nat → Nat) (L t : Nat) : Nat :=
  carry (iterPairs q L t).2 (iterPairs q L t).1

def lossAt (q : Nat → Nat) (L : Nat) (s p : Nat → Nat) (t : Nat) : Nat :=
  if clockAt q L t=0 then
    if carry (iterPairs q L t).2 (p t)=kap (s t) then 0 else 1
  else 0

def absorptionAt (q : Nat → Nat) (L : Nat) (p u : Nat → Nat) (t : Nat) : Nat :=
  if clockAt q L t=1 then p t-u t else 0

def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => sumN f t+f t

/-- Exact source growth balance on an arbitrary actual finite orbit segment.
The input contains only genuine maximal runs/companion blocks and the
displayed bulk-symbol itinerary; no run-length recurrence is assumed. -/
theorem growth_balance (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (s p u : Nat → Nat) (M : Nat)
    (hr : ∀ t, t≤M → Run (iterPairs q L t).2 (iterPairs q L t).1 (s t) (p t))
    (hs : ∀ t, t<M → 1≤s t ∧ s t≤17 ∧ s t≠9)
    (hF : ∀ t, t<M → s (t+1)=F (s t))
    (hcomp : ∀ t, t<M → clockAt q L t=1 →
      MaxBlock (iterPairs q L t).2 (iterPairs q L t).1 (Companion (base (s t))) (u t))
    (hsize : ∀ t, t<M → 3≤sizeAt q L p t) :
    sizeAt q L p M+sumN (clockAt q L) M+2*sumN (lossAt q L s p) M =
      sizeAt q L p 0+2*sumN (absorptionAt q L p u) M := by
  have hstep : ∀ t, t<M → sizeAt q L p (t+1)+clockAt q L t+2*lossAt q L s p t =
      sizeAt q L p t+2*absorptionAt q L p u t := by
    intro t ht
    obtain ⟨hs0,hs17,hsn⟩ := hs t ht
    exact transition_balance _ _ _ _ _ _ _ (iterPairs_admissible q L t ha)
      (hr t (by omega)) hs0 hs17 hsn (hr (t+1) (by omega)) (hF t ht)
      (hcomp t ht) (hsize t ht)
  have hall : ∀ t, t≤M →
      sizeAt q L p t+sumN (clockAt q L) t+2*sumN (lossAt q L s p) t =
      sizeAt q L p 0+2*sumN (absorptionAt q L p u) t := by
    intro t
    induction t with
    | zero => intro _; simp [sumN]
    | succ t ih =>
      intro ht
      have hi := ih (by omega)
      have hs' := hstep t (by omega)
      simp only [sumN]
      omega
  exact hall M (by omega)

theorem positive_growth_iff (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (s p u : Nat → Nat) (M : Nat)
    (hr : ∀ t, t≤M → Run (iterPairs q L t).2 (iterPairs q L t).1 (s t) (p t))
    (hs : ∀ t, t<M → 1≤s t ∧ s t≤17 ∧ s t≠9)
    (hF : ∀ t, t<M → s (t+1)=F (s t))
    (hcomp : ∀ t, t<M → clockAt q L t=1 →
      MaxBlock (iterPairs q L t).2 (iterPairs q L t).1 (Companion (base (s t))) (u t))
    (hsize : ∀ t, t<M → 3≤sizeAt q L p t) :
    sizeAt q L p 0<sizeAt q L p M ↔
      sumN (clockAt q L) M+2*sumN (lossAt q L s p) M <
        2*sumN (absorptionAt q L p u) M := by
  have h := growth_balance q L ha s p u M hr hs hF hcomp hsize
  omega

theorem ordinary_growth_balance (n : Nat) (d : Nat → Nat) (L : Nat)
    (hc : Canonical n d L) (s p u : Nat → Nat) (M : Nat)
    (hr : ∀ t, t≤M → Run (iterPairs (columnSum d L) L t).2
      (iterPairs (columnSum d L) L t).1 (s t) (p t))
    (hs : ∀ t, t<M → 1≤s t ∧ s t≤17 ∧ s t≠9)
    (hF : ∀ t, t<M → s (t+1)=F (s t))
    (hcomp : ∀ t, t<M → clockAt (columnSum d L) L t=1 →
      MaxBlock (iterPairs (columnSum d L) L t).2 (iterPairs (columnSum d L) L t).1
        (Companion (base (s t))) (u t))
    (hsize : ∀ t, t<M → 3≤sizeAt (columnSum d L) L p t) :
    (∀ t, ∃ e, Canonical (Lychrel196.orbit n t) e (iterPairs (columnSum d L) L t).1 ∧
      ∀ i, i<(iterPairs (columnSum d L) L t).1 →
        columnSum e (iterPairs (columnSum d L) L t).1 i=(iterPairs (columnSum d L) L t).2 i) ∧
    sizeAt (columnSum d L) L p M+sumN (clockAt (columnSum d L) L) M+
      2*sumN (lossAt (columnSum d L) L s p) M =
        sizeAt (columnSum d L) L p 0+2*sumN (absorptionAt (columnSum d L) L p u) M := by
  exact ⟨fun t => iterPairs_representation n d (columnSum d L) L t hc (fun _ _ => rfl),
    growth_balance _ L (NormalizationBridge.canonical_admissible n d L hc) s p u M
      hr hs hF hcomp hsize⟩

end PaperCompanionRuns
