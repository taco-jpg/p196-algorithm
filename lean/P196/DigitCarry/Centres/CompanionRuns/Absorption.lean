import P196.DigitCarry.Centres.CompanionRuns.Balance

namespace PaperCompanionRuns

open DecimalDigits FoldedDecimal PaperLowCenters RunAncestry
open OverflowCarryNormalization CarryHistory

/-- Without companion absorption, every actual overflow removes one
position and other steps cannot increase the run, even at lengths1/2. -/
theorem no_absorption_step (q : Nat → Nat) (L s p s' p' : Nat)
    (ha : Admissible L q) (hr : Run q L s p) (hs0 : 1≤s) (hs : s≤17) (hn : s≠9)
    (hnext : Run (nextColumns q L) (nextWidth q L) s' p') (hF : s'=F s)
    (hcomp : carry q L=1 → MaxBlock q L (Companion (base s)) p) :
    (nextWidth q L-2*p')+carry q L ≤ L-2*p := by
  have hc := carry_bounded q L ha.2.2.1 L (by omega)
  have hr0 := hr.1
  have hlen : Length (nextColumns q L) (nextWidth q L) (F s)
      (nextWidth q L-2*p') := by rw [←hF]; exact run_length _ _ _ _ hnext
  by_cases hov : carry q L=0
  · have he := length_unique _ _ (F s) _ _ hlen (no_overflow_exact q L s p ha hr hn hov)
    rw [hov]
    split at he <;> omega
  · have hc1 : carry q L=1 := by omega
    obtain ⟨hb0,hb8⟩ := base_range s hs0 hs hn
    have he := length_unique _ _ (F s) _ _ hlen
      (overflow_exact q L (base s) p ha hb0 hb8 (hcomp hc1) hc1)
    omega

/-- A same-sized companion block is exactly the same centered cut; no
extra alignment assumption is hidden in the no-absorption hypothesis. -/
theorem equal_companion_length (q : Nat → Nat) (L s p u : Nat)
    (hr : Run q L s p) (hb : MaxBlock q L (Companion (base s)) u)
    (hlen : L-2*u=L-2*p) : u=p := by
  have hp := hr.1
  have hu := hb.1
  omega

/-- The source's infinite no-absorption obstruction. It derives each
length loss from the exact actual transition and then uses the already
proved unbounded ordinary width, rather than assuming an overflow supply. -/
theorem no_persistent_without_absorption (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (s p : Nat → Nat)
    (hr : ∀ t, Run (iterPairs q L t).2 (iterPairs q L t).1 (s t) (p t))
    (hs : ∀ t, 1≤s t ∧ s t≤17 ∧ s t≠9)
    (hF : ∀ t, s (t+1)=F (s t))
    (hcomp : ∀ t, clockAt q L t=1 →
      MaxBlock (iterPairs q L t).2 (iterPairs q L t).1 (Companion (base (s t))) (p t)) : False := by
  have hstep : ∀ t, sizeAt q L p (t+1)+clockAt q L t≤sizeAt q L p t := by
    intro t
    obtain ⟨h0,h17,hn⟩ := hs t
    exact no_absorption_step _ _ _ _ _ _ (iterPairs_admissible q L t ha)
      (hr t) h0 h17 hn (hr (t+1)) (hF t) (hcomp t)
  have hpot : ∀ t, sizeAt q L p t+(iterPairs q L t).1≤sizeAt q L p 0+L := by
    intro t
    induction t with
    | zero => simp [iterPairs]
    | succ t ih =>
      have hh := hstep t
      have hw := width_add_carry (iterPairs q L t).2 (iterPairs q L t).1
        (iterPairs_admissible q L t ha)
      change sizeAt q L p (t+1)+nextWidth (iterPairs q L t).2 (iterPairs q L t).1≤_
      rw [hw]
      change sizeAt q L p (t+1)+((iterPairs q L t).1+clockAt q L t)≤_
      omega
  let K := 4*sizeAt q L p 0+1
  have hb := DecimalWidthGrowth.width_lower_bound q L K ha
  have hp := hpot K
  have hnonempty : 0<sizeAt q L p K := by
    have h := (hr K).1
    unfold sizeAt
    omega
  dsimp [K] at hb hp hnonempty
  omega

theorem no_persistent_equal_companion_lengths (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (s p u : Nat → Nat)
    (hr : ∀ t, Run (iterPairs q L t).2 (iterPairs q L t).1 (s t) (p t))
    (hs : ∀ t, 1≤s t ∧ s t≤17 ∧ s t≠9)
    (hF : ∀ t, s (t+1)=F (s t))
    (hcomp : ∀ t, clockAt q L t=1 →
      MaxBlock (iterPairs q L t).2 (iterPairs q L t).1 (Companion (base (s t))) (u t) ∧
        (iterPairs q L t).1-2*u t=sizeAt q L p t) : False := by
  apply no_persistent_without_absorption q L ha s p hr hs hF
  intro t ht
  obtain ⟨hb,hlen⟩ := hcomp t ht
  have he := equal_companion_length _ _ _ _ _ (hr t) hb hlen
  rwa [he] at hb

theorem no_persistent_ordinary_band (n : Nat) (d : Nat → Nat) (L : Nat)
    (hc : Canonical n d L) (s p u : Nat → Nat)
    (hr : ∀ t, Run (iterPairs (columnSum d L) L t).2
      (iterPairs (columnSum d L) L t).1 (s t) (p t))
    (hs : ∀ t, 1≤s t ∧ s t≤17 ∧ s t≠9)
    (hF : ∀ t, s (t+1)=F (s t))
    (hcomp : ∀ t, clockAt (columnSum d L) L t=1 →
      MaxBlock (iterPairs (columnSum d L) L t).2 (iterPairs (columnSum d L) L t).1
        (Companion (base (s t))) (u t) ∧
        (iterPairs (columnSum d L) L t).1-2*u t=sizeAt (columnSum d L) L p t) : False :=
  no_persistent_equal_companion_lengths _ L (NormalizationBridge.canonical_admissible n d L hc)
    s p u hr hs hF hcomp

end PaperCompanionRuns
