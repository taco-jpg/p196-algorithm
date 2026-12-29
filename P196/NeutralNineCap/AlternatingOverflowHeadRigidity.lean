import P196.Foundations.LychrelDigitSums

/-! Necessary leading coefficients for an exact indefinitely alternating
nongrowth/growth schedule. The original finite-row semantics and actual
global carries are retained. The conclusion restricts a proposed cap
witness; it supplies neither such a witness nor entry from196. -/
namespace NeutralNineCap.AlternatingOverflowHeadRigidity

open DecimalDigits FoldedDecimal OverflowCarryNormalization

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem flat_head_bound (L : Nat) (q : Nat→Nat)
    (hAd : Admissible L q) (hflat : carry q L=0) : q 0≤9 := by
  by_cases h : q 0≤9
  · exact h
  · have hg := OverflowNormalizationNine.outer_large_overflow q L hAd (by omega)
    omega

/-- Three consecutive original clock values0,1,0 give the exact
two-step leading recurrence. In particular, a growing neutral head9
would emit10 and contradict the following nongrowth; it is not dropped
silently from the growth case. -/
theorem three_clock_values_give_pair_head_law
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hflat : carry q L=0)
    (hgrow : carry (nextColumns q L) (nextWidth q L)=1)
    (hflatNext : carry
      (nextColumns (nextColumns q L) (nextWidth q L))
      (nextWidth (nextColumns q L) (nextWidth q L))=0) :
    q 0≤9 ∧ carry q (L-1)≤1 ∧
    nextColumns q L 0=2*q 0+carry q (L-1) ∧
    nextColumns (nextColumns q L) (nextWidth q L) 0+9=
      2*q 0+carry q (L-1) := by
  let Q : Nat→Nat := nextColumns q L
  let L1 := nextWidth q L
  let R : Nat→Nat := nextColumns Q L1
  have hgrowQ : carry Q L1=1 := hgrow
  have hQ : Admissible L1 Q :=
    NormalizationBridge.admissible_next q L hAd
  have hR : Admissible (nextWidth Q L1) R :=
    NormalizationBridge.admissible_next Q L1 hQ
  have hsmall := flat_head_bound L q hAd hflat
  have hRsmall : R 0≤9 := flat_head_bound _ R hR hflatNext
  have hb := carry_bounded q L hAd.2.2.1 (L-1) (by omega)
  have hc0 : carry q 0=0 := rfl
  have hc1 : carry q 1=0 := by
    change (q 0+0)/10=0
    omega
  have he := next_column_no_overflow q L 0 hAd.1 hAd.2.2.2.1 hflat
  simp only [Nat.zero_add,Nat.sub_zero,hflat,hc0,hc1,
    Nat.add_zero,Nat.mul_zero] at he
  have hfirst : Q 0=2*q 0+carry q (L-1) := he
  have hg := next_column_overflow_outer Q L1 hQ.1 hgrow
  have hcQ : carry Q 1=Q 0/10 := by
    change (Q 0+0)/10=Q 0/10
    rw [Nat.add_zero]
  rw [hcQ] at hg
  change R 0+10*(Q 0/10)=Q 0+1 at hg
  have hQbound := hQ.2.2.1 0 hQ.1
  have hQlarge : 9≤Q 0 := by
    by_cases h : 9≤Q 0
    · exact h
    · have hf := NormalizationBridge.outer_small_no_overflow Q L1 hQ (by omega)
      omega
  have hQten : 10≤Q 0 := by omega
  have hdiv : Q 0/10=1 := by omega
  rw [hdiv] at hg
  have hpair : R 0+9=2*q 0+carry q (L-1) := by omega
  exact ⟨hsmall,hb,hfirst,hpair⟩

private theorem recurrence_forces_heads
    (u b : Nat→Nat)
    (hpos : ∀ n,0<u n) (hbound : ∀ n,u n≤9) (hbit : ∀ n,b n≤1)
    (hstep : ∀ n,u (n+1)+9=2*u n+b n) :
    ∀ n,(u n=8 ∧ b n=1 ∧ u (n+1)=8) ∨
      (u n=9 ∧ b n=0 ∧ u (n+1)=9) := by
  have noSmall : ∀ v,∀ n,u n=v→v≤7→False := by
    intro v
    refine Nat.strongRecOn v ?_
    intro v ih n he hv
    have hp := hpos (n+1)
    have hb := hbit n
    have hs := hstep n
    have hlt : u (n+1)<v := by omega
    exact ih (u (n+1)) hlt (n+1) rfl (by omega)
  intro n
  have hn := hbound n
  have hb := hbit n
  have hs := hstep n
  have hnext := hbound (n+1)
  have hlo : 8≤u n := by
    by_cases h : 8≤u n
    · exact h
    · exact False.elim (noSmall (u n) n rfl (by omega))
  have hloNext : 8≤u (n+1) := by
    by_cases h : 8≤u (n+1)
    · exact h
    · exact False.elim (noSmall (u (n+1)) (n+1) rfl (by omega))
  by_cases h8 : u n=8
  · exact Or.inl ⟨h8,by omega,by omega⟩
  · exact Or.inr ⟨by omega,by omega,by omega⟩

/-- Along one exact original history, eternal0,1 alternation forces
the same two possible physical leading cycles8↔17 or9↔18.
The carry bit is the actual reverse inlet of each nongrowing row. -/
theorem infinite_alternation_forces_two_head_cycles
    (width : Nat→Nat) (row : Nat→Nat→Nat)
    (hAd : ∀ t,Admissible (width t) (row t))
    (hwidth : ∀ t,width (t+1)=nextWidth (row t) (width t))
    (hrow : ∀ t,row (t+1)=nextColumns (row t) (width t))
    (hflat : ∀ n,carry (row (2*n)) (width (2*n))=0)
    (hgrow : ∀ n,carry (row (2*n+1)) (width (2*n+1))=1) :
    ∀ n,
      (row (2*n) 0=8 ∧ row (2*n+1) 0=17 ∧
        carry (row (2*n)) (width (2*n)-1)=1) ∨
      (row (2*n) 0=9 ∧ row (2*n+1) 0=18 ∧
        carry (row (2*n)) (width (2*n)-1)=0) := by
  let u : Nat→Nat := fun n=>row (2*n) 0
  let b : Nat→Nat := fun n=>carry (row (2*n)) (width (2*n)-1)
  have laws : ∀ n,u n≤9 ∧ b n≤1 ∧
      row (2*n+1) 0=2*u n+b n ∧
      u (n+1)+9=2*u n+b n := by
    intro n
    have hidx : 2*(n+1)=(2*n+1)+1 := by omega
    have hg : carry (nextColumns (row (2*n)) (width (2*n)))
        (nextWidth (row (2*n)) (width (2*n)))=1 := by
      rw [←hrow (2*n),←hwidth (2*n)]
      exact hgrow n
    have hf : carry
        (nextColumns (nextColumns (row (2*n)) (width (2*n)))
          (nextWidth (row (2*n)) (width (2*n))))
        (nextWidth (nextColumns (row (2*n)) (width (2*n)))
          (nextWidth (row (2*n)) (width (2*n))))=0 := by
      rw [←hrow (2*n),←hwidth (2*n),←hrow (2*n+1),←hwidth (2*n+1),←hidx]
      exact hflat (n+1)
    have hl := three_clock_values_give_pair_head_law
      (width (2*n)) (row (2*n)) (hAd (2*n)) (hflat n) hg hf
    rw [←hrow (2*n),←hwidth (2*n),←hrow (2*n+1),←hidx] at hl
    exact hl
  have hrec := recurrence_forces_heads u b
    (fun n=>(hAd (2*n)).2.1) (fun n=>(laws n).1)
    (fun n=>(laws n).2.1) (fun n=>(laws n).2.2.2)
  intro n
  have hf := (laws n).2.2.1
  rcases hrec n with h|h
  · exact Or.inl ⟨h.1,by omega,h.2.1⟩
  · exact Or.inr ⟨h.1,by omega,h.2.1⟩

/-- The canonical exact pair-sum orbit supplies all admissibility and
successor equations. Only its proposed infinite alternating clock is
assumed; this result does not establish that clock for actual196. -/
theorem iterPairs_alternation_forces_two_head_cycles
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hflat : ∀ n,carry (iterPairs q L (2*n)).2 (iterPairs q L (2*n)).1=0)
    (hgrow : ∀ n,carry (iterPairs q L (2*n+1)).2 (iterPairs q L (2*n+1)).1=1) :
    ∀ n,
      ((iterPairs q L (2*n)).2 0=8 ∧ (iterPairs q L (2*n+1)).2 0=17 ∧
        carry (iterPairs q L (2*n)).2 ((iterPairs q L (2*n)).1-1)=1) ∨
      ((iterPairs q L (2*n)).2 0=9 ∧ (iterPairs q L (2*n+1)).2 0=18 ∧
        carry (iterPairs q L (2*n)).2 ((iterPairs q L (2*n)).1-1)=0) := by
  exact infinite_alternation_forces_two_head_cycles
    (fun t=>(iterPairs q L t).1) (fun t=>(iterPairs q L t).2)
    (fun t=>CarryHistory.iterPairs_admissible q L t hAd)
    (fun _=>rfl) (fun _=>rfl) hflat hgrow

#print axioms three_clock_values_give_pair_head_law
#print axioms infinite_alternation_forces_two_head_cycles
#print axioms iterPairs_alternation_forces_two_head_cycles

end NeutralNineCap.AlternatingOverflowHeadRigidity
