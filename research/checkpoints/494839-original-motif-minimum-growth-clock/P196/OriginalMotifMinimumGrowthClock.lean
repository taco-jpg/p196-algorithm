import P196.OriginalMotifPositiveReturn
import P196.SaturatedProfile.WholeWordBridge

/-! SOURCE_ONLY_UNCOMPILED. Equality in the qualified lower-width
potential forces the exact four-clock outer-column cycle, for every
positive period. This is a necessary projection only: the complete caps
are not asserted to have period four. The original map is unchanged. -/
namespace P196.OriginalMotifMinimumGrowthClock
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalWidthGrowth P196.OriginalMotifPositiveReturn
open P196.Agent4.Saturation P196.Agent4.WholeWord

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Exact one-column projection of the original normalization step.
The second argument is the actual carry entering the highest column. -/
def HeadStep (a b : Nat) : Nat × Nat :=
  if a+b<10 then (2*a+b,0) else (a+1-10*(a/10),1)

private theorem finite_tight_head :
    ∀ a ∈ List.range 19, ∀ b ∈ [0,1], 0<a →
    lowerPotential (HeadStep a b).1+1 =
      lowerPotential a+4*(HeadStep a b).2 →
    a≤11 ∧ (HeadStep a b).1≠11 ∧
      ((HeadStep a b).1≤11 → a≤5 ∨ a=10 ∨ a=11) ∧
      (((HeadStep a b).1≤5 ∨ (HeadStep a b).1=10 ∨
          (HeadStep a b).1=11) → a=1 ∨ a=2 ∨ a=5 ∨ a=10 ∨ a=11) ∧
      ((a=1 ∨ a=2 ∨ a=5 ∨ a=10) →
       ((HeadStep a b).1=1 ∨ (HeadStep a b).1=2 ∨
         (HeadStep a b).1=5 ∨ (HeadStep a b).1=10) →
       (a=1 ∧ (HeadStep a b).1=2 ∧ (HeadStep a b).2=0) ∨
       (a=2 ∧ (HeadStep a b).1=5 ∧ (HeadStep a b).2=0) ∨
       (a=5 ∧ (HeadStep a b).1=10 ∧ (HeadStep a b).2=0) ∨
       (a=10 ∧ (HeadStep a b).1=1 ∧ (HeadStep a b).2=1)) := by
  decide

private theorem next_phase (a : Nat → Nat) (p i : Nat)
    (hp : 0<p) (hi : i<p) (hc : a p=a 0) :
    a ((i+1)%p)=a (i+1) := by
  by_cases hn : i+1<p
  · rw [Nat.mod_eq_of_lt hn]
  · have he : i+1=p := by omega
    rw [he,Nat.mod_self,hc]

/-- Every positive tight closed head path has exactly the cycle
1 -> 2 -> 5 -> 10 -> 1. The temporal seam is retained explicitly. -/
theorem tight_closed_head_cycle
    (a b g : Nat → Nat) (p : Nat) (hp : 0<p)
    (ha : ∀ i, i<p → 0<a i ∧ a i≤18)
    (hb : ∀ i, i<p → b i≤1)
    (hs : ∀ i, i<p → HeadStep (a i) (b i)=(a (i+1),g i))
    (ht : ∀ i, i<p →
      lowerPotential (a (i+1))+1=lowerPotential (a i)+4*g i)
    (hc : a p=a 0) :
    ∀ i, i<p →
      (a i=1 ∧ a ((i+1)%p)=2 ∧ g i=0) ∨
      (a i=2 ∧ a ((i+1)%p)=5 ∧ g i=0) ∨
      (a i=5 ∧ a ((i+1)%p)=10 ∧ g i=0) ∨
      (a i=10 ∧ a ((i+1)%p)=1 ∧ g i=1) := by
  have hf : ∀ i, i<p →
      a i≤11 ∧ a (i+1)≠11 ∧
      (a (i+1)≤11 → a i≤5 ∨ a i=10 ∨ a i=11) ∧
      ((a (i+1)≤5 ∨ a (i+1)=10 ∨ a (i+1)=11) →
        a i=1 ∨ a i=2 ∨ a i=5 ∨ a i=10 ∨ a i=11) ∧
      ((a i=1 ∨ a i=2 ∨ a i=5 ∨ a i=10) →
       (a (i+1)=1 ∨ a (i+1)=2 ∨ a (i+1)=5 ∨ a (i+1)=10) →
       (a i=1 ∧ a (i+1)=2 ∧ g i=0) ∨
       (a i=2 ∧ a (i+1)=5 ∧ g i=0) ∨
       (a i=5 ∧ a (i+1)=10 ∧ g i=0) ∨
       (a i=10 ∧ a (i+1)=1 ∧ g i=1)) := by
    intro i hi
    have ham : a i ∈ List.range 19 := by
      simp only [List.mem_range]
      have h := (ha i hi).2
      omega
    have hbm : b i ∈ [0,1] := by
      have h := hb i hi
      simp only [List.mem_cons,List.mem_singleton]
      omega
    have h := finite_tight_head (a i) ham (b i) hbm (ha i hi).1
    rw [hs i hi] at h
    exact h (ht i hi)
  have hn : ∀ i, i<p → (i+1)%p<p :=
    fun i _ => Nat.mod_lt (i+1) hp
  have he : ∀ i, i<p → a ((i+1)%p)=a (i+1) :=
    fun i hi => next_phase a p i hp hi hc
  have hsmall : ∀ i, i<p → a i≤5 ∨ a i=10 ∨ a i=11 := by
    intro i hi
    apply (hf i hi).2.2.1
    have h := (hf ((i+1)%p) (hn i hi)).1
    rw [he i hi] at h
    exact h
  have hstates : ∀ i, i<p → a i=1 ∨ a i=2 ∨ a i=5 ∨ a i=10 ∨ a i=11 := by
    intro i hi
    apply (hf i hi).2.2.2.1
    have h := hsmall ((i+1)%p) (hn i hi)
    rw [he i hi] at h
    exact h
  have hne : ∀ i, i<p → a i≠11 := by
    intro i hi
    let j := if i=0 then p-1 else i-1
    have hj : j<p := by dsimp only [j]; split <;> omega
    have hji : a (j+1)=a i := by
      by_cases hz : i=0
      · have hidx : j+1=p := by dsimp only [j]; rw [if_pos hz]; omega
        rw [hidx,hc,hz]
      · have hidx : j+1=i := by dsimp only [j]; rw [if_neg hz]; omega
        rw [hidx]
    have h := (hf j hj).2.1
    rw [hji] at h
    exact h
  have hfour : ∀ i, i<p → a i=1 ∨ a i=2 ∨ a i=5 ∨ a i=10 := by
    intro i hi
    have h := hstates i hi
    have hnot := hne i hi
    omega
  intro i hi
  have hnext := hfour ((i+1)%p) (hn i hi)
  rw [he i hi] at hnext
  have h := (hf i hi).2.2.2.2 (hfour i hi) hnext
  rw [he i hi]
  exact h

/-- Pointwise equality from a supplied lower-bound telescope.
The budget itself is supplied by the already-qualified original theorem. -/
private theorem lower_edges_tight
    (u g : Nat → Nat) (p : Nat)
    (hs : ∀ i, i<p → u (i+1)+1≤u i+4*g i)
    (hb : ∀ n, n≤p → u n+n≤u 0+4*total g n)
    (he : u p+p=u 0+4*total g p) :
    ∀ i, i<p → u (i+1)+1=u i+4*g i := by
  induction p with
  | zero => intro i hi; omega
  | succ p ih =>
    have hp := hb p (by omega)
    have hl := hs p (by omega)
    have hpre : u p+p=u 0+4*total g p := by
      simp only [total] at he
      omega
    have hlast : u (p+1)+1=u p+4*g p := by
      simp only [total] at he
      omega
    intro i hi
    by_cases hip : i<p
    · exact ih (fun j hj => hs j (by omega))
        (fun n hn => hb n (by omega)) hpre i hip
    · have heq : i=p := by omega
      subst i
      exact hlast

private theorem actual_head_step (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) :
    HeadStep (q 0) (carry q (L-1)) =
      (nextColumns q L 0,carry q L) := by
  have hL := ha.1
  have hs := ha.2.2.2.1 0 hL
  simp only [Nat.sub_zero] at hs
  have hf := carry_bounded q L ha.2.2.1 L (by omega)
  have hidx : L=(L-1)+1 := by omega
  have hlast : carry q L=(q 0+carry q (L-1))/10 := by
    calc
      carry q L=carry q ((L-1)+1) := congrArg (carry q) hidx
      _=(q (L-1)+carry q (L-1))/10 := rfl
      _=(q 0+carry q (L-1))/10 := by rw [←hs]
  by_cases hg : carry q L=0
  · have hsmall : q 0+carry q (L-1)<10 := by omega
    have hfirst : carry q 1=0 := by simp only [carry]; omega
    have he := next_column_no_overflow q L 0 hL ha.2.2.2.1 hg
    simp only [Nat.zero_add,Nat.sub_zero,carry,hg,hfirst] at he
    unfold HeadStep
    rw [if_pos hsmall]
    apply Prod.ext <;> dsimp only <;> omega
  · have hlarge : ¬ q 0+carry q (L-1)<10 := by omega
    have hc : carry q L=1 := by omega
    have he := next_column_overflow_outer q L hL hc
    have hfirst : carry q 1=q 0/10 := by simp [carry]
    rw [hfirst] at he
    unfold HeadStep
    rw [if_neg hlarge]
    apply Prod.ext <;> dsimp only <;> omega

/-- Equality p=4*widthGain on a positive actual returned outer column
forces the four-state head clock, with its actual overflow at every phase.
No cap periodicity, scalar middle, or palindrome avoidance is concluded. -/
theorem actual_minimum_width_head_cycle
    (q : Nat → Nat) (L p : Nat) (hp : 0<p)
    (ha : Admissible L q)
    (hr : (iterPairs q L p).2 0=q 0)
    (hw : p+4*L=4*(iterPairs q L p).1) :
    let a := fun t => (iterPairs q L t).2 0
    ∀ i, i<p →
      (a i=1 ∧ a ((i+1)%p)=2 ∧ overflowAt q L i=0) ∨
      (a i=2 ∧ a ((i+1)%p)=5 ∧ overflowAt q L i=0) ∨
      (a i=5 ∧ a ((i+1)%p)=10 ∧ overflowAt q L i=0) ∨
      (a i=10 ∧ a ((i+1)%p)=1 ∧ overflowAt q L i=1) := by
  let a := fun t => (iterPairs q L t).2 0
  let b := fun t => carry (iterPairs q L t).2 ((iterPairs q L t).1-1)
  let w := fun t => (iterPairs q L t).1
  let g := overflowAt q L
  have hc : a p=a 0 := hr
  have hvalid : ∀ t, Admissible (w t) (iterPairs q L t).2 :=
    fun t => CarryHistory.iterPairs_admissible q L t ha
  have hab : ∀ i, i<p → 0<a i ∧ a i≤18 := by
    intro i _
    exact ⟨(hvalid i).2.1,(hvalid i).2.2.1 0 (hvalid i).1⟩
  have hbb : ∀ i, i<p → b i≤1 := by
    intro i _
    exact carry_bounded _ _ (hvalid i).2.2.1 _ (by omega)
  have hstep : ∀ i, i<p → HeadStep (a i) (b i)=(a (i+1),g i) := by
    intro i _
    exact actual_head_step (iterPairs q L i).2 (w i) (hvalid i)
  have hwidth : ∀ n, w n=L+total g n :=
    fun n => actual_width_overflow_identity q L n ha
  have hs : ∀ i, i<p →
      lowerPotential (a (i+1))+1≤lowerPotential (a i)+4*g i := by
    intro i _
    have h := lower_potential_step (iterPairs q L i).2 (w i) (hvalid i)
    change lowerPotential (a (i+1))+1+4*w i≤
      lowerPotential (a i)+4*w (i+1) at h
    rw [hwidth i,hwidth (i+1)] at h
    simp only [total] at h
    omega
  have hb : ∀ n, n≤p →
      lowerPotential (a n)+n≤lowerPotential (a 0)+4*total g n := by
    intro n _
    have h := iterPairs_lower_potential q L n ha
    change lowerPotential (a n)+n+4*L≤lowerPotential (a 0)+4*w n at h
    rw [hwidth n] at h
    omega
  have he : lowerPotential (a p)+p=lowerPotential (a 0)+4*total g p := by
    have hpw := hwidth p
    change p+4*L=4*w p at hw
    rw [hc]
    omega
  have ht := lower_edges_tight (fun i => lowerPotential (a i)) g p hs hb he
  exact tight_closed_head_cycle a b g p hp hab hbb hstep ht hc

#print axioms HeadStep
#print axioms tight_closed_head_cycle
#print axioms actual_minimum_width_head_cycle
end P196.OriginalMotifMinimumGrowthClock
