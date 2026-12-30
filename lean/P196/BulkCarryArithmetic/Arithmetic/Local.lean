import P196.BulkCarryArithmetic.Arithmetic.Scalar

/-! Actual finite-word carry and reflection bridge. Only the displayed local
run is required to be nonneutral; other columns may be neutral. -/

namespace PaperBulkArithmetic

open Agent422BaseDigits PaperPureProfiles

def ConstantRun (q : Nat → Nat) (lo hi s : Nat) : Prop :=
  ∀ i, lo≤i → i<hi → q i=s

theorem local_reset (b L : Nat) (q : Nat → Nat) (hb : 2≤b)
    (ha : Admissible b L q) (i s : Nat) (hi : i<L) (hq : q i=s)
    (hn : s≠b-1) : carry b q (i+1)=(if s<b-1 then 0 else 1) := by
  have hc := carry_bounded b (by omega) q L ha.2.2.1 i (by omega)
  have hs : s≤modulus b := by simpa [hq,modulus] using ha.2.2.1 i hi
  change (q i+carry b q i)/b=_
  rw [hq]
  split
  · exact (low_column b s _ hb (by assumption) hc).1
  · exact (high_column b s _ hb (by omega) hs hc).1

theorem saturated_output (b L : Nat) (q : Nat → Nat) (hb : 2≤b)
    (ha : Admissible b L q) (i s : Nat) (hi : 0<i) (hiL : i<L)
    (hp : q (i-1)=s) (hq : q i=s) (hn : s≠b-1) :
    output b q i=(if s<b-1 then s else s-(b-1)) := by
  have hc := local_reset b L q hb ha (i-1) s (by omega) hp hn
  rw [show i-1+1=i by omega] at hc
  unfold output
  rw [hq,hc]
  split
  · exact steady_low b s hb (by assumption)
  · exact steady_high b s hb (by omega)
      (by simpa [hq,modulus] using ha.2.2.1 i hiL)

theorem no_overflow_bulk (b L : Nat) (q : Nat → Nat) (hb : 2≤b)
    (ha : Admissible b L q) (hz : carry b q L=0) (i s : Nat)
    (hi : 0<i) (hiL : i+1<L) (hp : q (i-1)=s) (hq : q i=s)
    (hnxt : q (i+1)=s) (hn : s≠b-1) : nextColumns b q L i=phase b s := by
  let j := L-1-i
  have hj : 0<j ∧ j<L := by dsimp [j]; omega
  have hqj : q j=s := by
    rw [←ha.2.2.2.1 i (by omega)]
    exact hq
  have hpj : q (j-1)=s := by
    have hs := ha.2.2.2.1 (i+1) hiL
    have he : j-1=L-1-(i+1) := by dsimp [j]; omega
    rw [he,←hs]
    exact hnxt
  have h1 := saturated_output b L q hb ha i s hi (by omega) hp hq hn
  have h2 := saturated_output b L q hb ha j s hj.1 hj.2 hpj hqj hn
  have he : nextColumns b q L i=output b q i+output b q j := by
    simp only [nextColumns,columnSum,reflected,nextWidth,hz,Nat.add_zero,extended,
      show i<L by omega,show L-1-i<L by omega,if_true]
    rfl
  rw [he,h1,h2]
  unfold phase
  split <;> omega

theorem overflow_bulk (b L : Nat) (q : Nat → Nat) (hb : 2≤b)
    (ha : Admissible b L q) (ho : carry b q L=1) (i s : Nat)
    (hi : 0<i) (hiL : i<L) (hp : q (i-1)=s) (hq : q i=s)
    (hn : s≠b-1) : nextColumns b q L i=phase b s := by
  let j := L-i
  have hj : 0<j ∧ j<L := by dsimp [j]; omega
  have hqj : q j=s := by
    have hs := ha.2.2.2.1 (i-1) (by omega)
    have he : j=L-1-(i-1) := by dsimp [j]; omega
    rw [he,←hs]
    exact hp
  have hpj : q (j-1)=s := by
    have hs := ha.2.2.2.1 i hiL
    have he : j-1=L-1-i := by dsimp [j]; omega
    rw [he,←hs]
    exact hq
  have h1 := saturated_output b L q hb ha i s hi hiL hp hq hn
  have h2 := saturated_output b L q hb ha j s hj.1 hj.2 hpj hqj hn
  have he : nextColumns b q L i=output b q i+output b q j := by
    simp only [nextColumns,columnSum,reflected,nextWidth,ho,Nat.add_sub_cancel,
      extended,hiL,show L-i<L by omega,if_true]
    rfl
  rw [he,h1,h2]
  unfold phase
  split <;> omega

theorem neutral_run_carry (b L : Nat) (q : Nat → Nat) (hb : 2≤b)
    (ha : Admissible b L q) (lo hi : Nat) (hhi : hi≤L)
    (hr : ConstantRun q lo hi (b-1)) (i : Nat) (hlo : lo≤i) (hii : i≤hi) :
    carry b q i=carry b q lo := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
      by_cases he : i=lo
      · rw [he]
      · have hp : lo≤i-1 ∧ i-1<hi := by omega
        have hc := carry_bounded b (by omega) q L ha.2.2.1 (i-1) (by omega)
        have hn := (neutral_column b (carry b q (i-1)) hb hc).1
        have hh := ih (i-1) (by omega) hp.1 (by omega)
        have hi' : i=(i-1)+1 := by omega
        rw [hi',carry,hr (i-1) hp.1 hp.2,hn,hh]

theorem neutral_run_output (b L : Nat) (q : Nat → Nat) (hb : 2≤b)
    (ha : Admissible b L q) (lo hi : Nat) (hhi : hi≤L)
    (hr : ConstantRun q lo hi (b-1)) (i : Nat) (hlo : lo≤i) (hii : i<hi) :
    output b q i=(if carry b q lo=0 then b-1 else 0) := by
  have hc := carry_bounded b (by omega) q L ha.2.2.1 lo (by omega)
  unfold output
  rw [hr i hlo hii,neutral_run_carry b L q hb ha lo hi hhi hr i hlo (by omega)]
  exact (neutral_column b _ hb hc).2

theorem mirror_run (b L : Nat) (q : Nat → Nat) (ha : Admissible b L q)
    (lo hi s : Nat) (hhi : hi≤L) (hr : ConstantRun q lo hi s) :
    ConstantRun q (L-hi) (L-lo) s := by
  intro i hlo hii
  have hiL : i<L := by omega
  rw [ha.2.2.2.1 i hiL]
  exact hr (L-1-i) (by omega) (by omega)

/-- A single boundary position at each end suffices in both actual width cases.
This also includes neutral input runs and derives their selected output. -/
theorem constant_run_step (b L : Nat) (q : Nat → Nat) (hb : 2≤b)
    (ha : Admissible b L q) (lo hi s : Nat) (hspan : lo+2<hi) (hhi : hi≤L)
    (hr : ConstantRun q lo hi s) :
    ∃ t, BulkStep b s t ∧ ConstantRun (nextColumns b q L) (lo+1) (hi-1) t := by
  have hs : s≤modulus b := by
    simpa [hr lo (by omega) (by omega),modulus] using ha.2.2.1 lo (by omega)
  have hc := carry_bounded b (by omega) q L ha.2.2.1 L (by omega)
  by_cases hn : s=b-1
  · subst s
    let a := if carry b q lo=0 then b-1 else 0
    let c := if carry b q (L-hi)=0 then b-1 else 0
    have hm := mirror_run b L q ha lo hi (b-1) hhi hr
    refine ⟨a+c,⟨hs,?_⟩,?_⟩
    · simp only [if_pos rfl]
      dsimp [a,c]
      unfold Closed modulus
      split <;> split <;> omega
    · intro i hlo hii
      have hiL : i<L := by omega
      have h1 := neutral_run_output b L q hb ha lo hi hhi hr i (by omega) (by omega)
      have hf (j : Nat) (hlj : L-hi≤j) (hjj : j<L-lo) : output b q j=c :=
        neutral_run_output b L q hb ha (L-hi) (L-lo) (by omega) hm j hlj hjj
      by_cases hz : carry b q L=0
      · have hj : L-1-i<L := by omega
        have h2 := hf (L-1-i) (by omega) (by omega)
        simp only [nextColumns,columnSum,reflected,nextWidth,hz,Nat.add_zero,
          extended,hiL,hj,if_true,h1,h2]
        rfl
      · have ho : carry b q L=1 := by omega
        have hj : L-i<L := by omega
        have h2 := hf (L-i) (by omega) (by omega)
        simp only [nextColumns,columnSum,reflected,nextWidth,ho,Nat.add_sub_cancel,
          extended,hiL,hj,if_true,h1,h2]
        rfl
  · refine ⟨phase b s,⟨hs,by simp [hn]⟩,?_⟩
    intro i hlo hii
    by_cases hz : carry b q L=0
    · exact no_overflow_bulk b L q hb ha hz i s (by omega) (by omega)
        (hr (i-1) (by omega) (by omega)) (hr i (by omega) (by omega))
        (hr (i+1) (by omega) (by omega)) hn
    · exact overflow_bulk b L q hb ha (by omega) i s (by omega) (by omega)
        (hr (i-1) (by omega) (by omega)) (hr i (by omega) (by omega)) hn

theorem constant_run_step_value (b L : Nat) (q : Nat → Nat) (hb : 2≤b)
    (ha : Admissible b L q) (lo hi s : Nat) (hspan : lo+2<hi) (hhi : hi≤L)
    (hr : ConstantRun q lo hi s) :
    BulkStep b s (nextColumns b q L (lo+1)) ∧
      ConstantRun (nextColumns b q L) (lo+1) (hi-1) (nextColumns b q L (lo+1)) := by
  obtain ⟨t,ht,hr'⟩ := constant_run_step b L q hb ha lo hi s hspan hhi hr
  have he := hr' (lo+1) (by omega) (by omega)
  rw [he]
  exact ⟨ht,hr'⟩

end PaperBulkArithmetic

#print axioms PaperBulkArithmetic.no_overflow_bulk
#print axioms PaperBulkArithmetic.overflow_bulk
#print axioms PaperBulkArithmetic.constant_run_step
