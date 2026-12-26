import P196.DigitCarry.Centres.PureProfiles.Classification

namespace PaperPureProfiles

open Agent422BaseDigits

def iterPairs (b : Nat) (q : Nat → Nat) (L : Nat) : Nat → Nat × (Nat → Nat)
  | 0 => (L,q)
  | t+1 => let p:=iterPairs b q L t; (nextWidth b p.2 p.1,nextColumns b p.2 p.1)

def ceilingLog2 (b : Nat) : Nat := Nat.log2 (b-1)+1

theorem ceilingLog2_spec (b : Nat) (hb : 2≤b) :
    b≤2^ceilingLog2 b ∧ ∀ j, j<ceilingLog2 b → 2^j<b := by
  have h := Nat.lt_log2_self (n:=b-1)
  refine ⟨by unfold ceilingLog2; omega,?_⟩
  intro j hj
  have he : j≤Nat.log2 (b-1) := by unfold ceilingLog2 at hj; omega
  have hp := (Nat.le_log2 (show b-1≠0 by omega)).mp he
  omega

theorem pure_congr (b L : Nat) (q r : Nat → Nat) (hp : Pure b L q)
    (he : ∀ i, i<L → r i=q i) : Pure b L r := by
  obtain ⟨c,hc⟩ := hp
  refine ⟨c,admissible_congr b L q r hc.admissible he,hc.positive,hc.low,?_,?_,?_⟩
  · intro i hi; rw [he i hi]; exact hc.values i hi
  · obtain ⟨i,hi,hv⟩ := hc.lowOccurs
    exact ⟨i,hi,by rw [he i hi]; exact hv⟩
  · obtain ⟨i,hi,hv⟩ := hc.highOccurs
    exact ⟨i,hi,by rw [he i hi]; exact hv⟩

theorem iter_representation (b : Nat) (hb : 1<b) (n : Nat) (d q : Nat → Nat)
    (L t : Nat) (hcan : Canonical b n d L)
    (hrep : ∀ i, i<L → q i=columnSum d L i) :
    ∃ e, Canonical b (orbit b hb n t) e (iterPairs b q L t).1 ∧
      ∀ i, i<(iterPairs b q L t).1 →
        (iterPairs b q L t).2 i=columnSum e (iterPairs b q L t).1 i := by
  induction t with
  | zero => exact ⟨d,hcan,hrep⟩
  | succ t ih =>
      obtain ⟨e,he,hr⟩ := ih
      refine ⟨extended b (iterPairs b q L t).2 (iterPairs b q L t).1,?_,?_⟩
      · exact canonical_next b hb (orbit b hb n t) e (iterPairs b q L t).2
          (iterPairs b q L t).1 he hr
      · intro i _; rfl

/-- Every surviving pure-to-pure edge uses the low endpoint and the exact
affine endpoint update. This is a consequence of the full word classification. -/
theorem pure_endpoint_update (b L : Nat) (q : Nat → Nat) (hb : 2≤b)
    (hp : Pure b L q) (hn : Pure b (nextWidth b q L) (nextColumns b q L)) :
    0<q 0 ∧ q 0<b-1 ∧ nextColumns b q L 0=2*q 0+1 := by
  obtain ⟨c,hc⟩ := hp
  obtain ⟨hmod,hshape,_⟩ := (pure_successor_iff b L c q hb hc).mp hn
  have h0 : q 0=c := by simpa [pattern] using hshape 0 hc.admissible.1
  have hout := (pattern_successor b L c q hb hc hmod hshape).2.2 0 hc.admissible.1
  simp only [pattern,Nat.zero_mod,or_true,if_true] at hout
  exact ⟨by rw [h0]; exact hc.positive,by rw [h0]; exact hc.low,by simpa only [h0] using hout⟩

/-- Universal escape by any power-of-two threshold. All endpoint recurrence
facts used in the proof come from actual pure-to-pure transitions. -/
theorem pure_escape_by_power (b L K : Nat) (q : Nat → Nat)
    (hb : 3≤b) (hp : Pure b L q) (hK : b≤2^K) :
    ∃ t, 0<t ∧ t≤K ∧ ¬ Pure b (iterPairs b q L t).1 (iterPairs b q L t).2 := by
  classical
  have hK0 : 0<K := by
    by_cases hz : K=0
    · simp only [hz,Nat.pow_zero] at hK; omega
    · omega
  apply Classical.byContradiction
  intro hn
  have hall : ∀ t, t≤K → Pure b (iterPairs b q L t).1 (iterPairs b q L t).2 := by
    intro t ht
    by_cases hz : t=0
    · simpa only [hz,iterPairs] using hp
    · by_cases hh : Pure b (iterPairs b q L t).1 (iterPairs b q L t).2
      · exact hh
      · exact False.elim (hn ⟨t,by omega,ht,hh⟩)
  let a := fun t => (iterPairs b q L t).2 0
  have hstep : ∀ t, t<K → 0<a t ∧ a t<b-1 ∧ a (t+1)=2*a t+1 := by
    intro t ht
    exact pure_endpoint_update b (iterPairs b q L t).1 (iterPairs b q L t).2
      (by omega) (hall t (by omega)) (hall (t+1) (by omega))
  have hgrowth : ∀ t, t<K → 2^(t+1)≤a t+1 := by
    intro t
    induction t with
    | zero =>
        intro ht
        have h := (hstep 0 ht).1
        simp only [Nat.zero_add,Nat.pow_one]
        omega
    | succ t ih =>
        intro ht
        have hg := ih (by omega)
        have hs := (hstep t (by omega)).2.2
        rw [Nat.pow_succ]
        omega
  have hg := hgrowth (K-1) (by omega)
  have hlo := (hstep (K-1) (by omega)).2.1
  have hi : K-1+1=K := by omega
  rw [hi] at hg
  omega

theorem pure_logarithmic_escape (b L : Nat) (q : Nat → Nat)
    (hb : 3≤b) (hp : Pure b L q) :
    ∃ t, 0<t ∧ t≤ceilingLog2 b ∧
      ¬ Pure b (iterPairs b q L t).1 (iterPairs b q L t).2 :=
  pure_escape_by_power b L (ceilingLog2 b) q hb hp (ceilingLog2_spec b (by omega)).1

/-- The logarithmic bound for an actual positive base-b integer, with the
canonical representation supplied by the unchanged arithmetic bridge. -/
theorem ordinary_logarithmic_escape (b : Nat) (hb : 3≤b) (n : Nat)
    (d : Nat → Nat) (L : Nat) (hcan : Canonical b n d L)
    (hp : Pure b L (columnSum d L)) :
    ∃ t, 0<t ∧ t≤ceilingLog2 b ∧ ∃ e K,
      Canonical b (orbit b (by omega) n t) e K ∧ ¬ Pure b K (columnSum e K) := by
  obtain ⟨t,ht0,htB,ht⟩ := pure_logarithmic_escape b L (columnSum d L) hb hp
  obtain ⟨e,he,hr⟩ := iter_representation b (by omega) n d (columnSum d L) L t hcan
    (fun _ _ => rfl)
  refine ⟨t,ht0,htB,e,(iterPairs b (columnSum d L) L t).1,he,?_⟩
  intro hh
  exact ht (pure_congr b _ (columnSum e _) (iterPairs b (columnSum d L) L t).2 hh hr)

theorem decimal_ceiling : ceilingLog2 10=4 := by
  have hlo : 3≤Nat.log2 9 := (Nat.le_log2 (by decide : 9≠0)).mpr (by decide)
  have hhi : Nat.log2 9<4 := (Nat.log2_lt (by decide : 9≠0)).mpr (by decide)
  change Nat.log2 9+1=4
  omega

end PaperPureProfiles
