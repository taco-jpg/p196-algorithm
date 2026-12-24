import P196.DigitCarry.Centres.PureProfiles.Escape

namespace PaperPureProfiles

open Agent422BaseDigits

def affine (c t : Nat) : Nat := 2^t*(c+1)-1

theorem affine_plus_one (c t : Nat) : affine c t+1=2^t*(c+1) := by
  have hp := Nat.mul_pos (Nat.pow_pos (by decide : 0<2) : 0<2^t) (by omega : 0<c+1)
  unfold affine
  omega

theorem affine_zero (c : Nat) : affine c 0=c := by simp [affine]

theorem affine_step (c t : Nat) : affine c (t+1)=2*affine c t+1 := by
  have h0 := affine_plus_one c t
  have h1 := affine_plus_one c (t+1)
  have hmul : 2^(t+1)*(c+1)=2*(2^t*(c+1)) := by
    rw [Nat.pow_succ]
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  rw [hmul] at h1
  omega

theorem pureWith_of_low_pattern (b L c : Nat) (q : Nat → Nat)
    (hL : 0<L) (hmod : L%4=0) (hc : 0<c) (hclow : c<b-1)
    (hshape : ∀ i, i<L → q i=pattern c (2*(b-1)-c) i) : PureWith b L q c := by
  obtain ⟨a,ha⟩ := pure_of_pattern b L c q hL hmod hc (by omega) (by omega) hshape
  have h0 : q 0=c := by simpa [pattern] using hshape 0 hL
  have hv := ha.values 0 hL
  have hl := ha.low
  have he : a=c := by omega
  simpa only [he] using ha

/-- The closed affine word is proved by actual normalization at each phase;
the supplied threshold only says when the formula's endpoint remains low. -/
theorem pattern_prefix (b L c k : Nat) (q : Nat → Nat)
    (hb : 2≤b) (hp : PureWith b L q c) (hmod : L%4=0)
    (hshape : ∀ i, i<L → q i=pattern c (2*(b-1)-c) i)
    (hbefore : ∀ t, t<k → affine c t<b-1) :
    ∀ t, t≤k → (iterPairs b q L t).1=L ∧
      (∀ i, i<L → (iterPairs b q L t).2 i=pattern (affine c t) (2*(b-1)-affine c t) i) ∧
      0<affine c t ∧ affine c t<2*(b-1) := by
  intro t
  induction t with
  | zero =>
      intro _
      simp only [iterPairs,affine_zero]
      exact ⟨True.intro,hshape,hp.positive,by have := hp.low; omega⟩
  | succ t ih =>
      intro ht
      obtain ⟨hw,hs,hpos,htop⟩ := ih (by omega)
      have hlo := hbefore t (by omega)
      have hp' := pureWith_of_low_pattern b L (affine c t) (iterPairs b q L t).2
        hp.admissible.1 hmod hpos hlo hs
      obtain ⟨_,hnw,hns⟩ := pattern_successor b L (affine c t) (iterPairs b q L t).2
        hb hp' hmod hs
      refine ⟨?_,?_,?_,?_⟩
      · change nextWidth b (iterPairs b q L t).2 (iterPairs b q L t).1=L
        rw [hw]
        exact hnw
      · intro i hi
        change nextColumns b (iterPairs b q L t).2 (iterPairs b q L t).1 i=_
        rw [hw,affine_step]
        exact hns i hi
      · rw [affine_step]; omega
      · rw [affine_step]; omega

def FirstExit (b : Nat) (q : Nat → Nat) (L E : Nat) : Prop :=
  (∀ t, t<E → Pure b (iterPairs b q L t).1 (iterPairs b q L t).2) ∧
    ¬ Pure b (iterPairs b q L E).1 (iterPairs b q L E).2

/-- Exact first exit time, including equality at the neutral threshold. -/
theorem first_exit_formula (b L c k : Nat) (q : Nat → Nat)
    (hb : 2≤b) (hp : PureWith b L q c) (hmod : L%4=0)
    (hshape : ∀ i, i<L → q i=pattern c (2*(b-1)-c) i)
    (_hk : 0<k) (hbefore : ∀ t, t<k → 2^t*(c+1)<b) (hcut : b≤2^k*(c+1)) :
    FirstExit b q L (if 2^k*(c+1)=b then k else k+1) := by
  have hbefore' : ∀ t, t<k → affine c t<b-1 := by
    intro t ht
    have h := hbefore t ht
    have he := affine_plus_one c t
    omega
  have hprefix := pattern_prefix b L c k q hb hp hmod hshape hbefore'
  have he := affine_plus_one c k
  obtain ⟨hw,hs,hpos,htop⟩ := hprefix k (Nat.le_refl k)
  have hpast : ∀ t, t<k → Pure b (iterPairs b q L t).1 (iterPairs b q L t).2 := by
    intro t ht
    obtain ⟨hwt,hst,hpt,_⟩ := hprefix t (by omega)
    rw [hwt]
    exact ⟨affine c t,pureWith_of_low_pattern b L (affine c t) (iterPairs b q L t).2
      hp.admissible.1 hmod hpt (hbefore' t ht) hst⟩
  by_cases heq : 2^k*(c+1)=b
  · simp only [heq,if_true,FirstExit]
    refine ⟨hpast,?_⟩
    rw [hw]
    intro hn
    obtain ⟨a,ha⟩ := hn
    have hn0 := pure_nonneutral b L a (iterPairs b q L k).2 ha 0 hp.admissible.1
    have hs0 := hs 0 hp.admissible.1
    have haff : affine c k=b-1 := by omega
    simp only [haff,pattern,Nat.zero_mod,or_true,if_true] at hs0
    exact hn0 hs0
  · simp only [heq,if_false,FirstExit]
    have hhigh : b-1<affine c k := by omega
    have hpk : Pure b L (iterPairs b q L k).2 :=
      pure_of_pattern b L (affine c k) (iterPairs b q L k).2 hp.admissible.1 hmod
        hpos htop (by omega) hs
    refine ⟨?_,?_⟩
    · intro t ht
      by_cases he : t=k
      · simpa only [he,hw] using hpk
      · exact hpast t (by omega)
    · obtain ⟨a,ha⟩ := hpk
      have h0 : (iterPairs b q L k).2 0=affine c k := by
        simpa [pattern] using hs 0 hp.admissible.1
      have ho : carry b (iterPairs b q L k).2 L=1 := by
        rw [final_carry b L (iterPairs b q L k).2 hb ha.admissible
          (pure_nonneutral b L a (iterPairs b q L k).2 ha)]
        simp only [highBit,h0,show b≤affine c k by omega,if_true]
      change ¬ Pure b (nextWidth b (iterPairs b q L k).2 (iterPairs b q L k).1)
        (nextColumns b (iterPairs b q L k).2 (iterPairs b q L k).1)
      rw [hw]
      exact pure_overflow_exits b L a (iterPairs b q L k).2 hb ha ho

end PaperPureProfiles
