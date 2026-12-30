import P196.DigitCarry.Centres.PureProfiles.Pattern

namespace PaperPureProfiles

open Agent422BaseDigits

private theorem first_value (q : Nat → Nat) (L v : Nat)
    (hex : ∃ j, j<L ∧ q j=v) :
    ∃ j, j<L ∧ q j=v ∧ ∀ i, i<j → q i≠v := by
  classical
  have h : ∀ j, j<L → q j=v → ∃ k, k<L ∧ q k=v ∧ ∀ i, i<k → q i≠v := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
        intro hj hv
        by_cases he : ∃ i, i<j ∧ q i=v
        · obtain ⟨i,hi,hiv⟩ := he
          exact ih i hi (by omega) hiv
        · refine ⟨j,hj,hv,?_⟩
          intro i hi hh
          exact he ⟨i,hi,hh⟩
  obtain ⟨j,hj,hv⟩ := hex
  exact h j hj hv

theorem complementary_overflow_interface (b L c : Nat) (q : Nat → Nat)
    (hb : 2≤b) (hp : PureWith b L q c) (ho : carry b q L=1)
    (i : Nat) (hi : 0<i) (hiL : i<L) (hne : q i≠q (i-1)) :
    nextColumns b q L i=b-1 := by
  rw [overflow_interior b L q hb hp.admissible (pure_nonneutral b L c q hp) ho i hi hiL]
  have hc := hp.low
  rcases hp.values i hiL with hlo | hhi
  · rcases hp.values (i-1) (by omega) with hlo' | hhi'
    · exact False.elim (hne (hlo.trans hlo'.symm))
    · have hlbit := pure_low_bit b L c q hp i hlo
      have hhbit := pure_high_bit b L c q hp (i-1) hhi'
      simp only [reduced,hlbit,hhbit,hlo,hhi',Nat.mul_zero,Nat.mul_one,Nat.sub_zero]
      omega
  · rcases hp.values (i-1) (by omega) with hlo' | hhi'
    · have hhbit := pure_high_bit b L c q hp i hhi
      have hlbit := pure_low_bit b L c q hp (i-1) hlo'
      simp only [reduced,hlbit,hhbit,hhi,hlo',Nat.mul_zero,Nat.mul_one,Nat.sub_zero]
      omega
    · exact False.elim (hne (hhi.trans hhi'.symm))

theorem pure_overflow_exits (b L c : Nat) (q : Nat → Nat)
    (hb : 2≤b) (hp : PureWith b L q c) (ho : carry b q L=1) :
    ¬ Pure b (nextWidth b q L) (nextColumns b q L) := by
  intro hnext
  obtain ⟨j,hj,hjc,hfirst⟩ := first_value q L c hp.lowOccurs
  have hc := hp.low
  have hbit0 : highBit b q 0=1 := by
    rw [←final_carry b L q hb hp.admissible (pure_nonneutral b L c q hp),ho]
  have hjpos : 0<j := by
    by_cases hz : j=0
    · have h := pure_low_bit b L c q hp j hjc
      rw [hz] at h
      omega
    · omega
  have hprev : q (j-1)=2*(b-1)-c := by
    have hv := hp.values (j-1) (by omega)
    have hn := hfirst (j-1) (by omega)
    omega
  have hne : q j≠q (j-1) := by omega
  have hneutral := complementary_overflow_interface b L c q hb hp ho j hjpos hj hne
  obtain ⟨c',hp'⟩ := hnext
  have hn := pure_nonneutral b (nextWidth b q L) c' (nextColumns b q L) hp'
  exact hn j (by unfold nextWidth; omega) hneutral

theorem first_high_odd_output (b L c : Nat) (q : Nat → Nat)
    (hb : 2≤b) (hp : PureWith b L q c) (hz : carry b q L=0) :
    ∃ i, i<L ∧ nextColumns b q L i=2*c+1 := by
  obtain ⟨j,hj,hjh,hfirst⟩ := first_value q L (2*(b-1)-c) hp.highOccurs
  have hc := hp.low
  have hbit0 : highBit b q 0=0 := by
    rw [←final_carry b L q hb hp.admissible (pure_nonneutral b L c q hp),hz]
  have hjpos : 0<j := by
    by_cases he : j=0
    · have h := pure_high_bit b L c q hp j hjh
      rw [he] at h
      omega
    · omega
  have hlow : ∀ i, i<j → q i=c := by
    intro i hi
    have hv := hp.values i (by omega)
    have hn := hfirst i hi
    omega
  have hpv := hlow (j-1) (by omega)
  have hprevbit := pure_low_bit b L c q hp (j-1) hpv
  have hbefore : beforeBit b q (j-1)=0 := by
    unfold beforeBit
    split
    · rfl
    · exact pure_low_bit b L c q hp (j-1-1) (hlow _ (by omega))
  have hafter : afterBit b q L (j-1)=1 := by
    have he : j-1+1=j := by omega
    simp only [afterBit,he,hj,if_true]
    exact pure_high_bit b L c q hp j hjh
  have he := no_overflow_refolding b L q hb hp.admissible
    (pure_nonneutral b L c q hp) hz (j-1) (by omega)
  rw [hpv,hprevbit,hbefore,hafter] at he
  exact ⟨j-1,by omega,by simpa using he⟩

private theorem before_bound (b : Nat) (q : Nat → Nat) (i : Nat) : beforeBit b q i≤1 := by
  unfold beforeBit
  split
  · omega
  · exact highBit_bound b q (i-1)

private theorem after_bound (b : Nat) (q : Nat → Nat) (L i : Nat) : afterBit b q L i≤1 := by
  unfold afterBit
  split
  · exact highBit_bound b q (i+1)
  · omega

/-- Necessity in REPORT_202 §2: a pure successor forces the complete 0110
word, including the right boundary and the neutral-value exception. -/
theorem pure_successor_necessary (b L c : Nat) (q : Nat → Nat)
    (hb : 2≤b) (hp : PureWith b L q c)
    (hnext : Pure b (nextWidth b q L) (nextColumns b q L)) :
    carry b q L=0 ∧ L%4=0 ∧
      (∀ i, i<L → q i=pattern c (2*(b-1)-c) i) ∧ 2*c+1≠b-1 := by
  have ha := hp.admissible
  have hnc := pure_nonneutral b L c q hp
  have hc := carry_bounded b (by omega) q L ha.2.2.1 L (Nat.le_refl L)
  have hz : carry b q L=0 := by
    by_cases hz : carry b q L=0
    · exact hz
    · exact False.elim (pure_overflow_exits b L c q hb hp (by omega) hnext)
  have hw : nextWidth b q L=L := by simp [nextWidth,hz]
  obtain ⟨j,hj,hjodd⟩ := first_high_odd_output b L c q hb hp hz
  rw [hw] at hnext
  obtain ⟨c',hp'⟩ := hnext
  have hc' := hp'.low
  have hodd0 : c'%2=1 := by
    have hv := hp'.values j hj
    omega
  have hodd : ∀ i, i<L → nextColumns b q L i % 2=1 := by
    intro i hi
    have hv := hp'.values i hi
    omega
  have hneutral : 2*c+1≠b-1 := by
    have hn := pure_nonneutral b L c' (nextColumns b q L) hp' j hj
    omega
  have hneighbor : ∀ i, i<L → beforeBit b q i+afterBit b q L i=1 := by
    intro i hi
    have he := no_overflow_refolding b L q hb ha hnc hz i hi
    have ho := hodd i hi
    have hpv := before_bound b q i
    have hnv := after_bound b q L i
    have hbound : b*highBit b q i≤q i := by
      unfold highBit
      split <;> simp only [Nat.mul_one,Nat.mul_zero] <;> omega
    omega
  let x := fun k => if k<L then highBit b q k else 0
  have hbit0 : highBit b q 0=0 := by rw [←final_carry b L q hb ha hnc,hz]
  have hx0 : x 0=0 := by simp only [x,ha.1,if_true,hbit0]
  have hn0 := hneighbor 0 ha.1
  simp only [beforeBit,if_true,Nat.zero_add,afterBit,Nat.zero_add] at hn0
  have hL2 : 1<L := by
    by_cases h : 1<L
    · exact h
    · simp only [h,if_false] at hn0
      omega
  have hx1 : x 1=1 := by simpa only [x,hL2,if_true] using hn0
  have hnx : ∀ i, 0<i → i<L → x (i-1)+x (i+1)=1 := by
    intro i hi hiL
    have he := hneighbor i hiL
    simpa only [beforeBit,show i≠0 by omega,if_false,afterBit,x,
      show i-1<L by omega,if_true] using he
  have hpat := bits_from_neighbors L x hx0 hx1 hnx
  have hend : patternBit L=0 := by
    have h := hpat L (Nat.le_refl L)
    simpa only [x,Nat.lt_irrefl,if_false] using h.symm
  have hend' : patternBit (L-1)=0 := by
    have h := hpat (L-1) (by omega)
    have hs := highBit_symmetric b L q ha 0 ha.1
    simp only [Nat.sub_zero,hbit0] at hs
    simpa only [x,show L-1<L by have := ha.1; omega,if_true,←hs] using h.symm
  refine ⟨hz,zero_ending_pattern_length L ha.1 hend hend',?_,hneutral⟩
  · intro i hi
    have hbi : highBit b q i=patternBit i := by
      simpa only [x,hi,if_true] using hpat i (by omega)
    rcases hp.values i hi with hlo | hhi
    · have hbit := pure_low_bit b L c q hp i hlo
      rw [hbit] at hbi
      unfold patternBit at hbi
      unfold pattern
      split <;> split at hbi <;> first | exact hlo | omega
    · have hbit := pure_high_bit b L c q hp i hhi
      rw [hbit] at hbi
      unfold patternBit at hbi
      unfold pattern
      split <;> split at hbi <;> first | exact hhi | omega

end PaperPureProfiles
