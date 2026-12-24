import P196.Periodic.Bulk.BulkArithmetic.Ordinary
import P196.Bands.Complementary.LocalPhaseArithmetic.BulkPhase

/-! Exact finite base comparisons from REPORT_202 §4 and REPORT_212 §3.
The finite checks determine primitive arithmetic periods, then the general
theorems give all-time returns; no finite integer-orbit inference is made. -/

namespace PaperBulkArithmetic

def OrderData (d p q : Nat) : Prop :=
  0<p ∧ 0<q ∧ 2^p%d=1 ∧ (2^q%d=1 ∨ 2^q%d=d-1) ∧
    (∀ m : Fin p, 0<m.val → 2^m.val%d≠1) ∧
    (∀ m : Fin q, 0<m.val → ¬(2^m.val%d=1 ∨ 2^m.val%d=d-1))

theorem orders_of_data (d p q : Nat) (hd : 1<d) (ho : d%2=1) (h : OrderData d p q) :
    orderTwo d=p ∧ pairOrderTwo d=q := by
  have hl := orderTwo_spec d hd ho
  have hp := pairOrderTwo_spec d hd ho
  have hlb := hl.2.2 p h.1 h.2.2.1
  have hpb := hp.2.2 q h.2.1 h.2.2.2.1
  constructor
  · by_cases he : orderTwo d=p
    · exact he
    · exact False.elim (h.2.2.2.2.1 ⟨orderTwo d,by omega⟩ hl.1 hl.2.1)
  · by_cases he : pairOrderTwo d=q
    · exact he
    · exact False.elim (h.2.2.2.2.2 ⟨pairOrderTwo d,by omega⟩ hp.1 hp.2.1)

theorem orders_three : orderTwo 3=2 ∧ pairOrderTwo 3=1 :=
  orders_of_data 3 2 1 (by decide) (by decide) (by unfold OrderData; decide +kernel)
theorem orders_five : orderTwo 5=4 ∧ pairOrderTwo 5=2 :=
  orders_of_data 5 4 2 (by decide) (by decide) (by unfold OrderData; decide +kernel)
theorem orders_nine : orderTwo 9=6 ∧ pairOrderTwo 9=3 :=
  orders_of_data 9 6 3 (by decide) (by decide) (by unfold OrderData; decide +kernel)
theorem orders_nineteen : orderTwo 19=18 ∧ pairOrderTwo 19=9 :=
  orders_of_data 19 18 9 (by decide) (by decide) (by unfold OrderData; decide +kernel)
theorem orders_twentyfive : orderTwo 25=20 ∧ pairOrderTwo 25=10 :=
  orders_of_data 25 20 10 (by decide) (by decide) (by unfold OrderData; decide +kernel)

theorem recurrent_iff_mod (b s v u : Nat) (hb : 2≤b)
    (hM : modulus b=2^v*u) (hu : u%2=1) :
    (Interior b s ∧ Periodic b s) ↔ 0<s ∧ s<modulus b ∧ s≠b-1 ∧ s%(2^v)=0 := by
  constructor
  · rintro ⟨hs,hp⟩
    exact ⟨hs.1,hs.2.1,hs.2.2,Nat.mod_eq_zero_of_dvd ((periodic_iff_two_part b s v u hb hs hM hu).mp hp)⟩
  · rintro ⟨hp,hl,hn,hm⟩
    have hs : Interior b s := ⟨hp,hl,hn⟩
    exact ⟨hs,(periodic_iff_two_part b s v u hb hs hM hu).mpr (Nat.dvd_of_mod_eq_zero hm)⟩

theorem decimal_recurrent_values (s : Nat) :
    (Interior 10 s ∧ Periodic 10 s) ↔ s∈[2,4,6,8,10,12,14,16] := by
  rw [recurrent_iff_mod 10 s 1 9 (by omega) (by decide) (by decide)]
  simp only [List.mem_cons,List.mem_nil_iff,or_false]
  change (0<s ∧ s<18 ∧ s≠9 ∧ s%2=0) ↔ _
  omega

theorem base11_recurrent_values (s : Nat) :
    (Interior 11 s ∧ Periodic 11 s) ↔ s∈[4,8,12,16] := by
  rw [recurrent_iff_mod 11 s 2 5 (by omega) (by decide) (by decide)]
  simp only [List.mem_cons,List.mem_nil_iff,or_false]
  change (0<s ∧ s<20 ∧ s≠10 ∧ s%4=0) ↔ _
  omega

theorem base20_recurrent_values (s : Nat) :
    (Interior 20 s ∧ Periodic 20 s) ↔ 2≤s ∧ s≤36 ∧ s%2=0 := by
  rw [recurrent_iff_mod 20 s 1 19 (by omega) (by decide) (by decide)]
  change (0<s ∧ s<38 ∧ s≠19 ∧ s%2=0) ↔ _
  omega

theorem base26_recurrent_values (s : Nat) :
    (Interior 26 s ∧ Periodic 26 s) ↔ 2≤s ∧ s≤48 ∧ s%2=0 := by
  rw [recurrent_iff_mod 26 s 1 25 (by omega) (by decide) (by decide)]
  change (0<s ∧ s<50 ∧ s≠25 ∧ s%2=0) ↔ _
  omega

theorem base17_no_interior_recurrence : ¬∃ s, Interior 17 s ∧ Periodic 17 s := by
  rw [exists_periodic_iff_not_power_two 17 (by omega)]
  exact fun h => h ⟨4,by decide⟩

theorem base2_no_interior : ¬∃ s, Interior 2 s := by
  rintro ⟨s,hs⟩
  unfold Interior modulus at hs
  omega

private theorem denominator_tables :
    (∀ s : Fin 18, 0<s.val → s.val%2=0 → denominator 18 s.val=(if s.val%3=0 then 3 else 9)) ∧
    (∀ s : Fin 20, 0<s.val → s.val%4=0 → denominator 20 s.val=5) ∧
    (∀ s : Fin 38, 0<s.val → s.val%2=0 → denominator 38 s.val=19) ∧
    (∀ s : Fin 50, 0<s.val → s.val%2=0 → denominator 50 s.val=(if s.val%5=0 then 5 else 25)) := by
  decide +kernel

theorem decimal_periods (s : Nat) (hs : Interior 10 s) (hp : Periodic 10 s) :
    orderTwo (denominator 18 s)=(if s%3=0 then 2 else 6) ∧
      pairOrderTwo (denominator 18 s)=(if s%3=0 then 1 else 3) := by
  have he := (recurrent_iff_mod 10 s 1 9 (by omega) (by decide) (by decide)).mp ⟨hs,hp⟩
  have hd := denominator_tables.1 ⟨s,hs.2.1⟩ hs.1 he.2.2.2
  rw [hd]
  by_cases h : s%3=0
  · simpa only [h,if_true] using orders_three
  · simpa only [h,if_false] using orders_nine

theorem base11_periods (s : Nat) (hs : Interior 11 s) (hp : Periodic 11 s) :
    orderTwo (denominator 20 s)=4 ∧ pairOrderTwo (denominator 20 s)=2 := by
  have he := (recurrent_iff_mod 11 s 2 5 (by omega) (by decide) (by decide)).mp ⟨hs,hp⟩
  rw [denominator_tables.2.1 ⟨s,hs.2.1⟩ hs.1 he.2.2.2]
  exact orders_five

theorem base20_periods (s : Nat) (hs : Interior 20 s) (hp : Periodic 20 s) :
    orderTwo (denominator 38 s)=18 ∧ pairOrderTwo (denominator 38 s)=9 := by
  have he := (recurrent_iff_mod 20 s 1 19 (by omega) (by decide) (by decide)).mp ⟨hs,hp⟩
  rw [denominator_tables.2.2.1 ⟨s,hs.2.1⟩ hs.1 he.2.2.2]
  exact orders_nineteen

theorem base26_periods (s : Nat) (hs : Interior 26 s) (hp : Periodic 26 s) :
    orderTwo (denominator 50 s)=(if s%5=0 then 4 else 20) ∧
      pairOrderTwo (denominator 50 s)=(if s%5=0 then 2 else 10) := by
  have he := (recurrent_iff_mod 26 s 1 25 (by omega) (by decide) (by decide)).mp ⟨hs,hp⟩
  rw [denominator_tables.2.2.2 ⟨s,hs.2.1⟩ hs.1 he.2.2.2]
  by_cases h : s%5=0
  · simpa only [h,if_true] using orders_five
  · simpa only [h,if_false] using orders_twentyfive

theorem pair_divisibility_of_table (d p q : Nat) (hd : 1<d) (hp : 0<p)
    (hq : q∣p) (he : 2^p%d=1)
    (h : ∀ r : Fin p, (2^r.val%d=1 ∨ 2^r.val%d=d-1) ↔ q∣r.val) (m : Nat) :
    (2^m%d=1 ∨ 2^m%d=d-1) ↔ q∣m := by
  have hr := residue_mod_period d 1 p m hd hp (by simpa [residue] using he)
  have hr' : 2^m%d=2^(m%p)%d := by simpa [residue] using hr
  rw [hr']
  exact (h ⟨m%p,Nat.mod_lt _ hp⟩).trans (Nat.dvd_mod_iff hq)

theorem decimal_all_returns (s m : Nat) (hs : Interior 10 s) (hp : Periodic 10 s) :
    (Path 10 s s m ↔ (if s%3=0 then 2 else 6)∣m) ∧
      (PairReturn 10 s m ↔ (if s%3=0 then 1 else 3)∣m) := by
  constructor
  · rw [labeled_return_divisibility 10 s 1 9 (by omega) hs (by decide) (by decide) hp m]
    exact Iff.rfl.trans (by rw [show modulus 10=18 by rfl,(decimal_periods s hs hp).1])
  · rw [pair_return_congruence 10 s m (by omega) hs]
    have hev := (recurrent_iff_mod 10 s 1 9 (by omega) (by decide) (by decide)).mp ⟨hs,hp⟩
    have hd := denominator_tables.1 ⟨s,hs.2.1⟩ hs.1 hev.2.2.2
    change (2^m%denominator 18 s=1 ∨ 2^m%denominator 18 s=denominator 18 s-1) ↔ _
    rw [hd]
    by_cases h : s%3=0
    · simp only [h,if_true]
      exact pair_divisibility_of_table 3 2 1 (by omega) (by omega) (by decide)
        (by decide) (by decide +kernel) m
    · simp only [h,if_false]
      exact pair_divisibility_of_table 9 6 3 (by omega) (by omega) (by decide)
        (by decide) (by decide +kernel) m

/-- Agreement with the already verified decimal scalar phase convention. -/
theorem decimal_phase_agrees (s : Nat) : phase 10 s=P196.Agent3.phase s := by
  unfold phase P196.Agent3.phase P196.Agent3.bulkDigit
  change (if s<9 then 2*s else 2*(s-9))=2*(if s<9 then s else s-9)
  split <;> simp_all

end PaperBulkArithmetic

#print axioms PaperBulkArithmetic.decimal_recurrent_values
#print axioms PaperBulkArithmetic.base11_recurrent_values
#print axioms PaperBulkArithmetic.base20_recurrent_values
#print axioms PaperBulkArithmetic.base26_recurrent_values
#print axioms PaperBulkArithmetic.base17_no_interior_recurrence
#print axioms PaperBulkArithmetic.base2_no_interior
#print axioms PaperBulkArithmetic.decimal_periods
#print axioms PaperBulkArithmetic.base11_periods
#print axioms PaperBulkArithmetic.base20_periods
#print axioms PaperBulkArithmetic.base26_periods
#print axioms PaperBulkArithmetic.decimal_all_returns
#print axioms PaperBulkArithmetic.decimal_phase_agrees
