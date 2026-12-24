import P196.Periodic.UniformFamilies.RegularNoReturn.Zeros
import P196.Periodic.UniformFamilies.RegularNoReturn.Trace

/-! REPORT_212 §2: the complete quantified uniform-fixed-time obstruction.
The early cases use exact units digits; every later case uses two actual
adjacent zero column sums that the target family never has. -/

namespace PaperRegularNoReturn

open Agent120.Neutral PaperRegularFamily

theorem digitAt_append (A B : List Nat) (i : Nat) :
    digitAt (A++B) i=(if i<A.length then digitAt A i else digitAt B (i-A.length)) := by
  split
  · exact digitAt_append_left A B i (by assumption)
  · exact digitAt_append_right A B i (by omega)

theorem digitAt_cons (a i : Nat) (L : List Nat) :
    digitAt (a::L) i=(if i=0 then a else digitAt L (i-1)) := by
  cases i <;> simp [digitAt]

theorem digitAt_nil (i : Nat) : digitAt [] i=0 := by simp [digitAt]

theorem digitAt_replicate_all (n a i : Nat) :
    digitAt (List.replicate n a) i=(if i<n then a else 0) := by
  unfold digitAt
  rw [List.getElem?_replicate]
  split <;> rfl

theorem zero_positions (k i : Nat) (hi : i<2*k+8) :
    digitAt (band [1,0] 9 [18,17,17,18] 9 [0,1] k) i=0 ↔ i=1 ∨ i=2*k+6 := by
  simp only [band,digitAt_append,digitAt_cons,digitAt_nil,digitAt_replicate_all,
    List.length_cons,List.length_nil,List.length_replicate]
  repeat' (first | omega | split)

theorem W_length (s : Nat) : (W 10 s).length=2*s+4 := by
  simp only [W,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

theorem W_zero_positions (s i : Nat) (hs : 2≤s) (hi : i<(W 10 s).length) :
    digitAt (pairs (W 10 s)) i=0 ↔ i=1 ∨ i=2*s+2 := by
  have hp : pairs (W 10 s)=band [1,0] 9 [18,17,17,18] 9 [0,1] (s-2) := by
    have hh := pairs_W 10 (s-2) (by omega)
    rw [show s-2+2=s by omega] at hh
    exact hh
  rw [hp]
  have hlen := W_length s
  have hz := zero_positions (s-2) i (by omega)
  simpa only [show 2*(s-2)+6=2*s+2 by omega] using hz

theorem W_no_adjacent_zeros (s i : Nat) (hs : 2≤s) (hi : i+1<(W 10 s).length) :
    ¬(digitAt (pairs (W 10 s)) i=0 ∧ digitAt (pairs (W 10 s)) (i+1)=0) := by
  rintro ⟨h0,h1⟩
  have hz0 := (W_zero_positions s i hs (by omega)).mp h0
  have hz1 := (W_zero_positions s (i+1) hs hi).mp h1
  omega

theorem W_units_zero (s : Nat) (hs : 1≤s) : (W 10 s).head?=some 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s≠0)
  simp only [W,List.replicate_succ,List.cons_append,List.head?_cons]

theorem early_no_return (m r s : Nat) (hm : 1≤m) (hm16 : m<16)
    (hr : 20≤r) (hs : 2≤s) : orbit 10 (val 10 (W 10 r)) m≠val 10 (W 10 s) := by
  intro he
  have hd := congrArg (digits 10) he
  rw [sixteen_digit_table r m hr (by omega),digits_val 10 (by omega) _
    (W_canonical 10 s (by omega))] at hd
  have hh := congrArg List.head? hd
  rw [W_units_zero s (by omega)] at hh
  exact early_units_nonzero m r hm hm16 hh

theorem late_no_return (r h s : Nat) (hr : 20≤r) (hreserve : 2*h+10≤r)
    (hs : 2≤s) : orbit 10 (val 10 (W 10 r)) (16+h)≠val 10 (W 10 s) := by
  intro heq
  obtain ⟨d,L,i,hc,hi,h0,h1⟩ := late_adjacent_zeros r h hr hreserve
  rw [heq] at hc
  have ht : Agent422BaseDigits.Canonical 10 (val 10 (W 10 s))
      (digitAt (W 10 s)) (W 10 s).length :=
    list_canonical 10 _ (by rw [←phase_zero s]; exact phase_nonempty 0 s (by omega))
      (W_canonical 10 s (by omega))
  have hu := canonical_columns_unique _ d (digitAt (W 10 s)) L (W 10 s).length hc ht
  have hi' : i+1<(W 10 s).length := by omega
  apply W_no_adjacent_zeros s i hs hi'
  constructor
  · exact ((hu.2 i (by omega)).trans (columnSum_list _ i (by omega))).symm.trans h0
  · exact ((hu.2 (i+1) hi).trans (columnSum_list _ (i+1) hi')).symm.trans h1

/-- Original source bound, with all quantifiers and ordinary integer steps. -/
theorem uniform_fixed_time_no_return (m r s : Nat) (hm : 1≤m)
    (hr : max 20 (2*m-22)≤r) (hs : 2≤s) :
    orbit 10 (val 10 (W 10 r)) m≠val 10 (W 10 s) := by
  have hr20 : 20≤r := Nat.le_trans (Nat.le_max_left _ _) hr
  have hrm : 2*m-22≤r := Nat.le_trans (Nat.le_max_right _ _) hr
  by_cases he : m<16
  · exact early_no_return m r s hm he hr20 hs
  · have hh := late_no_return r (m-16) s hr20 (by omega) hs
    simpa only [show 16+(m-16)=m by omega] using hh

theorem return_parameter_bound (m r s : Nat) (hm : 1≤m) (hs : 2≤s)
    (he : orbit 10 (val 10 (W 10 r)) m=val 10 (W 10 s)) :
    r<max 20 (2*m-22) := by
  by_cases hr : max 20 (2*m-22)≤r
  · exact False.elim (uniform_fixed_time_no_return m r s hm hr hs he)
  · omega

theorem no_unbounded_fixed_return (m g : Nat) (hm : 1≤m) :
    ¬(∀ R, ∃ r, R≤r ∧ orbit 10 (val 10 (W 10 r)) m=val 10 (W 10 (r+g))) := by
  intro h
  obtain ⟨r,hr,he⟩ := h (max 20 (2*m-22))
  have h20 := Nat.le_max_left 20 (2*m-22)
  exact uniform_fixed_time_no_return m r (r+g) hm hr (by omega) he

/-- The same theorem in the repository's original decimal orbit semantics. -/
theorem decimal_uniform_fixed_time_no_return (m r s : Nat) (hm : 1≤m)
    (hr : max 20 (2*m-22)≤r) (hs : 2≤s) :
    Lychrel196.orbit (val 10 (W 10 r)) m≠val 10 (W 10 s) := by
  rw [PaperX07Predecessors.decimal_orbit_eq]
  exact uniform_fixed_time_no_return m r s hm hr hs

theorem late_no_return_sharper (r h s : Nat) (hr : 20≤r) (hreserve : 2*h+9≤r)
    (hs : 2≤s) : orbit 10 (val 10 (W 10 r)) (16+h)≠val 10 (W 10 s) := by
  intro heq
  obtain ⟨d,L,hc,hL,hz⟩ := late_zero_interval r h hr hreserve
  rw [heq] at hc
  have ht : Agent422BaseDigits.Canonical 10 (val 10 (W 10 s))
      (digitAt (W 10 s)) (W 10 s).length :=
    list_canonical 10 _ (by rw [←phase_zero s]; exact phase_nonempty 0 s (by omega))
      (W_canonical 10 s (by omega))
  have hu := canonical_columns_unique _ d (digitAt (W 10 s)) L (W 10 s).length hc ht
  have hlen := W_length s
  have hlarge : r+3≤s := by omega
  have hi : 8+h<L := by omega
  have hi' : 8+h<(W 10 s).length := by omega
  have h0 := hz (8+h) (by omega) (by omega)
  have h0' : digitAt (pairs (W 10 s)) (8+h)=0 :=
    ((hu.2 (8+h) hi).trans (columnSum_list _ (8+h) hi')).symm.trans h0
  have hp := (W_zero_positions s (8+h) hs hi').mp h0'
  omega

/-- The sharper bound also stated in REPORT_212 §2.4, retaining one zero
and deriving the necessary target-width alignment from canonical values. -/
theorem sharper_fixed_time_no_return (m r s : Nat) (hm : 1≤m)
    (hr : max 20 (2*m-23)≤r) (hs : 2≤s) :
    orbit 10 (val 10 (W 10 r)) m≠val 10 (W 10 s) := by
  have hr20 : 20≤r := Nat.le_trans (Nat.le_max_left _ _) hr
  have hrm : 2*m-23≤r := Nat.le_trans (Nat.le_max_right _ _) hr
  by_cases he : m<16
  · exact early_no_return m r s hm he hr20 hs
  · have hh := late_no_return_sharper r (m-16) s hr20 (by omega) hs
    simpa only [show 16+(m-16)=m by omega] using hh

end PaperRegularNoReturn

#print axioms PaperRegularNoReturn.W_no_adjacent_zeros
#print axioms PaperRegularNoReturn.early_no_return
#print axioms PaperRegularNoReturn.late_no_return
#print axioms PaperRegularNoReturn.uniform_fixed_time_no_return
#print axioms PaperRegularNoReturn.return_parameter_bound
#print axioms PaperRegularNoReturn.no_unbounded_fixed_return
#print axioms PaperRegularNoReturn.decimal_uniform_fixed_time_no_return
#print axioms PaperRegularNoReturn.sharper_fixed_time_no_return
