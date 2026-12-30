import P196.BulkCarryArithmetic.Arithmetic.Modular

/-! Periodic points of the complete, possibly neutral, bulk relation.
Returning interior paths are proved to avoid the closed exceptional set. -/

namespace PaperBulkArithmetic

def Path (b s t m : Nat) : Prop :=
  ∃ S : Nat → Nat, S 0=s ∧ S m=t ∧ ∀ k, k<m → BulkStep b (S k) (S (k+1))
def Periodic (b s : Nat) : Prop := ∃ m, 0<m ∧ Path b s s m
def PairReturn (b s m : Nat) : Prop := Path b s s m ∨ Path b s (modulus b-s) m

theorem phase_is_step (b s : Nat) (hs : s<modulus b) : BulkStep b s (phase b s) := by
  refine ⟨Nat.le_of_lt hs,?_⟩
  split
  · next h => simp [h,phase,Closed]
  · rfl

theorem residue_is_path (b s : Nat) (hb : 2≤b) (t : Nat) :
    BulkStep b (residue (modulus b) s t) (residue (modulus b) s (t+1)) := by
  have hm : 0<modulus b := by unfold modulus; omega
  have hs : residue (modulus b) s t<modulus b := Nat.mod_lt _ hm
  rw [residue_succ,←phase_mod b _ hb hs]
  exact phase_is_step b _ hs

theorem closed_path (b : Nat) (hb : 2≤b) (S : Nat → Nat) (m : Nat)
    (h0 : Closed b (S 0)) (h : ∀ t, t<m → BulkStep b (S t) (S (t+1))) :
    Closed b (S m) := by
  induction m with
  | zero => exact h0
  | succ m ih => exact closed_invariant b _ _ hb (ih (fun t ht => h t (by omega))) (h m (by omega))

theorem returning_path_interior (b : Nat) (hb : 2≤b) (S : Nat → Nat) (m : Nat)
    (hend : Interior b (S m)) (h : ∀ t, t<m → BulkStep b (S t) (S (t+1)))
    (t : Nat) (ht : t≤m) : Interior b (S t) := by
  by_cases he : t=m
  · simpa [he] using hend
  · have hs := (h t (by omega)).1
    apply (not_closed_iff_interior b (S t) hs).mp
    intro hc
    have hh := closed_path b hb (fun k => S (t+k)) (m-t)
      (by simpa only [Nat.add_zero] using hc)
      (fun k hk => by simpa only [Nat.add_assoc] using h (t+k) (by omega))
    dsimp only at hh
    rw [Nat.add_sub_of_le ht] at hh
    exact ((not_closed_iff_interior b (S m) (by have := hend.2.1; omega)).mpr hend) hh

theorem returning_path_residue (b : Nat) (hb : 2≤b) (S : Nat → Nat) (m : Nat)
    (hend : Interior b (S m)) (h : ∀ t, t<m → BulkStep b (S t) (S (t+1)))
    (t : Nat) (ht : t≤m) : S t=residue (modulus b) (S 0) t := by
  induction t with
  | zero => exact (residue_zero _ _ (returning_path_interior b hb S m hend h 0 (by omega)).2.1).symm
  | succ t ih =>
      have hs := returning_path_interior b hb S m hend h t (by omega)
      have he : S (t+1)=phase b (S t) := by simpa [hs.2.2] using (h t (by omega)).2
      rw [he,phase_mod b _ hb hs.2.1,ih (by omega),residue_succ]

theorem path_iff_residue (b s t m : Nat) (hb : 2≤b)
    (hs : Interior b s) (ht : Interior b t) :
    Path b s t m ↔ residue (modulus b) s m=t := by
  constructor
  · rintro ⟨S,h0,hm,h⟩
    have he := returning_path_residue b hb S m (by simpa [hm] using ht) h m (by omega)
    simpa [hm,h0] using he.symm
  · intro he
    exact ⟨residue (modulus b) s,residue_zero _ _ hs.2.1,he,fun k _ => residue_is_path b s hb k⟩

theorem labeled_return_iff (b s m : Nat) (hb : 2≤b) (hs : Interior b s) :
    Path b s s m ↔ denominator (modulus b) s∣2^m-1 := by
  rw [path_iff_residue b s s m hb hs hs,labeled_denominator _ _ _ hs.2.1]

theorem pair_return_iff (b s m : Nat) (hb : 2≤b) (hs : Interior b s) :
    PairReturn b s m ↔
      denominator (modulus b) s∣2^m-1 ∨ denominator (modulus b) s∣2^m+1 := by
  unfold PairReturn
  rw [labeled_return_iff b s m hb hs,
    path_iff_residue b s (modulus b-s) m hb hs (complement_interior b s hs),
    swap_denominator _ _ _ hs.1 hs.2.1]

theorem residue_periodic_iff (M s v u : Nat) (hp : 0<s) (hs : s<M)
    (hM : M=2^v*u) (hu : u%2=1) :
    (∃ m, 0<m ∧ residue M s m=s) ↔ 2^v∣s := by
  constructor
  · rintro ⟨m,hm,hr⟩
    exact return_two_part M s v u m hm hM ((labeled_divisibility M s m hs).mp hr)
  · intro hd
    have hu' : 1<u := by
      have huz : 0<u := by omega
      by_cases h1 : u=1
      · have hK : M=2^v := by simpa [h1] using hM
        have hh := Nat.le_of_dvd hp hd
        omega
      · omega
    obtain ⟨m,hm,hr⟩ := odd_modulus_period u hu' hu
    have hd' : u∣2^m-1 := by
      have hh := (labeled_divisibility u 1 m hu').mp (by simpa [residue] using hr)
      simpa using hh
    obtain ⟨k,hk⟩ := hd
    obtain ⟨j,hj⟩ := hd'
    refine ⟨m,hm,(labeled_divisibility M s m hs).mpr ⟨j*k,?_⟩⟩
    rw [hk,hj,hM]
    ac_rfl

/-- Exact recurrence criterion for the original three-valued neutral rule. -/
theorem periodic_iff_two_part (b s v u : Nat) (hb : 2≤b) (hs : Interior b s)
    (hM : modulus b=2^v*u) (hu : u%2=1) : Periodic b s ↔ 2^v∣s := by
  have h := residue_periodic_iff (modulus b) s v u hs.1 hs.2.1 hM hu
  simpa only [Periodic,path_iff_residue b s s _ hb hs hs] using h

theorem denominator_divides_odd_part (M s v u : Nat) (hM : 0<M)
    (hfac : M=2^v*u) (hs : 2^v∣s) : denominator M s∣u := by
  apply (gcd_reduction M s u hM).mp
  obtain ⟨k,hk⟩ := hs
  exact ⟨k,by rw [hk,hfac]; ac_rfl⟩

theorem odd_divisor (d u : Nat) (hd : d∣u) (hu : u%2=1) : d%2=1 := by
  obtain ⟨k,hk⟩ := hd
  have hz : d%2=0 ∨ d%2=1 := by omega
  rcases hz with hz|hz
  · rw [hk,Nat.mul_mod,hz,Nat.zero_mul,Nat.zero_mod] at hu
    omega
  · exact hz

theorem recurrent_denominator (b s v u : Nat) (hb : 2≤b) (hs : Interior b s)
    (hM : modulus b=2^v*u) (hu : u%2=1) (hr : Periodic b s) :
    1<denominator (modulus b) s ∧ denominator (modulus b) s%2=1 := by
  refine ⟨denominator_gt_one _ _ hs.1 hs.2.1,?_⟩
  exact odd_divisor _ u (denominator_divides_odd_part _ _ v u
    (by have := hs.2.1; omega) hM ((periodic_iff_two_part b s v u hb hs hM hu).mp hr)) hu

end PaperBulkArithmetic

#print axioms PaperBulkArithmetic.returning_path_interior
#print axioms PaperBulkArithmetic.path_iff_residue
#print axioms PaperBulkArithmetic.labeled_return_iff
#print axioms PaperBulkArithmetic.pair_return_iff
#print axioms PaperBulkArithmetic.periodic_iff_two_part
#print axioms PaperBulkArithmetic.recurrent_denominator
