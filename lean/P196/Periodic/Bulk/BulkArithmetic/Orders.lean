import P196.Periodic.Bulk.BulkArithmetic.Recurrence

/-! The exact least labeled and complementary-pair periods, and all-time
labeled return divisibility. -/

namespace PaperBulkArithmetic

theorem least_witness (P : Nat → Prop) (hex : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n≤m := by
  obtain ⟨n,hn⟩ := hex
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases he : ∃ m, m<n ∧ P m
      · obtain ⟨m,hm,hp⟩ := he
        exact ih m hm hp
      · refine ⟨n,hn,?_⟩
        intro m hm
        by_cases hmn : m<n
        · exact False.elim (he ⟨m,hmn,hm⟩)
        · omega

noncomputable def firstPositive (P : Nat → Prop) : Nat := by
  classical
  exact if h : ∃ n, 0<n ∧ P n then Classical.choose (least_witness (fun n => 0<n ∧ P n) h) else 0

theorem firstPositive_spec (P : Nat → Prop) (h : ∃ n, 0<n ∧ P n) :
    0<firstPositive P ∧ P (firstPositive P) ∧
      ∀ n, 0<n → P n → firstPositive P≤n := by
  classical
  unfold firstPositive
  rw [dif_pos h]
  have hs := Classical.choose_spec (least_witness (fun n => 0<n ∧ P n) h)
  exact ⟨hs.1.1,hs.1.2,fun n hn hp => hs.2 n ⟨hn,hp⟩⟩

noncomputable def orderTwo (d : Nat) : Nat := firstPositive (fun m => 2^m%d=1)
noncomputable def pairOrderTwo (d : Nat) : Nat :=
  firstPositive (fun m => 2^m%d=1 ∨ 2^m%d=d-1)

theorem orderTwo_spec (d : Nat) (hd : 1<d) (ho : d%2=1) :
    0<orderTwo d ∧ 2^(orderTwo d)%d=1 ∧
      ∀ m, 0<m → 2^m%d=1 → orderTwo d≤m :=
  firstPositive_spec _ (odd_modulus_period d hd ho)

theorem pairOrderTwo_spec (d : Nat) (hd : 1<d) (ho : d%2=1) :
    0<pairOrderTwo d ∧
      (2^(pairOrderTwo d)%d=1 ∨ 2^(pairOrderTwo d)%d=d-1) ∧
      ∀ m, 0<m → (2^m%d=1 ∨ 2^m%d=d-1) → pairOrderTwo d≤m := by
  obtain ⟨m,hm,he⟩ := odd_modulus_period d hd ho
  exact firstPositive_spec _ ⟨m,hm,Or.inl he⟩

theorem minus_congruence (d m : Nat) (hd : 1<d) :
    d∣2^m-1 ↔ 2^m%d=1 := by
  simpa only [residue,Nat.mul_one] using (labeled_divisibility d 1 m hd).symm

theorem plus_congruence (d m : Nat) (hd : 1<d) :
    d∣2^m+1 ↔ 2^m%d=d-1 :=
  (Nat.mod_eq_sub_iff (a:=2^m) (by omega : 0<1) (by omega : 1≤d)).symm

theorem labeled_return_congruence (b s m : Nat) (hb : 2≤b) (hs : Interior b s) :
    Path b s s m ↔ 2^m%denominator (modulus b) s=1 := by
  rw [labeled_return_iff b s m hb hs,minus_congruence _ _
    (denominator_gt_one _ _ hs.1 hs.2.1)]

theorem pair_return_congruence (b s m : Nat) (hb : 2≤b) (hs : Interior b s) :
    PairReturn b s m ↔
      2^m%denominator (modulus b) s=1 ∨
      2^m%denominator (modulus b) s=denominator (modulus b) s-1 := by
  have hd := denominator_gt_one _ _ hs.1 hs.2.1
  rw [pair_return_iff b s m hb hs,minus_congruence _ _ hd,plus_congruence _ _ hd]

theorem primitive_labeled_period (b s v u : Nat) (hb : 2≤b) (hs : Interior b s)
    (hM : modulus b=2^v*u) (hu : u%2=1) (hr : Periodic b s) :
    0<orderTwo (denominator (modulus b) s) ∧
      Path b s s (orderTwo (denominator (modulus b) s)) ∧
      ∀ m, 0<m → Path b s s m → orderTwo (denominator (modulus b) s)≤m := by
  have hd := recurrent_denominator b s v u hb hs hM hu hr
  have ho := orderTwo_spec _ hd.1 hd.2
  exact ⟨ho.1,(labeled_return_congruence b s _ hb hs).mpr ho.2.1,
    fun m hm he => ho.2.2 m hm ((labeled_return_congruence b s m hb hs).mp he)⟩

theorem primitive_pair_period (b s v u : Nat) (hb : 2≤b) (hs : Interior b s)
    (hM : modulus b=2^v*u) (hu : u%2=1) (hr : Periodic b s) :
    0<pairOrderTwo (denominator (modulus b) s) ∧
      PairReturn b s (pairOrderTwo (denominator (modulus b) s)) ∧
      ∀ m, 0<m → PairReturn b s m → pairOrderTwo (denominator (modulus b) s)≤m := by
  have hd := recurrent_denominator b s v u hb hs hM hu hr
  have ho := pairOrderTwo_spec _ hd.1 hd.2
  exact ⟨ho.1,(pair_return_congruence b s _ hb hs).mpr ho.2.1,
    fun m hm he => ho.2.2 m hm ((pair_return_congruence b s m hb hs).mp he)⟩

theorem residue_period_mul (M s p k : Nat) (hs : s<M)
    (hp : residue M s p=s) : residue M s (p*k)=s := by
  induction k with
  | zero => simpa using residue_zero M s hs
  | succ k ih => rw [Nat.mul_succ,residue_add,ih,hp]

theorem residue_mod_period (M s p m : Nat) (hs : s<M) (hp : 0<p)
    (he : residue M s p=s) : residue M s m=residue M s (m%p) := by
  have _ := hp
  calc
    residue M s m=residue M s (p*(m/p)+m%p) := by rw [Nat.div_add_mod]
    _=residue M (residue M s (p*(m/p))) (m%p) := residue_add M s _ _
    _=residue M s (m%p) := by rw [residue_period_mul M s p (m/p) hs he]

theorem orderTwo_divisibility (d : Nat) (hd : 1<d) (ho : d%2=1) (m : Nat) :
    2^m%d=1 ↔ orderTwo d∣m := by
  have hs := orderTwo_spec d hd ho
  have he : residue d 1 (orderTwo d)=1 := by simpa [residue] using hs.2.1
  have hmod := residue_mod_period d 1 (orderTwo d) m hd hs.1 he
  have hr : 2^m%d=2^(m%orderTwo d)%d := by simpa [residue] using hmod
  constructor
  · intro h
    have hsmall := Nat.mod_lt m hs.1
    apply Nat.dvd_of_mod_eq_zero
    by_cases hz : m%orderTwo d=0
    · exact hz
    · have hle := hs.2.2 (m%orderTwo d) (by omega) (by rw [←hr]; exact h)
      omega
  · intro h
    rw [hr,Nat.mod_eq_zero_of_dvd h]
    exact Nat.mod_eq_of_lt hd

theorem labeled_return_divisibility (b s v u : Nat) (hb : 2≤b) (hs : Interior b s)
    (hM : modulus b=2^v*u) (hu : u%2=1) (hr : Periodic b s) (m : Nat) :
    Path b s s m ↔ orderTwo (denominator (modulus b) s)∣m := by
  have hd := recurrent_denominator b s v u hb hs hM hu hr
  rw [labeled_return_congruence b s m hb hs,orderTwo_divisibility _ hd.1 hd.2]

end PaperBulkArithmetic

#print axioms PaperBulkArithmetic.primitive_labeled_period
#print axioms PaperBulkArithmetic.primitive_pair_period
#print axioms PaperBulkArithmetic.labeled_return_divisibility
