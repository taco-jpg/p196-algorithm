import P196.Agent104P620Witness.PrefixInverse

/-!
SOURCE_ONLY_NATIVE_PENDING.
Three supplied growing columns of the I15/E2 history.
The separate SAME-map attachment must establish every reverse-port premise,
including the two zero-output reverse ports from accepted whole-word tails.
The low_high and low_one_small helpers are exact companion scalar copies,
with zero independent helper credit.
-/
namespace Actual196FirstGrowingFifteenETwoGrowingScalar

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem low_one_small (x : Nat) (hx : x≤8) :
    lowDigit x 1=x+1 := by
  unfold lowDigit
  omega

private theorem low_high (x r : Nat)
    (hlo : 10≤x) (hhi : x≤18) (hr : r<2) :
    lowDigit x r=x+r-10 := by
  unfold lowDigit
  omega

private theorem small_constant_digit (x r : Nat)
    (hx : x≤8) (hr : r<2) :
    lowDigit x r=x+r := by
  unfold lowDigit
  omega

private theorem two_reverse_zero (r s : Nat)
    (hr : r<2) (hrev : carry 2 r=s) : s=0 := by
  unfold carry at hrev
  omega

private theorem fifteen_plus_reverse_one (p a r s : Nat)
    (ha : a<2) (hr : r<2) (hp : p=15+a)
    (hrev : carry p r=s) : s=1 := by
  unfold carry at hrev
  omega

private theorem sixth_final_linear (p c a r : Nat)
    (ha : a<2) (hr : r<2)
    (hp : p=15+a) (hc : c=p-7) (hrev : carry c r=1) :
    p=16 ∧ c=9 ∧ a=1 ∧ r=1 := by
  unfold carry at hrev
  omega

private theorem nine_reverse_one (r : Nat)
    (hr : r<2) (hrev : carry 9 r=1) : r=1 := by
  unfold carry at hrev
  omega

theorem e_two_growing_sixth_fields
    (a p c er6 ar6 pr6 er7 ar7 pr7 cr7 : Nat)
    (har6 : ar6<2) (her7 : er7<2) (har7 : ar7<2)
    (hpr7 : pr7<2) (hcr7 : cr7<2)
    (hEr : carry 2 er7=er6)
    (hAr : carry a ar7=ar6)
    (hPr : carry p pr7=pr6)
    (hCr : carry c cr7=1)
    (hEA : a=lowDigit 2 1+lowDigit 16 er6)
    (hAP : p=lowDigit a 0+lowDigit 6 ar6)
    (hPC : c=lowDigit p 1+lowDigit 11 pr6) :
    a=9 ∧ p=16 ∧ c=9 ∧ ar7=1 ∧ cr7=1 := by
  have her60 := two_reverse_zero er7 er6 her7 hEr
  have ha9 : a=9 := by
    simpa only [her60,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hEA
  have hp : p=15+ar6 := by
    rw [ha9,show lowDigit 9 0=9 from rfl,
      small_constant_digit 6 ar6 (by decide) har6] at hAP
    omega
  have hpr61 := fifteen_plus_reverse_one p ar6 pr7 pr6 har6 hpr7 hp hPr
  have hp10 : 10≤p := by omega
  have hp18 : p≤18 := by omega
  have hc : c=p-7 := by
    rw [hpr61,show lowDigit 11 1=2 from rfl,
      low_high p 1 hp10 hp18 (by decide)] at hPC
    omega
  obtain ⟨hp16,hc9,har61,hcr71⟩ :=
    sixth_final_linear p c ar6 cr7 har6 hcr7 hp hc hCr
  have har71 : ar7=1 := by
    apply nine_reverse_one ar7 har7
    simpa only [ha9,har61] using hAr
  exact ⟨ha9,hp16,hc9,har71,hcr71⟩

private theorem no_small_reverse_one (x r : Nat)
    (hx : x≤8) (hr : r<2) (hrev : carry x r=1) : False := by
  unfold carry at hrev
  omega

private theorem seventh_middle_twelve (a p c ar cr : Nat)
    (ha : a≤12) (har : ar<2) (hcr : cr<2)
    (hAr : carry a ar=1) (hCr : carry c cr=1)
    (hP : p=lowDigit a 0) (hC : c=lowDigit p 1+6) :
    a=12 ∧ p=2 ∧ c=9 ∧ cr=1 := by
  have ha9 : 9≤a := by
    unfold carry at hAr
    omega
  have hcases : a=9 ∨ a=10 ∨ a=11 ∨ a=12 := by omega
  rcases hcases with h9 | h10 | h11 | h12
  · have hp9 : p=9 := by
      simpa only [h9,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hP
    have hc6 : c=6 := by
      simpa only [hp9,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hC
    exact False.elim (no_small_reverse_one c cr (by omega) hcr hCr)
  · have hp0 : p=0 := by
      simpa only [h10,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hP
    have hc7 : c=7 := by
      simpa only [hp0,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hC
    exact False.elim (no_small_reverse_one c cr (by omega) hcr hCr)
  · have hp1 : p=1 := by
      simpa only [h11,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hP
    have hc8 : c=8 := by
      simpa only [hp1,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hC
    exact False.elim (no_small_reverse_one c cr (by omega) hcr hCr)
  · have hp2 : p=2 := by
      simpa only [h12,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hP
    have hc9 : c=9 := by
      simpa only [hp2,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hC
    have hcr1 : cr=1 := nine_reverse_one cr hcr (by simpa only [hc9] using hCr)
    exact ⟨h12,hp2,hc9,hcr1⟩

private theorem source_nine_twelve (e r s : Nat)
    (he : e≤18) (hr : r<2) (hs : s<2)
    (hemit : 12=lowDigit e 0+lowDigit 2 r)
    (hrev : carry e s=r) :
    e=9 ∧ r=1 ∧ s=1 := by
  rw [small_constant_digit 2 r (by decide) hr] at hemit
  unfold lowDigit carry at *
  omega

theorem e_two_growing_seventh_fields
    (e a p c er7 er8 ar8 cr8 : Nat)
    (he : e≤18) (her7 : er7<2) (her8 : er8<2)
    (har8 : ar8<2) (hcr8 : cr8<2)
    (hEr : carry e er8=er7)
    (hAr : carry a ar8=1) (hCr : carry c cr8=1)
    (hEA : a=lowDigit e 0+lowDigit 2 er7)
    (hAP : p=lowDigit a 0+lowDigit 9 1)
    (hPC : c=lowDigit p 1+lowDigit 16 0) :
    e=9 ∧ a=12 ∧ p=2 ∧ c=9 ∧ er7=1 ∧ er8=1 ∧ cr8=1 := by
  have hlow : lowDigit e 0≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have ha12 : a≤12 := by
    rw [small_constant_digit 2 er7 (by decide) her7] at hEA
    omega
  have hp : p=lowDigit a 0 := by
    simpa only [show lowDigit 9 1=0 from rfl,Nat.add_zero] using hAP
  have hc : c=lowDigit p 1+6 := by
    simpa only [show lowDigit 16 0=6 from rfl] using hPC
  obtain ⟨ha,hp2,hc9,hcr⟩ :=
    seventh_middle_twelve a p c ar8 cr8 ha12 har8 hcr8 hAr hCr hp hc
  have hemit : 12=lowDigit e 0+lowDigit 2 er7 := by
    simpa only [ha] using hEA
  obtain ⟨he9,her71,her81⟩ :=
    source_nine_twelve e er7 er8 he her7 her8 hemit hEr
  exact ⟨he9,ha,hp2,hc9,her71,her81,hcr⟩

private theorem small_eighth_middle_impossible (p c r s t : Nat)
    (hp : p≤6) (hs : s<2) (ht : t<2)
    (hPr : carry p s=r)
    (hC : c=lowDigit p 0+lowDigit 2 r)
    (hCr : carry c t=1) : False := by
  have hr0 : r=0 := by
    unfold carry at hPr
    omega
  have hPdigit : lowDigit p 0=p := by
    unfold lowDigit
    omega
  have hc : c=p+2 := by
    simpa only [hr0,hPdigit,show lowDigit 2 0=2 from rfl] using hC
  exact no_small_reverse_one c t (by omega) ht hCr

private theorem large_eighth_middle_impossible (p c r s t : Nat)
    (hplo : 10≤p) (hphi : p≤11) (hs : s<2) (ht : t<2)
    (hPr : carry p s=r)
    (hC : c=lowDigit p 0+lowDigit 2 r)
    (hCr : carry c t=1) : False := by
  have hr1 : r=1 := by
    unfold carry at hPr
    omega
  have hc : c=p-7 := by
    rw [hr1,show lowDigit 2 1=3 from rfl,
      low_high p 0 hplo (by omega) (by decide)] at hC
    omega
  exact no_small_reverse_one c t (by omega) ht hCr

private theorem eighth_middle_bounds (p c r s t : Nat)
    (hp : p≤11) (hs : s<2) (ht : t<2)
    (hPr : carry p s=r)
    (hC : c=lowDigit p 0+lowDigit 2 r)
    (hCr : carry c t=1) : 7≤p ∧ p≤9 := by
  have hlo : 7≤p := by
    by_cases hsmall : p≤6
    · exact False.elim (small_eighth_middle_impossible p c r s t hsmall hs ht hPr hC hCr)
    · omega
  have hhi : p≤9 := by
    by_cases hlarge : 10≤p
    · exact False.elim (large_eighth_middle_impossible p c r s t hlarge hp hs ht hPr hC hCr)
    · omega
  exact ⟨hlo,hhi⟩

private theorem eighth_first_bounds (a p : Nat)
    (ha : a≤9) (hplo : 7≤p) (hphi : p≤9)
    (hP : p=lowDigit a 1+2) :
    4≤a ∧ a≤6 ∧ p=a+3 := by
  by_cases hnine : a=9
  · have hp2 : p=2 := by
      simpa only [hnine,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hP
    omega
  · have ha8 : a≤8 := by omega
    rw [low_one_small a ha8] at hP
    exact ⟨by omega,by omega,by omega⟩

private theorem eighth_source_bounds (e a r : Nat)
    (he : e≤18) (hr : r<2) (halo : 4≤a) (hahi : a≤6)
    (hA : a=lowDigit e 0) (hEr : carry e r=1) :
    14≤e ∧ e≤16 := by
  have _he_preserved := he
  unfold lowDigit carry at *
  omega

theorem e_two_growing_eighth_fields
    (e a p c er9 pr8 pr9 cr9 : Nat)
    (he : e≤18) (her9 : er9<2) (hpr9 : pr9<2) (hcr9 : cr9<2)
    (hEr : carry e er9=1)
    (hPr : carry p pr9=pr8) (hCr : carry c cr9=1)
    (hEA : a=lowDigit e 0)
    (hAP : p=lowDigit a 1+2)
    (hPC : c=lowDigit p 0+lowDigit 2 pr8) :
    14≤e ∧ e≤16 ∧ 4≤a ∧ a≤6 ∧ 7≤p ∧ p≤9 ∧ p=a+3 := by
  have ha9 : a≤9 := by
    rw [hEA]
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hp11 : p≤11 := by
    have hd : lowDigit a 1≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    omega
  obtain ⟨hplo,hphi⟩ :=
    eighth_middle_bounds p c pr8 pr9 cr9 hp11 hpr9 hcr9 hPr hPC hCr
  obtain ⟨halo,hahi,hpeq⟩ := eighth_first_bounds a p ha9 hplo hphi hAP
  obtain ⟨helo,hehi⟩ := eighth_source_bounds e a er9 he her9 halo hahi hEA hEr
  exact ⟨helo,hehi,halo,hahi,hplo,hphi,hpeq⟩

#print axioms e_two_growing_sixth_fields
#print axioms e_two_growing_seventh_fields
#print axioms e_two_growing_eighth_fields

end Actual196FirstGrowingFifteenETwoGrowingScalar
