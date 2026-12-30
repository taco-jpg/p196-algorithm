import P196.Agent104P620Witness.PrefixInverse

/-!
A coupled seventh/eighth-column restriction for the supplied first j0 growing
history. The original bit v is retained. All four nongrowing emissions and
all three following growing emissions concern the SAME words.
This scalar theorem supplies a necessary condition only. It asserts neither
actual occurrence nor an original FirstHit entrance.
-/
namespace Actual196C2BOneJZeroFirstGrowingEighthScalar

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000


private theorem bounded_column_carry (x r : Nat)
    (hx : x≤18) (hr : r<2) : carry x r<2 := by
  unfold carry
  omega

private theorem small_column_carry (x r : Nat)
    (hx : x≤8) (hr : r<2) : carry x r=0 := by
  unfold carry
  omega

private theorem high_column_carry (x r : Nat)
    (hlo : 10≤x) (hhi : x≤18) (hr : r<2) : carry x r=1 := by
  unfold carry
  omega

private theorem nine_column_carry (r : Nat) (hr : r<2) :
    carry 9 r=r := by
  have hc : r=0 ∨ r=1 := by omega
  rcases hc with rfl | rfl <;> decide

private theorem small_column_digit (x r : Nat) (h : x+r<10) :
    lowDigit x r=x+r := by
  unfold lowDigit
  omega

private theorem high_column_digit (x r : Nat)
    (hlo : 10≤x) (hhi : x≤18) (hr : r<2) :
    lowDigit x r=x+r-10 := by
  unfold lowDigit
  omega

private theorem sixteen_delayed_digit (v r : Nat)
    (hv : v<2) (hr : r<2) :
    lowDigit (16+v) r=6+v+r := by
  unfold lowDigit
  omega

private theorem six_delayed_digit (v r : Nat)
    (hv : v<2) (hr : r<2) :
    lowDigit (6+v) r=6+v+r := by
  unfold lowDigit
  omega

private theorem eleven_delayed_digit (v r : Nat)
    (hv : v<2) (hr : r<2) :
    lowDigit (11+v) r=1+v+r := by
  unfold lowDigit
  omega

private theorem next_a_bounds (e a v r : Nat)
    (he : e≤18) (hv : v<2) (hr : r<2)
    (hmap : a=lowDigit e 1+lowDigit (16+v) (carry e r)) :
    6≤a ∧ a≤17 := by
  have hcarry := bounded_column_carry e r he hr
  have hdigit : lowDigit e 1≤9 := by
    unfold lowDigit
    omega
  rw [sixteen_delayed_digit v (carry e r) hv hcarry] at hmap
  omega

private theorem last_output_range (p c v r s : Nat)
    (hp : p≤18) (hv : v<2) (hr : r<2) (hs : s<2)
    (hmap : c=lowDigit p 1+lowDigit (11+v) (carry p r))
    (hrev : carry c s=1) :
    (7≤p+v ∧ p≤8) ∨ 16≤p+v := by
  have hcarry := bounded_column_carry p r hp hr
  rw [eleven_delayed_digit v (carry p r) hv hcarry] at hmap
  change (c+s)/10=1 at hrev
  by_cases hsmall : p≤8
  · have hd := small_column_digit p 1 (by omega)
    rw [small_column_carry p r hsmall hr,hd] at hmap
    left
    omega
  · by_cases hnine : p=9
    · subst p
      rw [show lowDigit 9 1=0 by decide,nine_column_carry r hr] at hmap
      omega
    · have hhigh : 10≤p := by omega
      rw [high_column_carry p r hhigh hp hr,
        high_column_digit p 1 hhigh hp (by decide)] at hmap
      right
      omega

private theorem middle_a_cases (a p v r : Nat)
    (halo : 6≤a) (hahi : a≤17) (hv : v<2) (hr : r<2)
    (hmap : p=lowDigit a 0+lowDigit (6+v) (carry a r))
    (hout : (7≤p+v ∧ p≤8) ∨ 16≤p+v) :
    (v=0 ∧ 9≤a ∧ a≤11) ∨
    (v=1 ∧ ((8≤a ∧ a≤10) ∨ a=17)) := by
  have ha18 : a≤18 := by omega
  have hcarry := bounded_column_carry a r ha18 hr
  rw [six_delayed_digit v (carry a r) hv hcarry] at hmap
  have hvCases : v=0 ∨ v=1 := by omega
  by_cases hsmall : a≤8
  · rw [small_column_carry a r hsmall hr,
      small_column_digit a 0 (by omega)] at hmap
    rcases hvCases with rfl | rfl <;> omega
  · by_cases hnine : a=9
    · subst a
      rcases hvCases with rfl | rfl <;> omega
    · have hhigh : 10≤a := by omega
      rw [high_column_carry a r hhigh ha18 hr,
        high_column_digit a 0 hhigh ha18 (by decide)] at hmap
      rcases hvCases with rfl | rfl <;> omega

private theorem earlier_e_cases (e a v r : Nat)
    (he : e≤18) (hv : v<2) (hr : r<2)
    (hmap : a=lowDigit e 1+lowDigit (16+v) (carry e r))
    (ha : (v=0 ∧ 9≤a ∧ a≤11) ∨
      (v=1 ∧ ((8≤a ∧ a≤10) ∨ a=17))) :
    (v=0 ∧ ((2≤e ∧ e≤4) ∨ (11≤e ∧ e≤13))) ∨
    (v=1 ∧ (e≤2 ∨ (9≤e ∧ e≤11) ∨ e=18)) := by
  have hcarry := bounded_column_carry e r he hr
  rw [sixteen_delayed_digit v (carry e r) hv hcarry] at hmap
  have hvCases : v=0 ∨ v=1 := by omega
  by_cases hsmall : e≤8
  · rw [small_column_carry e r hsmall hr,
      small_column_digit e 1 (by omega)] at hmap
    rcases hvCases with rfl | rfl <;> omega
  · by_cases hnine : e=9
    · subst e
      rw [show lowDigit 9 1=0 by decide,nine_column_carry r hr] at hmap
      rcases hvCases with rfl | rfl <;> omega
    · have hhigh : 10≤e := by omega
      rw [high_column_carry e r hhigh he hr,
        high_column_digit e 1 hhigh he (by decide)] at hmap
      rcases hvCases with rfl | rfl <;> omega

private theorem tail_e_cases (e a p c v er ar pr cr : Nat)
    (he : e≤18) (hp : p≤18) (hv : v<2)
    (her : er<2) (har : ar<2) (hpr : pr<2) (hcr : cr<2)
    (hEA : a=lowDigit e 1+lowDigit (16+v) (carry e er))
    (hAP : p=lowDigit a 0+lowDigit (6+v) (carry a ar))
    (hPC : c=lowDigit p 1+lowDigit (11+v) (carry p pr))
    (hCrev : carry c cr=1) :
    (v=0 ∧ ((2≤e ∧ e≤4) ∨ (11≤e ∧ e≤13))) ∨
    (v=1 ∧ (e≤2 ∨ (9≤e ∧ e≤11) ∨ e=18)) := by
  have ha := next_a_bounds e a v er he hv her hEA
  have hpout := last_output_range p c v pr cr hp hv hpr hcr hPC hCrev
  have hacases := middle_a_cases a p v ar ha.1 ha.2 hv har hAP hpout
  exact earlier_e_cases e a v er he hv her hEA hacases

private theorem first_four_port_cases
    (i h g f e v ir hr gr fr : Nat)
    (hilo : 15≤i) (hihi : i≤17)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (hIH : h=lowDigit i 1+lowDigit i ir)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGrev : carry g gr=v)
    (hGF : f=lowDigit g 1+lowDigit g gr)
    (hFrev : carry f fr+v=1)
    (hFE : e=lowDigit f 0+lowDigit f fr)
    (hecases :
      (v=0 ∧ ((2≤e ∧ e≤4) ∨ (11≤e ∧ e≤13))) ∨
      (v=1 ∧ (e≤2 ∨ (9≤e ∧ e≤11) ∨ e=18))) :
    (v=0 ∧ i=15 ∧ ir=1 ∧ hr=0) ∨
    (v=0 ∧ i=16 ∧ ir=0 ∧ hr=0) ∨
    (v=1 ∧ i=16 ∧ ir=1) ∨
    (v=1 ∧ i=17 ∧ (ir=0 ∨ hr=1)) := by
  have hiCases : i=15 ∨ i=16 ∨ i=17 := by omega
  have hirCases : ir=0 ∨ ir=1 := by omega
  have hhrCases : hr=0 ∨ hr=1 := by omega
  have hgrCases : gr=0 ∨ gr=1 := by omega
  have hfrCases : fr=0 ∨ fr=1 := by omega
  rcases hiCases with rfl | rfl | rfl <;>
    rcases hirCases with rfl | rfl <;>
    rcases hhrCases with rfl | rfl <;>
    rcases hgrCases with rfl | rfl <;>
    rcases hfrCases with rfl | rfl <;>
    simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hIH <;>
    subst h <;>
    simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hHG <;>
    subst g <;>
    simp only [carry,Nat.reduceAdd,Nat.reduceDiv] at hGrev <;>
    subst v <;>
    simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hGF <;>
    subst f <;>
    simp only [carry,Nat.reduceAdd,Nat.reduceDiv] at hFrev <;>
    simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hFE <;>
    subst e <;>
    first | decide | omega

private theorem reverse_one_lower (i r : Nat)
    (hr : r<2) (h : carry i r=1) : 9≤i := by
  change (i+r)/10=1 at h
  omega

private theorem reverse_zero_upper (i r : Nat)
    (h : carry i r=0) : i≤9 := by
  change (i+r)/10=0 at h
  omega

private theorem eighth_one_zero_bounds (i h r s : Nat)
    (hi : i≤18) (hr : r<2) (hs : s<2)
    (hmap : h=lowDigit i 1+lowDigit i r)
    (hI : carry i r=1) (hH : carry h s=0) :
    9≤i ∧ i≤14 := by
  have hlo := reverse_one_lower i r hr hI
  have hupper := reverse_zero_upper h s hH
  have _hs_preserved := hs
  by_cases hsmall : i≤9
  · exact ⟨hlo,by omega⟩
  · have hhigh : 10≤i := by omega
    rw [high_column_digit i 1 hhigh hi (by decide),
      high_column_digit i r hhigh hi hr] at hmap
    exact ⟨hlo,by omega⟩

private theorem eighth_zero_zero_bounds (i h r s : Nat)
    (hr : r<2)
    (hmap : h=lowDigit i 1+lowDigit i r)
    (hI : carry i r=0) (hH : carry h s=0) :
    i≤4 ∨ i=9 := by
  have hi := reverse_zero_upper i r hI
  have hh := reverse_zero_upper h s hH
  by_cases hnine : i=9
  · exact Or.inr hnine
  · have hsmall : i≤8 := by omega
    rw [small_column_digit i 1 (by omega),
      small_column_digit i r (by omega)] at hmap
    left
    omega

private theorem eighth_seventeen_bounds (i h r s : Nat)
    (hi : i≤18) (hr : r<2) (hs : s<2)
    (hmap : h=lowDigit i 1+lowDigit i r)
    (hports : carry i r=0 ∨ carry h s=1) :
    i≤9 ∨ 14≤i := by
  rcases hports with hI | hH
  · exact Or.inl (reverse_zero_upper i r hI)
  · by_cases hsmall : i≤9
    · exact Or.inl hsmall
    · have hhigh : 10≤i := by omega
      have hh := reverse_one_lower h s hs hH
      rw [high_column_digit i 1 hhigh hi (by decide),
        high_column_digit i r hhigh hi hr] at hmap
      right
      omega

theorem case_one_eighth_coupled_cases
    (i6 h6 g6 f6 e6 a6 p6 c6 i7 h7 : Nat)
    (v ir7 hr7 gr7 fr7 er7 ar7 pr7 cr7 ir8 hr8 : Nat)
    (hv : v<2)
    (hi6lo : 15≤i6) (hi6hi : i6≤17)
    (he6 : e6≤18) (ha6 : a6≤18) (hp6 : p6≤18) (hc6 : c6≤18)
    (hi7 : i7≤18) (hh7 : h7≤18)
    (hir7 : ir7<2) (hhr7 : hr7<2) (hgr7 : gr7<2) (hfr7 : fr7<2)
    (her7 : er7<2) (har7 : ar7<2) (hpr7 : pr7<2) (hcr7 : cr7<2)
    (hir8 : ir8<2) (hhr8 : hr8<2)
    (hIrev : carry i6 ir7=1)
    (hIH : h6=lowDigit i6 1+lowDigit i6 ir7)
    (hHrev : carry h6 hr7=1)
    (hHG : g6=lowDigit h6 1+lowDigit h6 hr7)
    (hGrev : carry g6 gr7=v)
    (hGF : f6=lowDigit g6 1+lowDigit g6 gr7)
    (hFrev : carry f6 fr7+v=1)
    (hFE : e6=lowDigit f6 0+lowDigit f6 fr7)
    (hEA : a6=lowDigit e6 1+lowDigit (16+v) (carry e6 er7))
    (hAP : p6=lowDigit a6 0+lowDigit (6+v) (carry a6 ar7))
    (hPC : c6=lowDigit p6 1+lowDigit (11+v) (carry p6 pr7))
    (hCrev : carry c6 cr7=1)
    (hIback7 : carry i7 ir8=ir7)
    (hIH7 : h7=lowDigit i7 1+lowDigit i7 ir8)
    (hHback7 : carry h7 hr8=hr7) :
    (v=0 ∧ i6=15 ∧ 9≤i7 ∧ i7≤14) ∨
    (v=0 ∧ i6=16 ∧ (i7≤4 ∨ i7=9)) ∨
    (v=1 ∧ i6=16 ∧ 9≤i7) ∨
    (v=1 ∧ i6=17 ∧ (i7≤9 ∨ 14≤i7)) := by
  have _ha6_preserved := ha6
  have _hc6_preserved := hc6
  have _hh7_preserved := hh7
  have _hIrev_preserved := hIrev
  have _hHrev_preserved := hHrev
  have hEcases := tail_e_cases e6 a6 p6 c6 v er7 ar7 pr7 cr7
    he6 hp6 hv her7 har7 hpr7 hcr7 hEA hAP hPC hCrev
  have hports := first_four_port_cases i6 h6 g6 f6 e6 v ir7 hr7 gr7 fr7
    hi6lo hi6hi hir7 hhr7 hgr7 hfr7 hIH hHG hGrev hGF hFrev hFE hEcases
  rcases hports with ⟨hv0,hi15,hir1,hhr0⟩ |
    ⟨hv0,hi16,hir0,hhr0⟩ | ⟨hv1,hi16,hir1⟩ | ⟨hv1,hi17,hlast⟩
  · exact Or.inl ⟨hv0,hi15,
      eighth_one_zero_bounds i7 h7 ir8 hr8 hi7 hir8 hhr8 hIH7
        (hIback7.trans hir1) (hHback7.trans hhr0)⟩
  · exact Or.inr (Or.inl ⟨hv0,hi16,
      eighth_zero_zero_bounds i7 h7 ir8 hr8 hir8 hIH7
        (hIback7.trans hir0) (hHback7.trans hhr0)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hv1,hi16,
      reverse_one_lower i7 ir8 hir8 (hIback7.trans hir1)⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨hv1,hi17,?_⟩))
    apply eighth_seventeen_bounds i7 h7 ir8 hr8 hi7 hir8 hhr8 hIH7
    rcases hlast with hir0 | hhr1
    · exact Or.inl (hIback7.trans hir0)
    · exact Or.inr (hHback7.trans hhr1)

#print axioms case_one_eighth_coupled_cases

end Actual196C2BOneJZeroFirstGrowingEighthScalar
