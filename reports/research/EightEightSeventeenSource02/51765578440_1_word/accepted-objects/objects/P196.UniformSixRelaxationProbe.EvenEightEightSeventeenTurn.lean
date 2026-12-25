import P196.UniformSixRelaxationProbe.FiniteNormalizedFieldReadouts
import P196.PaperCarryCentralizer.Words

/-! A finite SAME-field obstruction found in the original Query14 return.
The observed ten-row word is [8,8,17,16,14,9,0,0,0,7], with source
inlets [0,0,0,1,0,1,0,0,0]. Source rows0..8 are admissible; target9
may equal T and its inlet is unrestricted. No inward temporal period,
chosen existential witness, table coverage, or global complemented field
is assumed. Only depth4 updates are used; depth5 is an arbitrary remainder. -/
namespace UniformSixRelaxationProbe.EvenEightEightSeventeenTurn
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open FiniteNormalizedFieldReadouts

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

/-- One shared local stencil. Bounds are source-only. The fifth coefficient
has no update or inlet equation in this interface. -/
structure Rules (A L H : Nat → Nat → Nat) : Prop where
  bounds : ∀ i, i≤8 → ∀ d, A i d≤18 ∧ L i d≤1 ∧ H i d≤1
  low : ∀ i, i≤8 → ∀ d, 1≤d → d≤3 →
    L i d=(A i (d+1)+L i (d+1))/10
  high : ∀ i, i≤8 → ∀ d, 1≤d → d≤4 →
    H i d=(A i d+H i (d-1))/10
  even : ∀ i, i≤8 → i%2=0 → ∀ d, 1≤d → d≤4 →
    A (i+1) d=(A i d+L i d)%10+(A i (d+1)+H i d)%10
  odd : ∀ i, i≤7 → i%2=1 → ∀ d, 1≤d → d≤4 →
    A (i+1) d=(A i d+L i d)%10+(A i d+H i (d-1))%10

private theorem high_zero (a b q : Nat) (ha : a≤8) (hb : b≤1)
    (he : q=(a+b)/10) : q=0 := by omega

private theorem high_one (a b q : Nat)
    (ha : 10≤a) (hau : a≤18) (hb : b≤1)
    (he : q=(a+b)/10) : q=1 := by omega

private theorem nine_right_one (b : Nat) (hb : b≤1)
    (he : 0=(9+1)%10+(9+b)%10) : b=1 := by
  have hc : b=0 ∨ b=1 := by omega
  rcases hc with hc | hc
  · rw [hc] at he
    omega
  · exact hc

private theorem low_zero_value (v k out : Nat)
    (hl : (v+k)/10=0) (he : out=v%10) : v=out := by
  have hv : v<10 := by omega
  rw [Nat.mod_eq_of_lt hv] at he
  exact he.symm

private theorem low_zero_shift (v k out : Nat)
    (hl : (v+k)/10=0) (hout : 1≤out)
    (he : out=(v+1)%10) : v+1=out := by
  have hv : v≤9 := by omega
  by_cases hs : v+1<10
  · rw [Nat.mod_eq_of_lt hs] at he
    exact he.symm
  · have hv9 : v=9 := by omega
    rw [hv9] at he
    omega

private theorem zero_odd_formula (v k out : Nat)
    (hl : (v+k)/10=0)
    (he : out=(v+k)%10+v%10) : out=2*v+k := by
  have hs : v+k<10 := by omega
  have hv : v<10 := by omega
  rw [Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hv] at he
  omega

private theorem double_eight (v k : Nat) (hk : k≤1)
    (he : 8=2*v+k) : v=4 ∧ k=0 := by omega

private theorem double_seven (v k : Nat) (hk : k≤1)
    (he : 7=2*v+k) : v=3 ∧ k=1 := by omega

private theorem one_odd_formula (v k out : Nat)
    (hv : v≤18) (hk : k≤1) (hl : (v+k)/10=1)
    (he : out=(v+k)%10+(v+1)%10) :
    (v=9 ∧ k=1 ∧ out=0) ∨ (10≤v ∧ out+19=2*v+k) := by
  have hvlo : 9≤v := by omega
  by_cases h9 : v=9
  · have hk1 : k=1 := by omega
    rw [h9,hk1] at he
    exact Or.inl ⟨h9,hk1,by omega⟩
  · have hv10 : 10≤v := by omega
    have hq : (v+1)/10=1 := by omega
    have hm := Nat.mod_add_div (v+k) 10
    have hn := Nat.mod_add_div (v+1) 10
    rw [hl] at hm
    rw [hq] at hn
    exact Or.inr ⟨hv10,by omega⟩

private theorem one_odd_four (v k : Nat)
    (hv : v≤18) (hk : k≤1) (hl : (v+k)/10=1)
    (he : 4=(v+k)%10+(v+1)%10) : v=11 ∧ k=1 := by
  have hs := one_odd_formula v k 4 hv hk hl he
  rcases hs with hs | hs
  · omega
  · omega

private theorem one_odd_zero (v k : Nat)
    (hv : v≤18) (hk : k≤1) (hl : (v+k)/10=1)
    (he : 0=(v+k)%10+(v+1)%10) : v=9 ∧ k=1 := by
  have hs := one_odd_formula v k 0 hv hk hl he
  rcases hs with hs | hs
  · exact ⟨hs.1,hs.2.1⟩
  · omega

private theorem port_mod (k : Nat) (hk : k≤1) : k%10=k :=
  Nat.mod_eq_of_lt (by omega)

private theorem small_port_mod (a k : Nat) (ha : a≤8) (hk : k≤1) :
    (a+k)%10=a+k := Nat.mod_eq_of_lt (by omega)

/-- The quotient is the actual inlet of the SAME preceding coefficient. -/
private theorem residue_pair (v k j d : Nat)
    (hv : v≤18) (hk : k≤1) (hj : j≤1)
    (_hd : 1≤d) (hdu : d≤8)
    (hl : k=(v+j)/10) (he : d=k+v%10) :
    (v=d ∧ k=0) ∨ (v=d+9 ∧ k=1) := by
  have hc : k=0 ∨ k=1 := by omega
  rcases hc with hc | hc
  · have hv10 : v<10 := by omega
    rw [hc,Nat.mod_eq_of_lt hv10] at he
    exact Or.inl ⟨by omega,hc⟩
  · have hv9 : 9≤v := by omega
    have hv10 : 10≤v := by
      by_cases hn : v=9
      · rw [hn,hc] at he
        omega
      · omega
    have hq : v/10=1 := by omega
    have hm := Nat.mod_add_div v 10
    rw [hq] at hm
    exact Or.inr ⟨by omega,hc⟩

private theorem initial_n_lower (n j rem out : Nat)
    (hn : n=4 ∨ n=13) (hj : j≤1)
    (he : out=(n+j)%10+rem) : 3≤out := by
  rcases hn with hn | hn
  · rw [hn,small_port_mod 4 j (by decide) hj] at he
    omega
  · have hc : j=0 ∨ j=1 := by omega
    rcases hc with hc | hc
    · rw [hn,hc] at he
      omega
    · rw [hn,hc] at he
      omega

private theorem initial_n_selected (n j out : Nat)
    (hj : j≤1) (hout : out=3 ∨ out=12)
    (he : out=2*n+j) (hn : 3≤n) :
    n=6 ∧ j=0 ∧ out=12 := by
  rcases hout with hout | hout
  · omega
  · omega

private theorem twelve_even_upper (j rem out : Nat)
    (hj : j≤1) (hr : rem<10)
    (he : out=(12+j)%10+rem) : out≤12 := by
  have hc : j=0 ∨ j=1 := by omega
  rcases hc with hc | hc
  · rw [hc] at he
    omega
  · rw [hc] at he
    omega

private theorem middle_n_selected (n j out : Nat)
    (hn : n≤12) (hj : j≤1)
    (hl : (n+j)/10=1)
    (he : out=(n+j)%10+(n+1)%10)
    (hout : out=5 ∨ out=14) :
    n=12 ∧ j=0 ∧ out=5 := by
  have hs := one_odd_formula n j out (by omega) hj hl he
  rcases hs with hs | hs
  · omega
  · rcases hout with hout | hout
    · omega
    · omega

private theorem middle_saturation (p r j : Nat)
    (hp : p≤18) (hr : r≤1) (hj : j≤1)
    (hl : j=(p+r)/10)
    (he : 12=(12+j)%10+(p+1)%10) : p=18 ∧ j=1 := by
  have hm := Nat.mod_lt (p+1) (show 0<10 by decide)
  have hj1 : j=1 := by
    by_cases hz : j=0
    · rw [hz] at he
      omega
    · omega
  have hm9 : (p+1)%10=9 := by
    rw [hj1] at he
    omega
  have hp9 : 9≤p := by omega
  have hp10 : 10≤p := by
    by_cases h9 : p=9
    · rw [h9] at hm9
      omega
    · omega
  have hq : (p+1)/10=1 := by omega
  have hd := Nat.mod_add_div (p+1) 10
  rw [hq] at hd
  exact ⟨by omega,hj1⟩

private theorem eighteen_even_lower (r rem out : Nat)
    (hr : r≤1) (he : out=(18+r)%10+rem) : 8≤out := by
  have hc : r=0 ∨ r=1 := by omega
  rcases hc with hc | hc
  · rw [hc] at he
    omega
  · rw [hc] at he
    omega

private theorem quotient_zero_upper (p r : Nat)
    (hl : (p+r)/10=0) : p≤9 := by omega

private theorem p_four_cases (p r out : Nat)
    (hp : 8≤p) (hpu : p≤9) (hr : r≤1)
    (hl : (p+r)/10=0)
    (he : out=(p+r)%10+(p+1)%10) :
    out=9 ∨ out=17 ∨ out=18 := by
  have hc : p=8 ∨ p=9 := by omega
  rcases hc with hc | hc
  · rw [hc,small_port_mod 8 r (by decide) hr] at he
    omega
  · have hr0 : r=0 := by omega
    rw [hc,hr0] at he
    omega

private theorem n_five_range (p r j out : Nat)
    (hp : p=9 ∨ p=17 ∨ p=18) (hr : r≤1) (hj : j≤1)
    (hl : j=(p+r)/10)
    (he : out=(5+j)%10+p%10) : 13≤out ∧ out≤15 := by
  rw [small_port_mod 5 j (by decide) hj] at he
  rcases hp with hp | hp | hp
  · rw [hp] at he
    constructor <;> omega
  · have hj1 : j=1 := by omega
    rw [hp,hj1] at he
    constructor <;> omega
  · have hj1 : j=1 := by omega
    rw [hp,hj1] at he
    constructor <;> omega

private theorem n_six_relation (n j out : Nat)
    (hn : 13≤n) (hnu : n≤15) (hj : j≤1)
    (he : out=(n+j)%10+(n+1)%10) :
    out+19=2*n+j ∧ 7≤out := by
  have hq : (n+j)/10=1 := by omega
  have hq' : (n+1)/10=1 := by omega
  have hm := Nat.mod_add_div (n+j) 10
  have hm' := Nat.mod_add_div (n+1) 10
  rw [hq] at hm
  rw [hq'] at hm'
  constructor <;> omega

private theorem select_twelve (n : Nat)
    (hn : 7≤n) (hc : n=3 ∨ n=12) : n=12 := by omega

private theorem n_five_fifteen (n j : Nat) (hj : j≤1)
    (he : 12+19=2*n+j) : n=15 ∧ j=1 := by omega

private theorem n_four_maximum (p j : Nat)
    (hp : p=9 ∨ p=17 ∨ p=18) (hj : j≤1)
    (he : 15=(5+j)%10+p%10) : p=9 ∧ j=1 := by
  rw [small_port_mod 5 j (by decide) hj] at he
  rcases hp with hp | hp | hp
  · rw [hp] at he
    exact ⟨hp,by omega⟩
  · rw [hp] at he
    omega
  · rw [hp] at he
    omega

private theorem nine_low_one (r : Nat) (hr : r≤1)
    (hl : 1=(9+r)/10) : r=1 := by omega

private theorem remainder_upper (out n : Nat)
    (he : out=n%10) : out≤9 := by
  rw [he]
  exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))

private theorem nine_forced (p r : Nat)
    (hp : p≤9) (hr : r≤1)
    (hl : 1=(p+r)/10) : p=9 ∧ r=1 := by omega

private theorem final_low_impossible (j : Nat) (hj : j≤1)
    (hl : 1=(3+j)/10) : False := by omega

private theorem first_column (A L H : Nat → Nat → Nat) (r : Rules A L H)
    (h0 : A 0 1=8) (h1 : A 1 1=8) (h2 : A 2 1=17)
    (h3 : A 3 1=16) (h4 : A 4 1=14) (h5 : A 5 1=9)
    (h6 : A 6 1=0) (h7 : A 7 1=0) (h8 : A 8 1=0)
    (h9 : A 9 1=7)
    (l0 : L 0 1=0) (l1 : L 1 1=0) (l2 : L 2 1=0)
    (l3 : L 3 1=1) (l4 : L 4 1=0) (l5 : L 5 1=1)
    (l6 : L 6 1=0) (l7 : L 7 1=0) (l8 : L 8 1=0) :
    A 0 2=0 ∧ A 1 2=4 ∧ L 1 2=0 ∧ A 2 2=8 ∧
    A 3 2=11 ∧ L 3 2=1 ∧ A 4 2=4 ∧ A 5 2=9 ∧
    L 5 2=1 ∧ A 6 2=0 ∧ A 7 2=3 ∧ L 7 2=1 ∧ H 5 1=1 := by
  have hh0 : H 0 1=0 := high_zero (A 0 1) (H 0 0) (H 0 1)
    (by rw [h0]; decide) (r.bounds 0 (by decide) 0).2.2
    (r.high 0 (by decide) 1 (by decide) (by decide))
  have hh1 : H 1 1=0 := high_zero (A 1 1) (H 1 0) (H 1 1)
    (by rw [h1]; decide) (r.bounds 1 (by decide) 0).2.2
    (r.high 1 (by decide) 1 (by decide) (by decide))
  have hh2 : H 2 1=1 := high_one (A 2 1) (H 2 0) (H 2 1)
    (by rw [h2]; decide) (r.bounds 2 (by decide) 1).1
    (r.bounds 2 (by decide) 0).2.2
    (r.high 2 (by decide) 1 (by decide) (by decide))
  have hh3 : H 3 1=1 := high_one (A 3 1) (H 3 0) (H 3 1)
    (by rw [h3]; decide) (r.bounds 3 (by decide) 1).1
    (r.bounds 3 (by decide) 0).2.2
    (r.high 3 (by decide) 1 (by decide) (by decide))
  have hh4 : H 4 1=1 := high_one (A 4 1) (H 4 0) (H 4 1)
    (by rw [h4]; decide) (r.bounds 4 (by decide) 1).1
    (r.bounds 4 (by decide) 0).2.2
    (r.high 4 (by decide) 1 (by decide) (by decide))
  have hh5 : H 5 1=1 := by
    have hs : A 6 1=(A 5 1+L 5 1)%10+(A 5 1+H 5 0)%10 :=
      r.odd 5 (by decide) (by decide) 1 (by decide) (by decide)
    rw [h6,h5,l5] at hs
    have hr := nine_right_one (H 5 0) (r.bounds 5 (by decide) 0).2.2 hs
    have hh : H 5 1=(A 5 1+H 5 0)/10 :=
      r.high 5 (by decide) 1 (by decide) (by decide)
    simpa only [h5,hr] using hh
  have hh6 : H 6 1=0 := high_zero (A 6 1) (H 6 0) (H 6 1)
    (by rw [h6]; decide) (r.bounds 6 (by decide) 0).2.2
    (r.high 6 (by decide) 1 (by decide) (by decide))
  have hh7 : H 7 1=0 := high_zero (A 7 1) (H 7 0) (H 7 1)
    (by rw [h7]; decide) (r.bounds 7 (by decide) 0).2.2
    (r.high 7 (by decide) 1 (by decide) (by decide))
  have hh8 : H 8 1=0 := high_zero (A 8 1) (H 8 0) (H 8 1)
    (by rw [h8]; decide) (r.bounds 8 (by decide) 0).2.2
    (r.high 8 (by decide) 1 (by decide) (by decide))
  have v0 : A 0 2=0 := by
    have hs : A 1 1=(A 0 1+L 0 1)%10+(A 0 2+H 0 1)%10 :=
      r.even 0 (by decide) (by decide) 1 (by decide) (by decide)
    rw [h1,h0,l0,hh0,Nat.add_zero] at hs
    exact low_zero_value _ _ _
      ((r.low 0 (by decide) 1 (by decide) (by decide)).symm.trans l0)
      (Nat.add_left_cancel (show 8+0=8+A 0 2%10 from hs))
  have v2 : A 2 2=8 := by
    have hs : A 3 1=(A 2 1+L 2 1)%10+(A 2 2+H 2 1)%10 :=
      r.even 2 (by decide) (by decide) 1 (by decide) (by decide)
    rw [h3,h2,l2,hh2] at hs
    have hv := low_zero_shift (A 2 2) (L 2 2) 9
      ((r.low 2 (by decide) 1 (by decide) (by decide)).symm.trans l2)
      (by decide)
      (Nat.add_left_cancel (show 7+9=7+(A 2 2+1)%10 from hs))
    exact Nat.add_right_cancel (show A 2 2+1=8+1 from hv)
  have v4 : A 4 2=4 := by
    have hs : A 5 1=(A 4 1+L 4 1)%10+(A 4 2+H 4 1)%10 :=
      r.even 4 (by decide) (by decide) 1 (by decide) (by decide)
    rw [h5,h4,l4,hh4] at hs
    have hv := low_zero_shift (A 4 2) (L 4 2) 5
      ((r.low 4 (by decide) 1 (by decide) (by decide)).symm.trans l4)
      (by decide)
      (Nat.add_left_cancel (show 4+5=4+(A 4 2+1)%10 from hs))
    exact Nat.add_right_cancel (show A 4 2+1=4+1 from hv)
  have v6 : A 6 2=0 := by
    have hs : A 7 1=(A 6 1+L 6 1)%10+(A 6 2+H 6 1)%10 :=
      r.even 6 (by decide) (by decide) 1 (by decide) (by decide)
    rw [h7,h6,l6,hh6] at hs
    exact low_zero_value _ _ _
      ((r.low 6 (by decide) 1 (by decide) (by decide)).symm.trans l6)
      (by simpa only [Nat.add_zero,Nat.zero_mod,Nat.zero_add] using hs)
  have v8 : A 8 2=7 := by
    have hs : A 9 1=(A 8 1+L 8 1)%10+(A 8 2+H 8 1)%10 :=
      r.even 8 (by decide) (by decide) 1 (by decide) (by decide)
    rw [h9,h8,l8,hh8] at hs
    exact low_zero_value _ _ _
      ((r.low 8 (by decide) 1 (by decide) (by decide)).symm.trans l8)
      (by simpa only [Nat.add_zero,Nat.zero_mod,Nat.zero_add] using hs)
  have vk1 : A 1 2=4 ∧ L 1 2=0 := by
    have hs : A 2 2=(A 1 2+L 1 2)%10+(A 1 2+H 1 1)%10 :=
      r.odd 1 (by decide) (by decide) 2 (by decide) (by decide)
    rw [v2,hh1,Nat.add_zero] at hs
    exact double_eight _ _ (r.bounds 1 (by decide) 2).2.1
      (zero_odd_formula _ _ _
        ((r.low 1 (by decide) 1 (by decide) (by decide)).symm.trans l1) hs)
  have vk3 : A 3 2=11 ∧ L 3 2=1 := by
    have hs : A 4 2=(A 3 2+L 3 2)%10+(A 3 2+H 3 1)%10 :=
      r.odd 3 (by decide) (by decide) 2 (by decide) (by decide)
    rw [v4,hh3] at hs
    exact one_odd_four _ _ (r.bounds 3 (by decide) 2).1
      (r.bounds 3 (by decide) 2).2.1
      ((r.low 3 (by decide) 1 (by decide) (by decide)).symm.trans l3) hs
  have vk5 : A 5 2=9 ∧ L 5 2=1 := by
    have hs : A 6 2=(A 5 2+L 5 2)%10+(A 5 2+H 5 1)%10 :=
      r.odd 5 (by decide) (by decide) 2 (by decide) (by decide)
    rw [v6,hh5] at hs
    exact one_odd_zero _ _ (r.bounds 5 (by decide) 2).1
      (r.bounds 5 (by decide) 2).2.1
      ((r.low 5 (by decide) 1 (by decide) (by decide)).symm.trans l5) hs
  have vk7 : A 7 2=3 ∧ L 7 2=1 := by
    have hs : A 8 2=(A 7 2+L 7 2)%10+(A 7 2+H 7 1)%10 :=
      r.odd 7 (by decide) (by decide) 2 (by decide) (by decide)
    rw [v8,hh7,Nat.add_zero] at hs
    exact double_seven _ _ (r.bounds 7 (by decide) 2).2.1
      (zero_odd_formula _ _ _
        ((r.low 7 (by decide) 1 (by decide) (by decide)).symm.trans l7) hs)
  exact ⟨v0,vk1.1,vk1.2,v2,vk3.1,vk3.2,v4,vk5.1,vk5.2,v6,vk7.1,vk7.2,hh5⟩

/-- The complete shared-stencil contradiction. Every coefficient and carry
is taken from the same supplied arrays. No witness is replaced between windows. -/
theorem stencil_excluded (A L H : Nat → Nat → Nat) (r : Rules A L H)
    (h0 : A 0 1=8) (h1 : A 1 1=8) (h2 : A 2 1=17)
    (h3 : A 3 1=16) (h4 : A 4 1=14) (h5 : A 5 1=9)
    (h6 : A 6 1=0) (h7 : A 7 1=0) (h8 : A 8 1=0)
    (h9 : A 9 1=7)
    (l0 : L 0 1=0) (l1 : L 1 1=0) (l2 : L 2 1=0)
    (l3 : L 3 1=1) (l4 : L 4 1=0) (l5 : L 5 1=1)
    (l6 : L 6 1=0) (l7 : L 7 1=0) (l8 : L 8 1=0) : False := by
  obtain ⟨v0,v1,k1,v2,v3,k3,v4,v5,_k5,v6,v7,k7,hh5⟩ :=
    first_column A L H r h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
      l0 l1 l2 l3 l4 l5 l6 l7 l8
  have hv0 : H 0 2=0 := high_zero (A 0 2) (H 0 1) (H 0 2)
    (by rw [v0]; decide) (r.bounds 0 (by decide) 1).2.2
    (r.high 0 (by decide) 2 (by decide) (by decide))
  have hv1 : H 1 2=0 := high_zero (A 1 2) (H 1 1) (H 1 2)
    (by rw [v1]; decide) (r.bounds 1 (by decide) 1).2.2
    (r.high 1 (by decide) 2 (by decide) (by decide))
  have hv2 : H 2 2=0 := high_zero (A 2 2) (H 2 1) (H 2 2)
    (by rw [v2]; decide) (r.bounds 2 (by decide) 1).2.2
    (r.high 2 (by decide) 2 (by decide) (by decide))
  have hv3 : H 3 2=1 := high_one (A 3 2) (H 3 1) (H 3 2)
    (by rw [v3]; decide) (r.bounds 3 (by decide) 2).1
    (r.bounds 3 (by decide) 1).2.2
    (r.high 3 (by decide) 2 (by decide) (by decide))
  have hv4 : H 4 2=0 := high_zero (A 4 2) (H 4 1) (H 4 2)
    (by rw [v4]; decide) (r.bounds 4 (by decide) 1).2.2
    (r.high 4 (by decide) 2 (by decide) (by decide))
  have hv5 : H 5 2=1 := by
    have hs : H 5 2=(A 5 2+H 5 1)/10 :=
      r.high 5 (by decide) 2 (by decide) (by decide)
    simpa only [v5,hh5] using hs
  have hv6 : H 6 2=0 := high_zero (A 6 2) (H 6 1) (H 6 2)
    (by rw [v6]; decide) (r.bounds 6 (by decide) 1).2.2
    (r.high 6 (by decide) 2 (by decide) (by decide))
  have n0cases : A 0 3=4 ∨ A 0 3=13 := by
    have hs : A 1 2=(A 0 2+L 0 2)%10+(A 0 3+H 0 2)%10 :=
      r.even 0 (by decide) (by decide) 2 (by decide) (by decide)
    simp only [v0,v1,hv0,Nat.zero_add,Nat.add_zero,
      port_mod (L 0 2) (r.bounds 0 (by decide) 2).2.1] at hs
    have hx := residue_pair (A 0 3) (L 0 2) (L 0 3) 4
      (r.bounds 0 (by decide) 3).1 (r.bounds 0 (by decide) 2).2.1
      (r.bounds 0 (by decide) 3).2.1 (by decide) (by decide)
      (r.low 0 (by decide) 2 (by decide) (by decide)) hs
    exact hx.imp And.left And.left
  have n2cases : A 2 3=3 ∨ A 2 3=12 := by
    have hs : A 3 2=(A 2 2+L 2 2)%10+(A 2 3+H 2 2)%10 :=
      r.even 2 (by decide) (by decide) 2 (by decide) (by decide)
    simp only [v2,v3,hv2,Nat.add_zero,
      small_port_mod 8 (L 2 2) (by decide) (r.bounds 2 (by decide) 2).2.1] at hs
    have he : 3=L 2 2+A 2 3%10 :=
      Nat.add_left_cancel (show 8+3=8+(L 2 2+A 2 3%10) from
        (by simpa only [Nat.add_assoc] using hs))
    have hx := residue_pair (A 2 3) (L 2 2) (L 2 3) 3
      (r.bounds 2 (by decide) 3).1 (r.bounds 2 (by decide) 2).2.1
      (r.bounds 2 (by decide) 3).2.1 (by decide) (by decide)
      (r.low 2 (by decide) 2 (by decide) (by decide)) he
    exact hx.imp And.left And.left
  have n1lower : 3≤A 1 3 := initial_n_lower _ _ _ _ n0cases
    (r.bounds 0 (by decide) 3).2.1
    (show A 1 3=(A 0 3+L 0 3)%10+(A 0 4+H 0 3)%10 from
      r.even 0 (by decide) (by decide) 3 (by decide) (by decide))
  have n2 : A 2 3=12 := by
    have hs : A 2 3=(A 1 3+L 1 3)%10+(A 1 3+H 1 2)%10 :=
      r.odd 1 (by decide) (by decide) 3 (by decide) (by decide)
    rw [hv1,Nat.add_zero] at hs
    have he := zero_odd_formula _ _ _
      ((r.low 1 (by decide) 2 (by decide) (by decide)).symm.trans k1) hs
    exact (initial_n_selected _ _ _ (r.bounds 1 (by decide) 3).2.1
      n2cases he n1lower).2.2
  have n4cases : A 4 3=5 ∨ A 4 3=14 := by
    have hs : A 5 2=(A 4 2+L 4 2)%10+(A 4 3+H 4 2)%10 :=
      r.even 4 (by decide) (by decide) 2 (by decide) (by decide)
    simp only [v4,v5,hv4,Nat.add_zero,
      small_port_mod 4 (L 4 2) (by decide) (r.bounds 4 (by decide) 2).2.1] at hs
    have he : 5=L 4 2+A 4 3%10 :=
      Nat.add_left_cancel (show 4+5=4+(L 4 2+A 4 3%10) from
        (by simpa only [Nat.add_assoc] using hs))
    have hx := residue_pair (A 4 3) (L 4 2) (L 4 3) 5
      (r.bounds 4 (by decide) 3).1 (r.bounds 4 (by decide) 2).2.1
      (r.bounds 4 (by decide) 3).2.1 (by decide) (by decide)
      (r.low 4 (by decide) 2 (by decide) (by decide)) he
    exact hx.imp And.left And.left
  have n3upper : A 3 3≤12 := by
    have hs : A 3 3=(A 2 3+L 2 3)%10+(A 2 4+H 2 3)%10 :=
      r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    rw [n2] at hs
    exact twelve_even_upper _ _ _ (r.bounds 2 (by decide) 3).2.1
      (Nat.mod_lt _ (by decide)) hs
  have n34 : A 3 3=12 ∧ L 3 3=0 ∧ A 4 3=5 := by
    have hs : A 4 3=(A 3 3+L 3 3)%10+(A 3 3+H 3 2)%10 :=
      r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
    rw [hv3] at hs
    exact middle_n_selected _ _ _ n3upper
      (r.bounds 3 (by decide) 3).2.1
      ((r.low 3 (by decide) 2 (by decide) (by decide)).symm.trans k3)
      hs n4cases
  have n3 : A 3 3=12 := n34.1
  have j3 : L 3 3=0 := n34.2.1
  have n4 : A 4 3=5 := n34.2.2
  have hn2 : H 2 3=1 := high_one (A 2 3) (H 2 2) (H 2 3)
    (by rw [n2]; decide) (r.bounds 2 (by decide) 3).1
    (r.bounds 2 (by decide) 2).2.2
    (r.high 2 (by decide) 3 (by decide) (by decide))
  have hn3 : H 3 3=1 := high_one (A 3 3) (H 3 2) (H 3 3)
    (by rw [n3]; decide) (r.bounds 3 (by decide) 3).1
    (r.bounds 3 (by decide) 2).2.2
    (r.high 3 (by decide) 3 (by decide) (by decide))
  have hn4 : H 4 3=0 := high_zero (A 4 3) (H 4 2) (H 4 3)
    (by rw [n4]; decide) (r.bounds 4 (by decide) 2).2.2
    (r.high 4 (by decide) 3 (by decide) (by decide))
  have p2 : A 2 4=18 := by
    have hs : A 3 3=(A 2 3+L 2 3)%10+(A 2 4+H 2 3)%10 :=
      r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    rw [n3,n2,hn2] at hs
    exact (middle_saturation _ _ _ (r.bounds 2 (by decide) 4).1
      (r.bounds 2 (by decide) 4).2.1 (r.bounds 2 (by decide) 3).2.1
      (r.low 2 (by decide) 3 (by decide) (by decide)) hs).1
  have p3lower : 8≤A 3 4 := by
    have hs : A 3 4=(A 2 4+L 2 4)%10+(A 2 5+H 2 4)%10 :=
      r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    rw [p2] at hs
    exact eighteen_even_lower _ _ _ (r.bounds 2 (by decide) 4).2.1 hs
  have p3upper : A 3 4≤9 := quotient_zero_upper _ _
    ((r.low 3 (by decide) 3 (by decide) (by decide)).symm.trans j3)
  have p4cases : A 4 4=9 ∨ A 4 4=17 ∨ A 4 4=18 := by
    have hs : A 4 4=(A 3 4+L 3 4)%10+(A 3 4+H 3 3)%10 :=
      r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)
    rw [hn3] at hs
    exact p_four_cases _ _ _ p3lower p3upper (r.bounds 3 (by decide) 4).2.1
      ((r.low 3 (by decide) 3 (by decide) (by decide)).symm.trans j3) hs
  have n5range : 13≤A 5 3 ∧ A 5 3≤15 := by
    have hs : A 5 3=(A 4 3+L 4 3)%10+(A 4 4+H 4 3)%10 :=
      r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
    rw [n4,hn4,Nat.add_zero] at hs
    exact n_five_range _ _ _ _ p4cases
      (r.bounds 4 (by decide) 4).2.1 (r.bounds 4 (by decide) 3).2.1
      (r.low 4 (by decide) 3 (by decide) (by decide)) hs
  have n6rel : A 6 3+19=2*A 5 3+L 5 3 ∧ 7≤A 6 3 := by
    have hs : A 6 3=(A 5 3+L 5 3)%10+(A 5 3+H 5 2)%10 :=
      r.odd 5 (by decide) (by decide) 3 (by decide) (by decide)
    rw [hv5] at hs
    exact n_six_relation _ _ _ n5range.1 n5range.2
      (r.bounds 5 (by decide) 3).2.1 hs
  have n6 : A 6 3=12 := by
    have hs : A 7 2=(A 6 2+L 6 2)%10+(A 6 3+H 6 2)%10 :=
      r.even 6 (by decide) (by decide) 2 (by decide) (by decide)
    simp only [v6,v7,hv6,Nat.zero_add,Nat.add_zero,
      port_mod (L 6 2) (r.bounds 6 (by decide) 2).2.1] at hs
    have hx := residue_pair (A 6 3) (L 6 2) (L 6 3) 3
      (r.bounds 6 (by decide) 3).1 (r.bounds 6 (by decide) 2).2.1
      (r.bounds 6 (by decide) 3).2.1 (by decide) (by decide)
      (r.low 6 (by decide) 2 (by decide) (by decide)) hs
    exact select_twelve _ n6rel.2 (hx.imp And.left And.left)
  have n5j5 : A 5 3=15 ∧ L 5 3=1 := by
    have hs := n6rel.1
    rw [n6] at hs
    exact n_five_fifteen _ _ (r.bounds 5 (by decide) 3).2.1 hs
  have n5 : A 5 3=15 := n5j5.1
  have j5 : L 5 3=1 := n5j5.2
  have p4j4 : A 4 4=9 ∧ L 4 3=1 := by
    have hs : A 5 3=(A 4 3+L 4 3)%10+(A 4 4+H 4 3)%10 :=
      r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
    rw [n5,n4,hn4,Nat.add_zero] at hs
    exact n_four_maximum _ _ p4cases (r.bounds 4 (by decide) 3).2.1 hs
  have p4 : A 4 4=9 := p4j4.1
  have j4 : L 4 3=1 := p4j4.2
  have r4 : L 4 4=1 := by
    have hs : L 4 3=(A 4 4+L 4 4)/10 :=
      r.low 4 (by decide) 3 (by decide) (by decide)
    rw [j4,p4] at hs
    exact nine_low_one _ (r.bounds 4 (by decide) 4).2.1 hs
  have hp4 : H 4 4=0 := by
    have hs : H 4 4=(A 4 4+H 4 3)/10 :=
      r.high 4 (by decide) 4 (by decide) (by decide)
    simpa only [p4,hn4] using hs
  have p5upper : A 5 4≤9 := by
    have hs : A 5 4=(A 4 4+L 4 4)%10+(A 4 5+H 4 4)%10 :=
      r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    rw [p4,r4,hp4] at hs
    have hten : (9+1)%10=0 := by decide
    exact remainder_upper (A 5 4) (A 4 5) (by
      simpa only [hten,Nat.add_zero,Nat.zero_add] using hs)
  have p5r5 : A 5 4=9 ∧ L 5 4=1 := by
    have hs : L 5 3=(A 5 4+L 5 4)/10 :=
      r.low 5 (by decide) 3 (by decide) (by decide)
    rw [j5] at hs
    exact nine_forced _ _ p5upper (r.bounds 5 (by decide) 4).2.1 hs
  have hn5 : H 5 3=1 := high_one (A 5 3) (H 5 2) (H 5 3)
    (by rw [n5]; decide) (r.bounds 5 (by decide) 3).1
    (r.bounds 5 (by decide) 2).2.2
    (r.high 5 (by decide) 3 (by decide) (by decide))
  have p6 : A 6 4=0 := by
    have hs : A 6 4=(A 5 4+L 5 4)%10+(A 5 4+H 5 3)%10 :=
      r.odd 5 (by decide) (by decide) 4 (by decide) (by decide)
    simpa only [p5r5.1,p5r5.2,hn5] using hs
  have j6 : L 6 3=0 := high_zero (A 6 4) (L 6 4) (L 6 3)
    (by rw [p6]; decide) (r.bounds 6 (by decide) 4).2.1
    (r.low 6 (by decide) 3 (by decide) (by decide))
  have hn6 : H 6 3=1 := high_one (A 6 3) (H 6 2) (H 6 3)
    (by rw [n6]; decide) (r.bounds 6 (by decide) 3).1
    (r.bounds 6 (by decide) 2).2.2
    (r.high 6 (by decide) 3 (by decide) (by decide))
  have n7 : A 7 3=3 := by
    have hs : A 7 3=(A 6 3+L 6 3)%10+(A 6 4+H 6 3)%10 :=
      r.even 6 (by decide) (by decide) 3 (by decide) (by decide)
    simpa only [n6,j6,p6,hn6] using hs
  have hl : L 7 2=(A 7 3+L 7 3)/10 :=
    r.low 7 (by decide) 2 (by decide) (by decide)
  rw [k7,n7] at hl
  exact final_low_impossible _ (r.bounds 7 (by decide) 3).2.1 hl

private theorem complemented_column (p c : Nat) (hp : p≤18) (hc : c≤1) :
    (18-p+(1-c))%10=9-(p+c)%10 ∧
    (18-p+(1-c))/10=1-(p+c)/10 := by
  have hs := P196.PaperCarryCentralizer.complement_column
    (b:=10) (p:=p) (c:=c) (by decide) hp hc
  exact ⟨congrArg Prod.fst hs,congrArg Prod.snd hs⟩

private theorem complemented_update (p l n h q : Nat)
    (hp : p≤18) (hl : l≤1) (hn : n≤18) (hh : h≤1)
    (he : q=(p+l)%10+(n+h)%10) :
    18-q=(18-p+(1-l))%10+(18-n+(1-h))%10 := by
  rw [(complemented_column p l hp hl).1,
    (complemented_column n h hn hh).1,he]
  have hx := Nat.mod_lt (p+l) (show 0<10 by decide)
  have hy := Nat.mod_lt (n+h) (show 0<10 by decide)
  omega

/-- Existing scalar carry complement transports this restricted SAME-array
stencil. No bound on the ninth target coefficient or inlet is requested. -/
theorem complement_rules (A L H : Nat → Nat → Nat) (r : Rules A L H) :
    Rules (fun i d => 18-A i d) (fun i d => 1-L i d)
      (fun i d => 1-H i d) := by
  constructor
  · intro i _hi d
    exact ⟨Nat.sub_le 18 (A i d),Nat.sub_le 1 (L i d),Nat.sub_le 1 (H i d)⟩
  · intro i hi d hd hd3
    have hb := r.bounds i hi (d+1)
    change 1-L i d=(18-A i (d+1)+(1-L i (d+1)))/10
    rw [(complemented_column _ _ hb.1 hb.2.1).2,r.low i hi d hd hd3]
  · intro i hi d hd hd4
    have ha := (r.bounds i hi d).1
    have hh := (r.bounds i hi (d-1)).2.2
    change 1-H i d=(18-A i d+(1-H i (d-1)))/10
    rw [(complemented_column _ _ ha hh).2,r.high i hi d hd hd4]
  · intro i hi he d hd hd4
    have hb := r.bounds i hi d
    have hn := (r.bounds i hi (d+1)).1
    exact complemented_update _ _ _ _ _ hb.1 hb.2.1 hn hb.2.2
      (r.even i hi he d hd hd4)
  · intro i hi he d hd hd4
    have hi8 : i≤8 := Nat.le_trans hi (by decide)
    have hb := r.bounds i hi8 d
    have hh := (r.bounds i hi8 (d-1)).2.2
    exact complemented_update _ _ _ _ _ hb.1 hb.2.1 hb.1 hh
      (r.odd i hi he d hd hd4)

/-- Fixed clock rotation changes only the local coefficient and port
readouts. Absolute even/odd update parity is unchanged. -/
theorem normalized_rules (A L H : Nat → Nat → Nat) (r : Rules A L H)
    (rotation : Nat) :
    Rules (fun i d => normalizeCoefficient rotation (A i d))
      (fun i d => normalizeInlet rotation (L i d))
      (fun i d => normalizeInlet rotation (H i d)) := by
  by_cases hr : rotation%2=0
  · have ha : (fun i d => normalizeCoefficient rotation (A i d))=A := by
      funext i d
      simp only [normalizeCoefficient,if_pos hr]
    have hl : (fun i d => normalizeInlet rotation (L i d))=L := by
      funext i d
      simp only [normalizeInlet,if_pos hr]
    have hh : (fun i d => normalizeInlet rotation (H i d))=H := by
      funext i d
      simp only [normalizeInlet,if_pos hr]
    rw [ha,hl,hh]
    exact r
  · have ha : (fun i d => normalizeCoefficient rotation (A i d))=
        (fun i d => 18-A i d) := by
      funext i d
      simp only [normalizeCoefficient,if_neg hr]
    have hl : (fun i d => normalizeInlet rotation (L i d))=
        (fun i d => 1-L i d) := by
      funext i d
      simp only [normalizeInlet,if_neg hr]
    have hh : (fun i d => normalizeInlet rotation (H i d))=
        (fun i d => 1-H i d) := by
      funext i d
      simp only [normalizeInlet,if_neg hr]
    rw [ha,hl,hh]
    exact complement_rules A L H r

/-- All five rules are direct applications of the accepted physical API.
The origin margin is five, and every carry/bound is read at a source row. -/
theorem fields_rules {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+9≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+9 → origin u+5≤c) :
    Rules (fun i d => Fields.column E (t+i) (c-d))
      (fun i d => Fields.inlet E (t+i) (c-d))
      (fun i d => Fields.high E (t+i) (c-d)) := by
  constructor
  · intro i hi d
    exact ⟨Physical.column_bound E h (t+i) (c-d) (by omega),
      Physical.inlet_bound E h (t+i) (c-d) (by omega),
      Physical.high_bound E h (t+i) (c-d) (by omega)⟩
  · intro i hi d hd hd3
    have hou := ho (t+i) (by omega) (by omega)
    have hs := Physical.inlet_step E h (t+i) (c-(d+1))
      (by omega) (by omega) (by omega)
    have hp : c-(d+1)+1=c-d := by omega
    simpa only [hp] using hs
  · intro i hi d hd hd4
    have hou := ho (t+i) (by omega) (by omega)
    have hs := Physical.high_step E h (t+i) (c-d)
      (by omega) (by omega) (by omega)
    have hp : c-d+1=c-(d-1) := by omega
    simpa only [hp] using hs
  · intro i hi he d hd hd4
    have hou := ho (t+i) (by omega) (by omega)
    have hov := ho (t+i+1) (by omega) (by omega)
    have hg : growth (t+i)=1 := by unfold growth; omega
    have hs := Physical.column_step E h (t+i) (c-d)
      (by omega) (by omega) (by omega) (by omega)
    have hsub : c-d-1=c-(d+1) := by omega
    have hp : c-(d+1)+1=c-d := by omega
    simpa only [hg,hsub,hp,Nat.add_assoc] using hs
  · intro i hi he d hd hd4
    have hou := ho (t+i) (by omega) (by omega)
    have hov := ho (t+i+1) (by omega) (by omega)
    have hg : growth (t+i)=0 := by unfold growth; omega
    have hs := Physical.column_step E h (t+i) (c-d)
      (by omega) (by omega) (by omega) (by omega)
    have hp : c-d+1=c-(d-1) := by omega
    simpa only [hg,Nat.sub_zero,hp,Nat.add_assoc] using hs

/-- Finite actual-field exclusion. Target9 may equal T; its inlet is free. -/
theorem no_even_eight_eight_seventeen_sixteen_fourteen_nine_zero_zero_zero_seven {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+9≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+9 → origin u+5≤c)
    (h0 : Fields.column E t (c-1)=8)
    (h1 : Fields.column E (t+1) (c-1)=8)
    (h2 : Fields.column E (t+2) (c-1)=17)
    (h3 : Fields.column E (t+3) (c-1)=16)
    (h4 : Fields.column E (t+4) (c-1)=14)
    (h5 : Fields.column E (t+5) (c-1)=9)
    (h6 : Fields.column E (t+6) (c-1)=0)
    (h7 : Fields.column E (t+7) (c-1)=0)
    (h8 : Fields.column E (t+8) (c-1)=0)
    (h9 : Fields.column E (t+9) (c-1)=7)
    (l0 : Fields.inlet E t (c-1)=0)
    (l1 : Fields.inlet E (t+1) (c-1)=0)
    (l2 : Fields.inlet E (t+2) (c-1)=0)
    (l3 : Fields.inlet E (t+3) (c-1)=1)
    (l4 : Fields.inlet E (t+4) (c-1)=0)
    (l5 : Fields.inlet E (t+5) (c-1)=1)
    (l6 : Fields.inlet E (t+6) (c-1)=0)
    (l7 : Fields.inlet E (t+7) (c-1)=0)
    (l8 : Fields.inlet E (t+8) (c-1)=0) : False := by
  exact stencil_excluded
    (fun i d => Fields.column E (t+i) (c-d))
    (fun i d => Fields.inlet E (t+i) (c-d))
    (fun i d => Fields.high E (t+i) (c-d))
    (fields_rules E h t c ht hc heven ho)
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 l0 l1 l2 l3 l4 l5 l6 l7 l8

/-- Specialization to the genuine original First228 field construction. -/
theorem first228_no_even_eight_eight_seventeen_sixteen_fourteen_nine_zero_zero_zero_seven
    (Q : Nat → List Nat) (h : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+9 → origin u+5≤c)
    (h0 : Fields.column (edge228 Q) t (c-1)=8)
    (h1 : Fields.column (edge228 Q) (t+1) (c-1)=8)
    (h2 : Fields.column (edge228 Q) (t+2) (c-1)=17)
    (h3 : Fields.column (edge228 Q) (t+3) (c-1)=16)
    (h4 : Fields.column (edge228 Q) (t+4) (c-1)=14)
    (h5 : Fields.column (edge228 Q) (t+5) (c-1)=9)
    (h6 : Fields.column (edge228 Q) (t+6) (c-1)=0)
    (h7 : Fields.column (edge228 Q) (t+7) (c-1)=0)
    (h8 : Fields.column (edge228 Q) (t+8) (c-1)=0)
    (h9 : Fields.column (edge228 Q) (t+9) (c-1)=7)
    (l0 : Fields.inlet (edge228 Q) t (c-1)=0)
    (l1 : Fields.inlet (edge228 Q) (t+1) (c-1)=0)
    (l2 : Fields.inlet (edge228 Q) (t+2) (c-1)=0)
    (l3 : Fields.inlet (edge228 Q) (t+3) (c-1)=1)
    (l4 : Fields.inlet (edge228 Q) (t+4) (c-1)=0)
    (l5 : Fields.inlet (edge228 Q) (t+5) (c-1)=1)
    (l6 : Fields.inlet (edge228 Q) (t+6) (c-1)=0)
    (l7 : Fields.inlet (edge228 Q) (t+7) (c-1)=0)
    (l8 : Fields.inlet (edge228 Q) (t+8) (c-1)=0) : False := by
  exact no_even_eight_eight_seventeen_sixteen_fourteen_nine_zero_zero_zero_seven (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+9)) t c
    (Nat.le_refl _) hc heven ho
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 l0 l1 l2 l3 l4 l5 l6 l7 l8

/-- The identical exclusion for raw normalized observations at one fixed
rotation. Complementation is confined to the local arrays; no alternate
global Fields object or temporal return is constructed. -/
theorem fields_normalized_no_even_eight_eight_seventeen_sixteen_fourteen_nine_zero_zero_zero_seven {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation t c : Nat)
    (ht : t+9≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+9 → origin u+5≤c)
    (h0 : normalizeCoefficient rotation (Fields.column E t (c-1))=8)
    (h1 : normalizeCoefficient rotation (Fields.column E (t+1) (c-1))=8)
    (h2 : normalizeCoefficient rotation (Fields.column E (t+2) (c-1))=17)
    (h3 : normalizeCoefficient rotation (Fields.column E (t+3) (c-1))=16)
    (h4 : normalizeCoefficient rotation (Fields.column E (t+4) (c-1))=14)
    (h5 : normalizeCoefficient rotation (Fields.column E (t+5) (c-1))=9)
    (h6 : normalizeCoefficient rotation (Fields.column E (t+6) (c-1))=0)
    (h7 : normalizeCoefficient rotation (Fields.column E (t+7) (c-1))=0)
    (h8 : normalizeCoefficient rotation (Fields.column E (t+8) (c-1))=0)
    (h9 : normalizeCoefficient rotation (Fields.column E (t+9) (c-1))=7)
    (l0 : normalizeInlet rotation (Fields.inlet E t (c-1))=0)
    (l1 : normalizeInlet rotation (Fields.inlet E (t+1) (c-1))=0)
    (l2 : normalizeInlet rotation (Fields.inlet E (t+2) (c-1))=0)
    (l3 : normalizeInlet rotation (Fields.inlet E (t+3) (c-1))=1)
    (l4 : normalizeInlet rotation (Fields.inlet E (t+4) (c-1))=0)
    (l5 : normalizeInlet rotation (Fields.inlet E (t+5) (c-1))=1)
    (l6 : normalizeInlet rotation (Fields.inlet E (t+6) (c-1))=0)
    (l7 : normalizeInlet rotation (Fields.inlet E (t+7) (c-1))=0)
    (l8 : normalizeInlet rotation (Fields.inlet E (t+8) (c-1))=0) : False := by
  exact stencil_excluded
    (fun i d => normalizeCoefficient rotation (Fields.column E (t+i) (c-d)))
    (fun i d => normalizeInlet rotation (Fields.inlet E (t+i) (c-d)))
    (fun i d => normalizeInlet rotation (Fields.high E (t+i) (c-d)))
    (normalized_rules
      (fun i d => Fields.column E (t+i) (c-d))
      (fun i d => Fields.inlet E (t+i) (c-d))
      (fun i d => Fields.high E (t+i) (c-d))
      (fields_rules E h t c ht hc heven ho) rotation)
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 l0 l1 l2 l3 l4 l5 l6 l7 l8

/-- Genuine First228 specialization of the fixed-rotation readout theorem. -/
theorem first228_normalized_no_even_eight_eight_seventeen_sixteen_fourteen_nine_zero_zero_zero_seven
    (Q : Nat → List Nat) (h : First228 Q) (rotation t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+9 → origin u+5≤c)
    (h0 : normalizeCoefficient rotation (Fields.column (edge228 Q) t (c-1))=8)
    (h1 : normalizeCoefficient rotation (Fields.column (edge228 Q) (t+1) (c-1))=8)
    (h2 : normalizeCoefficient rotation (Fields.column (edge228 Q) (t+2) (c-1))=17)
    (h3 : normalizeCoefficient rotation (Fields.column (edge228 Q) (t+3) (c-1))=16)
    (h4 : normalizeCoefficient rotation (Fields.column (edge228 Q) (t+4) (c-1))=14)
    (h5 : normalizeCoefficient rotation (Fields.column (edge228 Q) (t+5) (c-1))=9)
    (h6 : normalizeCoefficient rotation (Fields.column (edge228 Q) (t+6) (c-1))=0)
    (h7 : normalizeCoefficient rotation (Fields.column (edge228 Q) (t+7) (c-1))=0)
    (h8 : normalizeCoefficient rotation (Fields.column (edge228 Q) (t+8) (c-1))=0)
    (h9 : normalizeCoefficient rotation (Fields.column (edge228 Q) (t+9) (c-1))=7)
    (l0 : normalizeInlet rotation (Fields.inlet (edge228 Q) t (c-1))=0)
    (l1 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+1) (c-1))=0)
    (l2 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+2) (c-1))=0)
    (l3 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+3) (c-1))=1)
    (l4 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+4) (c-1))=0)
    (l5 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+5) (c-1))=1)
    (l6 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+6) (c-1))=0)
    (l7 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+7) (c-1))=0)
    (l8 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+8) (c-1))=0) : False := by
  exact fields_normalized_no_even_eight_eight_seventeen_sixteen_fourteen_nine_zero_zero_zero_seven (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+9)) rotation t c
    (Nat.le_refl _) hc heven ho
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 l0 l1 l2 l3 l4 l5 l6 l7 l8

#print axioms stencil_excluded
#print axioms complement_rules
#print axioms normalized_rules
#print axioms fields_rules
#print axioms no_even_eight_eight_seventeen_sixteen_fourteen_nine_zero_zero_zero_seven
#print axioms first228_no_even_eight_eight_seventeen_sixteen_fourteen_nine_zero_zero_zero_seven
#print axioms fields_normalized_no_even_eight_eight_seventeen_sixteen_fourteen_nine_zero_zero_zero_seven
#print axioms first228_normalized_no_even_eight_eight_seventeen_sixteen_fourteen_nine_zero_zero_zero_seven
end UniformSixRelaxationProbe.EvenEightEightSeventeenTurn
