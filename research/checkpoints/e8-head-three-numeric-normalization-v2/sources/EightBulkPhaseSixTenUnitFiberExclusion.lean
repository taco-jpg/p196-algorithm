import P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions

/-!
SOURCE ONLY, UNCOMPILED.
The same early rows and overwritten boundary ports exclude a phase-six
second coefficient ten followed by two coefficients in the unit fiber.
All current cells are at most eleven; their successor scans may be twelve.
No interval, residue label, independent exterior bit, or return is selected.
-/
namespace NeutralNineCap.EightBulkPhaseSixTenUnitFiberExclusion

open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts
open NeutralNineCap.EightBulkPhaseSevenLeftCropSeam

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

private structure EarlyTrace (A L H : Nat → Nat → Nat) : Prop where
  bounds : ∀ u j, A u j≤18
  bits : ∀ u j, H u j≤1
  low : ∀ u j, 8≤j → j≤11 → L u (j+1)=(A u j+L u j)/10
  high : ∀ u j, 8≤j → j≤11 → H u j=(A u j+H u (j+1))/10
  step : ∀ u, 2≤u → u≤5 → ∀ j, 9≤j → j≤11 →
    A (u+1) j=if u%2=0 then
      (A u j+L u j)%10+(A u (j-1)+H u j)%10
    else (A u j+L u j)%10+(A u j+H u (j+1))%10
  low_ports : ∀ u, 2≤u → u≤5 → L u 8=if u%2=0 then 1 else 0
  first_cells : A 2 8=0 ∧ A 3 8=10 ∧ A 4 8=0 ∧ A 5 8=10
  odd_ports : H 3 9=0 ∧ H 5 9=0

private theorem actual_early_trace
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) :
    EarlyTrace
      (fun u j => cell (fullRow k R u) j)
      (fun u j => lowAt (fullRow k R u) (rightFrameAt u).lowIn j)
      (fun u j => highAt (fullRow k R u) (rightFrameAt u).highIn j) := by
  have profile := returning_phase_two_seven_first_cap_zero_profile
    k R hk h (by omega)
  rcases profile with ⟨a2,a3,a4,a5,_a6,_a7,h3,h5,_h7⟩
  refine { bounds := ?_, bits := ?_, low := ?_, high := ?_, step := ?_, low_ports := ?_, first_cells := ⟨a2,a3,a4,a5⟩, odd_ports := ⟨h3,h5⟩ }
  · intro u j
    exact existingSeamHeadCellBound (fullRow k R u)
      (existingSeamHeadEdge k R hk h u).1 j
  · intro u j
    exact existingSeamHeadHighBound (fullRow k R u)
      (existingSeamHeadEdge k R hk h u).1
      (rightFrameAt u).highIn j (existingSeamHeadFrameHigh u)
  · intro u j _hj0 hj1
    exact existingSeamHeadLowSucc (fullRow k R u) (rightFrameAt u).lowIn j
      (by rw [existingSeamHeadLength k R hk h]; omega)
  · intro u j _hj0 hj1
    exact existingSeamHeadHighSucc (fullRow k R u) (rightFrameAt u).highIn j
      (by rw [existingSeamHeadLength k R hk h]; omega)
  · intro u hu0 hu1 j hj0 hj1
    have crop : (rightFrameAt u).targetLeft.length=0 := by
      have cases : u=2 ∨ u=3 ∨ u=4 ∨ u=5 := by omega
      rcases cases with rfl | rfl | rfl | rfl <;> rfl
    have edge := right_cap_interior_step u j
      (fullRow k R u) (fullRow k R (u+1)) (existingSeamHeadEdge k R hk h u)
      (by omega) (by rw [existingSeamHeadLength k R hk h]; omega)
      (by rw [crop]; omega)
      (by rw [crop,Nat.sub_zero,existingSeamHeadLength k R hk h]; omega)
    simpa only [cell,crop,Nat.sub_zero] using edge
  · intro u hu0 hu1
    exact (returning_phase_two_six_left_ports k R hk h u hu0 (by omega)).1

private theorem second_profile
    (w c b g y f : Nat)
    (hw : w≤18) (hc : c≤1) (hb : b≤18) (hg : g≤1)
    (hy : y≤18) (hf : f≤1)
    (qw : (w+c)/10=0) (qy : (y+f)/10=0)
    (eb : b=(w+1)%10+(w+c)%10)
    (ey : y=b%10+(b+g)/10)
    (out : 10=(y+1)%10+(y+f)%10) :
    y=4 ∧ f=1 ∧ ((w=1 ∧ c=1 ∧ b=4) ∨ (w=6 ∧ c=0 ∧ b=13)) := by
  have ysmall : y≤8 := by
    have bound : y≤9 := by omega
    by_contra bad
    have nine : y=9 := by omega
    subst y
    omega
  have ym1 : (y+1)%10=y+1 := Nat.mod_eq_of_lt (by omega)
  have ymf : (y+f)%10=y+f := Nat.mod_eq_of_lt (by omega)
  rw [ym1,ymf] at out
  have yf : y=4 ∧ f=1 := by omega
  have bf : b=4 ∨ b=13 := by
    by_cases small : b≤8
    · have quotient : (b+g)/10=0 := by omega
      rw [quotient,Nat.mod_eq_of_lt (show b<10 by omega)] at ey
      omega
    · by_cases nine : b=9
      · subst b
        omega
      · have quotient : (b+g)/10=1 := by omega
        rw [quotient] at ey
        omega
  have wsmall : w≤8 := by
    have bound : w≤9 := by omega
    by_contra bad
    have nine : w=9 := by omega
    subst w
    rcases bf with four | thirteen <;> omega
  rw [Nat.mod_eq_of_lt (show w+1<10 by omega),
    Nat.mod_eq_of_lt (show w+c<10 by omega)] at eb
  refine ⟨yf.1,yf.2,?_⟩
  rcases bf with four | thirteen
  · exact Or.inl ⟨by omega,by omega,four⟩
  · exact Or.inr ⟨by omega,by omega,thirteen⟩

private theorem normalized_one_six
    (a h w : Nat) (ha : a≤18) (hh : h≤1)
    (heq : w=a%10+(a+h)/10) :
    (w=1 → a=1 ∨ a=10) ∧ (w=6 → a=6 ∨ a=15) := by
  by_cases small : a≤8
  · have quotient : (a+h)/10=0 := by omega
    rw [quotient,Nat.mod_eq_of_lt (show a<10 by omega)] at heq
    constructor <;> intro value <;> omega
  · by_cases nine : a=9
    · subst a
      constructor <;> intro value <;> omega
    · have quotient : (a+h)/10=1 := by omega
      rw [quotient] at heq
      constructor <;> intro value <;> omega

private theorem third_profile
    (b x g u f z : Nat)
    (hb : b=4 ∨ b=13) (hx : x≤18) (hg : g≤1)
    (hu : u≤18) (hf : f≤1) (hz : z=1 ∨ z=10)
    (eu : u=(x+b/10)%10+(b+(x+g)/10)%10)
    (quotient : (u+f)/10=1)
    (ez : z=u%10+(u+f)%10) :
    u=10 ∧ f=1 ∧ z=1 ∧ (x=6 ∨ x=15) := by
  have qbit : (x+g)/10≤1 := by omega
  have digit : (x+b/10)%10<10 := Nat.mod_lt _ (by decide)
  have upper : u≤14 := by rcases hb with four | thirteen <;> omega
  have not_nine : u≠9 := by
    intro nine
    subst u
    rcases hz with one | ten <;> omega
  have lower : 10≤u := by omega
  have uf : u=10 ∧ f=1 ∧ z=1 := by
    rcases hz with one | ten <;> omega
  refine ⟨uf.1,uf.2.1,uf.2.2,?_⟩
  by_cases small : x≤8
  · have q : (x+g)/10=0 := by omega
    rw [q] at eu
    rcases hb with four | thirteen <;> omega
  · by_cases nine : x=9
    · subst x
      rcases hb with four | thirteen <;> omega
    · have q : (x+g)/10=1 := by omega
      rw [q] at eu
      rcases hb with four | thirteen <;> omega

private theorem high_six_fifteen
    (z f x : Nat) (hz : z≤18) (hf : f≤1)
    (quotient : (z+f)/10=1)
    (heq : x=z%10+(z+f)%10)
    (hx : x=6 ∨ x=15) : 13≤z := by
  rcases hx with six | fifteen <;> omega

private theorem low_six_fifteen
    (z f x : Nat) (hz : z≤18) (hf : f≤1)
    (quotient : (z+f)/10=0)
    (heq : x=z%10+(z+f)%10)
    (hx : x=6 ∨ x=15) :
    (z=3 ∧ f=0 ∧ x=6) ∨ (z=7 ∧ f=1 ∧ x=15) := by
  have zm : z%10=z := Nat.mod_eq_of_lt (by omega)
  have zfm : (z+f)%10=z+f := Nat.mod_eq_of_lt (by omega)
  rw [zm,zfm] at heq
  rcases hx with six | fifteen
  · exact Or.inl ⟨by omega,by omega,six⟩
  · exact Or.inr ⟨by omega,by omega,fifteen⟩

private theorem even_six_seven
    (b z f : Nat) (hb : b=6 ∨ b=15) (hz : z≤18) (hf : f≤1)
    (heq : 7=(z+b/10)%10+(b+(z+f)/10)%10) :
    z=1 ∨ z=10 := by
  by_cases small : z≤8
  · have quotient : (z+f)/10=0 := by omega
    rw [quotient] at heq
    rcases hb with six | fifteen <;> omega
  · by_cases nine : z=9
    · subst z
      rcases hb with six | fifteen <;> omega
    · have quotient : (z+f)/10=1 := by omega
      rw [quotient] at heq
      rcases hb with six | fifteen <;> omega

private theorem last_small_output
    (a h x g v : Nat) (ha : a≤11) (hh : h≤1) (hg : g≤1)
    (quotient : (a+h)/10=1)
    (ex : x=a%10+(a+h)%10)
    (ev : v=(x+1)%10+(15+(x+g)/10)%10) : v≤9 := by
  have alternatives : x=9 ∨ x≤3 := by omega
  rcases alternatives with nine | small
  · rw [nine] at ev
    omega
  · have q : (x+g)/10=0 := by omega
    rw [q] at ev
    omega

private theorem early_ten_unit_impossible
    (A L H : Nat → Nat → Nat) (tr : EarlyTrace A L H)
    (h9 : A 6 9=10) (h10 : A 6 10=1 ∨ A 6 10=10)
    (h11 : A 6 11=1 ∨ A 6 11=10) : False := by
  rcases tr.first_cells with ⟨a28,a38,a48,a58⟩
  rcases tr.odd_ports with ⟨h39,h59⟩
  have digit (u j : Nat) : H u j%10=H u j := by
    have bit := tr.bits u j
    exact Nat.mod_eq_of_lt (by omega)
  have l29 : L 2 9=0 := by
    have step := tr.low 2 8 (by decide) (by decide)
    change L 2 9=(A 2 8+L 2 8)/10 at step
    have port := tr.low_ports 2 (by decide) (by decide)
    change L 2 8=1 at port
    omega
  have l39 : L 3 9=1 := by
    have step := tr.low 3 8 (by decide) (by decide)
    change L 3 9=(A 3 8+L 3 8)/10 at step
    have port := tr.low_ports 3 (by decide) (by decide)
    change L 3 8=0 at port
    omega
  have l49 : L 4 9=0 := by
    have step := tr.low 4 8 (by decide) (by decide)
    change L 4 9=(A 4 8+L 4 8)/10 at step
    have port := tr.low_ports 4 (by decide) (by decide)
    change L 4 8=1 at port
    omega
  have l59 : L 5 9=1 := by
    have step := tr.low 5 8 (by decide) (by decide)
    change L 5 9=(A 5 8+L 5 8)/10 at step
    have port := tr.low_ports 5 (by decide) (by decide)
    change L 5 8=0 at port
    omega
  have second3 := tr.step 2 (by decide) (by decide) 9 (by decide) (by decide)
  change A 3 9=(A 2 9+L 2 9)%10+(A 2 8+H 2 9)%10 at second3
  rw [l29,a28,Nat.add_zero,Nat.zero_add,digit 2 9,
    tr.high 2 9 (by decide) (by decide)] at second3
  have second4 := tr.step 3 (by decide) (by decide) 9 (by decide) (by decide)
  change A 4 9=(A 3 9+L 3 9)%10+(A 3 9+H 3 10)%10 at second4
  rw [l39] at second4
  have second5 := tr.step 4 (by decide) (by decide) 9 (by decide) (by decide)
  change A 5 9=(A 4 9+L 4 9)%10+(A 4 8+H 4 9)%10 at second5
  rw [l49,a48,Nat.add_zero,Nat.zero_add,digit 4 9,
    tr.high 4 9 (by decide) (by decide)] at second5
  have second6 := tr.step 5 (by decide) (by decide) 9 (by decide) (by decide)
  change A 6 9=(A 5 9+L 5 9)%10+(A 5 9+H 5 10)%10 at second6
  rw [l59,h9] at second6
  have quotient3 : (A 3 9+H 3 10)/10=0 := by
    rw [← tr.high 3 9 (by decide) (by decide)]
    exact h39
  have quotient5 : (A 5 9+H 5 10)/10=0 := by
    rw [← tr.high 5 9 (by decide) (by decide)]
    exact h59
  rcases second_profile (A 3 9) (H 3 10) (A 4 9) (H 4 10) (A 5 9) (H 5 10)
    (tr.bounds 3 9) (tr.bits 3 10) (tr.bounds 4 9) (tr.bits 4 10)
    (tr.bounds 5 9) (tr.bits 5 10) quotient3 quotient5 second4 second5 second6 with
    ⟨a594,h510,choices⟩
  have l510 : L 5 10=0 := by
    have step := tr.low 5 9 (by decide) (by decide)
    rw [a594,l59] at step
    exact step
  have l410 : L 4 10=A 4 9/10 := by
    have step := tr.low 4 9 (by decide) (by decide)
    rw [l49,Nat.add_zero] at step
    exact step
  have third5 := tr.step 4 (by decide) (by decide) 10 (by decide) (by decide)
  change A 5 10=(A 4 10+L 4 10)%10+(A 4 9+H 4 10)%10 at third5
  rw [l410,tr.high 4 10 (by decide) (by decide)] at third5
  have third6 := tr.step 5 (by decide) (by decide) 10 (by decide) (by decide)
  change A 6 10=(A 5 10+L 5 10)%10+(A 5 10+H 5 11)%10 at third6
  rw [l510,Nat.add_zero] at third6
  have q510 : (A 5 10+H 5 11)/10=1 := by
    rw [← tr.high 5 10 (by decide) (by decide)]
    exact h510
  have b4 : A 4 9=4 ∨ A 4 9=13 := by
    rcases choices with first | second
    · exact Or.inl first.2.2
    · exact Or.inr second.2.2
  rcases third_profile (A 4 9) (A 4 10) (H 4 11) (A 5 10) (H 5 11) (A 6 10)
    b4 (tr.bounds 4 10) (tr.bits 4 11) (tr.bounds 5 10) (tr.bits 5 11)
    h10 third5 q510 third6 with ⟨a510,h511,_a610,third4fiber⟩
  have second2fibers := normalized_one_six (A 2 9) (H 2 10) (A 3 9)
    (tr.bounds 2 9) (tr.bits 2 10) second3
  have third3 := tr.step 2 (by decide) (by decide) 10 (by decide) (by decide)
  change A 3 10=(A 2 10+L 2 10)%10+(A 2 9+H 2 10)%10 at third3
  have third4 := tr.step 3 (by decide) (by decide) 10 (by decide) (by decide)
  change A 4 10=(A 3 10+L 3 10)%10+(A 3 10+H 3 11)%10 at third4
  rcases choices with ⟨w1,c1,_b4⟩ | ⟨w6,c0,b13⟩
  · have second2 := second2fibers.1 w1
    have small3 : A 3 10≤11 := by
      have bit := tr.bits 2 10
      have mod_bound : (A 2 10+L 2 10)%10<10 := Nat.mod_lt _ (by decide)
      rcases second2 with one | ten <;> omega
    have l310 : L 3 10=0 := by
      have step := tr.low 3 9 (by decide) (by decide)
      rw [w1,l39] at step
      exact step
    rw [l310,Nat.add_zero] at third4
    have q310 : (A 3 10+H 3 11)/10=1 := by
      rw [← tr.high 3 10 (by decide) (by decide)]
      exact c1
    have large3 := high_six_fifteen (A 3 10) (H 3 11) (A 4 10)
      (tr.bounds 3 10) (tr.bits 3 11) q310 third4 third4fiber
    omega
  · have second2 := second2fibers.2 w6
    have lower3 : 5≤A 3 10 := by
      have bit := tr.bits 2 10
      rcases second2 with six | fifteen <;> omega
    have l310 : L 3 10=0 := by
      have step := tr.low 3 9 (by decide) (by decide)
      rw [w6,l39] at step
      exact step
    rw [l310,Nat.add_zero] at third4
    have q310 : (A 3 10+H 3 11)/10=0 := by
      rw [← tr.high 3 10 (by decide) (by decide)]
      exact c0
    have smallfibers := low_six_fifteen (A 3 10) (H 3 11) (A 4 10)
      (tr.bounds 3 10) (tr.bits 3 11) q310 third4 third4fiber
    have forced : A 3 10=7 ∧ H 3 11=1 ∧ A 4 10=15 := by
      rcases smallfibers with three | seven
      · omega
      · exact seven
    have l210 : L 2 10=A 2 9/10 := by
      have step := tr.low 2 9 (by decide) (by decide)
      rw [l29,Nat.add_zero] at step
      exact step
    rw [forced.1,l210,tr.high 2 10 (by decide) (by decide)] at third3
    have third2 := even_six_seven (A 2 9) (A 2 10) (H 2 11)
      second2 (tr.bounds 2 10) (tr.bits 2 11) third3
    have fourth3 := tr.step 2 (by decide) (by decide) 11 (by decide) (by decide)
    change A 3 11=(A 2 11+L 2 11)%10+(A 2 10+H 2 11)%10 at fourth3
    have small4 : A 3 11≤11 := by
      have bit := tr.bits 2 11
      have mod_bound : (A 2 11+L 2 11)%10<10 := Nat.mod_lt _ (by decide)
      rcases third2 with one | ten <;> omega
    have l311 : L 3 11=0 := by
      have step := tr.low 3 10 (by decide) (by decide)
      rw [forced.1,l310] at step
      exact step
    have fourth4 := tr.step 3 (by decide) (by decide) 11 (by decide) (by decide)
    change A 4 11=(A 3 11+L 3 11)%10+(A 3 11+H 3 12)%10 at fourth4
    rw [l311,Nat.add_zero] at fourth4
    have q311 : (A 3 11+H 3 12)/10=1 := by
      rw [← tr.high 3 11 (by decide) (by decide)]
      exact forced.2.1
    have low410 : L 4 10=1 := by rw [b13] at l410; exact l410
    have l411 : L 4 11=1 := by
      have step := tr.low 4 10 (by decide) (by decide)
      rw [forced.2.2,low410] at step
      exact step
    have fourth5 := tr.step 4 (by decide) (by decide) 11 (by decide) (by decide)
    change A 5 11=(A 4 11+L 4 11)%10+(A 4 10+H 4 11)%10 at fourth5
    rw [l411,forced.2.2,tr.high 4 11 (by decide) (by decide)] at fourth5
    have small5 := last_small_output (A 3 11) (H 3 12) (A 4 11) (H 4 12) (A 5 11)
      small4 (tr.bits 3 12) (tr.bits 4 12) q311 fourth4 fourth5
    have q511 : (A 5 11+H 5 12)/10=1 := by
      rw [← tr.high 5 11 (by decide) (by decide)]
      exact h511
    have last_pair : A 5 11=9 ∧ H 5 12=1 := by
      have bit := tr.bits 5 12
      omega
    have l511 : L 5 11=1 := by
      have step := tr.low 5 10 (by decide) (by decide)
      rw [a510,l510] at step
      exact step
    have fourth6 := tr.step 5 (by decide) (by decide) 11 (by decide) (by decide)
    change A 6 11=(A 5 11+L 5 11)%10+(A 5 11+H 5 12)%10 at fourth6
    rw [last_pair.1,last_pair.2,l511] at fourth6
    rcases h11 with one | ten <;> omega

theorem returning_phase_six_ten_unit_fiber_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (h9 : cell (fullRow k R 6) 9=10)
    (h10 : cell (fullRow k R 6) 10=1 ∨ cell (fullRow k R 6) 10=10)
    (h11 : cell (fullRow k R 6) 11=1 ∨ cell (fullRow k R 6) 11=10) : False :=
  early_ten_unit_impossible _ _ _ (actual_early_trace k R hk h hw) h9 h10 h11

#print axioms returning_phase_six_ten_unit_fiber_impossible
end NeutralNineCap.EightBulkPhaseSixTenUnitFiberExclusion
