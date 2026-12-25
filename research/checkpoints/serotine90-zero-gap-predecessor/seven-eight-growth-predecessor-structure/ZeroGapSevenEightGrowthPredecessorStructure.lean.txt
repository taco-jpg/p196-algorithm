import P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryGrowthObstruction

/-!
Necessary actual inner precursor structure for the correlated successor
suffix 7+9*t,5,9,13,2+9*c. No inverse-search completeness or converse is used.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPredecessorStructure

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def RigidSixteenPrecursor (p : Nat → Nat) (L s : Nat) : Prop :=
  p s = 9 ∧ p (s+1) = 15 ∧ p (s+2) = 3 ∧
  p (s+3) = 9 ∧ p (s+4) = 12 ∧
  carry p s = 0 ∧ carry p (s+1) = 0 ∧ carry p (s+2) = 1 ∧
  carry p (s+3) = 0 ∧ carry p (s+4) = 0 ∧
  carry p (s+5) = 1 ∧ carry p (s+6) = 1 ∧
  carry p (s+7) = 0 ∧ carry p (s+8) = 1 ∧ carry p (s+9) = 1 ∧
  extended p L (s+9) = 7

def RegularElevenPrecursor (p : Nat → Nat) (L s : Nat) : Prop :=
  ∃ r : Nat, 2 ≤ r ∧ r ≤ 7 ∧
    p s = r-2+9*carry p (s+1) ∧
    p (s+1) = 7-r+9*carry p (s+2) ∧
    p (s+2) = r+2+9*carry p (s+3) ∧
    p (s+3) = 11-r+9*carry p (s+4) ∧
    p (s+4) = r+9*carry p (s+5) ∧
    carry p (s+9) = carry p (s+1) ∧
    carry p (s+8) = carry p (s+2) ∧
    carry p (s+7) = carry p (s+3) ∧
    carry p (s+6) = carry p (s+4) ∧
    r%2 = carry p (s+5) ∧
    r+carry p s+extended p L (s+9) = 9+carry p (s+1)

def ExceptionalElevenPrecursor (p : Nat → Nat) (L s : Nat) : Prop :=
  p s = 15 ∧ p (s+1) = 9 ∧ p (s+2) = 9 ∧
  p (s+3) = 3 ∧ p (s+4) = 8 ∧
  carry p (s+1) = 1 ∧ carry p (s+2) = 1 ∧ carry p (s+3) = 1 ∧
  carry p (s+4) = 0 ∧ carry p (s+5) = 0 ∧ carry p (s+6) = 0 ∧
  carry p (s+7) = 0 ∧ carry p (s+8) = 0 ∧ carry p (s+9) = 1 ∧
  carry p s+extended p L (s+9) = 2

def GrowthPredecessorSupport (p : Nat → Nat) (k t c : Nat) : Prop :=
  (t = 1 ∧ c = 0 ∧ RigidSixteenPrecursor p (2*k+1) (k-4)) ∨
  (t = 0 ∧ c = 1 ∧
    (RegularElevenPrecursor p (2*k+1) (k-4) ∨
      ExceptionalElevenPrecursor p (2*k+1) (k-4)))

private theorem bit_cases (b : Nat) (hb : b ≤ 1) : b = 0 ∨ b = 1 := by
  omega

private theorem second_summand_bound (x y n : Nat)
    (h : x+y = n) : y ≤ n := by omega

private theorem first_sixteen_forces_nine (A a l z : Nat)
    (hA : A ≤ 18) (ha : a ≤ 1) (hl : l ≤ 1) (hz : z ≤ 9)
    (hfirst : (A+a)%10+z = 16) (hnext : (A+l)%10 ≤ 5) :
    A = 9 ∧ a = 0 ∧ l = 1 ∧ z = 7 := by
  rcases bit_cases a ha with ha0 | ha1 <;>
    rcases bit_cases l hl with hl0 | hl1 <;> omega

private theorem five_high_forces_fifteen (B i : Nat)
    (hB : B ≤ 18) (hi : i ≤ 1)
    (hhigh : (B+i)/10 = 1) (hmod : B%10 = 5) : B = 15 := by
  omega

private theorem nine_after_fifteen (C h i : Nat)
    (hC : C ≤ 18) (hh : h ≤ 1) (hi : i ≤ 1)
    (hhigh : i = (C+h)/10)
    (he : (C+1)%10+(15+i)%10 = 9) :
    (C = 3 ∧ i = 0) ∨ (C = 12 ∧ i = 1) := by
  rcases bit_cases i hi with hi0 | hi1 <;> omega

private theorem thirteen_excludes_twelve (D e h : Nat)
    (hh : h ≤ 1) (he : (D+e)%10+(12+h)%10 = 13) : False := by
  omega

private theorem thirteen_after_three (D h : Nat)
    (hD : D ≤ 18) (hh : h ≤ 1)
    (he : D%10+(3+h)%10 = 13) : D = 9 ∧ h = 1 := by
  omega

private theorem nine_high_bit (g : Nat) (hg : g ≤ 1)
    (h : (9+g)/10 = 1) : g = 1 := by omega

private theorem centre_after_rigid_nine (Z c : Nat)
    (hZ : Z ≤ 18) (hc : c ≤ 1)
    (hdiv : Z/10 = 1) (he : Z%10 = 2+9*c) :
    Z = 12 ∧ c = 0 := by omega

private theorem centre_eleven_equal_ports (D e f g h U V : Nat)
    (hD : D ≤ 18) (he : e ≤ 1) (hg : g ≤ 1)
    (hf : f = (D+e)/10) (hh : h = (D+g)/10)
    (hU : U ≤ 9) (hV : V ≤ 9)
    (h13 : (D+e)%10+U = 13)
    (h11 : V+(D+g)%10 = 11) : h = f := by
  rcases bit_cases e he with he0 | he1 <;>
    rcases bit_cases g hg with hg0 | hg1 <;> omega

private theorem centre_eleven_normalization (Z f g z : Nat)
    (hZ : Z ≤ 18) (hEven : Z%2 = 0)
    (hf : f ≤ 1) (hg : g ≤ 1) (hz : z ≤ 9)
    (hnext : g = (Z+f)/10) (he : (Z+f)%10+z = 11) :
    2 ≤ Z%10+g ∧ Z%10+g ≤ 9 ∧
      Z = (Z%10+g)+9*g ∧ (Z%10+g)%2 = g := by
  rcases bit_cases f hf with hf0 | hf1 <;>
    rcases bit_cases g hg with hg0 | hg1 <;> omega

private theorem centre_previous_balance (D Z f g h r : Nat)
    (hh : h = f) (hZ : Z = r+9*g)
    (he : 11+10*(g+h) = Z+D+f+g) :
    D+r = 11+9*f := by omega

private theorem adjacent_balance (C D e f i r : Nat)
    (hD : D+r = 11+9*f)
    (he : 13+10*(f+i) = D+C+e+f) :
    C+e = r+2+10*i := by omega

private theorem middle_or_exception (r C d e f i : Nat)
    (hr0 : 2 ≤ r) (hr1 : r ≤ 9) (hC : C ≤ 18)
    (hd : d ≤ 1) (he : e ≤ 1) (hf : f ≤ 1) (hi : i ≤ 1)
    (helow : e = (C+d)/10) (hihigh : i = (C+f)/10)
    (hbalance : C+e = r+2+10*i) :
    (r ≤ 7 ∧ e = i ∧ C = r+2+9*e) ∨
    (r = 8 ∧ C = 9 ∧ d = 1 ∧ e = 1 ∧ f = 0 ∧ i = 0) := by
  rcases bit_cases e he with he0 | he1 <;>
    rcases bit_cases i hi with hi0 | hi1 <;> omega

private theorem nine_balance (B C d e i l r : Nat)
    (hi : i = e) (hC : C = r+2+9*e)
    (he : 9+10*(e+l) = C+B+d+i) :
    B+r+d = 7+10*l := by omega

private theorem second_coefficient_normalization (B b d e l r : Nat)
    (hr0 : 2 ≤ r) (hr1 : r ≤ 7) (hB : B ≤ 18)
    (hb : b ≤ 1) (hd : d ≤ 1) (he : e ≤ 1) (hl : l ≤ 1)
    (hdlow : d = (B+b)/10) (hlhigh : l = (B+e)/10)
    (hbalance : B+r+d = 7+10*l) :
    d = l ∧ B = 7-r+9*d := by
  rcases bit_cases d hd with hd0 | hd1 <;>
    rcases bit_cases l hl with hl0 | hl1 <;> omega

private theorem five_balance (A B b d l m r : Nat)
    (hr : r ≤ 7) (hl : l = d) (hB : B = 7-r+9*d)
    (he : 5+10*(d+m) = B+A+b+l) :
    A+b+2 = r+10*m := by omega

private theorem first_coefficient_normalization (A a b d m r : Nat)
    (hr0 : 2 ≤ r) (hr1 : r ≤ 7) (hA : A ≤ 18)
    (ha : a ≤ 1) (hb : b ≤ 1) (hd : d ≤ 1) (hm : m ≤ 1)
    (hblow : b = (A+a)/10) (hmhigh : m = (A+d)/10)
    (hbalance : A+b+2 = r+10*m) :
    b = m ∧ A = r-2+9*b := by
  rcases bit_cases b hb with hb0 | hb1 <;>
    rcases bit_cases m hm with hm0 | hm1 <;> omega

private theorem previous_coefficient_normalization (D f r : Nat)
    (hr : r ≤ 7) (hbalance : D+r = 11+9*f) :
    D = 11-r+9*f := by omega

private theorem regular_outer_output (A a b z r : Nat)
    (hr : 2 ≤ r) (hA : A = r-2+9*b)
    (hb : b = (A+a)/10) (he : (A+a)%10+z = 7) :
    r+a+z = 9+b := by omega

private theorem exceptional_middle (Z g : Nat)
    (hg : g ≤ 1) (hEven : Z%2 = 0) (hZ : Z = 8+9*g) :
    Z = 8 ∧ g = 0 := by
  rcases bit_cases g hg with hg0 | hg1 <;> omega

private theorem exceptional_second (B l : Nat)
    (hB : B ≤ 18) (he : 9+10*(1+l) = 9+B+1+0) :
    B = 9 ∧ l = 0 := by omega

private theorem exceptional_first (A a m : Nat)
    (hA : A ≤ 18) (ha : a ≤ 1) (hm : m ≤ 1)
    (he : 5+10*(1+m) = 9+A+1+0)
    (hb : (A+a)/10 = 1) :
    A = 15 ∧ m = 1 := by
  rcases bit_cases m hm with hm0 | hm1 <;> omega

private theorem exceptional_outer_output (a z : Nat)
    (ha : a ≤ 1) (he : (15+a)%10+z = 7) : a+z = 2 := by omega

private theorem window_bound (s i : Nat) (hi : i ≤ 8) :
    s+i < 2*s+9 := by
  omega

private theorem window_high_indices (s i : Nat) (hi : i ≤ 8) :
    2*s+9-(s+i) = s+(9-i) ∧
      2*s+9-1-(s+i) = s+(8-i) := by
  omega

private theorem window_emission_indices (s i : Nat)
    (hi0 : 1 ≤ i) (hi : i ≤ 4) :
    s+i < 2*s+9 ∧ s+(9-i) < 2*s+9 ∧
      2*s+9-(s+i) = s+(9-i) ∧
      2*s+9-1-(s+(9-i)) = s+(i-1) := by
  omega

private theorem window_middle (s : Nat) :
    s+4 = 2*s+9-1-(s+4) := by
  omega

private theorem window_emission
    (p : Nat → Nat) (s i : Nat)
    (hi0 : 1 ≤ i) (hi : i ≤ 4)
    (hs : ∀ n, n < 2*s+9 → p n = p (2*s+9-1-n))
    (hc : carry p (2*s+9) = 1) :
    nextColumns p (2*s+9) (s+i) =
      (p (s+i)+carry p (s+i))%10+
        (p (s+(i-1))+carry p (s+(9-i)))%10 := by
  obtain ⟨hlo, hhi, hdelay, hreflect⟩ :=
    window_emission_indices s i hi0 hi
  have hsym := hs (s+(9-i)) hhi
  rw [hreflect] at hsym
  have h := folded_emission_overflow p (2*s+9) (s+i) hlo hc
  rw [hdelay] at h
  simpa only [extended, hhi, if_pos, DecimalDigits.output, hsym] using h

private theorem window_backward_carry
    (p : Nat → Nat) (s i : Nat) (hi : i ≤ 8)
    (hs : ∀ n, n < 2*s+9 → p n = p (2*s+9-1-n)) :
    carry p (s+(9-i)) =
      (p (s+i)+carry p (s+(8-i)))/10 := by
  obtain ⟨houter, hinner⟩ := window_high_indices s i hi
  have h := (folded_carry_transition p (2*s+9) (s+i)
    (window_bound s i hi) hs).2
  simpa only [houter, hinner] using h


private theorem window_top_index (s : Nat) : 2*s+9-s = s+9 := by omega

private theorem window_carry_index (s i : Nat) (hi : i ≤ 9) :
    s+i ≤ 2*s+9 := by omega

private theorem raw_window_indices (s i : Nat) (hi0 : 1 ≤ i) (hi : i ≤ 4) :
    0 < s+i ∧ s+i < 2*s+9 ∧
    2*s+9-(s+i)+1 = s+(10-i) ∧
    2*s+9-(s+i) = s+(9-i) ∧ s+i-1 = s+(i-1) := by omega

private theorem window_raw
    (p : Nat → Nat) (s i : Nat) (hi0 : 1 ≤ i) (hi : i ≤ 4)
    (hs : ∀ n, n < 2*s+9 → p n = p (2*s+9-1-n))
    (hc : carry p (2*s+9) = 1) :
    nextColumns p (2*s+9) (s+i)+
        10*(carry p (s+(i+1))+carry p (s+(10-i))) =
      p (s+i)+p (s+(i-1))+carry p (s+i)+carry p (s+(9-i)) := by
  obtain ⟨hpos, hin, houter, hinner, hprev⟩ := raw_window_indices s i hi0 hi
  have he := next_column_overflow_interior p (2*s+9) (s+i) hpos hin hs hc
  rw [houter, hinner, hprev] at he
  simpa only [Nat.add_assoc] using he

private theorem extended_bound_of_growth (p : Nat → Nat) (L n : Nat)
    (hc : carry p L = 1) : extended p L n ≤ 9 := by
  by_cases hi : n < L
  · simpa only [extended, hi, if_true] using DecimalDigits.output_bounded p n
  · simpa only [extended, hi, if_false, hc] using (by decide : (1 : Nat) ≤ 9)

private structure WindowData (p : Nat → Nat) (s t c : Nat) : Prop where
  bound : ∀ i, i ≤ 4 → p (s+i) ≤ 18
  bit : ∀ i, i ≤ 9 → carry p (s+i) ≤ 1
  middleEven : p (s+4)%2 = 0
  outerBound : extended p (2*s+9) (s+9) ≤ 9
  low : ∀ i, i ≤ 4 →
    carry p (s+(i+1)) = (p (s+i)+carry p (s+i))/10
  high : ∀ i, i ≤ 3 →
    carry p (s+(9-i)) = (p (s+i)+carry p (s+(8-i)))/10
  emit0 : (p s+carry p s)%10+extended p (2*s+9) (s+9) = 7+9*t
  emit1 : (p (s+1)+carry p (s+1))%10+
    (p s+carry p (s+8))%10 = 5
  emit2 : (p (s+2)+carry p (s+2))%10+
    (p (s+1)+carry p (s+7))%10 = 9
  emit3 : (p (s+3)+carry p (s+3))%10+
    (p (s+2)+carry p (s+6))%10 = 13
  emit4 : (p (s+4)+carry p (s+4))%10+
    (p (s+3)+carry p (s+5))%10 = 2+9*c
  raw1 : 5+10*(carry p (s+2)+carry p (s+9)) =
    p (s+1)+p s+carry p (s+1)+carry p (s+8)
  raw2 : 9+10*(carry p (s+3)+carry p (s+8)) =
    p (s+2)+p (s+1)+carry p (s+2)+carry p (s+7)
  raw3 : 13+10*(carry p (s+4)+carry p (s+7)) =
    p (s+3)+p (s+2)+carry p (s+3)+carry p (s+6)
  raw4 : (2+9*c)+10*(carry p (s+5)+carry p (s+6)) =
    p (s+4)+p (s+3)+carry p (s+4)+carry p (s+5)

private theorem actual_window_data
    (p : Nat → Nat) (s t c : Nat)
    (ha : Admissible (2*s+9) p) (hc : carry p (2*s+9) = 1)
    (h0 : nextColumns p (2*s+9) s = 7+9*t)
    (h1 : nextColumns p (2*s+9) (s+1) = 5)
    (h2 : nextColumns p (2*s+9) (s+2) = 9)
    (h3 : nextColumns p (2*s+9) (s+3) = 13)
    (h4 : nextColumns p (2*s+9) (s+4) = 2+9*c) :
    WindowData p s t c := by
  have hs := ha.2.2.2.1
  have eb := folded_emission_overflow p (2*s+9) s
    (window_bound s 0 (by decide)) hc
  have htop := window_top_index s
  have he0 : (p s+carry p s)%10+extended p (2*s+9) (s+9) = 7+9*t := by
    simpa only [htop] using eb.symm.trans h0
  have hr1 := window_raw p s 1 (by decide) (by decide) hs hc
  have hr2 := window_raw p s 2 (by decide) (by decide) hs hc
  have hr3 := window_raw p s 3 (by decide) (by decide) hs hc
  have hr4 := window_raw p s 4 (by decide) (by decide) hs hc
  rw [h1] at hr1
  rw [h2] at hr2
  rw [h3] at hr3
  rw [h4] at hr4
  exact {
    bound := fun i hi => ha.2.2.1 (s+i) (window_bound s i (Nat.le_trans hi (by decide)))
    bit := fun i hi => carry_bounded p (2*s+9) ha.2.2.1
      (s+i) (window_carry_index s i hi)
    middleEven := ha.2.2.2.2 (s+4) (window_bound s 4 (by decide)) (window_middle s)
    outerBound := extended_bound_of_growth p (2*s+9) (s+9) hc
    low := fun i _ => rfl
    high := fun i hi => window_backward_carry p s i
      (Nat.le_trans hi (by decide)) hs
    emit0 := he0
    emit1 := (window_emission p s 1 (by decide) (by decide) hs hc).symm.trans h1
    emit2 := (window_emission p s 2 (by decide) (by decide) hs hc).symm.trans h2
    emit3 := (window_emission p s 3 (by decide) (by decide) hs hc).symm.trans h3
    emit4 := (window_emission p s 4 (by decide) (by decide) hs hc).symm.trans h4
    raw1 := hr1
    raw2 := hr2
    raw3 := hr3
    raw4 := hr4
  }

private theorem sixteen_window_rigid
    (p : Nat → Nat) (s c : Nat) (hc : c ≤ 1)
    (w : WindowData p s 1 c) :
    c = 0 ∧ RigidSixteenPrecursor p (2*s+9) s := by
  let A := p s
  let B := p (s+1)
  let C := p (s+2)
  let D := p (s+3)
  let Z := p (s+4)
  let a := carry p s
  let b := carry p (s+1)
  let d := carry p (s+2)
  let e := carry p (s+3)
  let f := carry p (s+4)
  let g := carry p (s+5)
  let h := carry p (s+6)
  let i := carry p (s+7)
  let l := carry p (s+8)
  let m := carry p (s+9)
  let z := extended p (2*s+9) (s+9)
  have hb : b = (A+a)/10 := w.low 0 (by decide)
  have hd : d = (B+b)/10 := w.low 1 (by decide)
  have he : e = (C+d)/10 := w.low 2 (by decide)
  have hf : f = (D+e)/10 := w.low 3 (by decide)
  have hg : g = (Z+f)/10 := w.low 4 (by decide)
  have hm : m = (A+l)/10 := w.high 0 (by decide)
  have hl : l = (B+i)/10 := w.high 1 (by decide)
  have hi : i = (C+h)/10 := w.high 2 (by decide)
  have hh : h = (D+g)/10 := w.high 3 (by decide)
  have h0 : (A+a)%10+z = 16 := w.emit0
  have h1 : (B+b)%10+(A+l)%10 = 5 := w.emit1
  have h2 : (C+d)%10+(B+i)%10 = 9 := w.emit2
  have h3 : (D+e)%10+(C+h)%10 = 13 := w.emit3
  have h4 : (Z+f)%10+(D+g)%10 = 2+9*c := w.emit4
  obtain ⟨hA9, ha0, hl1, hz7⟩ :=
    first_sixteen_forces_nine A a l z (w.bound 0 (by decide))
      (w.bit 0 (by decide)) (w.bit 8 (by decide)) w.outerBound h0
      (second_summand_bound ((B+b)%10) ((A+l)%10) 5 h1)
  have hb0 : b = 0 := by simpa only [hA9, ha0] using hb
  have hm1 : m = 1 := by simpa only [hA9, hl1] using hm
  have hBmod : B%10 = 5 := by
    simpa only [hA9, hl1, hb0, Nat.add_zero] using h1
  have hB15 : B = 15 := five_high_forces_fifteen B i
    (w.bound 1 (by decide)) (w.bit 7 (by decide)) (hl.symm.trans hl1) hBmod
  have hd1 : d = 1 := by simpa only [hB15, hb0] using hd
  have hC3i0 : C = 3 ∧ i = 0 := by
    have hcandidates := nine_after_fifteen C h i
      (w.bound 2 (by decide)) (w.bit 6 (by decide)) (w.bit 7 (by decide)) hi
      (by simpa only [hB15, hd1] using h2)
    rcases hcandidates with hgood | hbad
    · exact hgood
    · exact False.elim (thirteen_excludes_twelve D e h (w.bit 6 (by decide))
        (by simpa only [hbad.1] using h3))
  have he0 : e = 0 := by simpa only [hC3i0.1, hd1] using he
  obtain ⟨hD9, hh1⟩ := thirteen_after_three D h
    (w.bound 3 (by decide)) (w.bit 6 (by decide))
    (by simpa only [hC3i0.1, he0, Nat.add_zero] using h3)
  have hf0 : f = 0 := by simpa only [hD9, he0] using hf
  have hg1 : g = 1 := nine_high_bit g (w.bit 5 (by decide))
    (by simpa only [hD9] using hh.symm.trans hh1)
  obtain ⟨hZ12, hc0⟩ := centre_after_rigid_nine Z c
    (w.bound 4 (by decide)) hc
    (by simpa only [hf0, Nat.add_zero] using hg.symm.trans hg1)
    (by simpa only [hD9, hg1, hf0, Nat.add_zero] using h4)
  refine ⟨hc0, ?_⟩
  dsimp only [RigidSixteenPrecursor]
  exact ⟨hA9, hB15, hC3i0.1, hD9, hZ12,
    ha0, hb0, hd1, he0, hf0, hg1, hh1, hC3i0.2, hl1, hm1, hz7⟩

private theorem eleven_window_structure
    (p : Nat → Nat) (s : Nat) (w : WindowData p s 0 1) :
    RegularElevenPrecursor p (2*s+9) s ∨
      ExceptionalElevenPrecursor p (2*s+9) s := by
  let A := p s
  let B := p (s+1)
  let C := p (s+2)
  let D := p (s+3)
  let Z := p (s+4)
  let a := carry p s
  let b := carry p (s+1)
  let d := carry p (s+2)
  let e := carry p (s+3)
  let f := carry p (s+4)
  let g := carry p (s+5)
  let h := carry p (s+6)
  let i := carry p (s+7)
  let l := carry p (s+8)
  let m := carry p (s+9)
  let z := extended p (2*s+9) (s+9)
  have hb : b = (A+a)/10 := w.low 0 (by decide)
  have hd : d = (B+b)/10 := w.low 1 (by decide)
  have he : e = (C+d)/10 := w.low 2 (by decide)
  have hf : f = (D+e)/10 := w.low 3 (by decide)
  have hg : g = (Z+f)/10 := w.low 4 (by decide)
  have hm : m = (A+l)/10 := w.high 0 (by decide)
  have hl : l = (B+i)/10 := w.high 1 (by decide)
  have hi : i = (C+h)/10 := w.high 2 (by decide)
  have hh : h = (D+g)/10 := w.high 3 (by decide)
  have h0 : (A+a)%10+z = 7 := w.emit0
  have h1 : (B+b)%10+(A+l)%10 = 5 := w.emit1
  have h2 : (C+d)%10+(B+i)%10 = 9 := w.emit2
  have h3 : (D+e)%10+(C+h)%10 = 13 := w.emit3
  have h4 : (Z+f)%10+(D+g)%10 = 11 := w.emit4
  have hr1 : 5+10*(d+m) = B+A+b+l := w.raw1
  have hr2 : 9+10*(e+l) = C+B+d+i := w.raw2
  have hr3 : 13+10*(f+i) = D+C+e+h := w.raw3
  have hr4 : 11+10*(g+h) = Z+D+f+g := w.raw4
  have hSame : h = f := centre_eleven_equal_ports D e f g h
    ((C+h)%10) ((Z+f)%10) (w.bound 3 (by decide))
    (w.bit 3 (by decide)) (w.bit 5 (by decide)) hf hh
    (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 10)))
    (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 10))) h3 h4
  let r := Z%10+g
  obtain ⟨hrlo, hrhi, hZform, hparity⟩ :=
    centre_eleven_normalization Z f g ((D+g)%10)
      (w.bound 4 (by decide)) w.middleEven
      (w.bit 4 (by decide)) (w.bit 5 (by decide))
      (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 10))) hg h4
  change Z = r+9*g at hZform
  have hDbalance : D+r = 11+9*f :=
    centre_previous_balance D Z f g h r hSame hZform hr4
  have hCbalance : C+e = r+2+10*i := adjacent_balance C D e f i r hDbalance
    (by simpa only [hSame] using hr3)
  have hihigh : i = (C+f)/10 := by simpa only [hSame] using hi
  have hcases := middle_or_exception r C d e f i hrlo hrhi
    (w.bound 2 (by decide)) (w.bit 2 (by decide)) (w.bit 3 (by decide))
    (w.bit 4 (by decide)) (w.bit 7 (by decide)) he hihigh hCbalance
  rcases hcases with ⟨hr7, hei, hCform⟩ |
      ⟨hr8, hC9, hd1, he1, hf0, hi0⟩
  · have hBbalance := nine_balance B C d e i l r hei.symm hCform hr2
    have hlhigh : l = (B+e)/10 := by simpa only [hei.symm] using hl
    obtain ⟨hdl, hBform⟩ := second_coefficient_normalization B b d e l r
      hrlo hr7 (w.bound 1 (by decide))
      (w.bit 1 (by decide)) (w.bit 2 (by decide))
      (w.bit 3 (by decide)) (w.bit 8 (by decide)) hd hlhigh hBbalance
    have hAbalance := five_balance A B b d l m r hr7 hdl.symm hBform hr1
    have hmhigh : m = (A+d)/10 := by simpa only [hdl.symm] using hm
    obtain ⟨hbm, hAform⟩ := first_coefficient_normalization A a b d m r
      hrlo hr7 (w.bound 0 (by decide)) (w.bit 0 (by decide))
      (w.bit 1 (by decide)) (w.bit 2 (by decide)) (w.bit 9 (by decide))
      hb hmhigh hAbalance
    have hDform := previous_coefficient_normalization D f r hr7 hDbalance
    have houter := regular_outer_output A a b z r hrlo hAform hb h0
    left
    exact ⟨r, hrlo, hr7, hAform, hBform, hCform, hDform, hZform,
      hbm.symm, hdl.symm, hei.symm, hSame, hparity, houter⟩
  · obtain ⟨hZ8, hg0⟩ := exceptional_middle Z g (w.bit 5 (by decide))
      w.middleEven (by simpa only [hr8] using hZform)
    have hD3 : D = 3 := Nat.add_right_cancel
      (show D+8 = 3+8 from by simpa only [hr8, hf0] using hDbalance)
    have hh0 : h = 0 := hSame.trans hf0
    obtain ⟨hB9, hl0⟩ := exceptional_second B l (w.bound 1 (by decide))
      (by simpa only [he1, hC9, hd1, hi0] using hr2)
    have hb1 : b = 1 := nine_high_bit b (w.bit 1 (by decide))
      (by simpa only [hB9] using hd.symm.trans hd1)
    obtain ⟨hA15, hm1⟩ := exceptional_first A a m
      (w.bound 0 (by decide)) (w.bit 0 (by decide)) (w.bit 9 (by decide))
      (by simpa only [hd1, hB9, hb1, hl0] using hr1)
      (hb.symm.trans hb1)
    have houter := exceptional_outer_output a z (w.bit 0 (by decide))
      (by simpa only [hA15] using h0)
    right
    exact ⟨hA15, hB9, hC9, hD3, hZ8,
      hb1, hd1, he1, hf0, hg0, hh0, hi0, hl0, hm1, houter⟩

private theorem window_reindex (k : Nat) (hk : 4 ≤ k) :
    2*(k-4)+9 = 2*k+1 ∧
    (k-4)+1 = k-3 ∧ (k-4)+2 = k-2 ∧
    (k-4)+3 = k-1 ∧ (k-4)+4 = k := by
  omega

/-- Necessary inner structure of one actual odd-width growth precursor.
The two target bits are complementary. The zero/zero branch is discharged
by the already established growth-suffix obstruction. -/
theorem odd_growth_correlated_suffix_predecessor_structure
    (p : Nat → Nat) (k t c : Nat) (hk : 4 ≤ k)
    (ha : Admissible (2*k+1) p)
    (hc : carry p (2*k+1) = 1)
    (ht : t ≤ 1) (hcbit : c ≤ 1)
    (hfirst : nextColumns p (2*k+1) (k-4) = 7+9*t)
    (hfive : nextColumns p (2*k+1) (k-3) = 5)
    (hnine : nextColumns p (2*k+1) (k-2) = 9)
    (hthirteen : nextColumns p (2*k+1) (k-1) = 13)
    (hcentre : nextColumns p (2*k+1) k = 2+9*c) :
    t+c = 1 ∧ GrowthPredecessorSupport p k t c := by
  obtain ⟨hwidth, hi1, hi2, hi3, hi4⟩ := window_reindex k hk
  have ha' : Admissible (2*(k-4)+9) p := by
    simpa only [hwidth] using ha
  have hc' : carry p (2*(k-4)+9) = 1 := by
    simpa only [hwidth] using hc
  have w := actual_window_data p (k-4) t c ha' hc'
    (by simpa only [hwidth] using hfirst)
    (by simpa only [hwidth, hi1] using hfive)
    (by simpa only [hwidth, hi2] using hnine)
    (by simpa only [hwidth, hi3] using hthirteen)
    (by simpa only [hwidth, hi4] using hcentre)
  rcases bit_cases t ht with ht0 | ht1
  · rcases bit_cases c hcbit with hc0 | hc1
    · exact False.elim
        (_root_.P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryGrowthObstruction.odd_growth_inner_suffix_impossible
          p k hk ha hc
          (by simpa only [ht0, Nat.mul_zero, Nat.add_zero] using hfirst)
          hfive hnine hthirteen
          (by simpa only [hc0, Nat.mul_zero, Nat.add_zero] using hcentre))
    · have w' : WindowData p (k-4) 0 1 := by
        simpa only [ht0, hc1] using w
      have hshape :
          RegularElevenPrecursor p (2*k+1) (k-4) ∨
            ExceptionalElevenPrecursor p (2*k+1) (k-4) := by
        simpa only [hwidth] using eleven_window_structure p (k-4) w'
      refine ⟨?_, Or.inr ⟨ht0, hc1, hshape⟩⟩
      simpa only [ht0, hc1] using (rfl : (0 : Nat)+1 = 1)
  · have w' : WindowData p (k-4) 1 c := by
      simpa only [ht1] using w
    obtain ⟨hc0, hshape⟩ := sixteen_window_rigid p (k-4) c hcbit w'
    have hshape' : RigidSixteenPrecursor p (2*k+1) (k-4) := by
      simpa only [hwidth] using hshape
    refine ⟨?_, Or.inl ⟨ht1, hc0, hshape'⟩⟩
    simpa only [ht1, hc0] using (rfl : (1 : Nat)+0 = 1)

private theorem successor_window_indices (k : Nat) :
    k-4 < 2*k+2 ∧ k-3 < 2*k+2 ∧ k-2 < 2*k+2 ∧
      k-1 < 2*k+2 ∧ k < 2*k+2 ∧ k+1 ≤ 2*k+2 := by
  omega

/-- The target bits are the literal carries of the SAME complete successor
word q. Finite equality is required on its whole growth width; no history,
numerical occurrence, or predecessor existence is inferred from admissibility. -/
theorem physical_growth_correlated_suffix_predecessor_structure
    (p q : Nat → Nat) (k : Nat) (hk : 4 ≤ k)
    (ha : Admissible (2*k+1) p)
    (hc : carry p (2*k+1) = 1)
    (hnext : ∀ i, i < 2*k+2 → nextColumns p (2*k+1) i = q i)
    (hfirst : q (k-4) = 7+9*carry q (k-3))
    (hfive : q (k-3) = 5)
    (hnine : q (k-2) = 9)
    (hthirteen : q (k-1) = 13)
    (hcentre : q k = 2+9*carry q (k+1)) :
    carry q (k-3)+carry q (k+1) = 1 ∧
      GrowthPredecessorSupport p k (carry q (k-3)) (carry q (k+1)) := by
  obtain ⟨hi0, hi1, hi2, hi3, hi4, hcut⟩ := successor_window_indices k
  have hwidth : nextWidth p (2*k+1) = 2*k+2 := by
    simp only [nextWidth, hc, show (1 : Nat) ≠ 0 from by decide, if_false]
  have haq' : Admissible (2*k+2) (nextColumns p (2*k+1)) := by
    simpa only [hwidth] using NormalizationBridge.admissible_next p (2*k+1) ha
  have haq : Admissible (2*k+2) q :=
    NormalizationBridge.admissible_congr (2*k+2)
      (nextColumns p (2*k+1)) q haq' hnext
  exact odd_growth_correlated_suffix_predecessor_structure
    p k (carry q (k-3)) (carry q (k+1)) hk ha hc
    (carry_bounded q (2*k+2) haq.2.2.1 (k-3) (Nat.le_of_lt hi1))
    (carry_bounded q (2*k+2) haq.2.2.1 (k+1) hcut)
    ((hnext (k-4) hi0).trans hfirst)
    ((hnext (k-3) hi1).trans hfive)
    ((hnext (k-2) hi2).trans hnine)
    ((hnext (k-1) hi3).trans hthirteen)
    ((hnext k hi4).trans hcentre)

#print axioms odd_growth_correlated_suffix_predecessor_structure
#print axioms physical_growth_correlated_suffix_predecessor_structure

end P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPredecessorStructure
