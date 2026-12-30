import P196.W20ScalarT240.Terminal56SixSixteenSixteenSeventhAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixteenSevenEighth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem seventh54_values (j x y A b t p C : Nat) (hb : b≤1) (hp : p=7)
    (selected :
      ((j=0 ∨ j=2) ∧
        ((x=11 ∧ Terminal56SixSixteenSixteenSeventh.OuterEleven y A b t p C) ∨
         (x=16 ∧ Terminal56SixSixteenSixteenSeventh.OuterSixteen y A b t p C))) ∨
      (j=1 ∧ x=6 ∧ Terminal56SixSixteenSixteenSeventh.Middle y A b t p C)) :
    t=4 ∨ t=13 := by
  simp only [Terminal56SixSixteenSixteenSeventh.OuterEleven,
    Terminal56SixSixteenSixteenSeventh.OuterSixteen,
    Terminal56SixSixteenSixteenSeventh.Middle] at selected
  omega

theorem high_digit_lower (t B : Nat) (hB : B≤1) (ht : t=4 ∨ t=13) :
    3≤(t+B)%10 := by
  rcases ht with ht | ht <;> omega

theorem coordinate55 (r a : Nat) :
    ((step 55 [7,6,3,5,8,8,7,r] a).take 8).getD 7 0 =
      r%10+(r+a)%10 := by
  rfl

theorem coordinate56 (w b : Nat) :
    ((step 56 [14,12,6,10,16,16,14,w] b).take 7).getD 6 0 =
      (w+1)%10+(14+(w+b)/10)%10 := by
  rfl

theorem coordinate57 (k A : Nat) :
    ((step 57 [8,9,7,8,14,12,k] A).take 7).getD 6 0 =
      (k+1)%10+(k+A)%10 := by
  rfl

theorem coordinate58 (u B : Nat) :
    ((step 58 [16,18,14,17,9,5,u] B).take 7).getD 6 0 =
      u%10+(5+(u+B)/10)%10 := by
  rfl

theorem coordinate59 (v C : Nat) :
    ((step 59 [15,16,14,13,7,15,v] C).take 7).getD 6 0 =
      (v+1)%10+(v+C)%10 := by
  rfl

theorem coordinate60 (z D : Nat) :
    ((step 60 [11,14,10,7,16,10,z] D).take 6).getD 5 0 =
      (z+1)%10+(10+(z+D)/10)%10 := by
  rfl

def Port (r a w b d k A u f v C z D h R : Nat) : Prop :=
  (r=4 ∧ a=1 ∧ w=9 ∧ b=0 ∧ d=0 ∧ k=4 ∧ A=1 ∧ u=10 ∧ f=1 ∧
    v=6 ∧ z=13+C ∧ h=1 ∧ R=5+C) ∨
  (r=4 ∧ a=1 ∧ w=9 ∧ b=1 ∧ d=1 ∧ k=5 ∧ A=0 ∧ u=11 ∧ f=1 ∧
    v=7 ∧ z=15+C ∧ h=1 ∧ R=7+C) ∨
  (r=5 ∧ a=0 ∧ w=10 ∧ d=1 ∧ k=6 ∧ A=0 ∧ u=13 ∧ f=1 ∧
    v=9 ∧ C=0 ∧ z=9 ∧ D=1 ∧ h=1 ∧ R=1)

private theorem bit_cases (a : Nat) (ha : a≤1) : a=0 ∨ a=1 := by
  omega

private theorem quotient_zero_bound (n : Nat) (h : n/10=0) : n≤9 := by
  omega

private theorem small_remainder (n : Nat) (h : n≤9) : n%10=n :=
  Nat.mod_eq_of_lt (by omega)

private theorem fourteen_remainder (d : Nat) (h : d≤1) :
    (14+d)%10=4+d := by
  omega

private theorem five_remainder (f : Nat) (h : f≤1) : (5+f)%10=5+f :=
  Nat.mod_eq_of_lt (by omega)

private theorem ten_remainder (h : Nat) (hh : h≤1) : (10+h)%10=h := by
  omega

private theorem source55_bounds (r a w : Nat) (ha : a≤1) (lower : 3≤r)
    (gate : (r+a)/10=0) (image : w=r%10+(r+a)%10) :
    w=2*r+a ∧ 6≤w ∧ w≤18 := by
  have ra := quotient_zero_bound (r+a) gate
  have rsmall : r≤9 := by omega
  rw [small_remainder r rsmall,small_remainder (r+a) ra] at image
  omega

private theorem source56_bounds (w d k A : Nat) (hd : d≤1)
    (image : k=(w+1)%10+(14+d)%10) (gate : (k+A)/10=0) :
    k=(w+1)%10+4+d ∧ 4≤k ∧ k≤9 := by
  have ka := quotient_zero_bound (k+A) gate
  rw [fourteen_remainder d hd] at image
  omega

private theorem source57_bounds (k A u : Nat) (hA : A≤1)
    (lower : 4≤k) (upper : k≤9) (gate : (k+A)/10=0)
    (image : u=(k+1)%10+(k+A)%10) :
    9≤u ∧ u≤18 ∧ (k=9 → u=9) ∧ (k≤8 → u=2*k+1+A) := by
  have ka := quotient_zero_bound (k+A) gate
  rw [small_remainder (k+A) ka] at image
  by_cases nine : k=9
  · have A0 : A=0 := by omega
    have u9 : u=9 := by simpa only [nine,A0] using image
    refine ⟨?_,?_,?_,?_⟩
    · omega
    · omega
    · intro _
      exact u9
    · intro impossible
      omega
  · have k8 : k≤8 := by omega
    have km : (k+1)%10=k+1 := Nat.mod_eq_of_lt (by omega)
    rw [km] at image
    have formula : u=2*k+1+A := by omega
    refine ⟨?_,?_,?_,?_⟩
    · omega
    · omega
    · intro impossible
      omega
    · intro _
      exact formula

private theorem source58_bounds (u B f v : Nat) (hB : B≤1) (hf : f≤1)
    (lower : 9≤u) (upper : u≤18)
    (link : f=(u+B)/10) (image : v=u%10+(5+f)%10) (vUpper : v≤9) :
    10≤u ∧ u≤13 ∧ f=1 ∧ v=u-4 := by
  rw [five_remainder f hf] at image
  have u10 : 10≤u := by
    by_cases small : u<10
    · rw [Nat.mod_eq_of_lt small] at image
      omega
    · omega
  have f1 : f=1 := by omega
  have remainder : u%10=u-10 := by omega
  rw [remainder,f1] at image
  omega

private theorem source57_select (k A u : Nat)
    (kLower : 4≤k) (kUpper : k≤9) (uLower : 10≤u) (uUpper : u≤13)
    (nine : k=9 → u=9) (small : k≤8 → u=2*k+1+A) :
    (k=4 ∨ k=5 ∨ k=6) ∧ u=2*k+1+A := by
  have k8 : k≤8 := by omega
  have formula := small k8
  omega

private theorem source56_inverse (w b d k : Nat) (hb : b≤1) (hd : d≤1)
    (lower : 6≤w) (upper : w≤18) (link : d=(w+b)/10)
    (image : k=(w+1)%10+4+d) :
    (k=4 → w=9 ∧ b=0 ∧ d=0) ∧
    (k=5 → w=9 ∧ b=1 ∧ d=1) ∧
    (k=6 → w=10 ∧ d=1) := by
  refine ⟨?_,?_,?_⟩
  · intro four
    omega
  · intro five
    omega
  · intro six
    omega

private theorem source55_inverse (r a w : Nat) (ha : a≤1)
    (image : w=2*r+a) :
    (w=9 → r=4 ∧ a=1) ∧ (w=10 → r=5 ∧ a=0) := by
  constructor
  · intro nine
    omega
  · intro ten
    omega

private theorem middle_four (A u v : Nat) (hA : A≤1) (lower : 10≤u)
    (image : u=2*4+1+A) (next : v=u-4) :
    A=1 ∧ u=10 ∧ v=6 := by
  omega

private theorem middle_five (A u v : Nat)
    (image : u=2*5+1+A) (next : v=u-4) :
    u=11+A ∧ v=7+A := by
  omega

private theorem middle_six (A u v C : Nat) (upper : u≤13)
    (image : u=2*6+1+A) (next : v=u-4) (gate : v+C≤9) :
    A=0 ∧ u=13 ∧ v=9 ∧ C=0 := by
  omega

private theorem tail_six (C z D h R : Nat) (hC : C≤1) (hD : D≤1) (hh : h≤1)
    (image : z=(6+1)%10+6+C) (link : h=(z+D)/10)
    (last : R=(z+1)%10+h) :
    z=13+C ∧ h=1 ∧ R=5+C := by
  omega

private theorem tail_seven (C z D h R : Nat) (hC : C≤1) (hD : D≤1) (hh : h≤1)
    (image : z=(7+1)%10+7+C) (link : h=(z+D)/10)
    (last : R=(z+1)%10+h) :
    z=15+C ∧ h=1 ∧ R=7+C := by
  omega

private theorem tail_eight_lower (C z D h R : Nat)
    (hC : C≤1) (hD : D≤1) (hh : h≤1)
    (image : z=(8+1)%10+8+C) (link : h=(z+D)/10)
    (last : R=(z+1)%10+h) : 9≤R := by
  omega

private theorem tail_nine (z D h R : Nat) (hD : D≤1) (hh : h≤1)
    (image : z=(9+1)%10+9+0) (link : h=(z+D)/10)
    (last : R=(z+1)%10+h) (lower : 1≤R) :
    z=9 ∧ D=1 ∧ h=1 ∧ R=1 := by
  omega

theorem eighth_ports
    (r w k u v z R : Nat) (a b A B C D d f h : Fin 2)
    (rLower : 3≤r) (rUpper : r≤18)
    (gate55 : (r+a.val)/10=0)
    (image55 : w=r%10+(r+a.val)%10)
    (link56 : d.val=(w+b.val)/10)
    (image56 : k=(w+1)%10+(14+d.val)%10)
    (gate57 : (k+A.val)/10=0)
    (image57 : u=(k+1)%10+(k+A.val)%10)
    (link58 : f.val=(u+B.val)/10)
    (image58 : v=u%10+(5+f.val)%10)
    (gate59 : (v+C.val)/10=0)
    (image59 : z=(v+1)%10+(v+C.val)%10)
    (link60 : h.val=(z+D.val)/10)
    (image60 : R=(z+1)%10+(10+h.val)%10)
    (lower61 : 1≤R) (upper61 : R≤8) :
    Port r a.val w b.val d.val k A.val u f.val v C.val z D.val h.val R := by
  have ha : a.val≤1 := Nat.le_of_lt_succ a.isLt
  have hb : b.val≤1 := Nat.le_of_lt_succ b.isLt
  have hA : A.val≤1 := Nat.le_of_lt_succ A.isLt
  have hB : B.val≤1 := Nat.le_of_lt_succ B.isLt
  have hC : C.val≤1 := Nat.le_of_lt_succ C.isLt
  have hD : D.val≤1 := Nat.le_of_lt_succ D.isLt
  have hd : d.val≤1 := Nat.le_of_lt_succ d.isLt
  have hf : f.val≤1 := Nat.le_of_lt_succ f.isLt
  have hh : h.val≤1 := Nat.le_of_lt_succ h.isLt
  obtain ⟨wFormula,wLower,wUpper⟩ :=
    source55_bounds r a.val w ha rLower gate55 image55
  obtain ⟨kFormula,kLower,kUpper⟩ :=
    source56_bounds w d.val k A.val hd image56 gate57
  obtain ⟨uLower,uUpper,nine,small⟩ :=
    source57_bounds k A.val u hA kLower kUpper gate57 image57
  have vcBound := quotient_zero_bound (v+C.val) gate59
  have vUpper : v≤9 := (Nat.le_add_right v C.val).trans vcBound
  obtain ⟨uTen,uThirteen,fOne,vFormula⟩ :=
    source58_bounds u B.val f.val v hB hf uLower uUpper link58 image58 vUpper
  obtain ⟨kChoice,uFormula⟩ :=
    source57_select k A.val u kLower kUpper uTen uThirteen nine small
  have source56 := source56_inverse w b.val d.val k hb hd wLower wUpper link56 kFormula
  have source55 := source55_inverse r a.val w ha wFormula
  have zFormula : z=(v+1)%10+v+C.val := by
    simpa only [small_remainder (v+C.val) vcBound,Nat.add_assoc] using image59
  have RFormula : R=(z+1)%10+h.val := by
    simpa only [ten_remainder h.val hh] using image60
  rcases kChoice with k4 | k5 | k6
  · have uFour : u=2*4+1+A.val := by simpa only [k4] using uFormula
    obtain ⟨A1,u10,v6⟩ := middle_four A.val u v hA uTen uFour vFormula
    obtain ⟨w9,b0,d0⟩ := source56.1 k4
    obtain ⟨r4,a1⟩ := source55.1 w9
    have zSix : z=(6+1)%10+6+C.val := by simpa only [v6] using zFormula
    obtain ⟨z13,h1,R5⟩ := tail_six C.val z D.val h.val R hC hD hh zSix link60 RFormula
    exact Or.inl ⟨r4,a1,w9,b0,d0,k4,A1,u10,fOne,v6,z13,h1,R5⟩
  · have uFive : u=2*5+1+A.val := by simpa only [k5] using uFormula
    obtain ⟨u11A,v7A⟩ := middle_five A.val u v uFive vFormula
    obtain ⟨w9,b1,d1⟩ := source56.2.1 k5
    obtain ⟨r4,a1⟩ := source55.1 w9
    rcases bit_cases A.val hA with A0 | A1
    · have u11 : u=11 := by simpa only [A0,Nat.add_zero] using u11A
      have v7 : v=7 := by simpa only [A0,Nat.add_zero] using v7A
      have zSeven : z=(7+1)%10+7+C.val := by simpa only [v7] using zFormula
      obtain ⟨z15,h1,R7⟩ :=
        tail_seven C.val z D.val h.val R hC hD hh zSeven link60 RFormula
      exact Or.inr (Or.inl ⟨r4,a1,w9,b1,d1,k5,A0,u11,fOne,v7,z15,h1,R7⟩)
    · have v8 : v=8 := by simpa only [A1] using v7A
      have zEight : z=(8+1)%10+8+C.val := by simpa only [v8] using zFormula
      have nineLower := tail_eight_lower C.val z D.val h.val R hC hD hh
        zEight link60 RFormula
      exact False.elim ((by decide : ¬ (9≤8)) (nineLower.trans upper61))
  · have uSix : u=2*6+1+A.val := by simpa only [k6] using uFormula
    obtain ⟨A0,u13,v9,C0⟩ := middle_six A.val u v C.val uThirteen uSix vFormula vcBound
    obtain ⟨w10,d1⟩ := source56.2.2 k6
    obtain ⟨r5,a0⟩ := source55.2 w10
    have zNine : z=(9+1)%10+9+0 := by simpa only [v9,C0] using zFormula
    obtain ⟨z9,D1,h1,R1⟩ := tail_nine z D.val h.val R hD hh zNine link60 RFormula lower61
    exact Or.inr (Or.inr ⟨r5,a0,w10,d1,k6,A0,u13,fOne,v9,C0,z9,D1,h1,R1⟩)

theorem port_values (r a w b d k A u f v C z D h R : Nat) (hC : C≤1)
    (selected : Port r a w b d k A u f v C z D h R) :
    (r=4 ∨ r=5) ∧ f=1 ∧ h=1 ∧ (R=1 ∨ R=5 ∨ R=6 ∨ R=7 ∨ R=8) := by
  simp only [Port] at selected
  omega

#print axioms seventh54_values
#print axioms high_digit_lower
#print axioms coordinate55
#print axioms coordinate56
#print axioms coordinate57
#print axioms coordinate58
#print axioms coordinate59
#print axioms coordinate60
#print axioms eighth_ports
#print axioms port_values
end W20ScalarT240.Terminal56SixSixteenSixteenSevenEighth
