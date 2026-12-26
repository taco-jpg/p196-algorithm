import P196.NeutralNineCap.EightBulkOneEighteenSixth

/-! The actual opening prefixes before the one-eighteen suffix constrain
the v8/v17 branches. Both zero-carry identifications concern the same
original rows, and the root predecessor is never an independent carry. -/
namespace NeutralNineCap.EightBulkOneEighteenNinePredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem binary_quotient (x c : Nat) (hx : x≤18) (hc : c≤1) :
    (x+c)/10≤1 := by omega

private theorem opening_prefix_bound
    (X : Nat → List Nat) (C J : Nat → Nat) (h : OpeningWindows X C J)
    (t : Nat) (ht : t<7) (P S : List Nat) (hs : X t=P++S) :
    exitCarry P (C t)≤1 :=
  exit_bound P (C t) (h.low_binary t ht) (by
    intro z hz
    apply h.source_bounded t ht z
    rw [hs]
    exact List.mem_append_left S hz)

private theorem image0 (u v c : Nat)
    (hu : u≤18) (hc : c≤1) (hv : v=8 ∨ v=17) :
    evenTail [u,v,1,18,12,1,4] c 1 0=
      [(v+(u+c)/10)%10+(u+v/10)%10,9,10,12,4,5,5] := by
  have hq := binary_quotient u c hu hc
  rcases hv with rfl|rfl
  · have hd : (8+(u+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (8+(u+c)/10)%10=8+(u+c)/10 :=
      Nat.mod_eq_of_lt (by omega)
    simp [evenTail,digits,exitCarry,hd,hm]
  · have hd : (17+(u+c)/10)/10=1 := by omega
    have hm : (17+(u+c)/10)%10=7+(u+c)/10 := by omega
    simp [evenTail,digits,exitCarry,hd,hm]

private theorem first_leading_ge_seven (u v c : Nat)
    (hu : u≤18) (hc : c≤1) (hv : v=8 ∨ v=17) :
    7≤(v+(u+c)/10)%10+(u+v/10)%10 := by
  have hq := binary_quotient u c hu hc
  rcases hv with rfl|rfl
  · have hm : (8+(u+c)/10)%10=8+(u+c)/10 :=
      Nat.mod_eq_of_lt (by omega)
    rw [hm]
    omega
  · have hm : (17+(u+c)/10)%10=7+(u+c)/10 := by omega
    rw [hm]
    omega

private theorem image1 (c : Nat) (hc : c≤1) :
    oddTail [9,10,12,4,5] c 5=
      [(9+c)%10,1+c,5,9,10,10] := by
  have hq : (9+c)/10=c := by omega
  have hd : (10+c)/10=1 := by omega
  have hm : (10+c)%10=c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq,hd,hm]

private theorem image2 (Z c d : Nat)
    (hZ : Z≤18) (hc : c≤1) (hd : d≤1) :
    evenTail [Z,1+c,5,9,10] d 1 0=
      [1+c+(Z+d)/10+Z%10,6+c,15,0,2] := by
  have hq := binary_quotient Z d hZ hd
  have ha : (1+c+(Z+d)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (1+c+(Z+d)/10)%10=1+c+(Z+d)/10 :=
    Nat.mod_eq_of_lt (by omega)
  have hcq : (1+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hcm : (1+c)%10=1+c := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,ha,hm,hcq,hcm,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> omega

private theorem middle_carry_zero (c : Nat) (h : 6=6+c) : c=0 := by
  omega

private theorem nine_lead (c : Nat) (hc : c≤1) :
    1+0+(9+c)/10+9%10=10+c := by
  have hd : (9+c)/10=c := by omega
  simp only [hd,Nat.reduceMod,Nat.add_zero]
  omega

private theorem next_carry_zero (c : Nat)
    (h : 10+c=9 ∨ 10+c=10) : c=0 := by omega

private theorem extended_image1 (A e : Nat) (hc : (A+e)/10=0) :
    oddTail [A,9,10,12,4,5] e 5=
      [(A+e)%10+(A+1)%10,9,1,5,9,10,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hc]

private theorem two_zero_prefixes_force_nine (A e f : Nat)
    (hA : 7≤A) (ha : (A+e)/10=0)
    (hb : ((A+e)%10+(A+1)%10+f)/10=0) : A=9 := by
  have hlt : A+e<10 := by omega
  by_cases h8 : A≤8
  · have hm : (A+e)%10=A+e := Nat.mod_eq_of_lt hlt
    have hm' : (A+1)%10=A+1 := Nat.mod_eq_of_lt (by omega)
    rw [hm,hm'] at hb
    omega
  · omega

private theorem source_one_or_ten (z w c : Nat)
    (hz : z=8 ∨ z=17) (hw : w≤18) (hc : c≤1)
    (he : 9=(z+(w+c)/10)%10+(w+z/10)%10) :
    w=1 ∨ w=10 := by
  have hq := binary_quotient w c hw hc
  rcases hz with rfl|rfl
  · have hm : (8+(w+c)/10)%10=8+(w+c)/10 :=
      Nat.mod_eq_of_lt (by omega)
    simp only [Nat.reduceDiv,Nat.add_zero,hm] at he
    by_cases hlo : w≤8
    · have hd : (w+c)/10=0 := Nat.div_eq_of_lt (by omega)
      have hr : w%10=w := Nat.mod_eq_of_lt (by omega)
      exact Or.inl (by omega)
    · by_cases h9 : w=9
      · have hd : (w+c)/10=c := by omega
        have hr : w%10=9 := by omega
        omega
      · have hd : (w+c)/10=1 := by omega
        have hr : w%10=w-10 := by omega
        exact Or.inr (by omega)
  · have hm : (17+(w+c)/10)%10=7+(w+c)/10 := by omega
    simp only [Nat.reduceDiv,hm] at he
    by_cases hlo : w≤8
    · have hd : (w+c)/10=0 := Nat.div_eq_of_lt (by omega)
      have hr : (w+1)%10=w+1 := Nat.mod_eq_of_lt (by omega)
      exact Or.inl (by omega)
    · by_cases h9 : w=9
      · have hd : (w+c)/10=c := by omega
        have hr : (w+1)%10=0 := by omega
        omega
      · have hd : (w+c)/10=1 := by omega
        have hr : (w+1)%10=w-9 := by omega
        exact Or.inr (by omega)

private theorem root_prefix_six_nonempty (P R0 : List Nat) (v : Nat)
    (hroot : word 0++R0=P++[v,1,18,12,1,4]) : P≠[] := by
  intro hnil
  have hlen := congrArg List.length hroot
  have hbulk : (word 0).length=8 := by rfl
  simp only [hnil,List.length_append,hbulk,List.length_cons,List.length_nil] at hlen
  omega

/-- The first two actual prefixes force the predecessor of v8/v17 to1or10. -/
theorem returning_full_eight_seventeen_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (u v : Nat) (hv : v=8 ∨ v=17)
    (hroot : word 0++R 0=P++[u,v,1,18,12,1,4]) : u=1 ∨ u=10 := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingClosingOpeningWindows k R hk h
  have hs : word 0++R 0=(P++[u])++[v,1,18,12,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  have hroute := EightBulkOneEighteenSixth.returning_full_one_eighteen_sixth_route
    k R hk h (P++[u]) v hs
  change EightBulkOneEighteenSixth.Route X C v at hroute
  obtain ⟨V1,V3,_,H,d,_,_,hroute1,_,hroute3,_,_,hcases⟩ := hroute
  have hdopts : d=9 ∨ d=10 := by
    rcases hcases with hlo|hhi
    · rcases hlo with ⟨_,_,_,_,_,hlo⟩
      have hnot : ¬EightBulkOneEighteenSixth.LowOptions v := by
        rcases hv with rfl|rfl <;> decide
      exact False.elim (hnot hlo)
    · exact hhi.2.2.2.1
  have h0 : X 0=P++[u,v,1,18,12,1,4] := hroot
  have hu : u≤18 := hW.source_bounded 0 (by decide) u (by rw [h0]; simp)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := opening_prefix_bound X C _ hW 0 (by decide) P _ h0
  let A := (v+(u+c0)/10)%10+(u+v/10)%10
  have hAlo : 7≤A := first_leading_ge_seven u v c0 hu hc0 hv
  obtain ⟨Q1,hw0⟩ := even_window_split P [v,1,18,12,1,4] u (C 0) 1 0 9
  have h1long : X 1=Q1++[A,9,10,12,4,5] := by
    have he := hw0.symm.trans (by simpa only [h0,Nat.zero_add] using hW.window0)
    change Q1++evenTail [u,v,1,18,12,1,4] c0 1 0=X 1++[5] at he
    rw [image0 u v c0 hu hc0 hv] at he
    have hh : (Q1++[A,9,10,12,4,5])++[5]=X 1++[5] := by
      simpa only [A,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hpref1 : V1++[H]=(Q1++[A])++[9] := by
    have he : (V1++[H])++[10,12,4,5]=
        ((Q1++[A])++[9])++[10,12,4,5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append]
        using hroute1.symm.trans h1long
    exact List.append_cancel_right he
  have hH9 : H=9 := by
    have hh := congrArg (fun L : List Nat => L.getLastD 0) hpref1
    simpa only [List.getLastD_concat] using hh
  have hV1 : V1=Q1++[A] := by
    have hh : V1++[9]=(Q1++[A])++[9] := by
      simpa only [hH9] using hpref1
    exact List.append_cancel_right hh
  have h1nine : X 1=V1++[9,10,12,4,5] := by
    simpa only [hH9] using hroute1
  let c1 := exitCarry V1 (C 1)
  have hc1 : c1≤1 := opening_prefix_bound X C _ hW 1 (by decide) V1 _ h1nine
  let Z := (9+c1)%10
  obtain ⟨P2,hw1⟩ := odd_window_split V1 [9,10,12,4,5] (C 1) 5
  have h2 : X 2=P2++[Z,1+c1,5,9,10] := by
    have he := hw1.symm.trans (by simpa only [h1nine] using hW.window1)
    change P2++oddTail [9,10,12,4,5] c1 5=X 2++[10] at he
    rw [image1 c1 hc1] at he
    have hh : (P2++[Z,1+c1,5,9,10])++[10]=X 2++[10] := by
      simpa only [Z,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hZ : Z≤18 := hW.source_bounded 2 (by decide) Z (by rw [h2]; simp)
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := opening_prefix_bound X C _ hW 2 (by decide) P2 _ h2
  let D := 1+c1+(Z+c2)/10+Z%10
  obtain ⟨P3,hw2⟩ := even_window_split P2 [1+c1,5,9,10] Z (C 2) 1 0 9
  have h3 : X 3=P3++[D,6+c1,15,0] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change P3++evenTail [Z,1+c1,5,9,10] c2 1 0=X 3++[2] at he
    rw [image2 Z c1 c2 hZ hc1 hc2] at he
    have hh : (P3++[D,6+c1,15,0])++[2]=X 3++[2] := by
      simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hsix : 6=6+c1 := by
    have he : ((V3++[d])++[6])++[15,0]=
        ((P3++[D])++[6+c1])++[15,0] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append]
        using hroute3.symm.trans h3
    have hpref := List.append_cancel_right he
    have hh := congrArg (fun L : List Nat => L.getLastD 0) hpref
    simpa only [List.getLastD_concat] using hh
  have hc10 : c1=0 := middle_carry_zero c1 hsix
  have hZ9 : Z=9 := by simp only [Z,hc10,Nat.reduceAdd,Nat.reduceMod]
  have hD : D=10+c2 := by
    change 1+c1+(Z+c2)/10+Z%10=10+c2
    simpa only [hc10,hZ9] using nine_lead c2 hc2
  have hd : d=D := by
    have he : (V3++[d])++[6,15,0]=(P3++[D])++[6,15,0] := by
      simpa only [hc10,Nat.add_zero,List.append_assoc,List.cons_append,List.nil_append]
        using hroute3.symm.trans h3
    have hpref := List.append_cancel_right he
    have hh := congrArg (fun L : List Nat => L.getLastD 0) hpref
    simpa only [List.getLastD_concat] using hh
  have hc20 : c2=0 := next_carry_zero c2 (by simpa only [hd,hD] using hdopts)
  have h2nine : X 2=P2++[9,1,5,9,10] := by
    simpa only [hc10,hZ9,Nat.add_zero] using h2
  let e1 := exitCarry Q1 (C 1)
  have hAcarry : (A+e1)/10=0 := by
    have hh : exitCarry V1 (C 1)=0 := hc10
    simpa only [hV1,exit_append,exitCarry] using hh
  let B := (A+e1)%10+(A+1)%10
  obtain ⟨Q2,hw1'⟩ := odd_window_split Q1 [A,9,10,12,4,5] (C 1) 5
  have h2long : X 2=Q2++[B,9,1,5,9,10] := by
    have he := hw1'.symm.trans (by simpa only [h1long] using hW.window1)
    change Q2++oddTail [A,9,10,12,4,5] e1 5=X 2++[10] at he
    rw [extended_image1 A e1 hAcarry] at he
    have hh : (Q2++[B,9,1,5,9,10])++[10]=X 2++[10] := by
      simpa only [B,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hP2 : P2=Q2++[B] := by
    have he : P2++[9,1,5,9,10]=(Q2++[B])++[9,1,5,9,10] := by
      simpa only [List.append_assoc,List.singleton_append] using h2nine.symm.trans h2long
    exact List.append_cancel_right he
  let e2 := exitCarry Q2 (C 2)
  have hBcarry : (B+e2)/10=0 := by
    have hh : exitCarry P2 (C 2)=0 := hc20
    simpa only [hP2,exit_append,exitCarry] using hh
  have hA9 : A=9 := two_zero_prefixes_force_nine A e1 e2 hAlo hAcarry hBcarry
  exact source_one_or_ten v u c0 hv hu hc0 (by
    change 9=A
    exact hA9.symm)

theorem returning_cap_eight_seventeen_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (u v : Nat) (hv : v=8 ∨ v=17)
    (hroot : R 0=P++[u,v,1,18,12,1,4]) : u=1 ∨ u=10 := by
  apply returning_full_eight_seventeen_predecessor k R hk h (word 0++P) u v hv
  simp only [hroot,List.append_assoc]

theorem returning_full_eight_seventeen_prefix
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (v : Nat) (hv : v=8 ∨ v=17)
    (hroot : word 0++R 0=P0++[v,1,18,12,1,4]) :
    ∃ P u, P0=P++[u] ∧ (u=1 ∨ u=10) := by
  have hPne := root_prefix_six_nonempty P0 (R 0) v hroot
  obtain ⟨P,u,hP⟩ : ∃ P u, P0=P++[u] := by
    rcases List.eq_nil_or_concat P0 with hnil|⟨P,u,hP⟩
    · exact False.elim (hPne hnil)
    · exact ⟨P,u,by simpa only [List.concat_eq_append] using hP⟩
  have hroot7 : word 0++R 0=P++[u,v,1,18,12,1,4] := by
    simpa only [hP,List.append_assoc,List.singleton_append] using hroot
  exact ⟨P,u,hP,returning_full_eight_seventeen_predecessor k R hk h P u v hv hroot7⟩

#print axioms returning_full_eight_seventeen_predecessor
#print axioms returning_cap_eight_seventeen_predecessor
#print axioms returning_full_eight_seventeen_prefix
end NeutralNineCap.EightBulkOneEighteenNinePredecessors
