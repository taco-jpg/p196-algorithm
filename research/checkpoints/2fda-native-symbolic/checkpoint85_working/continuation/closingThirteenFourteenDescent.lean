import P196.N228RootSuffixObstruction.Bridge

/-! Equality at the genuine closing13,14 boundary exposes the same
inner prefix with carry one. Its aligned image cannot end in two zeros. -/
namespace NeutralNineCap.EightBulkClosingThirteenFourteenDescent
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem last_cell_eq (P Q : List Nat) (a b : Nat)
    (h : P++[a]=Q++[b]) : a=b := by
  have hh := congrArg (fun L : List Nat => L.getLastD 0) h
  simpa only [List.getLastD_concat] using hh

private theorem padded_window_append (S : List Nat) (t h low J : Nat) :
    window (S++[t]) 1 h [low] [J] [] =
      window S 1 ((t+h)/10) [(t+exitCarry S 1)%10] [J] []++
        [low+(t+h)%10] := by
  have hlo : digits (S++[t]) 1=digits S 1++[(t+exitCarry S 1)%10] := by
    simp [digits_append,digits]
  have hhi : (digits (S++[t]).reverse h).reverse=
      (digits S.reverse ((t+h)/10)).reverse++[(t+h)%10] := by
    simp [List.reverse_append,digits_append,digits,exitCarry]
  unfold window
  rw [hlo,hhi]
  simp only [List.append_nil]
  have hz := List.zipWith_append (f := fun x y : Nat => x+y)
    (l₁ := digits S 1++[(t+exitCarry S 1)%10])
    (l₂ := [J]++(digits S.reverse ((t+h)/10)).reverse)
    (l₁' := [low]) (l₂' := [(t+h)%10]) (by simp [digits_length])
  simpa only [List.append_assoc,List.cons_append,List.nil_append,
    List.zipWith_cons_cons,List.zipWith_nil_left] using hz

private theorem aligned_last (U : List Nat) (m : Nat) :
    aligned (U++[m]) 0 0=
      aligned U 0 (m/10)++[(m+exitCarry U 0)%10+m%10] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry]

private theorem even_last_select (m c b : Nat) (hc : c≤1)
    (hzero : (m+c)/10=0) (h : (m+c)%10+m%10=2*b) :
    m=b ∧ c=0 := by
  have hsum : m+c<10 := by omega
  have hmod1 : (m+c)%10=m+c := Nat.mod_eq_of_lt hsum
  have hmod2 : m%10=m := Nat.mod_eq_of_lt (by omega)
  rw [hmod1,hmod2] at h
  omega

private theorem closing_low_below (b z y c : Nat)
    (hb1 : 1≤b) (hb9 : b≤9) (hy : y≤18) (hc : c≤1)
    (hz : z=0 ∨ (z=9 ∧ (y+c)/10=1))
    (he : (z+(y+c)/10)%10+(y+(z+1)/10)%10=b)
    (hlow : (y+c)%10<b) :
    y=b+9 ∧ c=0 ∧ (y+(z+1)/10)/10=1 ∧ (y+c)%10+1=b := by
  have hdivlt : (y+c)/10<10 := by omega
  rcases hz with hz0|⟨hz9,hcarry⟩
  · have he' : (y+c)/10+y%10=b := by
      simpa only [hz0,Nat.zero_add,Nat.reduceAdd,Nat.reduceDiv,
        Nat.add_zero,Nat.mod_eq_of_lt hdivlt] using he
    by_cases hys : y<10
    · have hymod : y%10=y := Nat.mod_eq_of_lt hys
      rw [hymod] at he'
      rcases (show (y+c)/10=0 ∨ (y+c)/10=1 by omega) with h0|h1
      · have hsum : y+c<10 := by omega
        have hm : (y+c)%10=y+c := Nat.mod_eq_of_lt hsum
        rw [hm] at hlow
        omega
      · have hy9 : y=9 := by omega
        omega
    · have hd : (y+c)/10=1 := by omega
      have hm1 : y%10=y-10 := by omega
      have hm2 : (y+c)%10=y+c-10 := by omega
      rw [hd,hm1] at he'
      rw [hm2] at hlow
      have hc0 : c=0 := by omega
      have hyb : y=b+9 := by omega
      refine ⟨hyb,hc0,?_,?_⟩
      · simp only [hz0,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero]
        omega
      · rw [hm2]
        omega
  · have he' : (y+1)%10=b := by
      simpa only [hz9,hcarry,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
        Nat.zero_add] using he
    have hy9 : 9≤y := by omega
    by_cases hyEq : y=9
    · rw [hyEq] at he'
      simp only [Nat.reduceAdd,Nat.reduceMod] at he'
      omega
    · have hy10 : 10≤y := by omega
      have hm1 : (y+1)%10=y-9 := by omega
      have hm2 : (y+c)%10=y+c-10 := by omega
      rw [hm1] at he'
      rw [hm2] at hlow
      have hc0 : c=0 := by omega
      have hyb : y=b+9 := by omega
      refine ⟨hyb,hc0,?_,?_⟩
      · simp only [hz9,Nat.reduceAdd,Nat.reduceDiv]
        omega
      · rw [hm2]
        omega

private theorem inner_nine_select (t d : Nat)
    (hzero : (t+d)/10=0) (hmod : (t+1)%10=0) :
    t=9 ∧ d=0 := by
  have ht9 : t≤9 := by omega
  have hdecomp := Nat.mod_add_div (t+1) 10
  have hdiv : (t+1)/10≤1 := by omega
  omega

private theorem aligned_zero_positive (a c : Nat)
    (hzero : (a+c)/10=0) :
    1≤(a+c)%10+(a+1)%10 := by
  have hsmall : a+c<10 := by omega
  have hmod : (a+c)%10=a+c := Nat.mod_eq_of_lt hsmall
  rw [hmod]
  by_cases heq : a=9
  · have hc : c=0 := by omega
    simp only [heq,hc,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod]
    omega
  · have ha : a+1<10 := by omega
    rw [Nat.mod_eq_of_lt ha]
    omega

private theorem aligned_last_one (U : List Nat) (a : Nat) :
    aligned (U++[a]) 0 1=
      aligned U 0 ((a+1)/10)++[(a+exitCarry U 0)%10+(a+1)%10] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry]

private theorem thirteen_select (n d : Nat) (hd : d≤1)
    (hzero : (n+d)/10=0) (h : (n+d)%10+n%10=13) :
    n=6 ∧ d=1 := by
  have hs : n+d<10 := by omega
  have hm1 : (n+d)%10=n+d := Nat.mod_eq_of_lt hs
  have hm2 : n%10=n := Nat.mod_eq_of_lt (by omega)
  rw [hm1,hm2] at h
  omega

private theorem low_below_seven (low v : Nat) (h : low+v=6) :
    low<7 := by omega

private theorem low_six_remainder_zero (low v : Nat)
    (h : low+v=6) (hlow : low+1=7) : v=0 := by omega

private theorem overflow_zero_select (m c : Nat) (hm : m≤18) (hc : c≤1)
    (hcarry : (m+c)/10=1) (hzero : (m+c)%10+m%10=0) :
    m=10 ∧ c=0 := by
  have hmzero : m%10=0 := by omega
  have hdecomp := Nat.mod_add_div m 10
  have hdiv : m/10≤1 := by omega
  have hmopts : m=0 ∨ m=10 := by omega
  rcases hmopts with hm0|hm10
  · have hsmall : m+c<10 := by omega
    have hh := Nat.div_eq_of_lt hsmall
    omega
  · have hmod : (m+c)%10=c := by omega
    rw [hmod,hmzero] at hzero
    exact ⟨hm10,by omega⟩

private theorem aligned_zero_one_cannot_end_zero (U Q : List Nat)
    (hzero : exitCarry U 0=0)
    (haligned : aligned U 0 1=Q++[0]) : False := by
  rcases List.eq_nil_or_concat U with hu0|⟨V,a,hUsplit⟩
  · have hh := congrArg List.length haligned
    simp only [hu0,NeutralRunInverse.aligned,digits,List.reverse_nil,
      List.zipWith_nil_left,List.length_nil,List.length_append,
      List.length_cons,Nat.add_zero] at hh
    omega
  · rw [List.concat_eq_append] at hUsplit
    have hlast : (a+exitCarry V 0)%10+(a+1)%10=0 := by
      have hh := haligned
      rw [hUsplit,aligned_last_one] at hh
      exact last_cell_eq (aligned V 0 ((a+1)/10)) Q _ 0 hh
    have hcarry : (a+exitCarry V 0)/10=0 := by
      simpa only [hUsplit,exit_append,exitCarry] using hzero
    have hpos := aligned_zero_positive a (exitCarry V 0) hcarry
    omega

private theorem aligned_one_cannot_end_double_zero (S Q : List Nat)
    (hS : bounded S) (hcarry : exitCarry S 0=1)
    (haligned : aligned S 0 0=Q++[0,0]) : False := by
  rcases List.eq_nil_or_concat S with hs0|⟨U,m,hSsplit⟩
  · have hh := hcarry
    rw [hs0] at hh
    change (0:Nat)=1 at hh
    exact (by decide : (0:Nat)≠1) hh
  · rw [List.concat_eq_append] at hSsplit
    have hU : bounded U := fun a ha => hS a (by
      rw [hSsplit]
      exact List.mem_append_left [m] ha)
    have hm : m≤18 := hS m (by rw [hSsplit]; simp)
    have hc : exitCarry U 0≤1 := exit_bound U 0 (by decide) hU
    have hlast : (m+exitCarry U 0)%10+m%10=0 := by
      have hh := haligned
      rw [hSsplit,aligned_last] at hh
      have he : aligned U 0 (m/10)++[(m+exitCarry U 0)%10+m%10]=
          (Q++[0])++[0] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
      exact last_cell_eq (aligned U 0 (m/10)) (Q++[0]) _ 0 he
    have hover : (m+exitCarry U 0)/10=1 := by
      simpa only [hSsplit,exit_append,exitCarry] using hcarry
    have hselect := overflow_zero_select m (exitCarry U 0) hm hc hover hlast
    have hinner : aligned U 0 1=Q++[0] := by
      have hh := haligned
      rw [hSsplit,aligned_last] at hh
      have he : aligned U 0 1++[0]=(Q++[0])++[0] := by
        simpa only [hselect.1,hselect.2,Nat.add_zero,Nat.reduceDiv,
          Nat.reduceMod,Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append] using hh
      exact List.append_cancel_right he
    exact aligned_zero_one_cannot_end_zero U Q hselect.2 hinner

/-- The equality case keeps the actual two source cells, the actual
inner high-one window, and the carry one of that same inner prefix. -/
theorem closing_thirteen_fourteen_descent
    (Z M Q : List Nat) (z J : Nat)
    (hZ : bounded Z) (hM : bounded M) (hlen : Z.length=Q.length+2)
    (hwindow : M=window Z 1 ((z+1)/10) [(z+exitCarry Z 1)%10] [J] [])
    (hzero : exitCarry M 0=0)
    (hz : z=0 ∨ (z=9 ∧ exitCarry Z 1=1))
    (haligned : aligned M 0 0=([9]++Q)++[13,14]) :
    ∃ V S : List Nat,
      Z=V++[9,16] ∧ M=S++[6,7] ∧
      bounded V ∧ bounded S ∧ V.length=Q.length ∧
      exitCarry V 1=0 ∧ S=window V 1 1 [9] [J] [] ∧
      exitCarry S 0=1 ∧ aligned S 0 0=[9]++Q := by
  rcases List.eq_nil_or_concat Z with hz0|⟨Y,y,hZsplit⟩
  · have hh := hlen
    simp only [hz0,List.length_nil] at hh
    omega
  rw [List.concat_eq_append] at hZsplit
  have hY : bounded Y := fun a ha => hZ a (by
    rw [hZsplit]
    exact List.mem_append_left [y] ha)
  have hy : y≤18 := hZ y (by rw [hZsplit]; simp)
  have hcY : exitCarry Y 1≤1 := exit_bound Y 1 (by decide) hY
  have hZcarry : exitCarry Z 1=(y+exitCarry Y 1)/10 := by
    simp only [hZsplit,exit_append,exitCarry]
  let hi := (y+(z+1)/10)/10
  let low := (y+exitCarry Y 1)%10
  let N := window Y 1 hi [low] [J] []
  let m := (z+exitCarry Z 1)%10+(y+(z+1)/10)%10
  have hMsplit : M=N++[m] := by
    calc
      M=window Z 1 ((z+1)/10) [(z+exitCarry Z 1)%10] [J] [] := hwindow
      _=window (Y++[y]) 1 ((z+1)/10) [(z+exitCarry Z 1)%10] [J] [] := by rw [hZsplit]
      _=N++[m] := padded_window_append Y y ((z+1)/10) ((z+exitCarry Z 1)%10) J
  have hN : bounded N := fun a ha => hM a (by
    rw [hMsplit]
    exact List.mem_append_left [m] ha)
  have hcN : exitCarry N 0≤1 := exit_bound N 0 (by decide) hN
  have hMcarry : (m+exitCarry N 0)/10=0 := by
    have hh := hzero
    rw [hMsplit,exit_append] at hh
    exact hh
  have hMlast : (m+exitCarry N 0)%10+m%10=2*7 := by
    have hh := haligned
    rw [hMsplit,aligned_last] at hh
    have he : aligned N 0 (m/10)++[(m+exitCarry N 0)%10+m%10]=
        (([9]++Q)++[13])++[14] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact last_cell_eq (aligned N 0 (m/10)) (([9]++Q)++[13]) _ 14 he
  have hlast := even_last_select m (exitCarry N 0) 7 hcN hMcarry hMlast
  have hNA : aligned N 0 0=([9]++Q)++[13] := by
    have hh := haligned
    rw [hMsplit,aligned_last] at hh
    have he : aligned N 0 0++[14]=(([9]++Q)++[13])++[14] := by
      simpa only [hlast.1,hlast.2,Nat.add_zero,Nat.reduceMod,
        Nat.reduceDiv,Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact List.append_cancel_right he
  rcases List.eq_nil_or_concat Y with hy0|⟨V,t,hYsplit⟩
  · have hh := hlen
    simp only [hZsplit,hy0,List.length_append,List.length_cons,
      List.length_nil,Nat.add_zero,Nat.zero_add] at hh
    omega
  rw [List.concat_eq_append] at hYsplit
  let S := window V 1 ((t+hi)/10) [(t+exitCarry V 1)%10] [J] []
  let n := low+(t+hi)%10
  have hNsplit : N=S++[n] := by
    calc
      N=window Y 1 hi [low] [J] [] := rfl
      _=window (V++[t]) 1 hi [low] [J] [] := by rw [hYsplit]
      _=S++[n] := padded_window_append V t hi low J
  have hSb : bounded S := fun a ha => hN a (by
    rw [hNsplit]
    exact List.mem_append_left [n] ha)
  have hcS : exitCarry S 0≤1 := exit_bound S 0 (by decide) hSb
  have hNcarry : (n+exitCarry S 0)/10=0 := by
    have hh := hlast.2
    rw [hNsplit,exit_append] at hh
    exact hh
  have hNlast : (n+exitCarry S 0)%10+n%10=13 := by
    have hh := hNA
    rw [hNsplit,aligned_last] at hh
    exact last_cell_eq (aligned S 0 (n/10)) ([9]++Q) _ 13 hh
  have hinner := thirteen_select n (exitCarry S 0) hcS hNcarry hNlast
  have hlowb : (y+exitCarry Y 1)%10<7 :=
    low_below_seven low ((t+hi)%10) hinner.1
  have hselect := closing_low_below 7 z y (exitCarry Y 1)
    (by decide) (by decide) hy hcY
    (by simpa only [hZcarry] using hz)
    (by simpa only [m,hZcarry] using hlast.1) hlowb
  have hhi : hi=1 := hselect.2.2.1
  have hlow : low+1=7 := hselect.2.2.2
  have htmod : (t+1)%10=0 := by
    have hh := low_six_remainder_zero low ((t+hi)%10) hinner.1 hlow
    simpa only [hhi] using hh
  have hYcarry : (t+exitCarry V 1)/10=0 := by
    simpa only [hYsplit,exit_append,exitCarry] using hselect.2.1
  have hVselect := inner_nine_select t (exitCarry V 1) hYcarry htmod
  have hZfinal : Z=V++[9,16] := by
    simpa only [hYsplit,hVselect.1,hselect.1,Nat.reduceAdd,
      List.append_assoc,List.cons_append,List.nil_append] using hZsplit
  have hMfinal : M=S++[6,7] := by
    simpa only [hNsplit,hinner.1,hlast.1,
      List.append_assoc,List.cons_append,List.nil_append] using hMsplit
  have hVb : bounded V := fun a ha => hY a (by
    rw [hYsplit]
    exact List.mem_append_left [t] ha)
  have hVlen : V.length=Q.length := by
    have hh := hlen
    simp only [hZfinal,List.length_append,List.length_cons,List.length_nil,Nat.reduceAdd] at hh
    exact Nat.add_right_cancel hh
  have hSwindow : S=window V 1 1 [9] [J] [] := by
    simp only [S,hhi,hVselect.1,hVselect.2,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod]
  have hSA : aligned S 0 0=[9]++Q := by
    have hh := hNA
    rw [hNsplit,aligned_last] at hh
    have he : aligned S 0 0++[13]=([9]++Q)++[13] := by
      simpa only [hinner.1,hinner.2,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh
    exact List.append_cancel_right he
  exact ⟨V,S,hZfinal,hMfinal,hVb,hSb,hVlen,hVselect.2,hSwindow,hinner.2,hSA⟩

theorem closing_double_zero_thirteen_fourteen_impossible
    (Z M Q : List Nat) (z J : Nat)
    (hZ : bounded Z) (hM : bounded M) (hlen : Z.length=Q.length+4)
    (hwindow : M=window Z 1 ((z+1)/10) [(z+exitCarry Z 1)%10] [J] [])
    (hzero : exitCarry M 0=0)
    (hz : z=0 ∨ (z=9 ∧ exitCarry Z 1=1))
    (haligned : aligned M 0 0=([9]++Q)++[0,0,13,14]) : False := by
  have hlen2 : Z.length=(Q++[0,0]).length+2 := by
    simpa only [List.length_append,List.length_cons,List.length_nil,
      Nat.reduceAdd,Nat.add_assoc] using hlen
  have hA : aligned M 0 0=([9]++(Q++[0,0]))++[13,14] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using haligned
  obtain ⟨_V,S,_hZ,_hM,_hVb,hSb,_hVlen,_hVzero,_hSwindow,hSone,hSA⟩ :=
    closing_thirteen_fourteen_descent Z M (Q++[0,0]) z J hZ hM hlen2
      hwindow hzero hz hA
  have htail : aligned S 0 0=([9]++Q)++[0,0] := by
    simpa only [List.append_assoc] using hSA
  exact aligned_one_cannot_end_double_zero S ([9]++Q) hSb hSone htail

#print axioms closing_thirteen_fourteen_descent
#print axioms closing_double_zero_thirteen_fourteen_impossible
end NeutralNineCap.EightBulkClosingThirteenFourteenDescent
