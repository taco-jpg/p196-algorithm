import P196.NeutralNineCap.EightBulkPhaseThreeEighteenTenCarryZero

/-! The carry-one alternative at the genuine nine boundary exposes a
second actual nine and the same phase3 prefix ending9,18 with carry zero. -/
namespace NeutralNineCap.EightBulkThirteenNineCarryOneDescent
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixCarry.Root114Windows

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

private theorem aligned_last_one (U : List Nat) (a : Nat) :
    aligned (U++[a]) 0 1=
      aligned U 0 ((a+1)/10)++[(a+exitCarry U 0)%10+(a+1)%10] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry]

private theorem four_pair_zero (e g : Nat)
    (hfirst : (4+e)/10=0)
    (hsecond : ((4+e)%10+5+g)/10=0) : e=0 ∧ g=0 := by
  have hs : 4+e<10 := by omega
  rw [Nat.mod_eq_of_lt hs] at hsecond
  omega

private theorem zero_nine_low_select (a c d : Nat)
    (hsource : (a+c)/10=0)
    (htarget : (9+a%10+d)/10=0) : a=0 := by
  have hs : a<10 := by omega
  rw [Nat.mod_eq_of_lt hs] at htarget
  omega

private theorem low_nine_zero_window_ends_zero (L M : List Nat) (J : Nat)
    (hL : exitCarry L 1=0) (hM : M=window L 1 0 [9] [J] [])
    (hMzero : exitCarry M 0=0) :
    ∃ V : List Nat, L=V++[0] := by
  rcases List.eq_nil_or_concat L with hl0|⟨V,a,hLsplit⟩
  · have hh := hL
    rw [hl0] at hh
    change (1:Nat)=0 at hh
    exact False.elim ((by decide : (1:Nat)≠0) hh)
  · rw [List.concat_eq_append] at hLsplit
    let B := window V 1 (a/10) [(a+exitCarry V 1)%10] [J] []
    have hMsplit : M=B++[9+a%10] := by
      rw [hM,hLsplit,padded_window_append]
      simp only [Nat.add_zero,B]
    have hc : (a+exitCarry V 1)/10=0 := by
      simpa only [hLsplit,exit_append,exitCarry] using hL
    have ht : (9+a%10+exitCarry B 0)/10=0 := by
      simpa only [hMsplit,exit_append,exitCarry] using hMzero
    have ha : a=0 := zero_nine_low_select a (exitCarry V 1) (exitCarry B 0) hc ht
    exact ⟨V,by simpa only [ha] using hLsplit⟩

private theorem aligned_zero_last_select (a c : Nat)
    (hsource : (a+c)/10=0) (hzero : (a+c)%10+a%10=0) : a=0 := by
  have hs : a+c<10 := by omega
  have ha : a<10 := by omega
  rw [Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt ha] at hzero
  omega

private theorem zero_aligned_zero_ends_zero (U V : List Nat)
    (hU : exitCarry U 0=0) (hA : aligned U 0 0=V++[0]) :
    ∃ B : List Nat, U=B++[0] := by
  rcases List.eq_nil_or_concat U with hu0|⟨B,a,hUsplit⟩
  · have hh := congrArg List.length hA
    simp only [hu0,NeutralRunInverse.aligned,digits,List.reverse_nil,
      List.zipWith_nil_left,List.length_nil,List.length_append,List.length_cons,
      Nat.add_zero] at hh
    omega
  · rw [List.concat_eq_append] at hUsplit
    have he : (a+exitCarry B 0)%10+a%10=0 := by
      have hh := hA
      rw [hUsplit,aligned_last] at hh
      exact last_cell_eq (aligned B 0 (a/10)) V _ 0 hh
    have hc : (a+exitCarry B 0)/10=0 := by
      simpa only [hUsplit,exit_append,exitCarry] using hU
    have ha := aligned_zero_last_select a (exitCarry B 0) hc he
    exact ⟨B,by simpa only [ha] using hUsplit⟩

private theorem nine_select (a c : Nat) (ha : a≤18) (hc : c≤1)
    (hcarry : (a+c)/10=1) (hmod : (a+1)%10=0) :
    a=9 ∧ c=1 := by
  have hh := Nat.mod_add_div (a+1) 10
  have hd : (a+1)/10≤1 := by omega
  omega

private theorem one_zero_window_ends_nine (T V B : List Nat)
    (hT : bounded T) (hTone : exitCarry T 1=1)
    (hV : V=window T 1 1 [0] [9] []) (hVsplit : V=B++[0]) :
    ∃ S : List Nat, T=S++[9] ∧ exitCarry S 1=1 := by
  rcases List.eq_nil_or_concat T with ht0|⟨S,a,hTsplit⟩
  · have hh : [9]=B++[0] := by
      simpa only [ht0,window,digits,List.reverse_nil,List.append_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,Nat.zero_add] using hV.symm.trans hVsplit
    have he := last_cell_eq [] B 9 0 hh
    exact False.elim ((by decide : (9:Nat)≠0) he)
  · rw [List.concat_eq_append] at hTsplit
    have hSb : bounded S := fun x hx => hT x (by rw [hTsplit]; exact List.mem_append_left [a] hx)
    have ha : a≤18 := hT a (by rw [hTsplit]; simp)
    have hc : exitCarry S 1≤1 := exit_bound S 1 (by decide) hSb
    let A := window S 1 ((a+1)/10) [(a+exitCarry S 1)%10] [9] []
    have hsplit : V=A++[(a+1)%10] := by
      rw [hV,hTsplit,padded_window_append]
      simp only [Nat.zero_add,A]
    have hm : (a+1)%10=0 := last_cell_eq A B _ 0 (hsplit.symm.trans hVsplit)
    have hs : (a+exitCarry S 1)/10=1 := by
      simpa only [hTsplit,exit_append,exitCarry] using hTone
    have hh := nine_select a (exitCarry S 1) ha hc hs hm
    exact ⟨S,by simpa only [hh.1] using hTsplit,hh.2⟩

private theorem zero_div_mod (c : Nat) (hd : c/10=0) (hm : c%10=0) : c=0 := by
  have hh := Nat.mod_add_div c 10
  omega

private theorem zero_div_small (c : Nat) (h : c/10=0) : c<10 := by omega

private theorem nine_zero (c : Nat) (h : (9+c)/10=0) : c=0 := by omega

theorem thirteen_nine_carry_one_descent
    (X : Nat → List Nat) (C J : Nat → Nat) (hOpen : OpeningWindows X C J)
    (hC3 : C 3=0) (T W Y N Q5 : List Nat)
    (hT : bounded T) (hTone : exitCarry T 1=1)
    (hWindow : W=window (T++[9]) 1 1 [3+exitCarry (T++[9]) 1] [9] [])
    (hWzero : exitCarry W 0=0)
    (hAligned : Y=aligned W 0 1) (hYzero : exitCarry Y 1=0)
    (hNwindow : N=window Y 1 0 [9] [9] [])
    (hrow3 : X 3=N++[10,1,1,9,14,10,5,2,5,5])
    (hrow5 : X 5=Q5++[4,6,12,18,10,3,6,5,2])
    (hzero5 : exitCarry Q5 (C 5)=0) :
    ∃ S D : List Nat, T=S++[9] ∧ exitCarry S 1=1 ∧
      N=D++[9,18] ∧ exitCarry D 0=0 := by
  let V := window T 1 1 [0] [9] []
  have hWsplit : W=V++[4] := by
    rw [hWindow,padded_window_append]
    simp only [exit_append,exitCarry,hTone,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,V]
  let L := aligned V 0 0
  let y := (4+exitCarry V 0)%10+5
  have hYsplit : Y=L++[y] := by
    rw [hAligned,hWsplit,aligned_last_one]
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,L,y]
  have hfirst : (4+exitCarry V 0)/10=0 := by
    simpa only [hWsplit,exit_append,exitCarry] using hWzero
  have hsecond : ((4+exitCarry V 0)%10+5+exitCarry L 1)/10=0 := by
    simpa only [hYsplit,exit_append,exitCarry,y] using hYzero
  have hz := four_pair_zero (exitCarry V 0) (exitCarry L 1) hfirst hsecond
  have hVzero : exitCarry V 0=0 := hz.1
  have hLzero : exitCarry L 1=0 := hz.2
  have hy : y=9 := by
    simp only [y,hVzero,Nat.add_zero,Nat.reduceMod,Nat.reduceAdd]
  let M := window L 1 0 [9] [9] []
  have hNsplit : N=M++[18] := by
    rw [hNwindow,hYsplit,hy,padded_window_append]
    simp only [hLzero,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,M]
  have h3 : X 3=M++[18,10,1,1,9,14,10,5,2,5,5] := by
    simpa only [hNsplit,List.append_assoc,List.cons_append,List.nil_append] using hrow3
  have hMzero : exitCarry M 0=0 := by
    have hh :=
      EightBulkPhaseThreeEighteenTenCarryZero.phase3_eighteen_ten_carry_zero
        X C J hOpen M Q5 h3 hrow5 hzero5
    simpa only [hC3] using hh.1
  obtain ⟨E,hLend⟩ := low_nine_zero_window_ends_zero L M 9 hLzero rfl hMzero
  obtain ⟨B,hVend⟩ := zero_aligned_zero_ends_zero V E hVzero hLend
  obtain ⟨S,hTsplit,hSone⟩ := one_zero_window_ends_nine T V B hT hTone rfl hVend
  let U := window S 1 1 [0] [9] []
  have hVsplit : V=U++[0] := by
    dsimp only [V]
    rw [hTsplit,padded_window_append]
    simp only [hSone,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.zero_add,U]
  have hUdiv : exitCarry U 0/10=0 := by
    simpa only [hVsplit,exit_append,exitCarry,Nat.zero_add] using hVzero
  have hUmod : exitCarry U 0%10=0 := by
    have hh : aligned V 0 0=E++[0] := hLend
    rw [hVsplit,aligned_last] at hh
    have he : aligned U 0 0++[exitCarry U 0%10]=E++[0] := by
      simpa only [Nat.reduceDiv,Nat.reduceMod,Nat.zero_add,Nat.add_zero] using hh
    exact last_cell_eq (aligned U 0 0) E _ 0 he
  have hUzero : exitCarry U 0=0 := zero_div_mod (exitCarry U 0) hUdiv hUmod
  let K := aligned U 0 0
  have hLsplit : L=K++[0] := by
    dsimp only [L]
    rw [hVsplit,aligned_last]
    simp only [hUzero,Nat.reduceDiv,Nat.reduceMod,Nat.zero_add,Nat.add_zero,K]
  have hKsmall : exitCarry K 1<10 :=
    zero_div_small (exitCarry K 1) (by
      simpa only [hLsplit,exit_append,exitCarry,Nat.zero_add] using hLzero)
  let D := window K 1 0 [exitCarry K 1] [9] []
  have hMsplit : M=D++[9] := by
    dsimp only [M]
    rw [hLsplit,padded_window_append]
    simp only [Nat.zero_add,Nat.add_zero,Nat.reduceDiv,Nat.reduceMod,
      Nat.mod_eq_of_lt hKsmall,D]
  have hDzero : exitCarry D 0=0 :=
    nine_zero (exitCarry D 0) (by
      simpa only [hMsplit,exit_append,exitCarry] using hMzero)
  have hNfull : N=D++[9,18] := by
    simpa only [hMsplit,List.append_assoc,List.cons_append,List.nil_append] using hNsplit
  exact ⟨S,D,hTsplit,hSone,hNfull,hDzero⟩

#print axioms thirteen_nine_carry_one_descent
end NeutralNineCap.EightBulkThirteenNineCarryOneDescent
