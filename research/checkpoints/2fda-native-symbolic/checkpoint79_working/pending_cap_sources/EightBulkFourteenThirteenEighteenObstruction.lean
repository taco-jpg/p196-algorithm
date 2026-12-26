import P196.N228RootSuffixObstruction.Bridge

/-! Opposing genuine predecessor bounds at an original18 before(14,13).
The first-window carry0 requires a small preceding cell, whereas the
specific closing image with its actual zero carry requires a large one. -/
namespace NeutralNineCap.EightBulkFourteenThirteenEighteenObstruction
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

private theorem opening_small (q c : Nat) (hq : q≤18) (hc : c≤1)
    (h : 8+(q+c)/10+(q+1)%10≤9) : q≤9 := by
  by_cases hs : q≤9
  · exact hs
  · have hd : (q+c)/10=1 := by omega
    have hm : (q+1)%10=q-9 := by omega
    rw [hd,hm] at h
    omega

private theorem zero_exit_bound (a c : Nat) (h : (a+c)/10=0) : a≤9 := by omega

/-- The exact opening window before the forced18 has a genuine
preceding coefficient at most9. The prefix is required to be nonempty. -/
theorem opening_predecessor_at_most_nine
    (Q S : List Nat) (hQ : bounded Q) (hne : Q≠[])
    (hS : S=window Q 1 1 [8+exitCarry Q 1] [9] [])
    (hzero : exitCarry S 0=0) :
    ∃ R : List Nat, ∃ q : Nat, Q=R++[q] ∧ q≤9 := by
  rcases List.eq_nil_or_concat Q with hq|⟨R,q,hQsplit⟩
  · exact False.elim (hne hq)
  rw [List.concat_eq_append] at hQsplit
  have hR : bounded R := fun a ha => hQ a (by
    rw [hQsplit]
    exact List.mem_append_left [q] ha)
  have hq : q≤18 := hQ q (by rw [hQsplit]; simp)
  have hcR : exitCarry R 1≤1 := exit_bound R 1 (by decide) hR
  let V := window R 1 ((q+1)/10) [(q+exitCarry R 1)%10] [9] []
  let a := 8+exitCarry Q 1+(q+1)%10
  have hSsplit : S=V++[a] := by
    calc
      S=window Q 1 1 [8+exitCarry Q 1] [9] [] := hS
      _=window (R++[q]) 1 1 [8+exitCarry Q 1] [9] [] := by rw [hQsplit]
      _=V++[a] := padded_window_append R q 1 (8+exitCarry Q 1) 9
  have ha : a≤9 := by
    have hh := hzero
    rw [hSsplit,exit_append] at hh
    exact zero_exit_bound a (exitCarry V 0) hh
  have hqcarry : exitCarry Q 1=(q+exitCarry R 1)/10 := by
    simp only [hQsplit,exit_append,exitCarry]
  have hsmall : q≤9 := opening_small q (exitCarry R 1) hq hcR
    (by simpa only [a,hqcarry] using ha)
  exact ⟨R,q,hQsplit,hsmall⟩

private theorem eighteen_select (m c : Nat) (hc : c≤1)
    (hzero : (m+c)/10=0) (h : (m+c)%10+m%10=18) :
    m=9 ∧ c=0 := by
  have hm : m+c<10 := by omega
  have hmod1 : (m+c)%10=m+c := Nat.mod_eq_of_lt hm
  have hmod2 : m%10=m := Nat.mod_eq_of_lt (by omega)
  rw [hmod1,hmod2] at h
  omega

private theorem closing_pad_lower (z y d : Nat) (hy : y≤18) (hd : d≤1)
    (hz : z=0 ∨ (z=9 ∧ (y+d)/10=1))
    (h : (z+(y+d)/10)%10+(y+(z+1)/10)%10=9) :
    8≤(y+d)%10 := by
  have hc : (y+d)/10≤1 := by omega
  have hc10 : (y+d)/10<10 := by omega
  rcases hz with hz0|⟨hz9,hc1⟩
  · have hh : (y+d)/10+y%10=9 := by
      simpa only [hz0,Nat.zero_add,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,
        Nat.mod_eq_of_lt hc10] using h
    by_cases hs : y<10
    · have hmy : y%10=y := Nat.mod_eq_of_lt hs
      rw [hmy] at hh
      have hb : (y+d)/10=0 ∨ (y+d)/10=1 := by omega
      rcases hb with h0|h1
      · have hy9 : y=9 := by omega
        have hd0 : d=0 := by rw [hy9] at h0; omega
        rw [hy9,hd0]
        decide
      · have hy8 : y=8 := by omega
        rw [hy8] at h1
        omega
    · have hdiv : (y+d)/10=1 := by omega
      have hmy : y%10=y-10 := by omega
      rw [hdiv,hmy] at hh
      have hy18 : y=18 := by omega
      have hm : (18+d)%10=8+d := by omega
      rw [hy18,hm]
      omega
  · have hh : (y+1)%10=9 := by
      simpa only [hz9,hc1,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.zero_add] using h
    have hy9 : 9≤y := by omega
    have hm : (y+1)%10=y-9 := by omega
    rw [hm] at hh
    have hy18 : y=18 := by omega
    have hmod : (18+d)%10=8+d := by omega
    rw [hy18,hmod]
    omega

private theorem window_last_lower (Y : List Nat) (h low J : Nat) :
    ∃ S : List Nat, ∃ n : Nat,
      window Y 1 h [low] [J] []=S++[n] ∧ low≤n := by
  rcases List.eq_nil_or_concat Y with hy|⟨S,s,hY⟩
  · rw [hy]
    exact ⟨[],low+J,rfl,by omega⟩
  · rw [List.concat_eq_append] at hY
    let V := window S 1 ((s+h)/10) [(s+exitCarry S 1)%10] [J] []
    refine ⟨V,low+(s+h)%10,?_,by omega⟩
    rw [hY]
    exact padded_window_append S s h low J

private theorem large_zero_aligned (n c q : Nat) (hn : 8≤n) (hq : q≤9)
    (hzero : (n+c)/10=0) (h : (n+c)%10+n%10=q) : False := by
  have hsum : n+c<10 := by omega
  have hmod1 : (n+c)%10=n+c := Nat.mod_eq_of_lt hsum
  have hmod2 : n%10=n := Nat.mod_eq_of_lt (by omega)
  rw [hmod1,hmod2] at h
  omega

/-- The exact closing image for(14,13) cannot produce an original
suffix[q,18] with q at most9. All prefix carries and window pads are fixed. -/
theorem closing_eighteen_small_predecessor_impossible
    (Z M Q R : List Nat) (z q J : Nat)
    (hZ : bounded Z) (hM : bounded M) (hZne : Z≠[])
    (hMwindow : M=window Z 1 ((z+1)/10) [(z+exitCarry Z 1)%10] [J] [])
    (hMzero : exitCarry M 0=0)
    (hz : z=0 ∨ (z=9 ∧ exitCarry Z 1=1))
    (haligned : aligned M 0 0=([9]++Q)++[18])
    (hQ : Q=R++[q]) (hq : q≤9) : False := by
  rcases List.eq_nil_or_concat Z with hz0|⟨Y,y,hZsplit⟩
  · exact hZne hz0
  rw [List.concat_eq_append] at hZsplit
  have hY : bounded Y := fun a ha => hZ a (by
    rw [hZsplit]
    exact List.mem_append_left [y] ha)
  have hy : y≤18 := hZ y (by rw [hZsplit]; simp)
  have hcY : exitCarry Y 1≤1 := exit_bound Y 1 (by decide) hY
  have hcZform : exitCarry Z 1=(y+exitCarry Y 1)/10 := by
    simp only [hZsplit,exit_append,exitCarry]
  let N := window Y 1 ((y+(z+1)/10)/10) [(y+exitCarry Y 1)%10] [J] []
  let m := (z+exitCarry Z 1)%10+(y+(z+1)/10)%10
  have hMsplit : M=N++[m] := by
    calc
      M=window Z 1 ((z+1)/10) [(z+exitCarry Z 1)%10] [J] [] := hMwindow
      _=window (Y++[y]) 1 ((z+1)/10) [(z+exitCarry Z 1)%10] [J] [] := by rw [hZsplit]
      _=N++[m] := padded_window_append Y y ((z+1)/10) ((z+exitCarry Z 1)%10) J
  have hN : bounded N := fun a ha => hM a (by
    rw [hMsplit]
    exact List.mem_append_left [m] ha)
  have hcN : exitCarry N 0≤1 := exit_bound N 0 (by decide) hN
  have hMcarry : (m+exitCarry N 0)/10=0 := by
    have hh := hMzero
    rw [hMsplit,exit_append] at hh
    exact hh
  have hlast : (m+exitCarry N 0)%10+m%10=18 := by
    have hh := haligned
    rw [hMsplit,aligned_last] at hh
    exact last_cell_eq (aligned N 0 (m/10)) ([9]++Q) _ 18 hh
  have hm9c0 := eighteen_select m (exitCarry N 0) hcN hMcarry hlast
  have hNA : aligned N 0 0=[9]++Q := by
    have hh := haligned
    rw [hMsplit,aligned_last] at hh
    have he : aligned N 0 0++[18]=([9]++Q)++[18] := by
      simpa only [hm9c0.1,hm9c0.2,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hh
    exact List.append_cancel_right he
  have hlow : 8≤(y+exitCarry Y 1)%10 := closing_pad_lower z y (exitCarry Y 1)
    hy hcY (by simpa only [hcZform] using hz)
    (by simpa only [m,hcZform] using hm9c0.1)
  obtain ⟨S,n,hNsplit,hn⟩ := window_last_lower Y ((y+(z+1)/10)/10)
    ((y+exitCarry Y 1)%10) J
  have hNsplit' : N=S++[n] := hNsplit
  have hn8 : 8≤n := Nat.le_trans hlow hn
  have hNcarry : (n+exitCarry S 0)/10=0 := by
    have hh := hm9c0.2
    rw [hNsplit',exit_append] at hh
    exact hh
  have hvalue : (n+exitCarry S 0)%10+n%10=q := by
    have hh := hNA
    rw [hNsplit',aligned_last,hQ] at hh
    have he : aligned S 0 (n/10)++[(n+exitCarry S 0)%10+n%10]=([9]++R)++[q] := by
      simpa only [List.append_assoc] using hh
    exact last_cell_eq (aligned S 0 (n/10)) ([9]++R) _ q he
  exact large_zero_aligned n (exitCarry S 0) q hn8 hq hNcarry hvalue

#print axioms opening_predecessor_at_most_nine
#print axioms closing_eighteen_small_predecessor_impossible
end NeutralNineCap.EightBulkFourteenThirteenEighteenObstruction
