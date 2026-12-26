import P196.N228RootSuffixObstruction.Bridge

/-! A genuine closing-window bound before an even coefficient.
The inner nine-pad descent keeps its actual high inlet and arbitrary
opposite boundary. The final bound uses the same two successive prefixes. -/
namespace NeutralNineCap.EightBulkEvenClosingPredecessor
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
private theorem zero_nine_last (a c d : Nat)
    (hsource : (a+c)/10=0)
    (htarget : (9+(a+1)%10+d)/10=0) :
    a=9 ∧ c=0 ∧ d=0 := by
  have ha : a≤9 := by omega
  have hm : (a+1)%10=0 := by omega
  have hdecomp := Nat.mod_add_div (a+1) 10
  have hdiv : (a+1)/10≤1 := by omega
  omega

/-- A zero-exit prefix cannot produce another zero-exit prefix through
this exact high-inlet-one, low-nine window, for any opposite boundary. -/
theorem zero_prefix_nine_window_impossible (P : List Nat) (J : Nat)
    (hsource : exitCarry P 1=0)
    (htarget : exitCarry (window P 1 1 [9] [J] []) 0=0) : False := by
  have haux : ∀ n : Nat, ∀ Q : List Nat, Q.length=n →
      exitCarry Q 1=0 →
      exitCarry (window Q 1 1 [9] [J] []) 0=0 → False := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih Q hlen hQzero hWzero
    rcases List.eq_nil_or_concat Q with hnil|⟨V,a,hQ⟩
    · have hh := hQzero
      rw [hnil] at hh
      change (1:Nat)=0 at hh
      exact (by decide : (1:Nat)≠0) hh
    · rw [List.concat_eq_append] at hQ
      let N := window V 1 ((a+1)/10) [(a+exitCarry V 1)%10] [J] []
      have hWsplit : window Q 1 1 [9] [J] []=N++[9+(a+1)%10] := by
        rw [hQ]
        exact padded_window_append V a 1 9 J
      have hs : (a+exitCarry V 1)/10=0 := by
        simpa only [hQ,exit_append,exitCarry] using hQzero
      have ht : (9+(a+1)%10+exitCarry N 0)/10=0 := by
        have hh := hWzero
        rw [hWsplit,exit_append] at hh
        exact hh
      have hsel := zero_nine_last a (exitCarry V 1) (exitCarry N 0) hs ht
      have hVwindow : exitCarry (window V 1 1 [9] [J] []) 0=0 := by
        simpa only [N,hsel.1,hsel.2.1,Nat.add_zero,Nat.reduceAdd,
          Nat.reduceMod,Nat.reduceDiv] using hsel.2.2
      have hlenV : V.length<n := by
        have hh := hlen
        simp only [hQ,List.length_append,List.length_cons,List.length_nil,
          Nat.add_zero] at hh
        omega
      exact ih V.length hlenV V rfl hsel.2.1 hVwindow
  exact haux P.length P rfl hsource htarget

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

private theorem small_aligned_bound (b n d q : Nat)
    (hzero : (n+d)/10=0) (h : (n+d)%10+n%10=q)
    (hsmall : q+1<2*b) : n<b := by
  have hsum : n+d<10 := by omega
  have hm1 : (n+d)%10=n+d := Nat.mod_eq_of_lt hsum
  have hm2 : n%10=n := Nat.mod_eq_of_lt (by omega)
  rw [hm1,hm2] at h
  omega

private theorem small_aligned_equal (b low n d q : Nat)
    (hlow : low+1=b) (hn : low≤n)
    (hzero : (n+d)/10=0) (h : (n+d)%10+n%10=q)
    (hsmall : q+1<2*b) : n+1=b ∧ d=0 := by
  have hsum : n+d<10 := by omega
  have hm1 : (n+d)%10=n+d := Nat.mod_eq_of_lt hsum
  have hm2 : n%10=n := Nat.mod_eq_of_lt (by omega)
  rw [hm1,hm2] at h
  omega

private theorem inner_nine_select (t d : Nat)
    (hzero : (t+d)/10=0) (hmod : (t+1)%10=0) :
    t=9 ∧ d=0 := by
  have ht9 : t≤9 := by omega
  have hdecomp := Nat.mod_add_div (t+1) 10
  have hdiv : (t+1)/10≤1 := by omega
  omega

/-- In the actual closing image, an even last coefficient needs a
preceding coefficient at least one smaller. The two source cells are
genuine and the zero carries belong to their actual successive prefixes. -/
theorem closing_even_predecessor_lower
    (Z M Q : List Nat) (z q b J : Nat)
    (hb1 : 1≤b) (hb9 : b≤9)
    (hZ : bounded Z) (hM : bounded M)
    (hlen : Z.length=Q.length+2)
    (hwindow : M=window Z 1 ((z+1)/10) [(z+exitCarry Z 1)%10] [J] [])
    (hzero : exitCarry M 0=0)
    (hz : z=0 ∨ (z=9 ∧ exitCarry Z 1=1))
    (haligned : aligned M 0 0=([9]++Q)++[q,2*b]) :
    2*b≤q+1 := by
  by_contra hbound
  have hsmall : q+1<2*b := by omega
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
  have hMlast : (m+exitCarry N 0)%10+m%10=2*b := by
    have hh := haligned
    rw [hMsplit,aligned_last] at hh
    have he : aligned N 0 (m/10)++[(m+exitCarry N 0)%10+m%10]=
        (([9]++Q)++[q])++[2*b] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact last_cell_eq (aligned N 0 (m/10)) (([9]++Q)++[q]) _ (2*b) he
  have hlast := even_last_select m (exitCarry N 0) b hcN hMcarry hMlast
  have hb10 : b<10 := by omega
  have hNA : aligned N 0 0=([9]++Q)++[q] := by
    have hh := haligned
    rw [hMsplit,aligned_last] at hh
    have he : aligned N 0 0++[2*b]=(([9]++Q)++[q])++[2*b] := by
      simpa only [hlast.1,hlast.2,Nat.add_zero,Nat.mod_eq_of_lt hb10,
        Nat.div_eq_of_lt hb10,Nat.two_mul,List.append_assoc,
        List.cons_append,List.nil_append] using hh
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
  have hNcarry : (n+exitCarry S 0)/10=0 := by
    have hh := hlast.2
    rw [hNsplit,exit_append] at hh
    exact hh
  have hNlast : (n+exitCarry S 0)%10+n%10=q := by
    have hh := hNA
    rw [hNsplit,aligned_last] at hh
    exact last_cell_eq (aligned S 0 (n/10)) ([9]++Q) _ q hh
  have hnlow : low≤n := by
    change low≤low+(t+hi)%10
    omega
  have hnb := small_aligned_bound b n (exitCarry S 0) q hNcarry hNlast hsmall
  have hlowb : (y+exitCarry Y 1)%10<b := Nat.lt_of_le_of_lt hnlow hnb
  have hselect := closing_low_below b z y (exitCarry Y 1) hb1 hb9 hy hcY
    (by simpa only [hZcarry] using hz)
    (by simpa only [m,hZcarry] using hlast.1) hlowb
  have hhi : hi=1 := hselect.2.2.1
  have hlow : low+1=b := hselect.2.2.2
  have hinner := small_aligned_equal b low n (exitCarry S 0) q
    hlow hnlow hNcarry hNlast hsmall
  have htmod : (t+1)%10=0 := by
    have hh := hinner.1
    change low+(t+hi)%10+1=b at hh
    rw [hhi] at hh
    omega
  have hYcarry : (t+exitCarry V 1)/10=0 := by
    simpa only [hYsplit,exit_append,exitCarry] using hselect.2.1
  have hVselect := inner_nine_select t (exitCarry V 1) hYcarry htmod
  have hSzero : exitCarry (window V 1 1 [9] [J] []) 0=0 := by
    simpa only [S,hhi,hVselect.1,hVselect.2,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using hinner.2
  exact zero_prefix_nine_window_impossible V J hVselect.2 hSzero

#print axioms zero_prefix_nine_window_impossible
#print axioms closing_even_predecessor_lower
end NeutralNineCap.EightBulkEvenClosingPredecessor
