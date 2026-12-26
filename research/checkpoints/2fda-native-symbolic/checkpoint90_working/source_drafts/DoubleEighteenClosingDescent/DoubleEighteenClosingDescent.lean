import P196.N228RootSuffixObstruction.Bridge

/-! Removing two genuine18 cells preserves the complete closing image,
including its true zero-or-nine source boundary and opposite pad. -/
namespace NeutralNineCap.EightBulkDoubleEighteenClosingDescent
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def ClosingImage (P : List Nat) (J : Nat) : Prop :=
  ∃ Z M : List Nat, ∃ z : Nat,
    bounded Z ∧ bounded M ∧ Z.length=P.length ∧
    M=window Z 1 ((z+1)/10) [(z+exitCarry Z 1)%10] [J] [] ∧
    exitCarry M 0=0 ∧
    (z=0 ∨ (z=9 ∧ exitCarry Z 1=1)) ∧
    aligned M 0 0=[9]++P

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

private theorem eighteen_select (m c : Nat) (hc : c≤1)
    (hzero : (m+c)/10=0) (h : (m+c)%10+m%10=18) :
    m=9 ∧ c=0 := by
  have hm : m+c<10 := by omega
  have hmod1 : (m+c)%10=m+c := Nat.mod_eq_of_lt hm
  have hmod2 : m%10=m := Nat.mod_eq_of_lt (by omega)
  rw [hmod1,hmod2] at h
  omega

private theorem nine_first_sources (z y d : Nat) (hy : y≤18) (hd : d≤1)
    (hz : z=0 ∨ (z=9 ∧ (y+d)/10=1))
    (he : (z+(y+d)/10)%10+(y+(z+1)/10)%10=9) :
    (y=9 ∧ d=0 ∧ (y+(z+1)/10)/10=0) ∨
      (y=18 ∧ (y+(z+1)/10)/10=1) := by
  have hdivlt : (y+d)/10<10 := by omega
  rcases hz with hz0|⟨hz9,hdiv1⟩
  · have he' : (y+d)/10+y%10=9 := by
      simpa only [hz0,Nat.zero_add,Nat.reduceAdd,Nat.reduceDiv,
        Nat.add_zero,Nat.mod_eq_of_lt hdivlt] using he
    by_cases hys : y<10
    · have hymod : y%10=y := Nat.mod_eq_of_lt hys
      rw [hymod] at he'
      rcases (show (y+d)/10=0 ∨ (y+d)/10=1 by omega) with h0|h1
      · have hy9 : y=9 := by omega
        have hd0 : d=0 := by rw [hy9] at h0; omega
        refine Or.inl ⟨hy9,hd0,?_⟩
        simp only [hy9,hz0,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero]
      · have hy8 : y=8 := by omega
        rw [hy8] at h1
        omega
    · have hdiv1 : (y+d)/10=1 := by omega
      have hymod : y%10=y-10 := by omega
      rw [hdiv1,hymod] at he'
      have hy18 : y=18 := by omega
      refine Or.inr ⟨hy18,?_⟩
      simp only [hy18,hz0,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero]
  · have he' : (y+1)%10=9 := by
      simpa only [hz9,hdiv1,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
        Nat.zero_add] using he
    have hy9 : 9≤y := by omega
    have hymod : (y+1)%10=y-9 := by omega
    rw [hymod] at he'
    have hy18 : y=18 := by omega
    refine Or.inr ⟨hy18,?_⟩
    simp only [hy18,hz9,Nat.reduceAdd,Nat.reduceDiv]

private theorem nine_second_source (t c : Nat) (ht : t≤18) (hc : c≤1)
    (he : 8+(t+c)/10+(t+1)%10=9) :
    t=0 ∨ (t=9 ∧ c=1) := by
  have hdiv : (t+c)/10=0 ∨ (t+c)/10=1 := by omega
  have hdecomp := Nat.mod_add_div (t+1) 10
  rcases hdiv with h0|h1
  · have ht9 : t≤9 := by omega
    have hm : (t+1)%10=1 := by omega
    have hd : (t+1)/10≤1 := by omega
    have ht0 : t=0 := by omega
    exact Or.inl ht0
  · have hm : (t+1)%10=0 := by omega
    have hd : (t+1)/10≤1 := by omega
    have ht9 : t=9 := by omega
    have hc1 : c=1 := by rw [ht9] at h1; omega
    exact Or.inr ⟨ht9,hc1⟩

private theorem double_nine_sources (z y t c : Nat)
    (hy : y≤18) (ht : t≤18) (hc : c≤1)
    (hz : z=0 ∨ (z=9 ∧ (y+(t+c)/10)/10=1))
    (hm : (z+(y+(t+c)/10)/10)%10+(y+(z+1)/10)%10=9)
    (hn : (y+(t+c)/10)%10+(t+(y+(z+1)/10)/10)%10=9) :
    (t=0 ∨ (t=9 ∧ c=1)) ∧
    (t+(y+(z+1)/10)/10)/10=(t+1)/10 ∧
    ((t=0 ∧ (y=9 ∨ y=18)) ∨ (t=9 ∧ y=18 ∧ c=1)) := by
  have hd : (t+c)/10≤1 := by omega
  rcases nine_first_sources z y ((t+c)/10) hy hd hz hm with
      ⟨hy9,hcarry0,hhi0⟩|⟨hy18,hhi1⟩
  · have htmod : t%10=0 := by
      have hh := hn
      rw [hhi0] at hh
      simp only [hy9,hcarry0,Nat.add_zero,Nat.reduceMod] at hh
      omega
    have htlt : t<10 := by omega
    have ht0 : t=0 := by rw [Nat.mod_eq_of_lt htlt] at htmod; exact htmod
    refine ⟨Or.inl ht0,?_,Or.inl ⟨ht0,Or.inl hy9⟩⟩
    simp only [ht0,hhi0,Nat.zero_add,Nat.reduceAdd,Nat.reduceDiv]
  · have hmod : (18+(t+c)/10)%10=8+(t+c)/10 := by omega
    have he : 8+(t+c)/10+(t+1)%10=9 := by
      have hh := hn
      rw [hhi1,hy18,hmod] at hh
      exact hh
    have hsel := nine_second_source t c ht hc he
    refine ⟨hsel,?_,?_⟩
    · rw [hhi1]
    · rcases hsel with ht0|⟨ht9,hc1⟩
      · exact Or.inl ⟨ht0,Or.inr hy18⟩
      · exact Or.inr ⟨ht9,hy18,hc1⟩

/-- Both removed cells and both shorter windows are taken from the same
physical closing image. The possible source pairs are retained explicitly. -/
theorem closing_double_eighteen_predecessors
    (Z M Q : List Nat) (z J : Nat)
    (hZ : bounded Z) (hM : bounded M)
    (hlen : Z.length=Q.length+2)
    (hwindow : M=window Z 1 ((z+1)/10) [(z+exitCarry Z 1)%10] [J] [])
    (hzero : exitCarry M 0=0)
    (hz : z=0 ∨ (z=9 ∧ exitCarry Z 1=1))
    (haligned : aligned M 0 0=([9]++Q)++[18,18]) :
    ∃ V S : List Nat, ∃ t y : Nat,
      Z=V++[t,y] ∧ M=S++[9,9] ∧ bounded V ∧ bounded S ∧
      V.length=Q.length ∧
      S=window V 1 ((t+1)/10) [(t+exitCarry V 1)%10] [J] [] ∧
      exitCarry S 0=0 ∧
      (t=0 ∨ (t=9 ∧ exitCarry V 1=1)) ∧
      aligned S 0 0=[9]++Q ∧
      ((t=0 ∧ (y=9 ∨ y=18)) ∨ (t=9 ∧ y=18 ∧ exitCarry V 1=1)) := by
  rcases List.eq_nil_or_concat Z with hz0|⟨Y,y,hZsplit⟩
  · have hh := hlen
    simp only [hz0,List.length_nil] at hh
    omega
  rw [List.concat_eq_append] at hZsplit
  have hY : bounded Y := fun a ha => hZ a (by
    rw [hZsplit]
    exact List.mem_append_left [y] ha)
  have hy : y≤18 := hZ y (by rw [hZsplit]; simp)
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
  have hMlast : (m+exitCarry N 0)%10+m%10=18 := by
    have hh := haligned
    rw [hMsplit,aligned_last] at hh
    have he : aligned N 0 (m/10)++[(m+exitCarry N 0)%10+m%10]=
        (([9]++Q)++[18])++[18] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact last_cell_eq (aligned N 0 (m/10)) (([9]++Q)++[18]) _ 18 he
  have hlast := eighteen_select m (exitCarry N 0) hcN hMcarry hMlast
  have hNA : aligned N 0 0=([9]++Q)++[18] := by
    have hh := haligned
    rw [hMsplit,aligned_last] at hh
    have he : aligned N 0 0++[18]=(([9]++Q)++[18])++[18] := by
      simpa only [hlast.1,hlast.2,Nat.reduceAdd,Nat.reduceMod,
        Nat.reduceDiv,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact List.append_cancel_right he
  rcases List.eq_nil_or_concat Y with hy0|⟨V,t,hYsplit⟩
  · have hh := hlen
    simp only [hZsplit,hy0,List.length_append,List.length_cons,
      List.length_nil,Nat.add_zero,Nat.zero_add] at hh
    omega
  rw [List.concat_eq_append] at hYsplit
  have hV : bounded V := fun a ha => hY a (by
    rw [hYsplit]
    exact List.mem_append_left [t] ha)
  have ht : t≤18 := hY t (by rw [hYsplit]; simp)
  have hcV : exitCarry V 1≤1 := exit_bound V 1 (by decide) hV
  have hYcarry : exitCarry Y 1=(t+exitCarry V 1)/10 := by
    simp only [hYsplit,exit_append,exitCarry]
  let S := window V 1 ((t+hi)/10) [(t+exitCarry V 1)%10] [J] []
  let n := low+(t+hi)%10
  have hNsplit : N=S++[n] := by
    calc
      N=window Y 1 hi [low] [J] [] := rfl
      _=window (V++[t]) 1 hi [low] [J] [] := by rw [hYsplit]
      _=S++[n] := padded_window_append V t hi low J
  have hS : bounded S := fun a ha => hN a (by
    rw [hNsplit]
    exact List.mem_append_left [n] ha)
  have hcS : exitCarry S 0≤1 := exit_bound S 0 (by decide) hS
  have hNcarry : (n+exitCarry S 0)/10=0 := by
    have hh := hlast.2
    rw [hNsplit,exit_append] at hh
    exact hh
  have hNlast : (n+exitCarry S 0)%10+n%10=18 := by
    have hh := hNA
    rw [hNsplit,aligned_last] at hh
    exact last_cell_eq (aligned S 0 (n/10)) ([9]++Q) _ 18 hh
  have hlast2 := eighteen_select n (exitCarry S 0) hcS hNcarry hNlast
  have hSA : aligned S 0 0=[9]++Q := by
    have hh := hNA
    rw [hNsplit,aligned_last] at hh
    have he : aligned S 0 0++[18]=([9]++Q)++[18] := by
      simpa only [hlast2.1,hlast2.2,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hh
    exact List.append_cancel_right he
  have hsel := double_nine_sources z y t (exitCarry V 1) hy ht hcV
    (by simpa only [hZcarry,hYcarry] using hz)
    (by simpa only [m,hZcarry,hYcarry] using hlast.1)
    (by simpa only [n,low,hi,hYcarry] using hlast2.1)
  have hZpair : Z=V++[t,y] := by
    simp only [hZsplit,hYsplit,List.append_assoc,List.cons_append,List.nil_append]
  have hMpair : M=S++[9,9] := by
    simp only [hMsplit,hNsplit,hlast.1,hlast2.1,List.append_assoc,
      List.cons_append,List.nil_append]
  have hVlen : V.length=Q.length := by
    have hh := hlen
    simp only [hZpair,List.length_append,List.length_cons,List.length_nil,
      Nat.reduceAdd] at hh
    omega
  have hSwindow : S=window V 1 ((t+1)/10) [(t+exitCarry V 1)%10] [J] [] := by
    change window V 1 ((t+(y+(z+1)/10)/10)/10)
      [(t+exitCarry V 1)%10] [J] []=
        window V 1 ((t+1)/10) [(t+exitCarry V 1)%10] [J] []
    rw [hsel.2.1]
  exact ⟨V,S,t,y,hZpair,hMpair,hV,hS,hVlen,hSwindow,
    hlast2.2,hsel.1,hSA,hsel.2.2⟩

theorem closing_double_eighteen_recurrence (Q : List Nat) (J : Nat)
    (h : ClosingImage (Q++[18,18]) J) : ClosingImage Q J := by
  obtain ⟨Z,M,z,hZ,hM,hlen,hwindow,hzero,hz,haligned⟩ := h
  have hlen2 : Z.length=Q.length+2 := by
    simpa only [List.length_append,List.length_cons,List.length_nil,Nat.reduceAdd] using hlen
  have hA : aligned M 0 0=([9]++Q)++[18,18] := by
    simpa only [List.append_assoc] using haligned
  obtain ⟨V,S,t,_y,_hZpair,_hMpair,hV,hS,hVlen,hSwindow,
    hSzero,ht,hSA,_hpairs⟩ :=
    closing_double_eighteen_predecessors Z M Q z J hZ hM hlen2 hwindow hzero hz hA
  exact ⟨V,S,t,hV,hS,hVlen,hSwindow,hSzero,ht,hSA⟩

/-- Any even-length terminal run of18 cells can be removed while
preserving a genuine closing image of the remaining prefix. -/
theorem closing_even_eighteen_run (Q : List Nat) (J n : Nat) :
    ClosingImage (Q++List.replicate (2*n) 18) J → ClosingImage Q J := by
  induction n with
  | zero =>
      intro h
      simpa only [Nat.mul_zero,List.replicate_zero,List.append_nil] using h
  | succ n ih =>
      intro h
      have hpair : ClosingImage ((Q++List.replicate (2*n) 18)++[18,18]) J := by
        simpa only [Nat.mul_succ,List.replicate_add,List.replicate_succ,
          List.replicate_zero,List.append_assoc,List.cons_append,List.nil_append] using h
      exact ih (closing_double_eighteen_recurrence (Q++List.replicate (2*n) 18) J hpair)

#print axioms closing_double_eighteen_predecessors
#print axioms closing_double_eighteen_recurrence
#print axioms closing_even_eighteen_run
end NeutralNineCap.EightBulkDoubleEighteenClosingDescent
