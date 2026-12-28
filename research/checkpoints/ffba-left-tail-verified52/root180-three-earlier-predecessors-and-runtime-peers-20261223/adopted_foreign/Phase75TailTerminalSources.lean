import P196.N228ClosingPrefix85.Phase75TailLapCycle

/-! A universal terminal obstruction for the same full-lap tail relation.
The proof uses the actual0,1,2 edges on that path and retains the complete
75-edge witness. No length, mass, or equality between laps is assumed. -/
namespace N228ClosingPrefix85.Phase75TailTerminalSources
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge Phase75ThreeTailReturn Phase75TailLapCycle
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem table0_terminal : tableFrame 0=f0 := rfl
private theorem table1_terminal : tableFrame 1=f1 := rfl
private theorem table2_terminal : tableFrame 2=f2 := rfl

private theorem append_last_terminal (F : List Nat) (hne : F≠[]) :
    ∃ P a, F=P++[a] := by
  cases hr : F.reverse with
  | nil =>
    have hf : F=[] := by
      have ht := congrArg (fun L : List Nat => L.reverse) hr
      simpa only [List.reverse_reverse,List.reverse_nil] using ht
    exact False.elim (hne hf)
  | cons a P =>
    refine ⟨P.reverse,a,?_⟩
    have ht := congrArg (fun L : List Nat => L.reverse) hr
    simpa only [List.reverse_reverse,List.reverse_cons] using ht

private theorem window_append_last_terminal (P : List Nat) (a l h L H : Nat) :
    window (P++[a]) l h [L] [H] [] =
      window P l ((a+h)/10) [(a+exitCarry P l)%10] [H] [] ++
        [L+(a+h)%10] := by
  unfold window
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.singleton_append,digits,List.append_nil]
  rw [digits_append]
  simp only [digits,List.append_nil]
  change List.zipWith (·+·)
      ((digits P l++[(a+exitCarry P l)%10])++[L])
      (([H]++(digits P.reverse ((a+h)/10)).reverse)++[(a+h)%10])=_
  rw [List.zipWith_append (by simp [digits_length,Nat.add_comm])]
  rfl

private theorem terminal_last_equation_terminal (P Z : List Nat) (a l H n : Nat)
    (hw : window (P++[a]) l 1 [exitCarry (P++[a]) l] [H] []=Z++[n]) :
    exitCarry (P++[a]) l+(a+1)%10=n := by
  have hlast :
      (window (P++[a]) l 1 [exitCarry (P++[a]) l] [H] []).getLastD 0=
        exitCarry (P++[a]) l+(a+1)%10 := by
    unfold window
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,digits,List.append_nil]
    change (List.zipWith (·+·)
      (digits (P++[a]) l++[exitCarry (P++[a]) l])
      (([H]++(digits P.reverse ((a+1)/10)).reverse)++[(a+1)%10])).getLastD 0=_
    rw [List.zipWith_append (by simp [digits_length,Nat.add_comm])]
    simp
  have he := congrArg (fun L : List Nat => L.getLastD 0) hw
  change (window (P++[a]) l 1 [exitCarry (P++[a]) l] [H] []).getLastD 0=
    (Z++[n]).getLastD 0 at he
  rw [hlast,List.getLastD_concat] at he
  exact he

private theorem aligned_zero_exit_last_terminal (X Y : List Nat) (l : Nat)
    (hl : l≤1) (bX : ∀ x ∈ X, x≤18) (bY : ∀ x ∈ Y, x≤18)
    (hXne : X≠[]) (hXl : exitCarry X l=0) (hY : Y=NeutralRunInverse.aligned X l 0) :
    ∃ P a, (∀ x ∈ P, x≤18) ∧ (∀ x ∈ NeutralRunInverse.aligned P l 0, x≤18) ∧
      X=P++[a] ∧ Y=NeutralRunInverse.aligned P l 0++[2*a+exitCarry P l] ∧ exitCarry P l≤1 := by
  obtain ⟨P,a,hXlast⟩ := append_last_terminal X hXne
  have ha : a≤18 := bX a (by rw [hXlast]; simp)
  have bP : ∀ x ∈ P, x≤18 := fun x hx =>
    bX x (by rw [hXlast]; exact List.mem_append_left [a] hx)
  have hu : exitCarry P l≤1 := exit_bound P l hl bP
  have hq : (a+exitCarry P l)/10=0 := by
    have ht := hXl
    rw [hXlast] at ht
    simpa only [exit_append,exitCarry] using ht
  have hsum : a+exitCarry P l<10 := by omega
  have hasmall : a<10 := by omega
  have hadiv : a/10=0 := by omega
  have hz : exitCarry [a].reverse 0=0 := by
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,
      exitCarry,Nat.add_zero,hadiv]
  have himage : NeutralRunInverse.aligned [a] (exitCarry P l) 0=[2*a+exitCarry P l] := by
    simp [aligned_cons,N152CarrySeparation.NeutralRunInverse.aligned,exitCarry,digits,
      Nat.mod_eq_of_lt hsum,Nat.mod_eq_of_lt hasmall,
      Nat.two_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  have hYlast : Y=NeutralRunInverse.aligned P l 0++[2*a+exitCarry P l] := by
    rw [hY,hXlast,aligned_append,hz,himage]
  have bS : ∀ x ∈ NeutralRunInverse.aligned P l 0, x≤18 := fun x hx =>
    bY x (by rw [hYlast]; exact List.mem_append_left [2*a+exitCarry P l] hx)
  exact ⟨P,a,bP,bS,hXlast,hYlast,hu⟩

private theorem phase1_terminal_ports (X Y : List Nat) (h : Accept f1 X Y) :
    exitCarry X 1=0 ∧ Y=NeutralRunInverse.aligned X 1 0 := by
  have hw := ((accept1 X Y).mp h).2.2
  rw [NeutralRunInverse.odd_window] at hw
  change NeutralRunInverse.aligned X 1 0++[5+exitCarry X 1+5]=Y++[10] at hw
  have he := congrArg (fun L : List Nat => L.getLastD 0) hw
  have hs : 5+exitCarry X 1+5=10 := by
    simpa only [List.getLastD_concat] using he
  have hl : exitCarry X 1=0 := by omega
  have hc : NeutralRunInverse.aligned X 1 0++[10]=Y++[10] := by
    simpa only [hl,Nat.reduceAdd] using hw
  exact ⟨hl,(List.append_cancel_right hc).symm⟩

private theorem terminal_two_last (P Z : List Nat) (a l H : Nat)
    (hl : l≤1) (bA : ∀ x ∈ P++[a], x≤18)
    (hw : window (P++[a]) l 1 [exitCarry (P++[a]) l] [H] []=Z++[2]) :
    (a=1 ∧ exitCarry (P++[a]) l=0) ∨
    (a=10 ∧ exitCarry (P++[a]) l=1) := by
  have ha : a≤18 := bA a (by simp)
  have bP : ∀ x ∈ P, x≤18 := fun x hx => bA x (List.mem_append_left [a] hx)
  have hb : exitCarry P l≤1 := exit_bound P l hl bP
  have hlo := exit_bound (P++[a]) l hl bA
  have hcases : exitCarry (P++[a]) l=0 ∨ exitCarry (P++[a]) l=1 := by omega
  have he := terminal_last_equation_terminal P Z a l H 2 hw
  have hdiv : exitCarry (P++[a]) l=(a+exitCarry P l)/10 := by
    simp only [exit_append,exitCarry]
  have qa : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have da := Nat.mod_add_div (a+1) 10
  rcases hcases with hl0|hl1
  · left
    refine ⟨?_,hl0⟩
    rcases qa with qa|qa
    all_goals rw [qa] at da
    all_goals omega
  · right
    refine ⟨?_,hl1⟩
    rcases qa with qa|qa
    all_goals rw [qa] at da
    all_goals omega

private theorem phase1_last_zero_five (X Y Z : List Nat)
    (h1 : Accept f1 X Y) (h2 : Accept f2 Y Z) :
    ∃ P a, bounded P ∧ X=P++[a] ∧
      ((a=0 ∧ exitCarry P 1=1) ∨ (a=5 ∧ exitCarry P 1=0)) := by
  have hne : X≠[] := by
    intro hn
    have hh := ((accept1 X Y).mp h1).2.1
    simp [hn,exitCarry] at hh
  obtain ⟨hl,hY⟩ := phase1_terminal_ports X Y h1
  obtain ⟨P,a,bP,bU,hX,hYend,hp⟩ :=
    aligned_zero_exit_last_terminal X Y 1 (by decide) h1.1 h2.1 hne hl hY
  have hw := ((accept2 Y Z).mp h2).2
  rw [hYend] at hw
  have bY : ∀ x ∈ NeutralRunInverse.aligned P 1 0++[2*a+exitCarry P 1], x≤18 := by
    rw [← hYend]
    exact h2.1
  have he := terminal_two_last (NeutralRunInverse.aligned P 1 0) Z
    (2*a+exitCarry P 1) 0
    (4+exitCarry (NeutralRunInverse.aligned P 1 0++[2*a+exitCarry P 1]).reverse 1)
    (by decide) bY hw
  refine ⟨P,a,bP,hX,?_⟩
  rcases he with he|he
  · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr ⟨by omega,by omega⟩


private theorem phase0_digit_one_ten (d e c : Nat)
    (hd : d≤18) (he : e≤1) (hc : c=(d+e)/10)
    (hq : 4+c+d%10=5) :
    (d=1 ∧ c=0) ∨ (d=10 ∧ c=1) := by
  have hb : c≤1 := by omega
  have cc : c=0 ∨ c=1 := by omega
  have qq : d/10=0 ∨ d/10=1 := by omega
  have dm := Nat.mod_add_div d 10
  rcases cc with cc|cc
  · left
    refine ⟨?_,cc⟩
    rcases qq with qq|qq
    all_goals rw [qq] at dm
    all_goals omega
  · right
    refine ⟨?_,cc⟩
    rcases qq with qq|qq
    all_goals rw [qq] at dm
    all_goals omega

/-- The prefix, the residual window and the carry in each case belong to
the same physical R and the same actual phase0/phase1 words. -/
def TerminalTailData (R : List Nat) (A : Nat → List Nat) : Prop :=
  ∃ (P V : List Nat) (a d : Nat),
    bounded P ∧ bounded (NeutralRunInverse.aligned P 0 0) ∧ bounded V ∧
    R=P++[a] ∧ exitCarry P.reverse 0=0 ∧
    A 0=NeutralRunInverse.aligned P 0 0++[d,4] ∧
    A 1=V++[5] ∧
    V=window (NeutralRunInverse.aligned P 0 0) 1 (d/10)
      [(d+exitCarry (NeutralRunInverse.aligned P 0 0) 1)%10]
      [3+exitCarry (A 0).reverse 1] [] ∧
    exitCarry V 1=0 ∧
    ((a=0 ∧ exitCarry P 0=1 ∧ d=1) ∨
     (a=5 ∧ exitCarry P 0=0 ∧ d=10))

private theorem terminal_tail_data (R : List Nat) (A : Nat → List Nat)
    (bR : bounded R) (lR : exitCarry R 0=0) (rR : exitCarry R.reverse 0=0)
    (hstart : A 0=NeutralRunInverse.aligned R 0 0++[4])
    (h0 : Accept f0 (A 0) (A 1))
    (h1 : Accept f1 (A 1) (A 2))
    (h2 : Accept f2 (A 2) (A 3)) : TerminalTailData R A := by
  have hRne : R≠[] := by
    intro hn
    have ha0 : A 0=[4] := by
      simpa only [hn,NeutralRunInverse.aligned,digits,List.reverse_nil,
        List.zipWith_nil_left,List.nil_append] using hstart
    have hw := ((accept0 (A 0) (A 1)).mp h0).2
    have hc : [8]++[5]=A 1++[5] := by
      simpa [ha0,window,digits,exitCarry] using hw
    have ha1 : A 1=[8] := (List.append_cancel_right hc).symm
    have hh := ((accept1 (A 1) (A 2)).mp h1).2.1
    simp [ha1,exitCarry] at hh
  have bD : bounded (NeutralRunInverse.aligned R 0 0) := by
    intro x hx
    exact h0.1 x (by rw [hstart]; exact List.mem_append_left [4] hx)
  obtain ⟨P,a,bP,bU,hR,hD,hp⟩ :=
    aligned_zero_exit_last_terminal R (NeutralRunInverse.aligned R 0 0) 0
      (by decide) bR bD hRne lR rfl
  let U := NeutralRunInverse.aligned P 0 0
  let d := 2*a+exitCarry P 0
  change NeutralRunInverse.aligned R 0 0=U++[d] at hD
  have ha0 : A 0=(U++[d])++[4] := by
    rw [hstart,hD]
  have bd : d≤18 := bD d (by rw [hD]; simp)
  have bUd : bounded (U++[d]) := by
    rw [← hD]
    exact bD
  have he : exitCarry U 1≤1 := exit_bound U 1 (by decide) bU
  let c := exitCarry (U++[d]) 1
  have hc : c≤1 := exit_bound (U++[d]) 1 (by decide) bUd
  have hceq : c=(d+exitCarry U 1)/10 := by
    dsimp only [c]
    simp only [exit_append,exitCarry]
  have hlow : exitCarry (A 0) 1=0 := by
    rw [ha0,exit_append]
    change (4+exitCarry (U++[d]) 1)/10=0
    change (4+c)/10=0
    omega
  let H := 3+exitCarry (A 0).reverse 1
  have hw := ((accept0 (A 0) (A 1)).mp h0).2
  rw [hlow] at hw
  change window (A 0) 1 1 [0] [H] []=A 1++[5] at hw
  rw [ha0,window_append_last_terminal] at hw
  have h4 : (4+exitCarry (U++[d]) 1)%10=4+c := by
    change (4+c)%10=4+c
    exact Nat.mod_eq_of_lt (by omega)
  have hc0 : window (U++[d]) 1 0 [4+c] [H] []++[5]=A 1++[5] := by
    simpa only [h4,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hw
  have ha1 : A 1=window (U++[d]) 1 0 [4+c] [H] [] :=
    (List.append_cancel_right hc0).symm
  let V := window U 1 (d/10) [(d+exitCarry U 1)%10] [H] []
  let q := 4+c+d%10
  have ha1end : A 1=V++[q] := by
    rw [ha1,window_append_last_terminal]
    change V++[4+c+(d+0)%10]=V++[q]
    simp only [Nat.add_zero, q]
  obtain ⟨P1,a1,bP1,hA1,ha1cases⟩ :=
    phase1_last_zero_five (A 1) (A 2) (A 3) h1 h2
  have hlast : q=a1 := by
    have hh := congrArg (fun L : List Nat => L.getLastD 0)
      (ha1end.symm.trans hA1)
    simpa only [List.getLastD_concat] using hh
  have hpositive : 4≤q := by dsimp only [q]; omega
  have hqfive : q=5 ∧ exitCarry P1 1=0 := by
    rcases ha1cases with hz|hz
    · have hf : False := by omega
      exact hf.elim
    · exact ⟨by omega,hz.2⟩
  have ha1five : a1=5 := hlast.symm.trans hqfive.1
  have hP1 : V=P1 := by
    have hh : V++[5]=P1++[5] := by
      simpa only [hqfive.1,ha1five] using ha1end.symm.trans hA1
    exact List.append_cancel_right hh
  have hlV : exitCarry V 1=0 := by rw [hP1]; exact hqfive.2
  have bV : bounded V := by
    rw [hP1]
    exact bP1
  have hdq : 4+c+d%10=5 := hqfive.1
  have hdcases := phase0_digit_one_ten d (exitCarry U 1) c bd he hceq hdq
  have had : (a=0 ∧ exitCarry P 0=1 ∧ d=1) ∨
      (a=5 ∧ exitCarry P 0=0 ∧ d=10) := by
    have hdeq : d=2*a+exitCarry P 0 := rfl
    rcases hdcases with hd|hd
    · left
      exact ⟨by omega,by omega,hd.1⟩
    · right
      exact ⟨by omega,by omega,hd.1⟩
  have hPrev : exitCarry P.reverse 0=0 := by
    have hh := rR
    rw [hR,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,exit_append] at hh
    rcases had with hz|hz
    · simpa only [exitCarry,hz.1,Nat.reduceAdd,Nat.reduceDiv] using hh
    · simpa only [exitCarry,hz.1,Nat.reduceAdd,Nat.reduceDiv] using hh
  refine ⟨P,V,a,d,bP,bU,bV,hR,hPrev,?_,?_,?_,hlV,had⟩
  · simpa only [List.append_assoc,List.cons_append,List.nil_append] using ha0
  · simpa only [hqfive.1] using ha1end
  · rfl

/-- Every complete physical lap obeys the terminal restriction; all75 edges remain. -/
theorem tail_lap_terminal_sources (R S : List Nat) (A : Nat → List Nat)
    (h : TailLap R S A) : TailLap R S A ∧ TerminalTailData R A := by
  have h0 : Accept f0 (A 0) (A 1) := by
    simpa only [table0_terminal] using h.edges 0 (by decide)
  have h1 : Accept f1 (A 1) (A 2) := by
    simpa only [table1_terminal] using h.edges 1 (by decide)
  have h2 : Accept f2 (A 2) (A 3) := by
    simpa only [table2_terminal] using h.edges 2 (by decide)
  exact ⟨h,terminal_tail_data R A h.left.bound h.left.low h.left.high
    h.start h0 h1 h2⟩

/-- A terminal coefficient outside{0,5} excludes the complete TailStep,
at arbitrary finite length and with the original ports. -/
theorem tail_step_terminal_obstruction (R S P : List Nat) (a : Nat)
    (h : TailStep R S) (he : R=P++[a]) (h0 : a≠0) (h5 : a≠5) : False := by
  rcases h with ⟨A,hA⟩
  rcases (tail_lap_terminal_sources R S A hA).2 with
    ⟨P0,V,a0,d,bP,bU,bV,hR,hPrev,hA0,hA1,hV,hVl,hcases⟩
  have hh := congrArg (fun L : List Nat => L.getLastD 0) (he.symm.trans hR)
  have haa : a=a0 := by simpa only [List.getLastD_concat] using hh
  rcases hcases with hz|hz
  · exact h0 (haa.trans hz.1)
  · exact h5 (haa.trans hz.1)

theorem tail_cycle_terminal_sources (R : Fin 3 → List Nat)
    (A : Fin 3 → Nat → List Nat) (h : TailCycle R A) :
    TailCycle R A ∧ ∀ k, TerminalTailData (R k) (A k) := by
  exact ⟨h,fun k => (tail_lap_terminal_sources (R k) (R (nextLap k)) (A k) (h k)).2⟩

theorem tail_cycle_terminal_obstruction (R : Fin 3 → List Nat)
    (A : Fin 3 → Nat → List Nat) (h : TailCycle R A)
    (k : Fin 3) (P : List Nat) (a : Nat)
    (he : R k=P++[a]) (h0 : a≠0) (h5 : a≠5) : False := by
  exact tail_step_terminal_obstruction (R k) (R (nextLap k)) P a
    ⟨A k,h k⟩ he h0 h5

/-- No selected-prefix assumption is needed: these are the actual three
tails and all three full paths of the given original First228. -/
theorem first228_terminal_tail_sources
    (Q : Nat → List Nat) (h : N228Construction.First228 Q) :
    N228Construction.First228 Q ∧
    TailCycle (seamTails Q) (fun k i => Q ((76*k.val+76+i)%228)) ∧
    ∀ k, TerminalTailData (seamTails Q k) (fun i => Q ((76*k.val+76+i)%228)) := by
  exact ⟨h,tail_cycle_terminal_sources (seamTails Q)
    (fun k i => Q ((76*k.val+76+i)%228)) (first228_tail_cycle Q h)⟩

#print axioms tail_lap_terminal_sources
#print axioms tail_step_terminal_obstruction
#print axioms tail_cycle_terminal_sources
#print axioms tail_cycle_terminal_obstruction
#print axioms first228_terminal_tail_sources
#check "D64B_PHASE75_TAIL_TERMINAL_SOURCES01_COMPLETE"
end N228ClosingPrefix85.Phase75TailTerminalSources
