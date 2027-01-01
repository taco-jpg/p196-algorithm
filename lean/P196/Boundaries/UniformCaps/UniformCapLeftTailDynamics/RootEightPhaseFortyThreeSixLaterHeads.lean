import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSixFollowingSources

/-! Continue the actual K43 second6 row through the complete phase46 inner
word and phase48 terminal4. The earlier producer is retained unchanged. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSixFollowingSources PhaseThirtyNineFiveSixSources
open PhaseFortyThreeSixSources PhaseThirtyThreeTwelveCoupledTrace
open PhaseFortySixFiftyComplete PhaseFortySevenFollowingPorts
open PhaseFiftyHeadExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSixLaterHeads

def sixPhase46Residual (N : List Nat) (c d : Nat) : List Nat :=
  List.zipWith (·+·) (digits N 1++[4+exitCarry N 1])
    ((2+2*c+d+exitCarry N.reverse 1)::(digits N.reverse 1).reverse)

def sixPhase48Residual (Y : List Nat) (b : Nat) : List Nat :=
  List.zipWith (·+·) (digits Y 0++[2+exitCarry Y 0])
    ((b+exitCarry Y.reverse 0)::(digits Y.reverse 0).reverse)

abbrev SixCarryChoices (c d : Nat) : Prop :=
  (c=0 ∧ d=0) ∨ (c=0 ∧ d=1) ∨ (c=1 ∧ d=0)

private theorem six_carry_choices
    (c d : Nat) (hc : c≤1) (hd : d≤1) (hcd : c=1 → d=0) :
    SixCarryChoices c d := by
  by_cases hc0 : c=0
  · have hd01 : d=0 ∨ d=1 := by omega
    rcases hd01 with hd0 | hd1
    · exact Or.inl ⟨hc0,hd0⟩
    · exact Or.inr (Or.inl ⟨hc0,hd1⟩)
  · have hc1 : c=1 := by omega
    exact Or.inr (Or.inr ⟨hc1,hcd hc1⟩)

private theorem phase46_six_seven_factor
    (N : List Nat) (c d : Nat)
    (hc : c≤1) (hd : d≤1) (hcd : c=1 → d=0)
    (hNr : exitCarry N.reverse 1≤1) :
    phase46Prefix ((12+2*c+d)::N)=
      (10+2*c+d)::sixPhase46Residual N c d := by
  have hchoices := six_carry_choices c d hc hd hcd
  have hrbit : exitCarry N.reverse 1=0 ∨ exitCarry N.reverse 1=1 := by omega
  have hhi := ffba_twelve_nine_nine_reverse_digits_cons (12+2*c+d) N 1
  rcases hchoices with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals
    rcases hrbit with hr|hr
    all_goals
      unfold phase46Prefix sixPhase46Residual
      rw [hhi]
      simp only [digits,List.reverse_cons,exit_append,exitCarry,hr,
        List.cons_append,List.zipWith_cons_cons,Nat.zero_add,Nat.add_zero,
        Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

abbrev SixPhase46Sources (W V A : List Nat) (c d : Nat) : Prop :=
  ∃ N Z,
    N=N152CarrySeparation.NeutralRunInverse.aligned W 0 1 ∧
    bounded N ∧ N≠[] ∧
    V=(12+2*c+d)::N ∧ A=(10+2*c+d)::Z ∧
    Z=sixPhase46Residual N c d ∧ bounded Z ∧
    2≤Z.length ∧ Z.length=W.length+1 ∧ exitCarry Z 1=1

/-- The complete phase46 word fixes the actual Q47 head and preserves
its whole following suffix. Its length is at least two, without a free
nonemptiness premise on that output suffix. -/
theorem phase46_six_seven_complete
    (W V A : List Nat) (c d : Nat)
    (hW : bounded W) (hWne : W≠[])
    (hWr : exitCarry W.reverse 1=d)
    (hc : c≤1) (hd : d≤1) (hcd : c=1 → d=0)
    (hV : bounded V) (hA : bounded A)
    (hVword : V=N152CarrySeparation.NeutralRunInverse.aligned ((6+c)::W) 0 1)
    (hAword : A=phase46Prefix V) (hAf : exitCarry A 1=1) :
    SixPhase46Sources W V A c d := by
  let N := N152CarrySeparation.NeutralRunInverse.aligned W 0 1
  have hulo : 6+c<10 := by omega
  have hum : (6+c)%10=6+c := Nat.mod_eq_of_lt hulo
  have hud : (6+c)/10=0 := Nat.div_eq_of_lt hulo
  have humd : (6+c+d)%10=6+c+d := Nat.mod_eq_of_lt (by omega)
  have hsum : (6+c)+(6+c+d)=12+2*c+d := by omega
  have hVshape : V=(12+2*c+d)::N := by
    simpa only [Nat.add_zero,hWr,hum,hud,humd,hsum,N] using
      hVword.trans (aligned_cons (6+c) W 0 1)
  have hN : bounded N := by
    intro x hx
    apply hV x
    rw [hVshape]
    exact List.mem_cons_of_mem (12+2*c+d) hx
  have hNlen : N.length=W.length := by
    simp [N,N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
  have hWpos : 1≤W.length := by
    cases W with
    | nil => exact False.elim (hWne rfl)
    | cons w T =>
      simp only [List.length_cons]
      omega
  have hNne : N≠[] := by
    intro hn
    have hz := hNlen
    simp only [hn,List.length_nil] at hz
    omega
  have hNr : exitCarry N.reverse 1≤1 := exit_bound N.reverse 1 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  let Z := sixPhase46Residual N c d
  have hAshape : A=(10+2*c+d)::Z :=
    hAword.trans ((congrArg phase46Prefix hVshape).trans
      (phase46_six_seven_factor N c d hc hd hcd hNr))
  have hZ : bounded Z := by
    intro x hx
    apply hA x
    rw [hAshape]
    exact List.mem_cons_of_mem (10+2*c+d) hx
  have hZlen : Z.length=N.length+1 := by
    simp [Z,sixPhase46Residual,digits_length]
  have hZlenW : Z.length=W.length+1 := by omega
  have hZtwo : 2≤Z.length := by omega
  have haq : (10+2*c+d+1)/10=1 := by omega
  have hZf : exitCarry Z 1=1 := by
    simpa only [hAshape,exitCarry,haq] using hAf
  exact ⟨N,Z,rfl,hN,hNne,hVshape,hAshape,rfl,hZ,hZtwo,hZlenW,hZf⟩


private theorem phase48_small_factor
    (Y : List Nat) (b : Nat) (hb : b≤6)
    (hYr : exitCarry Y.reverse 0≤1) :
    phase48Prefix (b::Y)=(b+2)::sixPhase48Residual Y b := by
  have hloq : (b+1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hlom : (b+1)%10=b+1 := Nat.mod_eq_of_lt (by omega)
  have hhiq : (b+exitCarry Y.reverse 0)/10=0 :=
    Nat.div_eq_of_lt (by omega)
  have hhim : (b+exitCarry Y.reverse 0)%10=b+exitCarry Y.reverse 0 :=
    Nat.mod_eq_of_lt (by omega)
  have hxr : exitCarry (b::Y).reverse 0=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hhiq
  have hhi := ffba_twelve_nine_nine_reverse_digits_cons b Y 0
  unfold phase48Prefix sixPhase48Residual
  rw [hhi]
  simp only [digits,exitCarry,hloq,hlom,hxr,hhim,
    List.cons_append,List.zipWith_cons_cons,Nat.zero_add,Nat.add_zero,
    Nat.add_assoc,Nat.reduceAdd]

abbrev SixLaterRows (c d g a b z k : Nat) : Prop :=
  (c=0 ∧ d=0 ∧ g=0 ∧ a=10 ∧ b=1 ∧ z=3) ∨
  (c=0 ∧ d=0 ∧ g=1 ∧ a=10 ∧ b=2 ∧ z=4 ∧ k=1) ∨
  (c=0 ∧ d=1 ∧ g=0 ∧ a=11 ∧ b=3 ∧ z=5) ∨
  (c=0 ∧ d=1 ∧ g=1 ∧ a=11 ∧ b=4 ∧ z=6) ∨
  (c=1 ∧ d=0 ∧ g=0 ∧ a=12 ∧ b=5 ∧ z=7) ∨
  (c=1 ∧ d=0 ∧ g=1 ∧ a=12 ∧ b=6 ∧ z=8 ∧ k=0)

private theorem actual_later_rows
    (c d g k : Nat) (hc : c≤1) (hd : d≤1) (hg : g≤1)
    (hcd : c=1 → d=0)
    (hfour : 1+4*c+2*d+g=2 → k=1)
    (height : 1+4*c+2*d+g=6 → k=0) :
    SixLaterRows c d g (10+2*c+d)
      (1+4*c+2*d+g) (3+4*c+2*d+g) k := by
  have hchoices := six_carry_choices c d hc hd hcd
  have hgbits : g=0 ∨ g=1 := by omega
  rcases hchoices with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals
    rcases hgbits with rfl|rfl
    all_goals
      simp_all [SixLaterRows,Nat.reduceMul,Nat.reduceAdd]

abbrev SixPhase48Sources (S D A : List Nat) (c d : Nat) : Prop :=
  ∃ g b Y T,
    g=exitCarry S.reverse 1 ∧ g≤1 ∧
    b=1+4*c+2*d+g ∧ b≤6 ∧
    Y=N152CarrySeparation.NeutralRunInverse.aligned S 1 1 ∧
    bounded Y ∧ Y.length=S.length ∧
    D=b::Y ∧ A=(b+2)::T ∧ bounded T ∧
    2≤T.length ∧ T.length=S.length ∧
    exitCarry T 0=0 ∧ exitCarry T.reverse 0≤1 ∧
    sixPhase48Residual Y b=T++[4] ∧
    SixLaterRows c d g (10+2*c+d) b (b+2) (exitCarry T.reverse 0)


/-- The complete terminal4 equation is retained after the actual small
phase48 head. The two existing phase49 following-port clauses are reused. -/
theorem phase48_six_seven_complete
    (S D A : List Nat) (c d : Nat)
    (hS : bounded S) (hStwo : 2≤S.length)
    (hc : c≤1) (hd : d≤1) (hcd : c=1 → d=0)
    (hD : bounded D) (hA : bounded A)
    (hDword : D=N152CarrySeparation.NeutralRunInverse.aligned
      ((10+2*c+d)::S) 1 1)
    (hmap : phase48Prefix D=A++[4]) (hAf : exitCarry A 1=0)
    (hA4 : A.headD 0=4 → exitCarry A.tail.reverse 0=1)
    (hA8 : A.headD 0=8 → exitCarry A.tail.reverse 0=0) :
    SixPhase48Sources S D A c d := by
  let g := exitCarry S.reverse 1
  have hg : g≤1 := exit_bound S.reverse 1 (by decide)
    (fun x hx => hS x (List.mem_reverse.mp hx))
  have hsmall : 2*c+d≤2 := by
    have hchoices := six_carry_choices c d hc hd hcd
    rcases hchoices with ⟨hc0,hd0⟩|⟨hc0,hd1⟩|⟨hc1,hd0⟩ <;> omega
  let b := 1+4*c+2*d+g
  let Y := N152CarrySeparation.NeutralRunInverse.aligned S 1 1
  have hb : b≤6 := by dsimp [b]; omega
  have hloq : (10+2*c+d+1)/10=1 := by omega
  have hlom : (10+2*c+d+1)%10=1+2*c+d := by omega
  have hhim : (10+2*c+d+g)%10=2*c+d+g := by omega
  have hsum : (1+2*c+d)+(2*c+d+g)=b := by dsimp [b]; omega
  have hDshape : D=b::Y := by
    simpa only [g,Y,hloq,hlom,hhim,hsum] using
      hDword.trans (aligned_cons (10+2*c+d) S 1 1)
  have hY : bounded Y := by
    intro x hx
    apply hD x
    rw [hDshape]
    exact List.mem_cons_of_mem b hx
  have hYlen : Y.length=S.length := by
    simp [Y,N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
  have hYr : exitCarry Y.reverse 0≤1 := exit_bound Y.reverse 0 (by decide)
    (fun x hx => hY x (List.mem_reverse.mp hx))
  have hmap' : phase48Prefix (b::Y)=A++[4] := by
    simpa only [hDshape] using hmap
  have hcons := (phase48_small_factor Y b hb hYr).symm.trans hmap'
  cases A with
  | nil =>
    have hh := congrArg List.length hcons
    have hbad : Y.length+2=1 := by
      simpa [sixPhase48Residual,digits_length,Nat.add_assoc] using hh
    omega
  | cons z T =>
    change (b+2)::sixPhase48Residual Y b=z::(T++[4]) at hcons
    have hz : z=b+2 := (List.cons.inj hcons).1.symm
    have hres : sixPhase48Residual Y b=T++[4] := (List.cons.inj hcons).2
    have hT : bounded T := by
      intro x hx
      exact hA x (List.mem_cons_of_mem z hx)
    have hTlen : T.length=Y.length := by
      have hh := congrArg List.length hres
      simp [sixPhase48Residual,digits_length] at hh
      omega
    have hTlenS : T.length=S.length := hTlen.trans hYlen
    have hTtwo : 2≤T.length := by omega
    have hzq : (z+1)/10=0 := Nat.div_eq_of_lt (by omega)
    have hTf : exitCarry T 0=0 := by
      simpa only [exitCarry,hzq] using hAf
    have hTr : exitCarry T.reverse 0≤1 := exit_bound T.reverse 0 (by decide)
      (fun x hx => hT x (List.mem_reverse.mp hx))
    have hb4 : b=2 → exitCarry T.reverse 0=1 := by
      intro hb2
      have hhead : (z::T).headD 0=4 := by change z=4; omega
      simpa only [List.tail_cons] using hA4 hhead
    have hb8 : b=6 → exitCarry T.reverse 0=0 := by
      intro hb6
      have hhead : (z::T).headD 0=8 := by change z=8; omega
      simpa only [List.tail_cons] using hA8 hhead
    have hfour : 1+4*c+2*d+g=2 → exitCarry T.reverse 0=1 := hb4
    have height : 1+4*c+2*d+g=6 → exitCarry T.reverse 0=0 := hb8
    have hrows := actual_later_rows c d g (exitCarry T.reverse 0)
      hc hd hg hcd hfour height
    have hbexact : b=1+4*c+2*d+g := rfl
    have hzexact : b+2=3+4*c+2*d+g := by dsimp [b]; omega
    rw [←hbexact,←hzexact] at hrows
    have hAshape : z::T=(b+2)::T := by rw [hz]
    exact ⟨g,b,Y,T,rfl,hg,rfl,hb,rfl,hY,hYlen,hDshape,hAshape,hT,
      hTtwo,hTlenS,hTf,hTr,hres,hrows⟩

private theorem low_phase46_suffix_head_le
    (N Z : List Nat) (hN : bounded N) (hNne : N≠[])
    (hZword : Z=sixPhase46Residual N 0 0) :
    Z.headD 0≤12 := by
  have hNr : exitCarry N.reverse 1≤1 := exit_bound N.reverse 1 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  cases N with
  | nil => exact False.elim (hNne rfl)
  | cons n P =>
    have hh := congrArg (fun X : List Nat => X.headD 0) hZword
    have hcell : Z.headD 0=(n+1)%10+2+exitCarry (n::P).reverse 1 := by
      simpa only [sixPhase46Residual,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,Nat.reduceMul,Nat.reduceAdd,
        Nat.zero_add,Nat.add_zero,Nat.add_assoc] using hh
    have hm : (n+1)%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    omega

private theorem high_twelve_aligned_head
    (z r : Nat) (hz : z≤12) (hr : r≤1)
    (hout : (z+r)/10=1) :
    (z+1)%10+(z+r)%10≤6 := by
  have hz9 : 9≤z := by omega
  by_cases h9 : z=9
  · have hr1 : r=1 := by omega
    subst z
    subst r
    decide
  · have hz10 : 10≤z := by omega
    have hlo : (z+1)%10=z+1-10 := by omega
    have hhi : (z+r)%10=z+r-10 := by omega
    rw [hlo,hhi]
    omega

private theorem actual_high_twelve_aligned_head
    (Z Y : List Nat) (hZ : bounded Z) (hZne : Z≠[])
    (hz : Z.headD 0≤12) (hZr : exitCarry Z.reverse 1=1)
    (hYword : Y=N152CarrySeparation.NeutralRunInverse.aligned Z 1 1) :
    Y.headD 0≤6 := by
  cases Z with
  | nil => exact False.elim (hZne rfl)
  | cons z P =>
    have hP : bounded P := by
      intro x hx
      exact hZ x (List.mem_cons_of_mem z hx)
    have hr : exitCarry P.reverse 1≤1 := exit_bound P.reverse 1 (by decide)
      (fun x hx => hP x (List.mem_reverse.mp hx))
    have hout : (z+exitCarry P.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hZr
    have hfull := hYword.trans (aligned_cons z P 1 1)
    have hhead : Y.headD 0=(z+1)%10+(z+exitCarry P.reverse 1)%10 := by
      simpa only [List.headD_cons] using
        congrArg (fun X : List Nat => X.headD 0) hfull
    have hs := high_twelve_aligned_head z (exitCarry P.reverse 1) hz hr hout
    simpa only [hhead] using hs

private theorem low_high_row_port
    (g b k : Nat) (hg : g=1)
    (hrows : SixLaterRows 0 0 g 10 b (b+2) k) :
    k=1 := by
  rcases hrows with
    ⟨_,_,hg0,_,_,_⟩|⟨_,_,_,_,_,_,hk⟩|
    ⟨_,hd,_,_,_,_⟩|⟨_,hd,_,_,_,_⟩|
    ⟨hc,_,_,_,_,_⟩|⟨hc,_,_,_,_,_,_⟩
  all_goals omega

/-- The low c/q arm cannot have a high actual Q47 following carry.
The full phase48 equation uses forward inlet0 after its literal head2.
Its terminal4 is retained before extracting any target coefficient. -/
theorem phase46_phase48_six_low_following_zero
    (W V A D E : List Nat)
    (h46 : SixPhase46Sources W V A 0 0)
    (h48 : SixPhase48Sources A.tail D E 0 0) :
    exitCarry A.tail.reverse 1=0 := by
  obtain ⟨N,Z,hNword,hN,hNne,hVword,hAword,hZword,hZ,
    hZtwo,hZlen,hZf⟩ := h46
  have hAtail : A.tail=Z := by
    simpa only [List.tail_cons] using congrArg List.tail hAword
  have hz : Z.headD 0≤12 := low_phase46_suffix_head_le N Z hN hNne hZword
  have hZne : Z≠[] := by
    intro hz0
    have hbad : 2≤(0:Nat) := by
      simpa only [hz0,List.length_nil] using hZtwo
    omega
  obtain ⟨g,b,Y,T,hgdef,hg,hbdef,hb,hYdef,hY,hYlen,hDword,hEword,
    hT,hTtwo,hTlen,hTf,hTr,hres,hrows⟩ := h48
  by_cases hg0 : g=0
  · exact hgdef.symm.trans hg0
  · have hg1 : g=1 := by omega
    have hrow : SixLaterRows 0 0 g 10 b (b+2) (exitCarry T.reverse 0) := by
      simpa only [Nat.reduceMul,Nat.reduceAdd] using hrows
    have hT1 : exitCarry T.reverse 0=1 :=
      low_high_row_port g b (exitCarry T.reverse 0) hg1 hrow
    have hb2 : b=2 := by
      simpa only [hg1,Nat.reduceMul,Nat.reduceAdd] using hbdef
    have hZr : exitCarry Z.reverse 1=1 := by
      simpa only [hAtail] using hgdef.symm.trans hg1
    have hYword : Y=N152CarrySeparation.NeutralRunInverse.aligned Z 1 1 := by
      simpa only [hAtail] using hYdef
    have hy : Y.headD 0≤6 :=
      actual_high_twelve_aligned_head Z Y hZ hZne hz hZr hYword
    have hYtwo : 2≤Y.length := by
      simpa only [hYlen,hAtail] using hZtwo
    cases Y with
    | nil =>
      have hbad : 2≤(0:Nat) := hYtwo
      exact False.elim (by omega)

    | cons y P =>
      have hP : bounded P := by
        intro x hx
        exact hY x (List.mem_cons_of_mem y hx)
      have hPr : exitCarry P.reverse 0≤1 := exit_bound P.reverse 0 (by decide)
        (fun x hx => hP x (List.mem_reverse.mp hx))
      have hy6 : y≤6 := hy
      have hyq : (y+exitCarry P.reverse 0)/10=0 :=
        Nat.div_eq_of_lt (by omega)
      have hYr : exitCarry (y::P).reverse 0=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hyq
      have hym : y%10=y := Nat.mod_eq_of_lt (by omega)
      cases T with
      | nil =>
        have hbad : 2≤(0:Nat) := hTtwo
        exact False.elim (by omega)
      | cons t O =>
        have hh := congrArg (fun X : List Nat => X.headD 0) hres
        have ht : t=y+2 := by
          simpa only [sixPhase48Residual,digits,hb2,hYr,hym,Nat.add_zero,
            List.cons_append,List.zipWith_cons_cons,List.headD_cons] using hh.symm
        have hO : bounded O := by
          intro x hx
          exact hT x (List.mem_cons_of_mem t hx)
        have hOr : exitCarry O.reverse 0≤1 := exit_bound O.reverse 0 (by decide)
          (fun x hx => hO x (List.mem_reverse.mp hx))
        have htq : (t+exitCarry O.reverse 0)/10=0 :=
          Nat.div_eq_of_lt (by omega)
        have hT0 : exitCarry (t::O).reverse 0=0 := by
          simpa only [List.reverse_cons,exit_append,exitCarry] using htq
        exact False.elim ((by decide : (0:Nat)≠1) (hT0.symm.trans hT1))

abbrev SixLaterFiveRows (c q r a b z k : Nat) : Prop :=
  (c=0 ∧ q=0 ∧ r=0 ∧ a=10 ∧ b=1 ∧ z=3) ∨
  (c=0 ∧ q=1 ∧ r=0 ∧ a=11 ∧ b=3 ∧ z=5) ∨
  (c=0 ∧ q=1 ∧ r=1 ∧ a=11 ∧ b=4 ∧ z=6) ∨
  (c=1 ∧ q=0 ∧ r=0 ∧ a=12 ∧ b=5 ∧ z=7) ∨
  (c=1 ∧ q=0 ∧ r=1 ∧ a=12 ∧ b=6 ∧ z=8 ∧ k=0)

private theorem refine_six_later_rows
    (c q r a b z k : Nat)
    (hrows : SixLaterRows c q r a b z k)
    (hlow : c=0 → q=0 → r=0) :
    SixLaterFiveRows c q r a b z k := by
  rcases hrows with hrow|hrow|hrow|hrow|hrow|hrow
  · exact Or.inl hrow
  · have hr0 := hlow hrow.1 hrow.2.1
    have hr1 := hrow.2.2.1
    omega
  · exact Or.inr (Or.inl hrow)
  · exact Or.inr (Or.inr (Or.inl hrow))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hrow)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hrow)))

private theorem five_rows_not_four
    (c q r a b z k : Nat) (hrows : SixLaterFiveRows c q r a b z k) :
    z≠4 := by
  intro hz
  rcases hrows with
    ⟨_,_,_,_,_,hz3⟩|⟨_,_,_,_,_,hz5⟩|⟨_,_,_,_,_,hz6⟩|
    ⟨_,_,_,_,_,hz7⟩|⟨_,_,_,_,_,hz8,_⟩
  all_goals omega

abbrev SixLaterActualTrace (Q : Nat → List Nat) : Prop :=
  ∃ L U W c q V,
    Q 43=6::6::L ∧ c=exitCarry L.reverse 0 ∧ c≤1 ∧
    SixFollowingSources (6::L) U ∧
    U=(6+c)::W ∧ Q 45=8::U ∧ bounded W ∧ W≠[] ∧
    exitCarry W 0=1 ∧ q=exitCarry W.reverse 1 ∧ q≤1 ∧
    (c=1 → q=0) ∧
    V=N152CarrySeparation.NeutralRunInverse.aligned U 0 1 ∧ bounded V ∧
    Q 46=V++[14] ∧ Q 47=phase46Prefix V ∧
    SixPhase46Sources W V (Q 47) c q ∧
    SixPhase48Sources (Q 47).tail (Q 48) (Q 49) c q ∧
    SixLaterFiveRows c q (exitCarry (Q 47).tail.reverse 1)
      ((Q 47).headD 0) ((Q 48).headD 0) ((Q 49).headD 0)
      (exitCarry (Q 49).tail.reverse 0)

/-- Every original K6 predicate remains. The new trace retains the
same L/U/W, complete terminal16/14/4 words and actual following carries.
Only the c0/q0/r1 row is removed; this is not a whole K6 exclusion. -/
theorem returning_phase43_six_later_heads
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk6 : (Q 43).tail.headD 0=6) :
    Head12CompleteTrace Q ∧ FortyThreeSixSourceTrace Q ∧
      FiveSixSecondRows ((Q 39).tail.headD 0)
        (exitCarry (Q 39).tail.tail.reverse 1)
        ((Q 41).tail.headD 0) (exitCarry (Q 41).tail.tail.reverse 1)
        ((Q 43).tail.headD 0) ∧
      FiftyHeadTrace Q ∧ FortySevenPortTrace Q ∧ SixActualTrace Q ∧
      SixLaterActualTrace Q ∧ (Q 49).headD 0≠4 := by
  have hprior := returning_phase43_six_following_sources Q h hsix hp hk6
  have hkeep := hprior.1
  have h50 := hprior.2.2.2.1
  have h4650 := hkeep.2.2.2.2.2.1
  obtain ⟨hEdges,U0,h45old,hU0,hU0ne,hU0r,h45r,h46old,
    hb46,hb47,hb48,hb49,hb50,h46map,h47f,h47r,h48word,h48map,
    h49f,h49r,h50word,h50map⟩ := h4650
  have hActual := hprior.2.2.2.2.2
  obtain ⟨A0,B0,C0,N0,L,U,h39,h40,h41,h42,h43,hA0,hB0,hC0,hN0,hL0,
    hAr,hCr,hCf,hBword,hNword,hm40,hm42,hEarly,h44,h45,h46,h47,
    hFollowing⟩ := hActual
  have hFollowingSaved := hFollowing
  obtain ⟨L1,M,c,W,hKword,hL,hLne,hLf,hcdef,hc,hMdef,hM,hMne,
    hAligned,hUword,hW,hWne,hWf,hWr,hcW,hres44,hMW,hLW⟩ := hFollowing
  have hLsame : L1=L := (List.cons.inj hKword).2.symm
  subst L1

  let q := exitCarry W.reverse 1
  let V := N152CarrySeparation.NeutralRunInverse.aligned U 0 1
  have hq : q≤1 := hWr
  have hcd : c=1 → q=0 := hcW
  have hQ46 : Q 46=V++[14] := h46
  have hV : bounded V := by
    intro x hx
    apply hb46 x
    rw [hQ46]
    exact List.mem_append_left _ hx
  have hVword : V=N152CarrySeparation.NeutralRunInverse.aligned
      ((6+c)::W) 0 1 :=
    congrArg (fun X : List Nat =>
      N152CarrySeparation.NeutralRunInverse.aligned X 0 1) hUword
  have hQ47 : Q 47=phase46Prefix V := h47
  have h46new := phase46_six_seven_complete W V (Q 47) c q
    hW hWne rfl hc hq hcd hV hb47 hVword hQ47 h47f
  have h46Saved := h46new
  obtain ⟨N1,Z,hN1def,hN1,hN1ne,hVshape,hAshape,hZdef,hZ,
    hZtwo,hZlen,hZf⟩ := h46new
  have hAtail : (Q 47).tail=Z := by
    simpa only [List.tail_cons] using congrArg List.tail hAshape
  have hDword : Q 48=N152CarrySeparation.NeutralRunInverse.aligned
      ((10+2*c+q)::Z) 1 1 :=
    h48word.trans (congrArg (fun X : List Nat =>
      N152CarrySeparation.NeutralRunInverse.aligned X 1 1) hAshape)
  have hA4 : (Q 49).headD 0=4 → exitCarry (Q 49).tail.reverse 0=1 :=
    h50.2.2.2.2.2.1
  have hA8 : (Q 49).headD 0=8 → exitCarry (Q 49).tail.reverse 0=0 :=
    h50.2.2.2.2.2.2
  have h48Z := phase48_six_seven_complete Z (Q 48) (Q 49) c q
    hZ hZtwo hc hq hcd hb48 hb49 hDword h48map h49f hA4 hA8
  have h48new : SixPhase48Sources (Q 47).tail (Q 48) (Q 49) c q := by
    simpa only [hAtail] using h48Z
  have hlow : c=0 → q=0 → exitCarry (Q 47).tail.reverse 1=0 := by
    intro hc0 hq0
    have h46low : SixPhase46Sources W V (Q 47) 0 0 := by
      simpa only [hc0,hq0] using h46Saved
    have h48low : SixPhase48Sources (Q 47).tail (Q 48) (Q 49) 0 0 := by
      simpa only [hc0,hq0] using h48new
    exact phase46_phase48_six_low_following_zero W V (Q 47) (Q 48) (Q 49)
      h46low h48low
  obtain ⟨g,b,Y,T,hgdef,hg,hbdef,hb,hYdef,hY,hYlen,hDshape,hEshape,
    hT,hTtwo,hTlen,hTf,hTr,hres48,hrows⟩ := h48Z
  have h47head : (Q 47).headD 0=10+2*c+q := by
    simpa only [List.headD_cons] using
      congrArg (fun X : List Nat => X.headD 0) hAshape
  have h48head : (Q 48).headD 0=b := by
    simpa only [List.headD_cons] using
      congrArg (fun X : List Nat => X.headD 0) hDshape
  have h49head : (Q 49).headD 0=b+2 := by
    simpa only [List.headD_cons] using
      congrArg (fun X : List Nat => X.headD 0) hEshape
  have h49tail : (Q 49).tail=T := by
    simpa only [List.tail_cons] using congrArg List.tail hEshape
  have hrowsActual :
      SixLaterRows c q (exitCarry (Q 47).tail.reverse 1)
        ((Q 47).headD 0) ((Q 48).headD 0) ((Q 49).headD 0)
        (exitCarry (Q 49).tail.reverse 0) := by
    simpa only [h47head,h48head,h49head,h49tail,hAtail,←hgdef] using hrows

  have hfive := refine_six_later_rows c q (exitCarry (Q 47).tail.reverse 1)
    ((Q 47).headD 0) ((Q 48).headD 0) ((Q 49).headD 0)
    (exitCarry (Q 49).tail.reverse 0) hrowsActual hlow
  have hnotfour := five_rows_not_four c q (exitCarry (Q 47).tail.reverse 1)
    ((Q 47).headD 0) ((Q 48).headD 0) ((Q 49).headD 0)
    (exitCarry (Q 49).tail.reverse 0) hfive
  have hnew : SixLaterActualTrace Q :=
    ⟨L,U,W,c,q,V,h43,hcdef.symm,hc,hFollowingSaved,hUword,h45,
      hW,hWne,hWf,rfl,hq,hcd,rfl,hV,hQ46,hQ47,h46Saved,h48new,hfive⟩
  exact ⟨hprior.1,hprior.2.1,hprior.2.2.1,hprior.2.2.2.1,
    hprior.2.2.2.2.1,hprior.2.2.2.2.2,hnew,hnotfour⟩

#print axioms phase46_six_seven_complete
#print axioms phase48_six_seven_complete
#print axioms phase46_phase48_six_low_following_zero
#print axioms returning_phase43_six_later_heads
end PhaseFortyThreeSixLaterHeads
end UniformCapLeftTailDynamics
