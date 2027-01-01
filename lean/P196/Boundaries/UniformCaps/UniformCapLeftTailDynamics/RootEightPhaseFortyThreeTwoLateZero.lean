import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeTwoZeroFollowing

/-! Join the SAME K2 W-head5/6 word to both complete accepted raw
phase46/48 records. The actual phase48 reverse inlet is0. The target
terminal4 is retained before extracting the following head. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSixLaterHeads PhaseFortyThreeTwoLaterHeads
open PhaseFortyThreeTwoSevenOpening PhaseFortyThreeTwoUniformFiltered
open PhaseFortyThreeTwoZeroFollowing PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeTwoLateZero

private theorem seven_five_six_scalar
    (w q n u z r y s t v : Nat)
    (hw : w=5 ∨ w=6) (hq : q≤1) (hu : u≤1)
    (hr : r≤1) (hs : s≤1) (hv : v≤1)
    (hn : n=2*w+q)
    (hz : z=(n+1)%10+4+(n+u)/10)
    (hZreset : (z+r)/10=0)
    (hy : y=(z+1)%10+(z+r)%10)
    (ht : t=y%10+5+(y+s)/10)
    (hTreset : (t+v)/10=0) :
    w=5 ∧ q=0 ∧ n=10 ∧ z=6 ∧ r=0 ∧
      y=13 ∧ (y+s)/10=1 ∧ t=9 ∧ v=0 := by
  have hw5 : 5≤w := by rcases hw with h|h <;> omega
  have hw6 : w≤6 := by rcases hw with h|h <;> omega
  have hn10 : 10≤n := by omega
  have hn13 : n≤13 := by omega
  have hnq : (n+u)/10=1 := by omega
  have hnm : (n+1)%10=n-9 := by omega
  have hzn : z+4=n := by
    rw [hnq,hnm] at hz
    omega
  have hz6 : 6≤z := by omega
  have hz9 : z≤9 := by omega
  have hzr9 : z+r≤9 := by omega
  have ht9 : t≤9 := by omega
  have hznot9 : z≠9 := by
    intro h9
    have hr0 : r=0 := by omega
    have hy9 : y=9 := by
      simpa only [h9,hr0,Nat.reduceAdd,Nat.reduceMod] using hy
    have ht14 : 14≤t := by
      rw [hy9] at ht
      omega
    omega
  have hz8 : z≤8 := by omega
  have hzm : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
  have hzrm : (z+r)%10=z+r := Nat.mod_eq_of_lt (by omega)
  have hylin : y=2*z+1+r := by
    rw [hzm,hzrm] at hy
    omega
  have hy13 : 13≤y := by omega
  have hy18 : y≤18 := by omega
  have hyq : (y+s)/10=1 := by omega
  have hym : y%10=y-10 := by omega
  have hyexact : y=13 := by
    rw [hyq,hym] at ht
    omega
  have hzexact : z=6 := by omega
  have hrexact : r=0 := by omega
  have hnexact : n=10 := by omega
  have hwexact : w=5 := by omega
  have hqexact : q=0 := by omega
  have htexact : t=9 := by
    have hcell := ht
    rw [hyq,hyexact] at hcell
    simpa only [Nat.reduceMod,Nat.reduceAdd] using hcell
  have hvexact : v=0 := by omega
  exact ⟨hwexact,hqexact,hnexact,hzexact,hrexact,hyexact,
    hyq,htexact,hvexact⟩

abbrev SevenFiveSixPorts (W A D E : List Nat) : Prop :=
  W.headD 0=5 ∧ exitCarry W.tail.reverse 1=0 ∧
    A.tail.headD 0=6 ∧ exitCarry A.tail.tail.reverse 1=0 ∧
    D.tail.headD 0=13 ∧ exitCarry D.tail.reverse 0=1 ∧
    E.tail.headD 0=9 ∧ exitCarry E.tail.tail.reverse 0=0

/-- Both full residual records are returned. The actual N/Z/Y/H
words and their length bounds reject every empty head extraction.
The phase48 target is H++[4], never a substituted terminal coefficient. -/
theorem phase46_phase48_seven_five_six_ports
    (W V A D E : List Nat)
    (hW : bounded W) (hWne : W≠[])
    (hWheads : W.headD 0=5 ∨ W.headD 0=6)
    (h46 : SixPhase46Sources W V A 1 0)
    (h48 : SixPhase48Sources A.tail D E 1 0)
    (hAr : exitCarry A.tail.reverse 1=0)
    (hEr : exitCarry E.tail.reverse 0=0) :
    SixPhase46Sources W V A 1 0 ∧
      SixPhase48Sources A.tail D E 1 0 ∧ SevenFiveSixPorts W A D E := by
  have h46keep := h46
  have h48keep := h48
  obtain ⟨N,Z,hNword,hN,hNne,hVword,hAword,hZword,hZ,
    hZtwo,hZlen,hZf⟩ := h46
  have hAtail : A.tail=Z := by
    simpa only [List.tail_cons] using congrArg List.tail hAword
  obtain ⟨g,b,Y,H,hgdef,hg,hbdef,hb,hYdef,hY,hYlen,hDword,hEword,
    hH,hHtwo,hHlen,hHf,hHr,hres48,hrows⟩ := h48
  have hg0 : g=0 := hgdef.trans hAr
  have hb5 : b=5 := by
    simpa only [hg0,Nat.reduceMul,Nat.reduceAdd,Nat.zero_add,Nat.add_zero]
      using hbdef
  have hYword : Y=N152CarrySeparation.NeutralRunInverse.aligned Z 1 1 := by
    simpa only [hAtail] using hYdef
  have hYtwo : 2≤Y.length := by
    simpa only [hYlen,hAtail] using hZtwo
  have hDtail : D.tail=Y := by
    simpa only [List.tail_cons] using congrArg List.tail hDword
  have hEtail : E.tail=H := by
    simpa only [List.tail_cons] using congrArg List.tail hEword
  have hres : sixPhase48Residual Y 5=H++[4] := by
    simpa only [hb5] using hres48
  obtain ⟨w,P,hWshape⟩ : ∃ w P, W=w::P := by
    cases W with
    | nil => exact False.elim (hWne rfl)
    | cons w P => exact ⟨w,P,rfl⟩
  obtain ⟨n,O,hNshape⟩ : ∃ n O, N=n::O := by
    cases N with
    | nil => exact False.elim (hNne rfl)
    | cons n O => exact ⟨n,O,rfl⟩
  obtain ⟨z,R,hZshape⟩ : ∃ z R, Z=z::R := by
    cases Z with
    | nil =>
      have hbad : 2≤(0:Nat) := hZtwo
      exact False.elim (by omega)
    | cons z R => exact ⟨z,R,rfl⟩
  obtain ⟨y,S,hYshape⟩ : ∃ y S, Y=y::S := by
    cases Y with
    | nil =>
      have hbad : 2≤(0:Nat) := hYtwo
      exact False.elim (by omega)
    | cons y S => exact ⟨y,S,rfl⟩
  obtain ⟨t,T,hHshape⟩ : ∃ t T, H=t::T := by
    cases H with
    | nil =>
      have hbad : 2≤(0:Nat) := hHtwo
      exact False.elim (by omega)
    | cons t T => exact ⟨t,T,rfl⟩
  have hP : bounded P := by
    intro x hx
    apply hW x
    rw [hWshape]
    exact List.mem_cons_of_mem w hx
  have hO : bounded O := by
    intro x hx
    apply hN x
    rw [hNshape]
    exact List.mem_cons_of_mem n hx
  have hR : bounded R := by
    intro x hx
    apply hZ x
    rw [hZshape]
    exact List.mem_cons_of_mem z hx
  have hS : bounded S := by
    intro x hx
    apply hY x
    rw [hYshape]
    exact List.mem_cons_of_mem y hx
  have hT : bounded T := by
    intro x hx
    apply hH x
    rw [hHshape]
    exact List.mem_cons_of_mem t hx
  let q := exitCarry P.reverse 1
  let u := exitCarry O.reverse 1
  let r := exitCarry R.reverse 1
  let s := exitCarry S.reverse 0
  let v := exitCarry T.reverse 0
  have hq : q≤1 := exit_bound P.reverse 1 (by decide)
    (fun x hx => hP x (List.mem_reverse.mp hx))
  have hu : u≤1 := exit_bound O.reverse 1 (by decide)
    (fun x hx => hO x (List.mem_reverse.mp hx))
  have hr : r≤1 := exit_bound R.reverse 1 (by decide)
    (fun x hx => hR x (List.mem_reverse.mp hx))
  have hs : s≤1 := exit_bound S.reverse 0 (by decide)
    (fun x hx => hS x (List.mem_reverse.mp hx))
  have hv : v≤1 := exit_bound T.reverse 0 (by decide)
    (fun x hx => hT x (List.mem_reverse.mp hx))
  have hw : w=5 ∨ w=6 := by
    simpa only [hWshape,List.headD_cons] using hWheads
  have hwm : w%10=w := Nat.mod_eq_of_lt (by rcases hw with h|h <;> omega)
  have hwqm : (w+q)%10=w+q :=
    Nat.mod_eq_of_lt (by rcases hw with h|h <;> omega)
  have hNalign : n::O=N152CarrySeparation.NeutralRunInverse.aligned (w::P) 0 1 := by
    simpa only [hNshape,hWshape] using hNword
  have hnraw : n=w%10+(w+q)%10 := by
    have hh := congrArg (fun X : List Nat => X.headD 0)
      (hNalign.trans (aligned_cons w P 0 1))
    change n=w%10+(w+exitCarry P.reverse 1)%10 at hh
    exact hh
  have hn : n=2*w+q := by
    rw [hwm,hwqm] at hnraw
    omega
  have hNr : exitCarry (n::O).reverse 1=(n+u)/10 := by
    simp only [List.reverse_cons,exit_append,exitCarry,u]
  have hz : z=(n+1)%10+4+(n+u)/10 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hZword
    rw [hZshape,hNshape] at hh
    simpa only [sixPhase46Residual,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,Nat.reduceMul,Nat.reduceAdd,
      Nat.zero_add,Nat.add_zero,Nat.add_assoc,hNr] using hh
  have hZr0 : exitCarry Z.reverse 1=0 := by
    simpa only [hAtail] using hAr
  have hZreset : (z+r)/10=0 := by
    simpa only [hZshape,List.reverse_cons,exit_append,exitCarry,r] using hZr0
  have hYalign : y::S=N152CarrySeparation.NeutralRunInverse.aligned (z::R) 1 1 := by
    simpa only [hYshape,hZshape] using hYword
  have hy : y=(z+1)%10+(z+r)%10 := by
    have hh := congrArg (fun X : List Nat => X.headD 0)
      (hYalign.trans (aligned_cons z R 1 1))
    change y=(z+1)%10+(z+exitCarry R.reverse 1)%10 at hh
    exact hh
  have hYr : exitCarry (y::S).reverse 0=(y+s)/10 := by
    simp only [List.reverse_cons,exit_append,exitCarry,s]
  have ht : t=y%10+5+(y+s)/10 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hres
    rw [hYshape,hHshape] at hh
    simpa only [sixPhase48Residual,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,Nat.add_zero,Nat.add_assoc,hYr]
      using hh.symm
  have hHr0 : exitCarry H.reverse 0=0 := by
    simpa only [hEtail] using hEr
  have hHreset : (t+v)/10=0 := by
    simpa only [hHshape,List.reverse_cons,exit_append,exitCarry,v] using hHr0
  obtain ⟨hw5,hq0,hn10,hz6,hr0,hy13,hy1,ht9,hv0⟩ :=
    seven_five_six_scalar w q n u z r y s t v
      hw hq hu hr hs hv hn hz hZreset hy ht hHreset
  refine ⟨h46keep,h48keep,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [hWshape,List.headD_cons] using hw5
  · simpa only [hWshape,List.tail_cons,q] using hq0
  · simpa only [hAtail,hZshape,List.headD_cons] using hz6
  · simpa only [hAtail,hZshape,List.tail_cons,r] using hr0
  · simpa only [hDtail,hYshape,List.headD_cons] using hy13
  · simpa only [hDtail,hYshape,hYr] using hy1
  · simpa only [hEtail,hHshape,List.headD_cons] using ht9
  · simpa only [hEtail,hHshape,List.tail_cons,v] using hv0

private theorem early_zero_row_fields
    (a d n r l : Nat)
    (hrows : EarlyTwoSevenRows a d n r l) (hl : l=0) :
    a=9 ∧ d=1 ∧ n=9 ∧ r=0 := by
  rcases hrows with hrow|hrow|hrow
  · exact ⟨hrow.1,hrow.2.1,hrow.2.2.1,hrow.2.2.2.1⟩
  · have hbad : l=1 := hrow.2.2.2.2
    omega
  · have hbad : l=1 := hrow.2.2.2.2
    omega

/-- Every coordinate belongs to the literal Q word. Both L-head1
rows are removed, while the SAME following Q49 word starts in9
and has its next actual reverse0 outlet0. -/
abbrev TwoLateZeroPorts (Q : Nat → List Nat) : Prop :=
  (Q 43).tail.tail.headD 0=0 ∧
    exitCarry (Q 43).tail.tail.tail.reverse 0=1 ∧
    (Q 45).tail.tail.headD 0=5 ∧
    exitCarry (Q 45).tail.tail.tail.reverse 1=0 ∧
    (Q 47).tail.headD 0=6 ∧
    exitCarry (Q 47).tail.tail.reverse 1=0 ∧
    (Q 48).tail.headD 0=13 ∧ exitCarry (Q 48).tail.reverse 0=1 ∧
    (Q 49).tail.headD 0=9 ∧ exitCarry (Q 49).tail.tail.reverse 0=0 ∧
    (Q 41).tail.tail.headD 0=9 ∧
    exitCarry (Q 41).tail.tail.tail.reverse 1=1 ∧
    (Q 42).tail.tail.headD 0=9 ∧ exitCarry (Q 42).tail.tail.reverse 0=0

abbrev TwoLateZeroTrace (Q : Nat → List Nat) : Prop :=
  TwoUniformFilteredTrace Q ∧ TwoZeroFollowingTrace Q ∧ TwoLateZeroPorts Q

/-- Retain both complete parent traces and use their SAME W/Z/Y/H
suffixes. No new carry is freely selected and no terminal is dropped. -/
theorem returning_phase43_two_late_zero
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk2 : (Q 43).tail.headD 0=2) :
    TwoLateZeroTrace Q := by
  have hbase := returning_phase43_two_zero_following Q h hsix hp hk2
  have hprior := hbase.1
  have hzero := hbase.2
  have huniformPorts : TwoUniformPorts Q := hprior.2.2
  have hlater : TwoLaterCompleteTrace Q := hprior.1.2.1
  have hactual : TwoLaterActualTrace Q := hlater.2.2.2.2.2.2.1
  obtain ⟨L,U,W,V,h43,hFollowing,hUword,h45,hW,hWne,hWf,hWr,
    hVword,hV,hQ46,hQ47,h46,h48,hrows⟩ := hactual
  have hWheads : W.headD 0=5 ∨ W.headD 0=6 := by
    simpa only [h45,hUword,List.tail_cons] using hzero.2.2
  have hAr : exitCarry (Q 47).tail.reverse 1=0 := huniformPorts.1
  have hEr : exitCarry (Q 49).tail.reverse 0=0 := huniformPorts.2.2.2.2.1
  have hraw := phase46_phase48_seven_five_six_ports
    W V (Q 47) (Q 48) (Q 49) hW hWne hWheads h46 h48 hAr hEr
  obtain ⟨hWfive,hWfollow0,h47second6,h47next0,h48second13,h48rev1,
    h49second9,h49next0⟩ := hraw.2.2
  have hWphysical : (Q 45).tail.tail.headD 0=5 := by
    simpa only [h45,hUword,List.tail_cons] using hWfive
  have hWfollowPhysical : exitCarry (Q 45).tail.tail.tail.reverse 1=0 := by
    simpa only [h45,hUword,List.tail_cons] using hWfollow0
  have hLzero : (Q 43).tail.tail.headD 0=0 := by
    have hformula := hzero.2.1
    have hcancel : (Q 43).tail.tail.headD 0+5=0+5 :=
      hformula.symm.trans hWphysical
    exact Nat.add_right_cancel hcancel
  have hLfollowing : exitCarry (Q 43).tail.tail.tail.reverse 0=1 := by
    have hsum := hzero.1
    simpa only [hLzero,Nat.zero_add] using hsum
  have hEarly : EarlyTwoSevenRows
      ((Q 41).tail.tail.headD 0)
      (exitCarry (Q 41).tail.tail.tail.reverse 1)
      ((Q 42).tail.tail.headD 0)
      (exitCarry (Q 42).tail.tail.reverse 0)
      ((Q 43).tail.tail.headD 0) := hprior.1.2.2.2.2.2.2.2
  have hEarlyFields := early_zero_row_fields
    ((Q 41).tail.tail.headD 0)
    (exitCarry (Q 41).tail.tail.tail.reverse 1)
    ((Q 42).tail.tail.headD 0)
    (exitCarry (Q 42).tail.tail.reverse 0)
    ((Q 43).tail.tail.headD 0) hEarly hLzero
  exact ⟨hprior,hzero,hLzero,hLfollowing,hWphysical,hWfollowPhysical,
    h47second6,h47next0,h48second13,h48rev1,h49second9,h49next0,
    hEarlyFields.1,hEarlyFields.2.1,hEarlyFields.2.2.1,hEarlyFields.2.2.2⟩

/-- The original terminal2/second9 continuation remains literal.
This selects the surviving early K2 row without an additional head49
or following-port assumption. -/
theorem returning_phase12_two_second9_two_late_zero
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk2 : (Q 43).tail.headD 0=2) :
    SecondNineContinuationTrace Q ∧ TwoLateZeroTrace Q := by
  have ht := returning_phase12_two_second9_complete_continuation Q h P hrow12 h9
  exact ⟨ht,returning_phase43_two_late_zero Q h
    ht.1.2.1.2.2.1 ht.2.2.2.2.1 hk2⟩

#print axioms phase46_phase48_seven_five_six_ports
#print axioms returning_phase43_two_late_zero
#print axioms returning_phase12_two_second9_two_late_zero
end PhaseFortyThreeTwoLateZero
end UniformCapLeftTailDynamics
