import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeRefinement

/-! The same K3 source U=9::W is transported through the actual phase46,
phase48 and phase50 words. Terminal14/4/16 and all quotient inlets remain. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtyThreeTwelveCoupledTrace PhaseFortySixFiftyComplete
open PhaseFiftyHeadExclusion PhaseFortySevenFollowingPorts
open PhaseFortyThreeSixSources PhaseFortyThreeThreeSources
open PhaseFortyThreeThreeRefinement PhaseThirtyNineFiveSixSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeThreeLater

def phase46NineResidual (D : List Nat) (n : Nat) : List Nat :=
  List.zipWith (·+·) (digits D 1++[4+exitCarry D 1])
    (((n+exitCarry D.reverse 1)%10)::(digits D.reverse 1).reverse)

def phase48NineResidual (Y : List Nat) (v : Nat) : List Nat :=
  List.zipWith (·+·) (digits Y 1++[2+exitCarry Y 1])
    (((v+exitCarry Y.reverse 0)%10)::(digits Y.reverse 0).reverse)

def phase50SevenResidual (X : List Nat) (a : Nat) : List Nat :=
  List.zipWith (·+·) (digits X 1++[8+exitCarry X 1])
    (((a+exitCarry X.reverse 0)%10)::(digits X.reverse 0).reverse)

private theorem phase46_eighteen_large_factor
    (n : Nat) (D : List Nat) (hnlo : 14≤n) (hnhi : n≤18)
    (hD : bounded D) :
    phase46Prefix (18::n::D)=16::n::phase46NineResidual D n := by
  have hr := exit_bound D.reverse 1 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hq : (n+exitCarry D.reverse 1)/10=1 := by omega
  have hNr : exitCarry (n::D).reverse 1=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  have hAr : exitCarry (18::n::D).reverse 1=1 := by
    have hh : (18+exitCarry (n::D).reverse 1)/10=1 := by rw [hNr]
    simpa only [List.reverse_cons,exit_append,exitCarry] using hh
  have hndiv : (n+1)/10=1 := by omega
  have hncell : (n+1)%10+9=n := by omega
  have hh18 := ffba_twelve_nine_nine_reverse_digits_cons 18 (n::D) 1
  have hhn := ffba_twelve_nine_nine_reverse_digits_cons n D 1
  unfold phase46Prefix phase46NineResidual
  rw [hh18,hhn]
  simp only [digits,exitCarry,List.cons_append,List.zipWith_cons_cons,
    hAr,hNr,hndiv,hncell,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]

private theorem phase48_fourteen_large_factor
    (v : Nat) (Y : List Nat) (hvlo : 9≤v) (hvhi : v≤18)
    (hY : bounded Y) :
    phase48Prefix (14::v::Y)=
      7::((v+1)%10+4+(v+exitCarry Y.reverse 0)/10)::
        phase48NineResidual Y v := by
  have hr := exit_bound Y.reverse 0 (by decide)
    (fun x hx => hY x (List.mem_reverse.mp hx))
  have hq : (v+exitCarry Y.reverse 0)/10≤1 := by omega
  have hVr : exitCarry (v::Y).reverse 0=
      (v+exitCarry Y.reverse 0)/10 := by
    simp only [List.reverse_cons,exit_append,exitCarry]
  have hAr : exitCarry (14::v::Y).reverse 0=1 := by
    have hh : (14+(v+exitCarry Y.reverse 0)/10)/10=1 := by omega
    simpa only [List.reverse_cons,exit_append,exitCarry] using hh
  have hm : (14+(v+exitCarry Y.reverse 0)/10)%10=
      4+(v+exitCarry Y.reverse 0)/10 := by omega
  have hvdiv : (v+1)/10=1 := by omega
  have hh14 := ffba_twelve_nine_nine_reverse_digits_cons 14 (v::Y) 0
  have hhv := ffba_twelve_nine_nine_reverse_digits_cons v Y 0
  unfold phase48Prefix phase48NineResidual
  rw [hh14,hhv]
  simp only [digits,exitCarry,List.cons_append,List.zipWith_cons_cons,
    hAr,hVr,hm,hvdiv,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
    Nat.add_assoc]

private theorem phase50_fifteen_sixteen_factor
    (s : Nat) (X : List Nat) (hs : s≤1) (hX : bounded X) :
    phase50Prefix ((15+s)::X)=(7+s)::phase50SevenResidual X (15+s) := by
  have hr := exit_bound X.reverse 0 (by decide)
    (fun x hx => hX x (List.mem_reverse.mp hx))
  have hq : (15+s+exitCarry X.reverse 0)/10=1 := by omega
  have hAr : exitCarry ((15+s)::X).reverse 0=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  have ha : (15+s)/10=1 := by omega
  have hm : (15+s)%10=5+s := by omega
  have hcell : (5+s)+2=7+s := by omega
  have hh := ffba_twelve_nine_nine_reverse_digits_cons (15+s) X 0
  unfold phase50Prefix phase50SevenResidual
  rw [hh]
  simp only [digits,exitCarry,List.cons_append,List.zipWith_cons_cons,
    hAr,ha,hm,Nat.add_zero,Nat.reduceAdd,hcell]

private theorem peel_two_before_terminal
    (a b t : Nat) (X Z : List Nat) (hlen : 1≤X.length)
    (hword : a::b::X=Z++[t]) :
    ∃ R : List Nat, Z=a::b::R ∧ X=R++[t] := by
  cases Z with
  | nil =>
    have hh := congrArg List.length hword
    simp only [List.nil_append,List.length_cons,List.length_nil] at hh
    omega
  | cons z Z =>
    cases Z with
    | nil =>
      have hh := congrArg List.length hword
      simp only [List.cons_append,List.nil_append,List.length_cons,
        List.length_nil] at hh
      omega
    | cons y R =>
      change a::b::X=z::y::(R++[t]) at hword
      have hfirst := List.cons.inj hword
      have hsecond := List.cons.inj hfirst.2
      exact ⟨R, by rw [hfirst.1,hsecond.1], hsecond.2⟩

private theorem late_second_bounds
    (v r z : Nat) (hvlo : 9≤v) (hvhi : v≤18) (hr : r≤1)
    (hz : z=(v+1)%10+4+(v+r)/10) :
    4≤z ∧ z≤14 ∧ (v=9 → z=4+r) ∧ (10≤v → z=v-4) := by
  by_cases hv9 : v=9
  · have hq : (v+r)/10=r := by omega
    rw [hq] at hz
    have hz0 : z=4+r := by
      simpa only [hv9,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using hz
    exact ⟨by omega,by omega,fun _ => hz0,by intro hh;omega⟩
  · have hv10 : 10≤v := by omega
    have hq : (v+r)/10=1 := by omega
    have hm : (v+1)%10=v-9 := by omega
    have hz0 : z=v-4 := by omega
    exact ⟨by omega,by omega,by intro hh;omega,fun _ => hz0⟩

abbrev NineDownstreamWords
    (W V A D Z G H : List Nat) : Prop :=
  ∃ (w n v z s : Nat) (P E F Y R X J : List Nat),
    W=w::P ∧ (w=7 ∨ w=8 ∨ w=9) ∧ bounded P ∧ P≠[] ∧
    exitCarry P 0=1 ∧ (w+exitCarry P.reverse 1)/10=0 ∧
    n=2*w+exitCarry P.reverse 1 ∧ 14≤n ∧ n≤18 ∧
    E=N152CarrySeparation.NeutralRunInverse.aligned P 0 1 ∧
    bounded E ∧ E≠[] ∧
    N152CarrySeparation.NeutralRunInverse.aligned W 0 1=n::E ∧
    V=(18::n::E)++[14] ∧ A=16::n::F ∧
    F=phase46NineResidual E n ∧ bounded F ∧ F≠[] ∧
    F.length=P.length+1 ∧ exitCarry F 1=1 ∧
    v=2*n+exitCarry F.reverse 1-19 ∧ 9≤v ∧ v≤18 ∧
    Y=N152CarrySeparation.NeutralRunInverse.aligned F 1 1 ∧ bounded Y ∧
    D=14::v::Y ∧
    z=(v+1)%10+4+(v+exitCarry Y.reverse 0)/10 ∧
    4≤z ∧ z≤14 ∧
    (v=9 → z=4+exitCarry Y.reverse 0) ∧
    (10≤v → z=v-4) ∧
    Z=7::z::R ∧ bounded R ∧ R≠[] ∧ R.length=F.length ∧
    phase48NineResidual Y v=R++[4] ∧ exitCarry R (z/10)=0 ∧
    s=exitCarry (z::R).reverse 0 ∧ s≤1 ∧
    X=N152CarrySeparation.NeutralRunInverse.aligned (z::R) 0 0 ∧
    bounded X ∧ G=(15+s)::X ∧ H=(7+s)::J ∧
    phase50SevenResidual X (15+s)=J++[16]

/-- The complete original terminal maps are inputs. Every new suffix is
identified from those same words; the source W may have arbitrary width. -/
theorem phase46_phase48_nine_complete
    (W V A D Z G H : List Nat)
    (hW : bounded W) (hWne : W≠[])
    (hWf : exitCarry W 0=1) (hWr : exitCarry W.reverse 1=0)
    (hw : W.headD 0=7 ∨ W.headD 0=8 ∨ W.headD 0=9)
    (hV : bounded V) (hA : bounded A) (hD : bounded D)
    (hZ : bounded Z) (hG : bounded G)
    (hVword : V=N152CarrySeparation.NeutralRunInverse.aligned (9::W) 0 1++[14])
    (hAword : A=phase46Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned (9::W) 0 1))
    (hAf : exitCarry A 1=1)
    (hDword : D=N152CarrySeparation.NeutralRunInverse.aligned A 1 1)
    (hmap48 : phase48Prefix D=Z++[4]) (hZf : exitCarry Z 1=0)
    (hGword : G=N152CarrySeparation.NeutralRunInverse.aligned Z 1 0)
    (hmap50 : phase50Prefix G=H++[16]) :
    NineDownstreamWords W V A D Z G H := by
  cases W with
  | nil => exact False.elim (hWne rfl)
  | cons w P =>
    have hwcases : w=7 ∨ w=8 ∨ w=9 := by
      simpa only [List.headD_cons] using hw
    have hwlo : 7≤w := by omega
    have hwhi : w≤9 := by omega
    have hwd : w/10=0 := Nat.div_eq_of_lt (by omega)
    have hwm : w%10=w := Nat.mod_eq_of_lt (by omega)
    have hP : bounded P := by
      intro x hx
      exact hW x (List.mem_cons_of_mem w hx)
    let c := exitCarry P.reverse 1
    have hc : c≤1 := exit_bound P.reverse 1 (by decide)
      (fun x hx => hP x (List.mem_reverse.mp hx))
    have hsource : (w+exitCarry P.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hWr
    have hsmall : w+c<10 := by change (w+c)/10=0 at hsource;omega
    have hwc : (w+exitCarry P.reverse 1)%10=w+exitCarry P.reverse 1 :=
      Nat.mod_eq_of_lt hsmall
    have hPf : exitCarry P 0=1 := by
      simpa only [exitCarry,Nat.add_zero,hwd] using hWf
    have hPne : P≠[] := by
      intro hnil
      have hh : (0:Nat)=1 := by simpa only [hnil,exitCarry] using hPf
      omega
    let n := 2*w+c
    have hnlo : 14≤n := by dsimp only [n];omega
    have hnhi : n≤18 := by dsimp only [n];omega
    let E := N152CarrySeparation.NeutralRunInverse.aligned P 0 1
    have hNword : N152CarrySeparation.NeutralRunInverse.aligned (w::P) 0 1=n::E := by
      simpa only [Nat.add_zero,hwm,hwc,hwd,E,n,c,Nat.two_mul,Nat.add_assoc] using
        aligned_cons w P 0 1
    have hUaligned : N152CarrySeparation.NeutralRunInverse.aligned
        (9::w::P) 0 1=18::n::E := by
      simpa only [hWr,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,
        Nat.reduceDiv,hNword] using aligned_cons 9 (w::P) 0 1
    have hVform : V=(18::n::E)++[14] := by
      simpa only [hUaligned] using hVword
    have hE : bounded E := by
      intro x hx
      apply hV x
      rw [hVform]
      exact List.mem_append_left _ (List.mem_cons_of_mem 18
        (List.mem_cons_of_mem n hx))
    have hElen : E.length=P.length := by
      simp [E,N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
    have hEne : E≠[] := by
      intro hnil
      apply hPne
      apply List.length_eq_zero_iff.mp
      simpa only [hnil,List.length_nil] using hElen.symm
    let F := phase46NineResidual E n
    have hAform : A=16::n::F := by
      rw [hUaligned] at hAword
      exact hAword.trans (phase46_eighteen_large_factor n E hnlo hnhi hE)
    have hF : bounded F := by
      intro x hx
      apply hA x
      rw [hAform]
      exact List.mem_cons_of_mem 16 (List.mem_cons_of_mem n hx)
    have hFlen : F.length=P.length+1 := by
      simp [F,phase46NineResidual,digits_length,hElen]
    have hFne : F≠[] := by
      intro hnil
      have hh := hFlen
      simp only [hnil,List.length_nil] at hh
      omega
    have hndiv : (n+1)/10=1 := by omega
    have hFf : exitCarry F 1=1 := by
      simpa only [hAform,exitCarry,Nat.reduceAdd,Nat.reduceDiv,hndiv] using hAf
    let q := exitCarry F.reverse 1
    have hq : q≤1 := exit_bound F.reverse 1 (by decide)
      (fun x hx => hF x (List.mem_reverse.mp hx))
    let v := 2*n+q-19
    have hvlo : 9≤v := by dsimp only [v];omega
    have hvhi : v≤18 := by dsimp only [v];omega
    have hnq : (n+q)/10=1 := by omega
    have hnFr : exitCarry (n::F).reverse 1=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,q] using hnq
    have hvcell : (n+1)%10+(n+exitCarry F.reverse 1)%10=v := by
      change (n+1)%10+(n+q)%10=v
      dsimp only [v]
      omega
    let Y := N152CarrySeparation.NeutralRunInverse.aligned F 1 1
    have hNaligned : N152CarrySeparation.NeutralRunInverse.aligned
        (n::F) 1 1=v::Y := by
      simpa only [hndiv,hvcell,Y] using aligned_cons n F 1 1
    have hDform : D=14::v::Y := by
      rw [hAform] at hDword
      have hh := hDword.trans (aligned_cons 16 (n::F) 1 1)
      simpa only [hnFr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
        hNaligned] using hh
    have hY : bounded Y := by
      intro x hx
      apply hD x
      rw [hDform]
      exact List.mem_cons_of_mem 14 (List.mem_cons_of_mem v hx)
    let z := (v+1)%10+4+(v+exitCarry Y.reverse 0)/10
    have hrY : exitCarry Y.reverse 0≤1 := exit_bound Y.reverse 0 (by decide)
      (fun x hx => hY x (List.mem_reverse.mp hx))
    have hzBounds := late_second_bounds v (exitCarry Y.reverse 0) z
      hvlo hvhi hrY rfl
    have hresLen : 1≤(phase48NineResidual Y v).length := by
      simp [phase48NineResidual,digits_length]
    have hfull48 : 7::z::phase48NineResidual Y v=Z++[4] := by
      have hh := (phase48_fourteen_large_factor v Y hvlo hvhi hY).symm
      exact hh.trans (by simpa only [hDform] using hmap48)
    obtain ⟨R,hZform,hres48⟩ :=
      peel_two_before_terminal 7 z 4 (phase48NineResidual Y v) Z hresLen hfull48
    have hR : bounded R := by
      intro x hx
      apply hZ x
      rw [hZform]
      exact List.mem_cons_of_mem 7 (List.mem_cons_of_mem z hx)
    have hYlen : Y.length=F.length := by
      simp [Y,N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
    have hRlen : R.length=F.length := by
      have hh := congrArg List.length hres48
      simp [phase48NineResidual,digits_length,hYlen] at hh
      omega
    have hRne : R≠[] := by
      intro hnil
      have hh := hRlen
      simp only [hnil,List.length_nil] at hh
      exact hFne (List.length_eq_zero_iff.mp hh.symm)
    have hRf : exitCarry R (z/10)=0 := by
      simpa only [hZform,exitCarry,Nat.reduceAdd,Nat.reduceDiv,
        Nat.add_zero] using hZf
    let s := exitCarry (z::R).reverse 0
    have hzR : bounded (z::R) := by
      intro x hx
      apply hZ x
      rw [hZform]
      exact List.mem_cons_of_mem 7 hx
    have hs : s≤1 := exit_bound (z::R).reverse 0 (by decide)
      (fun x hx => hzR x (List.mem_reverse.mp hx))
    let X := N152CarrySeparation.NeutralRunInverse.aligned (z::R) 0 0
    have hm7 : (7+s)%10=7+s := Nat.mod_eq_of_lt (by omega)
    have hcell : 8+(7+s)=15+s := by omega
    have hGform : G=(15+s)::X := by
      rw [hZform] at hGword
      have hh := hGword.trans (aligned_cons 7 (z::R) 1 0)
      change G=(8+(7+s)%10)::X at hh
      simpa only [hm7,hcell] using hh
    have hX : bounded X := by
      intro x hx
      apply hG x
      rw [hGform]
      exact List.mem_cons_of_mem (15+s) hx
    have hfull50 : (7+s)::phase50SevenResidual X (15+s)=H++[16] := by
      have hh := (phase50_fifteen_sixteen_factor s X hs hX).symm
      exact hh.trans (by simpa only [hGform] using hmap50)
    have hH : ∃ J : List Nat, H=(7+s)::J ∧
        phase50SevenResidual X (15+s)=J++[16] := by
      cases H with
      | nil =>
        have hh := congrArg (fun T : List Nat => T.headD 0) hfull50
        have hbad : 7+s=16 := by
          simpa only [List.nil_append,List.headD_cons] using hh
        omega
      | cons a J =>
        change (7+s)::phase50SevenResidual X (15+s)=a::(J++[16]) at hfull50
        have hh := List.cons.inj hfull50
        exact ⟨J,by rw [hh.1],hh.2⟩
    obtain ⟨J,hHform,hres50⟩ := hH
    exact ⟨w,n,v,z,s,P,E,F,Y,R,X,J,rfl,hwcases,hP,hPne,hPf,hsource,
      rfl,hnlo,hnhi,rfl,hE,hEne,hNword,hVform,hAform,rfl,hF,hFne,hFlen,hFf,
      rfl,hvlo,hvhi,rfl,hY,hDform,rfl,hzBounds.1,hzBounds.2.1,
      hzBounds.2.2.1,hzBounds.2.2.2,hZform,hR,hRne,hRlen,hres48,hRf,
      rfl,hs,rfl,hX,hGform,hHform,hres50⟩

abbrev ThreeLaterTrace (Q : Nat → List Nat) : Prop :=
  ∃ U W : List Nat,
    Q 45=8::U ∧ U=9::W ∧
    ThreeSources (Q 43).tail.tail U ∧
    NineDownstreamWords W (Q 46) (Q 47) (Q 48) (Q 49) (Q 50) (Q 51)

private theorem refined_next_head
    (l c m r w : Nat) (hrows : RefinedThreeSourceRows l c m r w) :
    w=7 ∨ w=8 ∨ w=9 := by
  rcases hrows with
    ⟨_,_,_,_,hw⟩|⟨_,_,_,_,hw⟩|⟨_,_,_,_,hw⟩|
    ⟨_,_,_,_,hw⟩|⟨_,_,_,_,hw⟩
  all_goals omega

/-- Preserve the complete seven-field K3 refinement and its SAME original
L/U witnesses. The added phase46/48/50 trace never chooses a replacement Q. -/
theorem returning_phase43_three_later
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk3 : (Q 43).tail.headD 0=3) :
    Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧ FortySevenPortTrace Q ∧
      FortyThreeSixSourceTrace Q ∧ FortyThreeThreeTrace Q ∧
      FiveSixSecondRows ((Q 39).tail.headD 0)
        (exitCarry (Q 39).tail.tail.reverse 1)
        ((Q 41).tail.headD 0) (exitCarry (Q 41).tail.tail.reverse 1)
        ((Q 43).tail.headD 0) ∧ ThreeActualTrace Q ∧ ThreeLaterTrace Q := by
  have hprior := returning_phase43_three_refinement Q h hsix hp hk3
  have hkeep := hprior.1
  have hActual := hprior.2.2.2.2.2.2
  obtain ⟨A0,B0,C0,N0,L,U,h39,h40,h41,h42,h43,hA0,hB0,hC0,hN0,hL,
    hAr,hAf,hCr,hCf,hBword,hNword,hm40,hm42,hRaw,h44,hm44,
    h45,hU,hUne,hUr,hUf,h46,h47⟩ := hActual
  obtain ⟨hThree,hres40,hres42,hBne,hCne,hNne,hLne,hlenBC,hlenNL,
    hC2,hC6,hL1,hL6,hRefRows,hEarlier⟩ := hRaw
  have hThreeKeep := hThree
  obtain ⟨l0,P0,M,W,hLword,hL0,hP0,hLf,hLr,hMword,hM,hMne,hMshape,
    hUword,hW,hWne,hWf,hWr,hOldRows,hW9,hres44⟩ := hThree
  have hw : W.headD 0=7 ∨ W.headD 0=8 ∨ W.headD 0=9 := by
    have hh := refined_next_head (L.headD 0) (exitCarry L.tail.reverse 0)
      ((N152CarrySeparation.NeutralRunInverse.aligned L 0 0).headD 0)
      (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned L 0 0).reverse 0)
      (U.tail.headD 0) hRefRows
    simpa only [hUword,List.tail_cons] using hh
  have h4650 := hkeep.2.2.2.2.2.1
  obtain ⟨hEdges,U0,h45old,hU0,hU0ne,hU0r,h45r,h46old,
    hb46,hb47,hb48,hb49,hb50,h46map,h47f,h47r,h48word,h48map,
    h49f,h49r,h50word,h50map⟩ := h4650
  have h46same : Q 46=
      N152CarrySeparation.NeutralRunInverse.aligned (9::W) 0 1++[14] := by
    simpa only [hUword] using h46
  have h47same : Q 47=phase46Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned (9::W) 0 1) := by
    simpa only [hUword] using h47
  have hnewRaw := phase46_phase48_nine_complete W
    (Q 46) (Q 47) (Q 48) (Q 49) (Q 50) (Q 51)
    hW hWne hWf hWr hw hb46 hb47 hb48 hb49 hb50
    h46same h47same h47f h48word h48map h49f h50word h50map
  have hThreeActual : ThreeSources (Q 43).tail.tail U := by
    simpa only [h43,List.tail_cons] using hThreeKeep
  have hnew : ThreeLaterTrace Q := ⟨U,W,h45,hUword,hThreeActual,hnewRaw⟩
  exact ⟨hprior.1,hprior.2.1,hprior.2.2.1,hprior.2.2.2.1,
    hprior.2.2.2.2.1,hprior.2.2.2.2.2.1,hprior.2.2.2.2.2.2,hnew⟩

#print axioms phase46_phase48_nine_complete
#print axioms returning_phase43_three_later
end PhaseFortyThreeThreeLater
end UniformCapLeftTailDynamics
