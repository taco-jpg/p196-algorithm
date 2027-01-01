import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwelveTwoSecondNineContinuation
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortySevenFollowingPorts
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyNineFiftyTwoHeadRows

/-! The surviving phase43 second7 arm keeps its actual phase44/46/48
words and the entire original physical producers. The later uniform
head filter is used only on the same Q49/50/51/52 words. Every carry is
the outlet of a named actual suffix; no row realization is asserted. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyHeadExclusion PhaseFortyOneFortyFiveComplete
open PhaseThirtyThreeTwelveFortyFiveHeads PhaseThirtyThreeTwelveCoupledTrace
open PhaseFortyThreeSixSources PhaseThirtyNineFiveSixSources
open PhaseFortySevenFollowingPorts PhaseFiftyHeadExclusion
open PhaseFortySixFiftyComplete PhaseFiftyOneFiftyThreeComplete
open PhaseFortyNineFiftyTwoHeadRows PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSevenLaterSources

def sevenFollowingResidual (M : List Nat) (c : Nat) : List Nat :=
  List.zipWith (·+·) (digits M 1++[8+exitCarry M 1])
    ((4+c+exitCarry M.reverse 0)::(digits M.reverse 0).reverse)

def sevenPhase46Residual (N : List Nat) (c q : Nat) : List Nat :=
  List.zipWith (·+·) (digits N 1++[4+exitCarry N 1])
    ((6+2*c+q+exitCarry N.reverse 1)::(digits N.reverse 1).reverse)

def sevenPhase48Residual (Y : List Nat) (b : Nat) : List Nat :=
  List.zipWith (·+·) (digits Y 1++[2+exitCarry Y 1])
    (((b+exitCarry Y.reverse 0)%10)::(digits Y.reverse 0).reverse)

private theorem phase44_seven_factor
    (M : List Nat) (c : Nat) (hc : c≤1)
    (hMr : exitCarry M.reverse 0≤1) :
    phase44AfterTwelve ((14+c)::M)=(8+c)::sevenFollowingResidual M c := by
  have hd : (14+c+1)/10=1 := by omega
  have hm : (14+c+1)%10=5+c := by omega
  have hrd : (14+c+exitCarry M.reverse 0)/10=1 := by omega
  have hrm : (14+c+exitCarry M.reverse 0)%10=4+c+exitCarry M.reverse 0 := by omega
  have hfirst : (5+c)+3=8+c := by omega
  have hhi := ffba_twelve_nine_nine_reverse_digits_cons (14+c) M 0
  unfold phase44AfterTwelve sevenFollowingResidual
  rw [hhi]
  simp only [digits,List.reverse_cons,exit_append,exitCarry,hd,hm,hrd,hrm,
    List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,hfirst]

abbrev SevenFollowingSources (K U : List Nat) : Prop :=
  SixTailSources K U ∧
  ∃ L M c W,
    K=7::L ∧ bounded L ∧ L≠[] ∧
    exitCarry L 0=0 ∧ exitCarry L.reverse 0=c ∧ c≤1 ∧
    M=N152CarrySeparation.NeutralRunInverse.aligned L 0 0 ∧ bounded M ∧ M≠[] ∧
    N152CarrySeparation.NeutralRunInverse.aligned K 0 0=(14+c)::M ∧
    U=(8+c)::W ∧ bounded W ∧ W≠[] ∧
    exitCarry W 0=1 ∧ exitCarry W.reverse 1≤1 ∧
    (c=1 → exitCarry W.reverse 1=0) ∧
    sevenFollowingResidual M c=W++[16] ∧
    M.length=W.length ∧ L.length=W.length

/-- The complete terminal16 equation and the old source record stay.
The U9 port follows from the actual whole-U reverse1 outlet zero. -/
theorem phase44_seven_tail_complete
    (K U : List Nat) (hk : K.headD 0=7)
    (hKf : exitCarry K 0=0) (hU : bounded U) (hUne : U≠[])
    (hUr : exitCarry U.reverse 1=0) (hUf : exitCarry U 0=1)
    (hAligned : bounded (N152CarrySeparation.NeutralRunInverse.aligned K 0 0))
    (hsource : SixTailSources K U) : SevenFollowingSources K U := by
  have hkeep := hsource
  obtain ⟨k,L,hKword,hL,hk7,hc,hc3,hc4,halign,hfirst,hmap⟩ := hsource
  have hkval : k=7 := by simpa only [hKword,List.headD_cons] using hk
  let c := exitCarry L.reverse 0
  let M := N152CarrySeparation.NeutralRunInverse.aligned L 0 0
  have hK7 : K=7::L := by simpa only [hkval] using hKword
  have hLf : exitCarry L 0=0 := by
    simpa only [hK7,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hKf
  have hMword : N152CarrySeparation.NeutralRunInverse.aligned K 0 0=
      (14+c)::M := by
    simpa only [hkval,Nat.reduceMul,c,M] using halign
  have hM : bounded M := by
    intro x hx
    apply hAligned x
    rw [hMword]
    exact List.mem_cons_of_mem (14+c) hx
  have hMr : exitCarry M.reverse 0≤1 := exit_bound M.reverse 0 (by decide)
    (fun x hx => hM x (List.mem_reverse.mp hx))
  have hfull : phase44AfterTwelve ((14+c)::M)=U++[16] := by
    simpa only [hMword] using hmap
  have hcons := (phase44_seven_factor M c hc hMr).symm.trans hfull
  cases U with
  | nil => exact False.elim (hUne rfl)
  | cons u W =>
    change (8+c)::sevenFollowingResidual M c=u::(W++[16]) at hcons
    have hu : u=8+c := (List.cons.inj hcons).1.symm
    have hres : sevenFollowingResidual M c=W++[16] := (List.cons.inj hcons).2
    have hW : bounded W := fun x hx => hU x (List.mem_cons_of_mem u hx)
    have hud : u/10=0 := Nat.div_eq_of_lt (by omega)
    have hWf : exitCarry W 0=1 := by
      simpa only [exitCarry,Nat.add_zero,hud] using hUf
    have hWne : W≠[] := by
      intro hw
      have hz : (0:Nat)=1 := by simpa only [hw,exitCarry] using hWf
      omega
    have hWr : exitCarry W.reverse 1≤1 := exit_bound W.reverse 1 (by decide)
      (fun x hx => hW x (List.mem_reverse.mp hx))
    have hW9 : c=1 → exitCarry W.reverse 1=0 := by
      intro hc1
      have hq : (u+exitCarry W.reverse 1)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hUr
      omega
    have hlenMW : M.length=W.length := by
      have hh := congrArg List.length hres
      simp [sevenFollowingResidual,digits_length] at hh
      omega
    have hMne : M≠[] := by
      intro hm
      apply hWne
      apply List.length_eq_zero_iff.mp
      simpa only [hm,List.length_nil] using hlenMW.symm
    have hlenLM : L.length=M.length := by
      simp [M,N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
    have hLne : L≠[] := by
      intro hl
      apply hMne
      apply List.length_eq_zero_iff.mp
      simpa only [hl,List.length_nil] using hlenLM.symm
    have hUshape : u::W=(8+c)::W := by rw [hu]
    exact ⟨hkeep,L,M,c,W,hK7,hL,hLne,hLf,rfl,hc,rfl,hM,hMne,
      hMword,hUshape,hW,hWne,hWf,hWr,hW9,hres,hlenMW,hlenLM.trans hlenMW⟩

private theorem seven_carry_bounds
    (c q : Nat) (hc : c≤1) (hq : q≤1) (hport : c=1 → q=0) :
    c+q≤1 ∧ 2*c+q≤2 := by
  by_cases hc0 : c=0
  · omega
  · have hc1 : c=1 := by omega
    have hq0 := hport hc1
    omega

private theorem phase46_seven_factor
    (N : List Nat) (c q : Nat)
    (hc : c≤1) (hq : q≤1) (hport : c=1 → q=0)
    (hNr : exitCarry N.reverse 1≤1) :
    phase46Prefix ((16+2*c+q)::N)=
      (14+2*c+q)::sevenPhase46Residual N c q := by
  have hbits := seven_carry_bounds c q hc hq hport
  have hd : (16+2*c+q+1)/10=1 := by omega
  have hm : (16+2*c+q+1)%10=7+2*c+q := by omega
  have hrd : (16+2*c+q+exitCarry N.reverse 1)/10=1 := by omega
  have hrm : (16+2*c+q+exitCarry N.reverse 1)%10=
      6+2*c+q+exitCarry N.reverse 1 := by omega
  have hfirst : (7+2*c+q)+7=14+2*c+q := by omega
  have hhi := ffba_twelve_nine_nine_reverse_digits_cons (16+2*c+q) N 1
  unfold phase46Prefix sevenPhase46Residual
  rw [hhi]
  simp only [digits,List.reverse_cons,exit_append,exitCarry,hd,hm,hrd,hrm,
    List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,hfirst]

abbrev SevenPhase46Sources (W V A : List Nat) (c q : Nat) : Prop :=
  ∃ N Z,
    N=N152CarrySeparation.NeutralRunInverse.aligned W 0 1 ∧
    bounded N ∧ N≠[] ∧ N.length=W.length ∧
    V=(16+2*c+q)::N ∧ A=(14+2*c+q)::Z ∧
    Z=sevenPhase46Residual N c q ∧ bounded Z ∧
    2≤Z.length ∧ Z.length=W.length+1 ∧ exitCarry Z 1=1

/-- The phase46 inner word retains its complete collar4+exit. The
physical Q46 terminal14 is retained separately. -/
theorem phase46_eight_nine_complete
    (W V A : List Nat) (c q : Nat)
    (hW : bounded W) (hWne : W≠[])
    (hWr : exitCarry W.reverse 1=q)
    (hc : c≤1) (hq : q≤1) (hport : c=1 → q=0)
    (hV : bounded V) (hA : bounded A)
    (hVword : V=N152CarrySeparation.NeutralRunInverse.aligned ((8+c)::W) 0 1)
    (hAword : A=phase46Prefix V) (hAf : exitCarry A 1=1) :
    SevenPhase46Sources W V A c q := by
  have hbits := seven_carry_bounds c q hc hq hport
  let N := N152CarrySeparation.NeutralRunInverse.aligned W 0 1
  have hum : (8+c)%10=8+c := Nat.mod_eq_of_lt (by omega)
  have hud : (8+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have huqm : (8+c+q)%10=8+c+q := Nat.mod_eq_of_lt (by omega)
  have hsum : (8+c)+(8+c+q)=16+2*c+q := by omega
  have hVshape : V=(16+2*c+q)::N := by
    simpa only [Nat.add_zero,hWr,hum,hud,huqm,hsum,N] using
      hVword.trans (aligned_cons (8+c) W 0 1)
  have hN : bounded N := by
    intro x hx
    apply hV x
    rw [hVshape]
    exact List.mem_cons_of_mem (16+2*c+q) hx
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
    have hh := hNlen
    simp only [hn,List.length_nil] at hh
    omega
  have hNr : exitCarry N.reverse 1≤1 := exit_bound N.reverse 1 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  let Z := sevenPhase46Residual N c q
  have hAshape : A=(14+2*c+q)::Z :=
    hAword.trans ((congrArg phase46Prefix hVshape).trans
      (phase46_seven_factor N c q hc hq hport hNr))
  have hZ : bounded Z := by
    intro x hx
    apply hA x
    rw [hAshape]
    exact List.mem_cons_of_mem (14+2*c+q) hx
  have hZlen : Z.length=N.length+1 := by
    simp [Z,sevenPhase46Residual,digits_length]
  have hZlenW : Z.length=W.length+1 := by omega
  have hZtwo : 2≤Z.length := by omega
  have had : (14+2*c+q+1)/10=1 := by omega
  have hZf : exitCarry Z 1=1 := by
    simpa only [hAshape,exitCarry,had] using hAf
  exact ⟨N,Z,rfl,hN,hNne,hNlen,hVshape,hAshape,rfl,hZ,hZtwo,hZlenW,hZf⟩

def SevenLaterRows (c q r a b v z k : Nat) : Prop :=
  (c=0 ∧ q=0 ∧ r=0 ∧ a=14 ∧ b=9 ∧ v=1 ∧ z=2 ∧ k=1) ∨
  (c=0 ∧ q=1 ∧ r=1 ∧ a=15 ∧ b=12 ∧ z=5 ∧ k=0) ∨
  (c=1 ∧ q=0 ∧ r=1 ∧ a=16 ∧ b=14 ∧ z=7 ∧ k=0)

private theorem seven_later_scalar
    (c q r v z k : Nat)
    (hc : c≤1) (hq : q≤1) (hr : r≤1) (hv : v≤1)
    (hport : c=1 → q=0)
    (hz : z=(10+4*c+2*q+r)%10+1+(9+4*c+2*q+r+v)/10)
    (hfilter : (z=0 ∧ k=1) ∨ (z=2 ∧ k=1) ∨
      (z=5 ∧ k=0) ∨ (z=7 ∧ k=0)) :
    SevenLaterRows c q r (14+2*c+q) (9+4*c+2*q+r) v z k := by
  have hbits := seven_carry_bounds c q hc hq hport
  have hchoices : (c=0 ∧ q=0) ∨ (c=0 ∧ q=1) ∨ (c=1 ∧ q=0) := by omega
  have hrbits : r=0 ∨ r=1 := by omega
  have hvbits : v=0 ∨ v=1 := by omega
  rcases hchoices with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals
    rcases hrbits with rfl|rfl
    all_goals
      rcases hvbits with rfl|rfl
      all_goals
        rcases hfilter with ⟨hz0,hk⟩|⟨hz2,hk⟩|⟨hz5,hk⟩|⟨hz7,hk⟩
        all_goals simp_all [SevenLaterRows]

private theorem phase48_seven_factor
    (Y : List Nat) (b : Nat) (hblo : 9≤b) (hbhi : b≤14) :
    phase48Prefix (b::Y)=
      ((b+1)%10+1+(b+exitCarry Y.reverse 0)/10)::sevenPhase48Residual Y b := by
  have hd : (b+1)/10=1 := by omega
  have hhi := ffba_twelve_nine_nine_reverse_digits_cons b Y 0
  unfold phase48Prefix sevenPhase48Residual
  rw [hhi]
  simp only [digits,List.reverse_cons,exit_append,exitCarry,hd,
    List.cons_append,List.zipWith_cons_cons,Nat.add_assoc]

abbrev SevenPhase48Sources (Z D E : List Nat) (c q : Nat) : Prop :=
  D=N152CarrySeparation.NeutralRunInverse.aligned ((14+2*c+q)::Z) 1 1 ∧
  phase48Prefix D=E++[4] ∧
  ∃ r b z Y H,
    r=exitCarry Z.reverse 1 ∧ r≤1 ∧
    b=9+4*c+2*q+r ∧ 9≤b ∧ b≤14 ∧
    Y=N152CarrySeparation.NeutralRunInverse.aligned Z 1 1 ∧
    bounded Y ∧ Y.length=Z.length ∧ D=b::Y ∧ E=z::H ∧
    bounded H ∧ 2≤H.length ∧ H.length=Z.length ∧
    exitCarry H 0=0 ∧ exitCarry H.reverse 0≤1 ∧
    sevenPhase48Residual Y b=H++[4] ∧
    SevenLaterRows c q r (14+2*c+q) b (exitCarry Y.reverse 0)
      z (exitCarry H.reverse 0)

/-- The uniform filter is used on this same E and its literal tail.
The complete terminal4 equation precedes every target-head extraction.
Both the aligned tail and the residual use their actual inlet1. -/
theorem phase48_eight_nine_actual_rows
    (Z D E : List Nat) (c q b50 c51 k51 e52 : Nat)
    (hZ : bounded Z) (hZtwo : 2≤Z.length)
    (hc : c≤1) (hq : q≤1) (hport : c=1 → q=0)
    (hD : bounded D) (hE : bounded E)
    (hDword : D=N152CarrySeparation.NeutralRunInverse.aligned
      ((14+2*c+q)::Z) 1 1)
    (hmap : phase48Prefix D=E++[4]) (hEf : exitCarry E 1=0)
    (hglobal : FortyNineFiftyTwoRows (E.headD 0)
      (exitCarry E.tail.reverse 0) b50 c51 k51 e52) :
    SevenPhase48Sources Z D E c q := by
  have hbits := seven_carry_bounds c q hc hq hport
  let r := exitCarry Z.reverse 1
  have hr : r≤1 := exit_bound Z.reverse 1 (by decide)
    (fun x hx => hZ x (List.mem_reverse.mp hx))
  let b := 9+4*c+2*q+r
  let Y := N152CarrySeparation.NeutralRunInverse.aligned Z 1 1
  have hblo : 9≤b := by dsimp [b]; omega
  have hbhi : b≤14 := by dsimp [b]; omega
  have had : (14+2*c+q+1)/10=1 := by omega
  have ham : (14+2*c+q+1)%10=5+2*c+q := by omega
  have harm : (14+2*c+q+r)%10=4+2*c+q+r := by omega
  have hsum : (5+2*c+q)+(4+2*c+q+r)=b := by dsimp [b]; omega
  have hDshape : D=b::Y := by
    have hh := hDword.trans (aligned_cons (14+2*c+q) Z 1 1)
    change D=((14+2*c+q+1)%10+(14+2*c+q+r)%10)::
      N152CarrySeparation.NeutralRunInverse.aligned Z ((14+2*c+q+1)/10) 1 at hh
    simpa only [had,ham,harm,hsum,Y] using hh
  have hY : bounded Y := by
    intro x hx
    apply hD x
    rw [hDshape]
    exact List.mem_cons_of_mem b hx
  have hYlen : Y.length=Z.length := by
    simp [Y,N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
  have hYr : exitCarry Y.reverse 0≤1 := exit_bound Y.reverse 0 (by decide)
    (fun x hx => hY x (List.mem_reverse.mp hx))
  have hm : phase48Prefix (b::Y)=E++[4] := by
    simpa only [hDshape] using hmap
  have hcons := (phase48_seven_factor Y b hblo hbhi).symm.trans hm
  cases E with
  | nil =>
    have hbad : (1:Nat)=0 := hEf
    exact False.elim (by omega)
  | cons z H =>
    change ((b+1)%10+1+(b+exitCarry Y.reverse 0)/10)::
      sevenPhase48Residual Y b=z::(H++[4]) at hcons
    have hz : z=(b+1)%10+1+(b+exitCarry Y.reverse 0)/10 :=
      (List.cons.inj hcons).1.symm
    have hres : sevenPhase48Residual Y b=H++[4] := (List.cons.inj hcons).2
    have hH : bounded H := fun x hx => hE x (List.mem_cons_of_mem z hx)
    have hHlenY : H.length=Y.length := by
      have hh := congrArg List.length hres
      simp [sevenPhase48Residual,digits_length] at hh
      omega
    have hHlen : H.length=Z.length := hHlenY.trans hYlen
    have hHtwo : 2≤H.length := by omega
    have hHr : exitCarry H.reverse 0≤1 := exit_bound H.reverse 0 (by decide)
      (fun x hx => hH x (List.mem_reverse.mp hx))
    have hfilter : (z=0 ∧ exitCarry H.reverse 0=1) ∨
        (z=2 ∧ exitCarry H.reverse 0=1) ∨
        (z=5 ∧ exitCarry H.reverse 0=0) ∨
        (z=7 ∧ exitCarry H.reverse 0=0) := by
      rcases hglobal with ⟨hz0,hk,_,_,_,_⟩|⟨hz2,hk,_,_,_,_⟩|
        ⟨hz5,hk,_,_,_,_⟩|⟨hz7,hk,_,_,_,_⟩
      · exact Or.inl ⟨hz0,hk⟩
      · exact Or.inr (Or.inl ⟨hz2,hk⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hz5,hk⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hz7,hk⟩))
    have hzlinear : z=(10+4*c+2*q+r)%10+1+
        (9+4*c+2*q+r+exitCarry Y.reverse 0)/10 := by
      have hb1 : b+1=10+4*c+2*q+r := by dsimp [b]; omega
      have hh := hz
      rw [hb1] at hh
      simpa only [b] using hh
    have hrows := seven_later_scalar c q r (exitCarry Y.reverse 0)
      z (exitCarry H.reverse 0) hc hq hr hYr hport hzlinear hfilter
    have hzhi : z≤7 := by
      rcases hfilter with ⟨hz0,_⟩|⟨hz2,_⟩|⟨hz5,_⟩|⟨hz7,_⟩ <;> omega
    have hzd : (z+1)/10=0 := Nat.div_eq_of_lt (by omega)
    have hHf : exitCarry H 0=0 := by
      simpa only [exitCarry,hzd] using hEf
    exact ⟨hDword,hmap,r,b,z,Y,H,rfl,hr,rfl,hblo,hbhi,rfl,hY,hYlen,
      hDshape,rfl,hH,hHtwo,hHlen,hHf,hHr,hres,hrows⟩

private theorem actual_seven_row
    (p t y u k : Nat) (hrows : FiveSixSecondRows p t y u k) (hk : k=7) :
    p=6 ∧ t=1 ∧ y=7 ∧ u=0 := by
  rcases hrows with
    ⟨hp,ht,hy,hu,hkrow⟩|⟨hp,ht,hy,hu,hkrow⟩|⟨hp,ht,hy,hu,hkrow⟩|
    ⟨hp,ht,hy,hu,hkrow⟩|⟨hp,ht,hy,hu,hkrow⟩|⟨hp,ht,hy,hu,hkrow⟩
  all_goals omega

abbrev SevenActualTrace (Q : Nat → List Nat) : Prop :=
  (Q 39).tail.headD 0=6 ∧ exitCarry (Q 39).tail.tail.reverse 1=1 ∧
  (Q 41).tail.headD 0=7 ∧ exitCarry (Q 41).tail.tail.reverse 1=0 ∧
  ∃ L U W V c,
    Q 43=6::7::L ∧ bounded L ∧ L≠[] ∧
    c=exitCarry L.reverse 0 ∧ c≤1 ∧
    Q 44=12::N152CarrySeparation.NeutralRunInverse.aligned (7::L) 0 0 ∧
    Q 45=8::U ∧ bounded U ∧ U≠[] ∧
    exitCarry U 0=1 ∧ exitCarry U.reverse 1=0 ∧ U=(8+c)::W ∧
    bounded W ∧ W≠[] ∧ exitCarry W 0=1 ∧
    exitCarry W.reverse 1≤1 ∧ (c=1 → exitCarry W.reverse 1=0) ∧
    V=N152CarrySeparation.NeutralRunInverse.aligned U 0 1 ∧ bounded V ∧
    Q 46=V++[14] ∧ phase46Prefix (Q 46)=(Q 47)++[10] ∧
    Q 47=phase46Prefix V ∧
    Q 48=N152CarrySeparation.NeutralRunInverse.aligned (Q 47) 1 1 ∧
    phase48Prefix (Q 48)=(Q 49)++[4] ∧
    SevenFollowingSources (7::L) U ∧
    SevenPhase46Sources W V (Q 47) c (exitCarry W.reverse 1) ∧
    SevenPhase48Sources (Q 47).tail (Q 48) (Q 49) c (exitCarry W.reverse 1) ∧
    SevenLaterRows c (exitCarry W.reverse 1)
      (exitCarry (Q 47).tail.reverse 1) ((Q 47).headD 0)
      ((Q 48).headD 0) (exitCarry (Q 48).tail.reverse 0)
      ((Q 49).headD 0) (exitCarry (Q 49).tail.reverse 0)

abbrev SevenContinuationTrace (Q : Nat → List Nat) : Prop :=
  Head12CompleteTrace Q ∧ FortyThreeSixSourceTrace Q ∧
    FiveSixSecondRows ((Q 39).tail.headD 0)
      (exitCarry (Q 39).tail.tail.reverse 1)
      ((Q 41).tail.headD 0) (exitCarry (Q 41).tail.tail.reverse 1)
      ((Q 43).tail.headD 0) ∧
    FiftyHeadTrace Q ∧ FortySevenPortTrace Q ∧
    FiftyOneFiftyThreeTrace Q ∧ FortyNineFiftyTwoTrace Q ∧ SevenActualTrace Q

/-- Keep the entire earlier producer, both full uniform traces, and the
literal Q46 terminal14/Q47 inner map/Q48 terminal4 equations. -/
theorem returning_phase43_seven_later_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) :
    SevenContinuationTrace Q := by
  have hprior := returning_phase39_five_six_second_sources Q h hsix hp
  have hkeep := hprior.1
  have h43Saved := hprior.2.1
  have hrowsSaved := hprior.2.2
  have hselected := actual_seven_row ((Q 39).tail.headD 0)
    (exitCarry (Q 39).tail.tail.reverse 1)
    ((Q 41).tail.headD 0) (exitCarry (Q 41).tail.tail.reverse 1)
    ((Q 43).tail.headD 0) hrowsSaved hk7
  have hports := returning_phase47_following_ports Q h
  have h50Saved := hports.2.1
  have hPortSaved := hports.2.2
  have hUniform := returning_phase49_fiftytwo_head_rows Q h
  have hlate : TwelveLateTrace Q := hkeep.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_,hrowsLate,_,_,_,_,h43word,h44word,_⟩ := hlate
  have h4145 := hkeep.2.2.2.2.1
  obtain ⟨hEdges,U0,hb42,hb43,hb44,hb45,h41f,h42word,hmap42,
    h43f,h43r,h44aligned,h44map,h45map,h45word0,hU0,hU0ne,hU0r,
    h45r,h46word0⟩ := h4145
  have hmaps : FortySixFiftyTrace Q := hkeep.2.2.2.2.2.1
  obtain ⟨hEdges46,U2,h45two,hU2,hU2ne,hU2r,h45r2,h46two,
    hb46,hb47,hb48,hb49,hb50,h46map,h47f,h47r,h48word,h48map,
    h49f,h49r,h50word,h50map⟩ := hmaps
  obtain ⟨hKf,U,h45,hU,hUne,hUr,hsource⟩ := h43Saved
  obtain ⟨h47a,h47b,h47c,U1,h45one,hU1,hU1ne,hU1r,hU1f,
    h46one,h47one,hU1zero,hU1three,hU1four,hU1five,hU1seven⟩ := hPortSaved
  have hUsame : U=U1 := (List.cons.inj (h45.symm.trans h45one)).2
  have hUf : exitCarry U 0=1 := by simpa only [hUsame] using hU1f
  have hAligned : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 43).tail 0 0) := by
    intro x hx
    apply hb44 x
    rw [h44word]
    exact List.mem_cons_of_mem 12 hx
  have hFollowing := phase44_seven_tail_complete (Q 43).tail U hk7
    hKf hU hUne hUr hUf hAligned hsource
  have hFollowingSaved := hFollowing
  obtain ⟨hSixSource,L,M,c,W,hK7,hL,hLne,hLf,hcdef,hc,hMdef,hM,hMne,
    hMword,hUshape,hW,hWne,hWf,hWr,hW9,hres44,hlenMW,hlenLW⟩ := hFollowing
  have hQ43 : Q 43=6::7::L :=
    h43word.trans (congrArg (fun X : List Nat => 6::X) hK7)
  have hQ44 : Q 44=12::
      N152CarrySeparation.NeutralRunInverse.aligned (7::L) 0 0 := by
    simpa only [hK7] using h44word
  have hFollowingActual : SevenFollowingSources (7::L) U := by
    simpa only [hK7] using hFollowingSaved
  let V := N152CarrySeparation.NeutralRunInverse.aligned U 0 1
  have hQ46 : Q 46=V++[14] := by
    simpa only [hUsame,V] using h46one
  have hV : bounded V := by
    intro x hx
    apply hb46 x
    rw [hQ46]
    exact List.mem_append.mpr (Or.inl hx)
  have hQ47 : Q 47=phase46Prefix V := by
    simpa only [hUsame,V] using h47one
  have hVword : V=N152CarrySeparation.NeutralRunInverse.aligned ((8+c)::W) 0 1 := by
    simpa only [V,hUshape]
  have h46raw := phase46_eight_nine_complete W V (Q 47) c
    (exitCarry W.reverse 1) hW hWne rfl hc hWr hW9 hV hb47 hVword hQ47 h47f
  have h46Saved := h46raw
  obtain ⟨N,Z,hNdef,hN,hNne,hNlen,hVshape,hQ47shape,hZdef,hZ,
    hZtwo,hZlen,hZf⟩ := h46raw
  have hDword : Q 48=N152CarrySeparation.NeutralRunInverse.aligned
      ((14+2*c+exitCarry W.reverse 1)::Z) 1 1 := by
    simpa only [hQ47shape] using h48word
  have h48raw := phase48_eight_nine_actual_rows Z (Q 48) (Q 49) c
    (exitCarry W.reverse 1) ((Q 50).headD 0) ((Q 51).headD 0)
    (exitCarry (Q 51).tail.reverse 1) ((Q 52).headD 0)
    hZ hZtwo hc hWr hW9 hb48 hb49 hDword h48map h49f hUniform.2.2.2.2
  have hQ47tail : (Q 47).tail=Z := by
    simpa only [List.tail_cons] using congrArg List.tail hQ47shape
  have h48Actual : SevenPhase48Sources (Q 47).tail (Q 48) (Q 49)
      c (exitCarry W.reverse 1) := by
    simpa only [hQ47tail] using h48raw

  obtain ⟨h48D,h48Map,r,b,z,Y,H,hrdef,hr,hbdef,hblo,hbhi,hYdef,hY,hYlen,
    hQ48shape,hQ49shape,hH,hHtwo,hHlen,hHf,hHr,hres48,hrows⟩ := h48raw
  have hactualRows : SevenLaterRows c (exitCarry W.reverse 1)
      (exitCarry (Q 47).tail.reverse 1) ((Q 47).headD 0)
      ((Q 48).headD 0) (exitCarry (Q 48).tail.reverse 0)
      ((Q 49).headD 0) (exitCarry (Q 49).tail.reverse 0) := by
    have hh := hrows
    rw [hrdef] at hh
    simpa only [hQ47shape,hQ48shape,hQ49shape,List.headD_cons,List.tail_cons] using hh
  have hnew : SevenActualTrace Q :=
    ⟨hselected.1,hselected.2.1,hselected.2.2.1,hselected.2.2.2,
      L,U,W,V,c,hQ43,hL,hLne,hcdef.symm,hc,hQ44,h45,hU,hUne,hUf,hUr,
      hUshape,hW,hWne,hWf,hWr,hW9,rfl,hV,hQ46,h46map,hQ47,h48word,h48map,
      hFollowingActual,h46Saved,h48Actual,hactualRows⟩
  exact ⟨hkeep,hprior.2.1,hrowsSaved,h50Saved,hports.2.2,
    hUniform.2.2.1,hUniform.2.2.2,hnew⟩

/-- The original terminal2/phase33-second9 interface is retained, with
the K7 premise explicit. This is a necessary-row statement only. -/
theorem returning_phase12_two_second9_seven_later_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7) :
    SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q := by
  have hkeep := returning_phase12_two_second9_complete_continuation Q h P hrow12 h9
  have hsix : (Q 37).tail.headD 0=6 := hkeep.1.2.1.2.2.1
  have hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6 := hkeep.2.2.2.2.1
  exact ⟨hkeep,returning_phase43_seven_later_sources Q h hsix hp hk7⟩

#print axioms phase44_seven_tail_complete
#print axioms phase46_eight_nine_complete
#print axioms phase48_eight_nine_actual_rows
#print axioms returning_phase43_seven_later_sources
#print axioms returning_phase12_two_second9_seven_later_sources
end PhaseFortyThreeSevenLaterSources
end UniformCapLeftTailDynamics
