import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSixLaterHeads

/-! A same-word refinement of the remaining K6 high-following row.
The full earlier and later terminal equations are retained. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSixFollowingSources PhaseFortyThreeSixLaterHeads
open PhaseThirtyNineFiveSixSources PhaseFortyThreeSixSources
open PhaseThirtyThreeTwelveCoupledTrace PhaseFortySevenFollowingPorts
open PhaseFiftyHeadExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSixTenHead

private theorem ten_head_reverse_one (L : List Nat) (hL : bounded L)
    (hl : L.headD 0=10) : exitCarry L.reverse 0=1 := by
  cases L with
  | nil => exact False.elim ((by decide : (0:Nat)≠10) hl)
  | cons l P =>
    have hl10 : l=10 := hl
    subst l
    have hP : bounded P := by
      intro x hx
      exact hL x (List.mem_cons_of_mem 10 hx)
    have hr : exitCarry P.reverse 0≤1 := exit_bound P.reverse 0 (by decide)
      (fun x hx => hP x (List.mem_reverse.mp hx))
    have hq : (10+exitCarry P.reverse 0)/10=1 := by omega
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq

private theorem ten_high_scalar
    (e t u k z : Nat) (he : e≤1) (ht : t≤1) (hu : u≤1) (hk : k≤1)
    (hz : z=(2*(e+4)+t+1)%10+4+(2*(e+4)+t+u)/10)
    (hout : (z+k)/10=1) : z=13 := by
  have heb : e=0 ∨ e=1 := by omega
  have htb : t=0 ∨ t=1 := by omega
  rcases heb with rfl | rfl
  all_goals
    rcases htb with rfl | rfl
    all_goals
      simp only [Nat.reduceMul,Nat.reduceAdd,Nat.reduceMod] at hz
      omega

/-- The complete phase44 residual of the same L.head10 word, followed
by the actual phase46 residual, forces head13 when the latter reverse1
outlet is high. Both source suffixes may have empty tails. -/
theorem phase44_phase46_ten_high_source
    (L M W N Z : List Nat)
    (hL : bounded L) (hM : bounded M) (hW : bounded W)
    (hN : bounded N) (hZ : bounded Z)
    (hl : L.headD 0=10) (hWne : W≠[]) (hZtwo : 2≤Z.length)
    (hMword : M=N152CarrySeparation.NeutralRunInverse.aligned L 0 0)
    (h44 : sixFollowingResidual M 1=W++[16])
    (hNword : N=N152CarrySeparation.NeutralRunInverse.aligned W 0 1)
    (h46 : Z=sixPhase46Residual N 1 0)
    (hZr : exitCarry Z.reverse 1=1) : Z.headD 0=13 := by
  cases L with
  | nil => exact False.elim ((by decide : (0:Nat)≠10) hl)
  | cons l P =>
    have hl10 : l=10 := hl
    subst l
    have hP : bounded P := by
      intro x hx
      exact hL x (List.mem_cons_of_mem 10 hx)
    let e := exitCarry P.reverse 0
    have he : e≤1 := exit_bound P.reverse 0 (by decide)
      (fun x hx => hP x (List.mem_reverse.mp hx))
    have hem : (10+e)%10=e := by omega
    let P0 := N152CarrySeparation.NeutralRunInverse.aligned P 1 0
    have hMshape : M=e::P0 := by
      have hstep := hMword.trans (aligned_cons 10 P 0 0)
      change M=(10%10+(10+e)%10)::P0 at hstep
      simpa only [Nat.reduceMod,hem,Nat.zero_add] using hstep
    have hP0 : bounded P0 := by
      intro x hx
      apply hM x
      rw [hMshape]
      exact List.mem_cons_of_mem e hx
    have hP0r : exitCarry P0.reverse 0≤1 := exit_bound P0.reverse 0 (by decide)
      (fun x hx => hP0 x (List.mem_reverse.mp hx))
    have hMq : (e+exitCarry P0.reverse 0)/10=0 :=
      Nat.div_eq_of_lt (by omega)
    have hMr : exitCarry M.reverse 0=0 := by
      simpa only [hMshape,List.reverse_cons,exit_append,exitCarry] using hMq
    have hemod : (e+1)%10=e+1 := Nat.mod_eq_of_lt (by omega)
    cases W with
    | nil => exact False.elim (hWne rfl)
    | cons w R =>
      have hh := congrArg (fun X : List Nat => X.headD 0) h44
      simp only [sixFollowingResidual,hMr] at hh
      have hw : w=e+4 := by
        simpa only [hMshape,digits,hemod,Nat.add_zero,Nat.add_assoc,
          Nat.reduceAdd,List.cons_append,List.zipWith_cons_cons,
          List.headD_cons] using hh.symm
      have hR : bounded R := by
        intro x hx
        exact hW x (List.mem_cons_of_mem w hx)
      let t := exitCarry R.reverse 1
      have ht : t≤1 := exit_bound R.reverse 1 (by decide)
        (fun x hx => hR x (List.mem_reverse.mp hx))
      have hwq : w/10=0 := Nat.div_eq_of_lt (by omega)
      have hwm : w%10=w := Nat.mod_eq_of_lt (by omega)
      have hwtm : (w+t)%10=w+t := Nat.mod_eq_of_lt (by omega)
      have hsum : w+(w+t)=2*w+t := by omega
      let R1 := N152CarrySeparation.NeutralRunInverse.aligned R 0 1
      have hNshape : N=(2*w+t)::R1 := by
        have hstep := hNword.trans (aligned_cons w R 0 1)
        change N=(w%10+(w+t)%10)::
          N152CarrySeparation.NeutralRunInverse.aligned R (w/10) 1 at hstep
        simpa only [hwm,hwq,hwtm,hsum] using hstep
      have hR1 : bounded R1 := by
        intro x hx
        apply hN x
        rw [hNshape]
        exact List.mem_cons_of_mem (2*w+t) hx
      let u := exitCarry R1.reverse 1
      have hu : u≤1 := exit_bound R1.reverse 1 (by decide)
        (fun x hx => hR1 x (List.mem_reverse.mp hx))
      have hNr : exitCarry N.reverse 1=(2*w+t+u)/10 := by
        simp only [hNshape,List.reverse_cons,exit_append,exitCarry,u]
      have hhZ := congrArg (fun X : List Nat => X.headD 0) h46
      simp only [sixPhase46Residual,hNr] at hhZ
      have hZhead : Z.headD 0=(2*w+t+1)%10+4+(2*w+t+u)/10 := by
        simpa only [hNshape,digits,List.cons_append,List.zipWith_cons_cons,
          List.headD_cons,Nat.reduceMul,Nat.reduceAdd,Nat.add_zero,
          Nat.add_assoc] using hhZ
      cases Z with
      | nil =>
        have hbad : 2≤(0:Nat) := hZtwo
        exact False.elim (by omega)
      | cons z R2 =>
        have hR2 : bounded R2 := by
          intro x hx
          exact hZ x (List.mem_cons_of_mem z hx)
        let k := exitCarry R2.reverse 1
        have hk : k≤1 := exit_bound R2.reverse 1 (by decide)
          (fun x hx => hR2 x (List.mem_reverse.mp hx))
        have hout : (z+k)/10=1 := by
          simpa only [List.reverse_cons,exit_append,exitCarry,k] using hZr
        have hz : z=(2*(e+4)+t+1)%10+4+(2*(e+4)+t+u)/10 := by
          simpa only [hw,List.headD_cons] using hZhead
        exact ten_high_scalar e t u k z he ht hu hk hz hout

/-- A genuine high source head13 cannot meet the actual head8 target
following-port condition. The entire terminal4 equation is used before
extracting the nonempty target head. -/
theorem phase48_six_thirteen_reverse_contradiction
    (Z Y T : List Nat) (hZ : bounded Z) (hz : Z.headD 0=13)
    (hYword : Y=N152CarrySeparation.NeutralRunInverse.aligned Z 1 1)
    (hmap : sixPhase48Residual Y 6=T++[4])
    (hTtwo : 2≤T.length) (hTr : exitCarry T.reverse 0=0) : False := by
  cases Z with
  | nil => exact (by decide : (0:Nat)≠13) hz
  | cons z R =>
    have hz13 : z=13 := hz
    subst z
    have hR : bounded R := by
      intro x hx
      exact hZ x (List.mem_cons_of_mem 13 hx)
    let r := exitCarry R.reverse 1
    have hr : r≤1 := exit_bound R.reverse 1 (by decide)
      (fun x hx => hR x (List.mem_reverse.mp hx))
    have hrmod : (13+r)%10=3+r := by omega
    have hsum : 4+(3+r)=7+r := by omega
    let R1 := N152CarrySeparation.NeutralRunInverse.aligned R 1 1
    have hYshape : Y=(7+r)::R1 := by
      have hstep := hYword.trans (aligned_cons 13 R 1 1)
      change Y=((13+1)%10+(13+r)%10)::R1 at hstep
      simpa only [Nat.reduceAdd,Nat.reduceMod,hrmod,hsum] using hstep
    have hym : (7+r)%10=7+r := Nat.mod_eq_of_lt (by omega)
    cases T with
    | nil =>
      have hbad : 2≤(0:Nat) := hTtwo
      omega
    | cons t O =>
      have hh := congrArg (fun X : List Nat => X.headD 0) hmap
      simp only [sixPhase48Residual] at hh
      have ht : t=(7+r)+6+exitCarry Y.reverse 0 := by
        simpa only [hYshape,digits,Nat.add_zero,hym,Nat.add_assoc,
          List.cons_append,List.zipWith_cons_cons,List.headD_cons] using hh.symm
      have hq : (t+exitCarry O.reverse 0)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hTr
      omega

private theorem high_zero_row_head
    (c q r a b z k : Nat) (hc : c=1) (hr : r=0)
    (hrows : SixLaterFiveRows c q r a b z k) : z=7 := by
  rcases hrows with
    ⟨hc0,_,_,_,_,_⟩|⟨hc0,_,_,_,_,_⟩|⟨hc0,_,_,_,_,_⟩|
    ⟨_,_,_,_,_,hz⟩|⟨_,_,hr1,_,_,_,_⟩
  all_goals omega

/-- In the same original K6 trace, L.head10 forces the low Q47 following
carry and the actual Q49 head7. Every predicate of the five-row producer
is retained literally. -/
theorem returning_phase43_six_ten_head_seven
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk6 : (Q 43).tail.headD 0=6)
    (hl10 : (Q 43).tail.tail.headD 0=10) :
    Head12CompleteTrace Q ∧ FortyThreeSixSourceTrace Q ∧
      FiveSixSecondRows ((Q 39).tail.headD 0)
        (exitCarry (Q 39).tail.tail.reverse 1)
        ((Q 41).tail.headD 0) (exitCarry (Q 41).tail.tail.reverse 1)
        ((Q 43).tail.headD 0) ∧
      FiftyHeadTrace Q ∧ FortySevenPortTrace Q ∧ SixActualTrace Q ∧
      SixLaterActualTrace Q ∧ (Q 49).headD 0≠4 ∧
      exitCarry (Q 47).tail.reverse 1=0 ∧ (Q 49).headD 0=7 := by
  have hprior := returning_phase43_six_later_heads Q h hsix hp hk6
  have h50 := hprior.2.2.2.1
  have hActual := hprior.2.2.2.2.2.2.1
  obtain ⟨L,U,W,c,q,V,h43,hcdef,hc,hFollowing,hUword,h45,
    hW,hWne,hWf,hqdef,hq,hcd,hVword,hV,h46word,h47word,
    h46,h48,hfive⟩ := hActual
  have hL10 : L.headD 0=10 := by
    simpa only [h43,List.tail_cons] using hl10
  obtain ⟨L1,M,c1,W1,hKword,hL,hLne,hLf,hc1def,hc1bound,
    hMword,hM,hMne,hAligned,hUinner,hW1,hW1ne,hW1f,hW1r,
    hW1zero,hres44,hMW,hLW⟩ := hFollowing
  have hLsame : L1=L := (List.cons.inj hKword).2.symm
  subst L1
  have hcsame : c1=c := hc1def.symm.trans hcdef.symm
  rw [hcsame] at hUinner hres44
  have hWsame : W1=W := (List.cons.inj (hUinner.symm.trans hUword)).2
  subst W1
  have hcOne : c=1 := hcdef.trans (ten_head_reverse_one L hL hL10)
  have hqZero : q=0 := hcd hcOne
  obtain ⟨N,Z,hNword,hN,hNne,hVshape,hAshape,hZword,hZ,hZtwo,
    hZlen,hZf⟩ := h46
  have hAtail : (Q 47).tail=Z := by
    simpa only [List.tail_cons] using congrArg List.tail hAshape
  obtain ⟨g,b,Y,T,hgdef,hg,hbdef,hb,hYdef,hY,hYlen,hDshape,hEshape,
    hT,hTtwo,hTlen,hTf,hTr,hres48,hrows⟩ := h48
  have hzero : exitCarry (Q 47).tail.reverse 1=0 := by
    by_cases hgZero : g=0
    · exact hgdef.symm.trans hgZero
    · have hgOne : g=1 := by omega
      have hZhigh : exitCarry Z.reverse 1=1 := by
        simpa only [hAtail] using hgdef.symm.trans hgOne
      have h44one : sixFollowingResidual M 1=W++[16] := by
        simpa only [hcOne] using hres44
      have h46one : Z=sixPhase46Residual N 1 0 := by
        simpa only [hcOne,hqZero] using hZword
      have hz13 := phase44_phase46_ten_high_source L M W N Z
        hL hM hW hN hZ hL10 hWne hZtwo hMword h44one hNword h46one hZhigh
      have hb6 : b=6 := by
        simpa only [hcOne,hqZero,hgOne,Nat.reduceMul,Nat.reduceAdd] using hbdef
      have hYactual : Y=N152CarrySeparation.NeutralRunInverse.aligned Z 1 1 := by
        simpa only [hAtail] using hYdef
      have hmap6 : sixPhase48Residual Y 6=T++[4] := by
        simpa only [hb6] using hres48
      have hhead8 : (Q 49).headD 0=8 := by
        simp only [hEshape,hb6,List.headD_cons,Nat.reduceAdd]
      have hTzero : exitCarry T.reverse 0=0 := by
        simpa only [hEshape,List.tail_cons] using h50.2.2.2.2.2.2 hhead8
      exact False.elim (phase48_six_thirteen_reverse_contradiction
        Z Y T hZ hz13 hYactual hmap6 hTtwo hTzero)
  have hseven := high_zero_row_head c q (exitCarry (Q 47).tail.reverse 1)
    ((Q 47).headD 0) ((Q 48).headD 0) ((Q 49).headD 0)
    (exitCarry (Q 49).tail.reverse 0) hcOne hzero hfive
  exact ⟨hprior.1,hprior.2.1,hprior.2.2.1,hprior.2.2.2.1,
    hprior.2.2.2.2.1,hprior.2.2.2.2.2.1,hprior.2.2.2.2.2.2.1,
    hprior.2.2.2.2.2.2.2,hzero,hseven⟩

#print axioms phase44_phase46_ten_high_source
#print axioms phase48_six_thirteen_reverse_contradiction
#print axioms returning_phase43_six_ten_head_seven
end PhaseFortyThreeSixTenHead
end UniformCapLeftTailDynamics
