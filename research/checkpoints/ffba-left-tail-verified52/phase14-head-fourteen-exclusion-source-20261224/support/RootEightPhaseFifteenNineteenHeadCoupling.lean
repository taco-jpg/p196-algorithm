import P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenHeadPullback
import P196.UniformCapLeftTailDynamics.RootEightPhaseSeventeenHeadSupport

/-! Couple the SAME phase15, phase17 and phase19 words. The two
reverse-tail carries are retained; the phase15 head14 wrap remains. -/
namespace UniformCapLeftTailDynamics.PhaseFifteenNineteenHead
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFifteenHead PhaseSixteenPrefix PhaseEighteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev PhaseFifteenNineteenHeadState (a e c x b : Nat) : Prop :=
  (a,e,c,x,b) ∈ ([(11,3,1,9,1),(11,8,0,12,0),
    (13,4,0,10,0),(13,4,0,14,1),(13,9,0,12,1)] :
      List (Nat × Nat × Nat × Nat × Nat))

private theorem coupled_head_scalar (x b q e c d a : Nat)
    (hx : x≤14) (hstate : PhaseFifteenHeadState x b)
    (hq : q≤1) (hc : c≤1) (hd : d≤1)
    (he : e=((x+1)%10+(x+b)%10)%10+
      (3+(((x+1)%10+(x+b)%10)+q)/10))
    (hzero : (e+c)/10=0)
    (ha : a=((e+1)%10+(e+c)%10)%10+
      (3+(((e+1)%10+(e+c)%10)+d)/10))
    (hs : a=11 ∨ a=13) :
    PhaseFifteenNineteenHeadState a e c x b := by
  have hqCases : q=0 ∨ q=1 := by omega
  have hcCases : c=0 ∨ c=1 := by omega
  have hdCases : d=0 ∨ d=1 := by omega
  simp only [PhaseFifteenHeadState,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at hstate
  rcases hstate with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
  rcases hqCases with rfl|rfl <;>
  rcases hcCases with rfl|rfl <;>
  rcases hdCases with rfl|rfl <;>
  simp_all [PhaseFifteenNineteenHeadState]

/-- All four word maps and both displayed tail carries belong to the
same B,D,E,U,A. The upper bound on B is a separate explicit premise. -/
theorem phase15_nineteen_heads
    (B D E U A : List Nat)
    (hB : bounded B) (hBne : B≠[]) (hD : bounded D)
    (hE : bounded E) (hU : bounded U) (hA : bounded A)
    (hBrev : exitCarry B.reverse 1=1)
    (hDform : D=N152CarrySeparation.NeutralRunInverse.aligned B 1 1)
    (hEform : E=phase16Prefix D) (hErev : exitCarry E.reverse 1=0)
    (hUform : U=N152CarrySeparation.NeutralRunInverse.aligned E 1 1)
    (hmap : phase18Prefix U=A++[4]) (hArev : exitCarry A.reverse 0=1)
    (hx : B.headD 0≤14) (hAhead : A.headD 0=11 ∨ A.headD 0=13) :
    PhaseFifteenNineteenHeadState (A.headD 0) (E.headD 0)
      (exitCarry E.tail.reverse 1) (B.headD 0)
      (exitCarry B.tail.reverse 1) := by
  have hsupport := PhaseSeventeenHead.phase16_eighteen_head_support
    D E U A hD hE hU hA hEform hErev hUform hmap hArev
  have hstate := phase16_support_head_predecessor B D E hB hBne hD hE
    hBrev hDform hEform hErev hsupport
  cases B with
  | nil => exact False.elim (hBne rfl)
  | cons x P =>
    cases E with
    | nil =>
      change (1 : Nat)=0 at hErev
      exact False.elim ((by decide : (1 : Nat)≠0) hErev)
    | cons e T =>
      cases A with
      | nil =>
        change (0 : Nat)=1 at hArev
        exact False.elim ((by decide : (0 : Nat)≠1) hArev)
      | cons a S =>
        let b := exitCarry P.reverse 1
        let r := (x+1)%10+(x+b)%10
        let R := N152CarrySeparation.NeutralRunInverse.aligned P ((x+1)/10) 1
        let q := exitCarry R.reverse 1
        have hDword : D=r::R := by
          simpa only [aligned_cons] using hDform
        have hR : bounded R := by
          intro y hy
          apply hD y
          rw [hDword]
          exact List.mem_cons_of_mem r hy
        have hq : q≤1 := exit_bound R.reverse 1 (by decide)
          (by simpa [bounded] using hR)
        have hDreverse : exitCarry (r::R).reverse 1=(r+q)/10 := by
          simp only [List.reverse_cons,exit_append,exitCarry,q]
        have he := congrArg (fun L : List Nat => L.headD 0) hEform
        dsimp only at he
        rw [hDword] at he
        change e=r%10+(3+exitCarry (r::R).reverse 1) at he
        rw [hDreverse] at he
        let c := exitCarry T.reverse 1
        let u := (e+1)%10+(e+c)%10
        let W := N152CarrySeparation.NeutralRunInverse.aligned T ((e+1)/10) 1
        let d := exitCarry W.reverse 0
        have hT : bounded T := by
          intro y hy
          exact hE y (List.mem_cons_of_mem e hy)
        have hc : c≤1 := exit_bound T.reverse 1 (by decide)
          (by simpa [bounded] using hT)
        have hzero : (e+c)/10=0 := by
          simpa only [List.reverse_cons,exit_append,exitCarry] using hErev
        have hUword : U=u::W := by
          simpa only [aligned_cons] using hUform
        have hW : bounded W := by
          intro y hy
          apply hU y
          rw [hUword]
          exact List.mem_cons_of_mem u hy
        have hd : d≤1 := exit_bound W.reverse 0 (by decide)
          (by simpa [bounded] using hW)
        have hUreverse : exitCarry (u::W).reverse 0=(u+d)/10 := by
          simp only [List.reverse_cons,exit_append,exitCarry,d]
        have ha := congrArg (fun L : List Nat => L.headD 0) hmap
        dsimp only at ha
        rw [hUword] at ha
        change u%10+(3+exitCarry (u::W).reverse 0)=a at ha
        rw [hUreverse] at ha
        have hx14 : x≤14 := by simpa only [List.headD_cons] using hx
        have hpaired : PhaseFifteenHeadState x b := by
          simpa only [List.headD_cons,List.tail_cons] using hstate
        have hheads : a=11 ∨ a=13 := by
          simpa only [List.headD_cons] using hAhead
        exact coupled_head_scalar x b q e c d a hx14 hpaired hq hc hd
          he hzero ha.symm hheads

#print axioms phase15_nineteen_heads
end UniformCapLeftTailDynamics.PhaseFifteenNineteenHead
