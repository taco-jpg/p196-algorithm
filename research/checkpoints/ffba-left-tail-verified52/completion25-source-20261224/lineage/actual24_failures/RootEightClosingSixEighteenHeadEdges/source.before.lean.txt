import P196.UniformCapLeftTailDynamics.RootEightClosingSeventeenHeadEdges
import P196.UniformCapLeftTailDynamics.RootEightClosingSixEighteenRelayEdges
import P196.UniformCapLeftTailDynamics.RootEightClosingSixEighteenPrefixEdges

/-! Head transport for the actual sixth-eighteen prefix maps.
Only heads are compared with the shifted auxiliary words; the physical
reverse inlets remain zero at phase6 and one at phase4. -/
namespace UniformCapLeftTailDynamics.ClosingSixEighteenHeads
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem zero_aligned_head (E V T : List Nat)
    (hE : bounded E) (hV : bounded V)
    (hform : V=aligned E 1 1)
    (hrev : exitCarry E.reverse 1=0)
    (hborder : ClosingSixEighteenRelay.zeroPrefix V=8::T) :
    ∃ F : List Nat,
      (E=3::F ∧ exitCarry F.reverse 1=0 ∧ V.headD 0=7) ∨
      (E=7::F ∧ exitCarry F.reverse 1=1 ∧ V.headD 0=16) := by
  cases E with
  | nil =>
      have hv : V=[] := by simpa [aligned,digits] using hform
      rw [hv] at hborder
      have hh := congrArg (fun L : List Nat => L.headD 0) hborder
      change (1 : Nat)=8 at hh
      omega
  | cons e F =>
      let j := exitCarry F.reverse 1
      let v := (e+1)%10+(e+j)%10
      let W := aligned F ((e+1)/10) 1
      have he : e≤18 := hE e (by simp)
      have hF : bounded F := by
        intro x hx
        exact hE x (by simp [hx])
      have hj : j≤1 :=
        exit_bound F.reverse 1 (by decide) (by simpa [bounded] using hF)
      have hout : (e+j)/10=0 := by
        simpa [List.reverse_cons,exit_append,exitCarry,j] using hrev
      have hcons : V=v::W := by rw [hform,aligned_cons]
      have hv : v≤18 := by
        apply hV v
        rw [hcons]
        simp
      have hW : bounded W := by
        intro x hx
        apply hV x
        rw [hcons]
        simp [hx]
      have hk : exitCarry W.reverse 0≤1 :=
        exit_bound W.reverse 0 (by decide) (by simpa [bounded] using hW)
      have hex : exitCarry V.reverse 0=(v+exitCarry W.reverse 0)/10 := by
        rw [hcons]
        simp [List.reverse_cons,exit_append,exitCarry]
      have hh := congrArg (fun L : List Nat => L.headD 0) hborder
      rw [hcons] at hh
      change (v+0)%10+(1+exitCarry (v::W).reverse 0)=8 at hh
      rw [←hcons,hex] at hh
      simp only [Nat.add_zero] at hh
      have hpre : (v+exitCarry W.reverse 0)/10+v%10=7 := by omega
      have hcases : v=7 ∨ v=16 :=
        existingRootEightClosingDigitPreimage v (exitCarry W.reverse 0) 7
          hv hk (by decide) (Or.inl hpre)
      have hvhead : V.headD 0=v := by rw [hcons]; rfl
      rcases hcases with hv7|hv16
      · have hd : (e+1)%10+(e+j)%10=7 := hv7
        obtain ⟨he3,hj0⟩ := nonnine_cell_unique e 3 1 j 0
          he (by decide) (by decide) hj (by decide)
          (by simpa using hout) (by simpa using hd) (by rw [hd]; decide)
        exact ⟨F,Or.inl ⟨by simp only [he3],hj0,hvhead.trans hv7⟩⟩
      · have hd : (e+1)%10+(e+j)%10=16 := hv16
        obtain ⟨he7,hj1⟩ := nonnine_cell_unique e 7 1 j 1
          he (by decide) (by decide) hj (by decide)
          (by simpa using hout) (by simpa using hd) (by rw [hd]; decide)
        exact ⟨F,Or.inr ⟨by simp only [he7],hj1,hvhead.trans hv16⟩⟩

private theorem phase2_head_bound (B : List Nat) (hB : bounded B) :
    (ClosingSixEighteenPrefix.phase2Prefix B).headD 0≤14 := by
  have hb := exit_bound B.reverse 1 (by decide) (by simpa [bounded] using hB)
  cases B with
  | nil => decide
  | cons b T =>
      have hm : b%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
      change (b+0)%10+(4+exitCarry (b::T).reverse 1)≤14
      simp only [Nat.add_zero]
      omega

/-- The phase4 reverse inlet is one. No equality of the full auxiliary
shifted word with the physical phase4 image is asserted. -/
theorem phase2_aligned_phase4_head_chain (B C D E : List Nat)
    (hB : bounded B) (hC : bounded C) (hD : bounded D)
    (hCform : C=ClosingSixEighteenPrefix.phase2Prefix B)
    (hDform : D=aligned C 1 0)
    (hCrev : exitCarry C.reverse 0=1)
    (hEform : E=ClosingSixEighteenRelay.phase4Prefix D)
    (hEheads : E.headD 0=3 ∨ E.headD 0=7) :
    exitCarry C.tail.reverse 0=1 ∧
      ((C.headD 0=10 ∧ D.headD 0=2 ∧ E.headD 0=3) ∨
       (C.headD 0=12 ∧ D.headD 0=6 ∧ E.headD 0=7)) := by
  have hDne : D≠[] := by
    intro hd
    cases C with
    | nil =>
        change (0 : Nat)=1 at hCrev
        omega
    | cons c A =>
        rw [aligned_cons,hd] at hDform
        contradiction
  let F := ShiftedZeroPrefix.word D (1+exitCarry D.reverse 1)
  have hh : F.headD 0=E.headD 0 := by
    rw [hEform]
    cases D with
    | nil => exact False.elim (hDne rfl)
    | cons d A => rfl
  have hFheads : F.headD 0=3 ∨ F.headD 0=7 := by
    simpa only [hh] using hEheads
  have hChe : C.headD 0≤14 := by
    rw [hCform]
    exact phase2_head_bound B hB
  have hr := ClosingSeventeenHeads.aligned_zero_shifted_head_chain
    C D F 1 (by decide) hC hD hChe hDform hCrev rfl hFheads
  simpa only [hh] using hr

/-- Transport only the head of the phase2 prefix through the common
aligned predecessor. The actual appended final cell remains untouched. -/
theorem aligned_phase2_head_chain (R B C : List Nat)
    (hR : bounded R) (hB : bounded B)
    (hBform : B=aligned R 1 1)
    (hCform : C=ClosingSixEighteenPrefix.phase2Prefix B)
    (hRheads : R.headD 0=12 ∨ R.headD 0=13)
    (hCheads : C.headD 0=10 ∨ C.headD 0=12) :
    exitCarry R.tail.reverse 1=1 ∧
      ((R.headD 0=12 ∧ B.headD 0=6 ∧ C.headD 0=10) ∨
       (R.headD 0=13 ∧ B.headD 0=8 ∧ C.headD 0=12)) := by
  have hBne : B≠[] := by
    intro hb
    cases R with
    | nil =>
        change (0=12 ∨ 0=13) at hRheads
        omega
    | cons r A =>
        rw [aligned_cons,hb] at hBform
        contradiction
  let F := ClosingSixSeventeenOpening.phase2Prefix B
  have hh : F.headD 0=C.headD 0 := by
    rw [hCform]
    cases B with
    | nil => exact False.elim (hBne rfl)
    | cons b A => rfl
  have hFheads : F.headD 0=10 ∨ F.headD 0=12 := by
    simpa only [hh] using hCheads
  have hr := ClosingSeventeenHeads.aligned_phase2_head_chain
    R B F hR hB hBform rfl hRheads hFheads
  simpa only [hh] using hr

#print axioms zero_aligned_head
#print axioms phase2_aligned_phase4_head_chain
#print axioms aligned_phase2_head_chain
end UniformCapLeftTailDynamics.ClosingSixEighteenHeads
