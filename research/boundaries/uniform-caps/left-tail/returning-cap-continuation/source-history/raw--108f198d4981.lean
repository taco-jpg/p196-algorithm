import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Opposite-end constraints from the SAME complete phase50 and phase52
maps. The terminal16 and terminal10 coefficients are retained exactly.
No occurrence claim or whole C14 exclusion is asserted here.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyFiftyTwoRightBoundary

private theorem exists_snoc (V : List Nat) (hV : V≠[]) :
    ∃ A a, V=A++[a] := by
  have hr : V.reverse≠[] := by
    intro he
    apply hV
    have hh := congrArg List.reverse he
    simpa only [List.reverse_reverse,List.reverse_nil] using hh
  obtain ⟨a,R,hR⟩ := List.exists_cons_of_ne_nil hr
  refine ⟨R.reverse,a,?_⟩
  have hh := congrArg List.reverse hR
  simpa only [List.reverse_reverse,List.reverse_cons] using hh

private theorem padded_scan_last_append
    (A : List Nat) (a i j p t d : Nat) :
    (paddedScan (A++[a]) i j p t).getLastD d=
      (a+j)%10+t+exitCarry (A++[a]) i := by
  induction A generalizing i p d with
  | nil =>
    simp only [List.nil_append,paddedScan,digits,exitCarry,
      List.reverse_cons,List.reverse_nil,List.cons_append,
      List.zipWith_cons_cons,List.zipWith_nil_left,
      List.getLastD_cons,List.getLastD_nil]
    omega
  | cons x A ih =>
    have hh := ih ((x+i)/10)
      ((x+exitCarry (A++[a]).reverse j)%10) ((x+i)%10+p)
    simpa only [List.cons_append,padded_scan_cons,List.getLastD_cons,
      exitCarry] using hh

private theorem aligned_terminal_last_data
    (V Z : List Nat) (l h i j p t z : Nat)
    (hV : bounded V) (hI : bounded (aligned V l h))
    (hVne : V≠[]) (hl : l≤1) (hi : i≤1)
    (hMap : paddedScan (aligned V l h) i j p t=Z++[z]) :
    ∃ A a, V=A++[a] ∧ a≤18 ∧ exitCarry A l≤1 ∧
      exitCarry (aligned A l ((a+h)/10)) i≤1 ∧
      (((a+exitCarry A l)%10+(a+h)%10+j)%10+t+
        (((a+exitCarry A l)%10+(a+h)%10+
          exitCarry (aligned A l ((a+h)/10)) i)/10))=z := by
  obtain ⟨A,a,hWord⟩ := exists_snoc V hVne
  have hA : bounded A := by
    intro x hx
    exact hV x (by rw [hWord]; exact List.mem_append_left _ hx)
  have ha : a≤18 := by
    apply hV
    rw [hWord]
    exact List.mem_append_right A List.mem_cons_self
  have hR := exit_bound A l hl hA
  have hImageWord : aligned V l h=
      aligned A l ((a+h)/10)++
        [(a+exitCarry A l)%10+(a+h)%10] := by
    rw [hWord]
    simpa only [List.reverse_cons,List.reverse_nil,List.nil_append,
      exitCarry,aligned_cons] using (aligned_append A [a] l h)
  have hIA : bounded (aligned A l ((a+h)/10)) := by
    intro x hx
    exact hI x (by rw [hImageWord]; exact List.mem_append_left _ hx)
  have hQ := exit_bound (aligned A l ((a+h)/10)) i hi hIA
  have hLast := congrArg (fun W : List Nat => W.getLastD 0) hMap
  change (paddedScan (aligned V l h) i j p t).getLastD 0 =
    (Z++[z]).getLastD 0 at hLast
  rw [hImageWord,padded_scan_last_append,List.getLastD_concat] at hLast
  have hScalar :
      (((a+exitCarry A l)%10+(a+h)%10+j)%10+t+
        (((a+exitCarry A l)%10+(a+h)%10+
          exitCarry (aligned A l ((a+h)/10)) i)/10))=z := by
    simpa only [exit_append,exitCarry] using hLast
  exact ⟨A,a,hWord,ha,hR,hQ,hScalar⟩

private theorem phase50_last_scalar
    (a r q : Nat) (ha : a≤18) (hr : r≤1) (hq : q≤1)
    (hForward : (a+r)/10=0)
    (hLast : ((a+r)%10+a%10)%10+8+
      (((a+r)%10+a%10+q)/10)=16) :
    (a=4 ∧ r=0) ∨ (a=8 ∧ r=1) := by
  have aa : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨
      a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨
      a=13 ∨ a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 := by omega
  have rr : r=0 ∨ r=1 := by omega
  have qq : q=0 ∨ q=1 := by omega
  rcases aa with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases rr with rfl|rfl <;> rcases qq with rfl|rfl
  all_goals (first | decide | omega)

private theorem phase52_last_scalar
    (a r q : Nat) (ha : a≤18) (hr : r≤1) (hq : q≤1)
    (hForward : (a+r)/10=1)
    (hLast : ((a+r)%10+(a+1)%10+1)%10+4+
      (((a+r)%10+(a+1)%10+q)/10)=10) :
    (a=12 ∧ r=0) ∨ (a=16 ∧ r=1) := by
  have aa : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨
      a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨
      a=13 ∨ a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 := by omega
  have rr : r=0 ∨ r=1 := by omega
  have qq : q=0 ∨ q=1 := by omega
  rcases aa with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases rr with rfl|rfl <;> rcases qq with rfl|rfl
  all_goals (first | decide | omega)

theorem phase50_terminal_sixteen_source_last_rows
    (V W : List Nat)
    (hV : bounded V) (hI : bounded (aligned V 0 0))
    (hVne : V≠[]) (hForward : exitCarry V 0=0)
    (hMap : paddedScan (aligned V 0 0) 1 0
      (exitCarry (aligned V 0 0).reverse 0) 8=W++[16]) :
    ∃ A, (V=A++[4] ∧ exitCarry A 0=0) ∨
      (V=A++[8] ∧ exitCarry A 0=1) := by
  obtain ⟨A,a,hWord,ha,hr,hq,hLast⟩ := aligned_terminal_last_data
    V W 0 0 1 0 (exitCarry (aligned V 0 0).reverse 0) 8 16
      hV hI hVne (by decide) (by decide) hMap
  have hForwardScalar : (a+exitCarry A 0)/10=0 := by
    simpa only [hWord,exit_append,exitCarry] using hForward
  have hLastScalar :
      ((a+exitCarry A 0)%10+a%10)%10+8+
        (((a+exitCarry A 0)%10+a%10+
          exitCarry (aligned A 0 (a/10)) 1)/10)=16 := by
    simpa only [Nat.add_zero] using hLast
  have hq0 : exitCarry (aligned A 0 (a/10)) 1≤1 := by
    simpa only [Nat.add_zero] using hq
  obtain hFour|hEight := phase50_last_scalar a (exitCarry A 0)
    (exitCarry (aligned A 0 (a/10)) 1) ha hr hq0 hForwardScalar hLastScalar
  · exact ⟨A,Or.inl ⟨by simpa only [hFour.1] using hWord,hFour.2⟩⟩
  · exact ⟨A,Or.inr ⟨by simpa only [hEight.1] using hWord,hEight.2⟩⟩

theorem phase52_terminal_ten_source_last_rows
    (W C : List Nat) (p : Nat)
    (hW : bounded W) (hI : bounded (aligned W 1 1))
    (hWne : W≠[]) (hForward : exitCarry W 1=1)
    (hMap : paddedScan (aligned W 1 1) 0 1 p 4=C++[10]) :
    ∃ B, (W=B++[12] ∧ exitCarry B 1=0) ∨
      (W=B++[16] ∧ exitCarry B 1=1) := by
  obtain ⟨B,b,hWord,hb,hr,hq,hLast⟩ := aligned_terminal_last_data
    W C 1 1 0 1 p 4 10 hW hI hWne (by decide) (by decide) hMap
  have hForwardScalar : (b+exitCarry B 1)/10=1 := by
    simpa only [hWord,exit_append,exitCarry] using hForward
  obtain hTwelve|hSixteen := phase52_last_scalar b (exitCarry B 1)
    (exitCarry (aligned B 1 ((b+1)/10)) 0) hb hr hq hForwardScalar hLast
  · exact ⟨B,Or.inl ⟨by simpa only [hTwelve.1] using hWord,hTwelve.2⟩⟩
  · exact ⟨B,Or.inr ⟨by simpa only [hSixteen.1] using hWord,hSixteen.2⟩⟩

#print axioms phase50_terminal_sixteen_source_last_rows
#print axioms phase52_terminal_ten_source_last_rows
end PhaseFiftyFiftyTwoRightBoundary
end UniformCapLeftTailDynamics
