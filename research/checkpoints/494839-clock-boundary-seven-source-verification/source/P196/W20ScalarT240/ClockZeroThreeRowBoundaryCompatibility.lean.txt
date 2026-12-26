import Lean.Elab.ElabRules
import P196.W20ScalarT240.ClockZeroThreeRowCellFinite
import P196.W20ScalarT240.Terminal20ThreeFiveFourteenLowCoreSupport

namespace W20ScalarT240.ClockZeroThreeRowBoundaryCompatibility
open JointChargeSupport Terminal20ThreeFiveFourteenLowCoreSupport
open ClockZeroThreeRowCellFinite
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- Access only the two retained original cell formulas. Their complete proofs
remain in the unchanged accepted MovingNineTail and StationaryNineTail modules. -/
elab "retainedThreeRowCell% " kind:ident : term => do
  let (rootName, sourceNamespace, leafName) ←
    if kind.getId == `moving then
      pure (`_private.P196.W20ScalarT240.MovingNineTail,
        "MovingNineTail", "moving_cell")
    else if kind.getId == `stationary then
      pure (`_private.P196.W20ScalarT240.StationaryNineTail,
        "StationaryNineTail", "stationary_cell")
    else
      throwError "Expected retained moving or stationary cell"
  let root := Lean.Name.num rootName 0
  let name := Lean.Name.str
    (Lean.Name.str (Lean.Name.str root "W20ScalarT240") sourceNamespace) leafName
  unless (← Lean.getEnv).contains name do
    throwError "Missing retained original cell declaration: {name}"
  return Lean.mkConst name

/-- Three-word obstruction. The first edge has clock zero and the second has
clock one. Both possible advances of the second edge are covered. The
normalization time v of the final word is arbitrary, as in the retained
nine-tail APIs; the cap wrapper below binds it to the actual successor. -/
theorem edge_boundary_impossible
    (width t u v : Nat) (Q R S : List Nat) (k c : Nat)
    (eQR : edgeB width t Q R=true)
    (eRS : edgeB width u R S=true)
    (hclockQ : clock t=0) (hclockR : clock u=1)
    (hk0 : 0<k) (hkw : k≤width)
    (hnine : R.getD (k-1) 0=9)
    (hQL : lowCarry t Q k≠c)
    (hQH : highCarry t Q k=c)
    (hRL : lowCarry u R k=c)
    (hRH : highCarry u R k=c)
    (hSH : highCarry v S (k-advance u)=c) : False := by
  by_cases hlast : k=width
  · subst k
    obtain ⟨_,_,_,_,lowEnd,highEnd⟩ := edge_physical_data width t Q R eQR
    exact hQL (lowEnd.trans (highEnd.symm.trans hQH))
  have hlt : k<width := by omega
  have originalCell := edge_original_cell width t Q R eQR hclockQ k hlt
  have lowData := (N228OddCellJoin.normalization_mem_iff _ _ _ _).mp originalCell.1
  have highData := (N228OddCellJoin.normalization_mem_iff _ _ _ _).mp originalCell.2.1
  have sumData := (N228OddCellJoin.sum_mem_iff _ _ _).mp originalCell.2.2
  have qBound : Q.getD k 0<19 := lowData.1
  have qLowBound : lowCarry t Q k<2 := lowData.2.1
  have qNextBound : highCarry t Q (k+1)<2 := highData.2.1
  have qStep : highCarry t Q k=
      (Q.getD k 0+highCarry t Q (k+1))/10 := highData.2.2.2
  have qRaw : R.getD k 0=
      (Q.getD k 0+lowCarry t Q k)%10+
      (Q.getD k 0+highCarry t Q (k+1))%10 := by
    simpa only [lowDigit,highDigit] using sumData.2.2
  have carryEquation : c=(Q.getD k 0+highCarry t Q (k+1))/10 :=
    hQH.symm.trans qStep
  have bitCases : c=0 ∨ c=1 := by omega
  have payload := eRS
  simp only [edgeB,Bool.and_eq_true,decide_eq_true_eq] at payload
  rcases payload with ⟨⟨⟨⟨⟨⟨⟨_,rLength⟩,sLength⟩,rAll⟩,sAll⟩,_⟩,_⟩,_⟩
  have rBound : ∀ x∈R,x≤18 := by
    simpa only [List.all_eq_true,decide_eq_true_eq] using rAll
  have sBound : ∀ x∈S,x≤18 := by
    simpa only [List.all_eq_true,decide_eq_true_eq] using sAll
  have rNextBound : highCarry u R (k+1)<2 := by
    exact Nat.lt_succ_of_le (norm_carry_le_one (R.drop (k+1)).reverse
      (scalarCarry u)
      (fun x hx => rBound x (List.mem_of_mem_drop (List.mem_reverse.mp hx)))
      (scalarCarry_le_one u))
  have sNextBound : highCarry v S (k-advance u+1)<2 := by
    exact Nat.lt_succ_of_le (norm_carry_le_one (S.drop (k-advance u+1)).reverse
      (scalarCarry v)
      (fun x hx => sBound x (List.mem_of_mem_drop (List.mem_reverse.mp hx)))
      (scalarCarry_le_one v))
  have rStep := high_carry_step u R k (by omega)
  have sStep := high_carry_step v S (k-advance u) (by omega)
  have rRaw : S.getD (k-advance u) 0=
      (R.getD k 0+lowCarry u R k)%10+
      (R.getD (k-1) 0+highCarry u R k)%10 := by
    by_cases hmove : advance u=1
    · simpa only [hmove] using
        (retainedThreeRowCell% moving) width u R S k eRS hclockR hmove hk0 hlt
    · have hdiv : u%4≠0 := by
        intro hz
        apply hmove
        simp only [advance,if_pos hz]
      have hmove0 : advance u=0 := by
        simp only [advance,if_neg hdiv]
      simpa only [hmove0,Nat.sub_zero] using
        (retainedThreeRowCell% stationary) width u R S k eRS hclockR hmove0 hk0 hlt
  rcases bitCases with rfl | rfl
  · have lowOne : lowCarry t Q k=1 := by omega
    have coefficient : R.getD k 0=
        targetCoefficient (Q.getD k 0) 1 (highCarry t Q (k+1)) := by
      simpa only [targetCoefficient,lowOne] using qRaw
    have qZero : (Q.getD k 0+highCarry t Q (k+1))/10=0 :=
      qStep.symm.trans hQH
    have rZero :
        (targetCoefficient (Q.getD k 0) 1 (highCarry t Q (k+1))+
          highCarry u R (k+1))/10=0 := by
      rw [←coefficient]
      exact rStep.symm.trans hRH
    rw [hRL,hnine,hRH] at rRaw
    change S.getD (k-advance u) 0=R.getD k 0%10+9 at rRaw
    have sZero :
        ((targetCoefficient (Q.getD k 0) 1 (highCarry t Q (k+1)))%10+
          9+highCarry v S (k-advance u+1))/10=0 := by
      rw [←coefficient,←rRaw]
      exact sStep.symm.trans hSH
    exact zero_boundary_impossible (Q.getD k 0) (highCarry t Q (k+1))
      (highCarry u R (k+1)) (highCarry v S (k-advance u+1))
      qBound qNextBound rNextBound sNextBound qZero rZero sZero
  · have lowZero : lowCarry t Q k=0 := by omega
    have coefficient : R.getD k 0=
        targetCoefficient (Q.getD k 0) 0 (highCarry t Q (k+1)) := by
      simpa only [targetCoefficient,lowZero] using qRaw
    have qOne : (Q.getD k 0+highCarry t Q (k+1))/10=1 :=
      qStep.symm.trans hQH
    have rOne :
        (targetCoefficient (Q.getD k 0) 0 (highCarry t Q (k+1))+
          highCarry u R (k+1))/10=1 := by
      rw [←coefficient]
      exact rStep.symm.trans hRH
    rw [hRL,hnine,hRH] at rRaw
    change S.getD (k-advance u) 0=(R.getD k 0+1)%10 at rRaw
    have sOne :
        (((targetCoefficient (Q.getD k 0) 0 (highCarry t Q (k+1))+1)%10)+
          highCarry v S (k-advance u+1))/10=1 := by
      rw [←coefficient,←rRaw]
      exact sStep.symm.trans hSH
    exact one_boundary_impossible (Q.getD k 0) (highCarry t Q (k+1))
      (highCarry u R (k+1)) (highCarry v S (k-advance u+1))
      qBound qNextBound rNextBound sNextBound qOne rOne sOne

/-- Unwrapped consecutive actual cap rows. No original N12 or later phase
guard is required. The final carry is at depth k-advance(t+1). -/
theorem caps_boundary_impossible
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t+2<240) (k c : Nat)
    (hk0 : 0<k) (hkw : k≤width) (hclock : clock t=0)
    (hnine : (rows.getD (t+1) []).getD (k-1) 0=9)
    (hQL : lowCarry t (rows.getD t []) k≠c)
    (hQH : highCarry t (rows.getD t []) k=c)
    (hRL : lowCarry (t+1) (rows.getD (t+1) []) k=c)
    (hRH : highCarry (t+1) (rows.getD (t+1) []) k=c)
    (hSH : highCarry (t+2) (rows.getD (t+2) []) (k-advance (t+1))=c) :
    False := by
  have eQR := caps_edge width rows hc t (by omega)
  rw [Nat.mod_eq_of_lt (by omega : t+1<240)] at eQR
  have eRS := caps_edge width rows hc (t+1) (by omega)
  rw [Nat.mod_eq_of_lt (by omega : t+1+1<240)] at eRS
  have hodd : t%2≠0 := by
    intro heven
    simp [clock,heven] at hclock
  have heven : (t+1)%2=0 := by omega
  have nextClock : clock (t+1)=1 := by
    simp only [clock,if_pos heven]
  exact edge_boundary_impossible width t (t+1) (t+2)
    (rows.getD t []) (rows.getD (t+1) []) (rows.getD (t+2) []) k c
    eQR eRS hclock nextClock hk0 hkw hnine hQL hQH hRL hRH hSH

/-- The three-row necessary predicate. The low carry of the third row does
not occur. Actual source and middle prefixes have the same depth. -/
def boundaryCompatible (t : Nat) (Q R : List Nat)
    (first middle following : Nat) : Bool :=
  if clock t=0 then
    decide (¬(R.getD (R.length-1) 0=9 ∧
      (norm Q (leftLow t (cut t))).2≠first ∧
      (norm R (leftLow (t+1) (cut (t+1)))).2=first ∧
      middle=first ∧ following=first))
  else true

theorem caps_boundary_compatible
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t+2<240)
    (k : Nat) (hk0 : 0<k) (hkw : k≤width) :
    boundaryCompatible t ((rows.getD t []).take k)
      ((rows.getD (t+1) []).take k)
      (highCarry t (rows.getD t []) k)
      (highCarry (t+1) (rows.getD (t+1) []) k)
      (highCarry (t+2) (rows.getD (t+2) []) (k-advance (t+1)))=true := by
  by_cases hclock : clock t=0
  · rw [boundaryCompatible,if_pos hclock]
    apply decide_eq_true
    rintro ⟨hnine,hQL,hRL,hRH,hSH⟩
    have middleEdge := caps_edge width rows hc (t+1) (by omega)
    have middleLength := (edge_physical_data width (t+1)
      (rows.getD (t+1) []) (rows.getD ((t+1+1)%240) []) middleEdge).1
    have hkR : k≤(rows.getD (t+1) []).length := by omega
    have prefixLength : ((rows.getD (t+1) []).take k).length=k := by
      rw [List.length_take,Nat.min_eq_left hkR]
    rw [prefixLength] at hnine
    have digit : ((rows.getD (t+1) []).take k).getD (k-1) 0=
        (rows.getD (t+1) []).getD (k-1) 0 := by
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (by omega : k-1<k)]
    rw [digit] at hnine
    change lowCarry t (rows.getD t []) k≠highCarry t (rows.getD t []) k at hQL
    change lowCarry (t+1) (rows.getD (t+1) []) k=
      highCarry t (rows.getD t []) k at hRL
    exact caps_boundary_impossible width rows hc t ht k
      (highCarry t (rows.getD t []) k) hk0 hkw hclock hnine hQL rfl hRL hRH hSH
  · simp only [boundaryCompatible,if_neg hclock]

/-- Only the known phase and physical left ports are normalized. All three
inward carry arguments remain unchanged. -/
theorem boundaryCompatible_offset
    (b s : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (Q R : List Nat) (first middle following : Nat) :
    boundaryCompatible (b+s) Q R first middle following=
      boundaryCompatible s Q R first middle following := by
  have h2 : (b+s)%2=s%2 := by
    rcases hb with rfl | rfl | rfl <;> omega
  have hclock : clock (b+s)=clock s := by
    simp only [clock,h2]
  have hlow (n : Nat) : leftLow (b+n) (cut (b+n))=leftLow n (cut n) := by
    have h8 : (b+n)%8=n%8 := by
      rcases hb with rfl | rfl | rfl <;> omega
    have hcut : cut (b+n)%20=cut n%20 := by
      unfold cut
      rcases hb with rfl | rfl | rfl <;> omega
    simp only [leftLow,leftRow,h8,hcut]
  have hnext : b+s+1=b+(s+1) := by omega
  simp only [boundaryCompatible,hclock,hlow s,hnext,hlow (s+1)]

#print axioms edge_boundary_impossible
#print axioms caps_boundary_impossible
#print axioms caps_boundary_compatible
#print axioms boundaryCompatible_offset
end W20ScalarT240.ClockZeroThreeRowBoundaryCompatibility
