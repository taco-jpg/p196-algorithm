import Lean.PrivateName
import P196.NeutralNineCap.EightBulkThirteenClosing

/-! Two phase12 outer coefficients are excluded by the complete
physical continuation through the actual second crop. -/
namespace NeutralNineCap.EightBulkFourteenFourTail
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

macro "existingFourteenFourWindow13" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenClosing
    `NeutralNineCap.EightBulkThirteenClosing.window13))
macro "existingFourteenFourWindow14" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenClosing
    `NeutralNineCap.EightBulkThirteenClosing.window14))

private theorem even_twelve (a c : Nat) (ha : a=14 ∨ a=15) (hc : c≤1) :
    evenTail [a,4,10] c 1 0=[a-5,5,2] := by
  have hq : (a+c)/10=1 := by omega
  have hm : a%10=a-10 := by omega
  have hs : 5+(a-10)=a-5 := by omega
  simp [evenTail,digits,exitCarry,hq,hm,hs]

private theorem odd_thirteen (y c : Nat) (hy : y=9 ∨ y=10) (hc : c≤1) :
    oddTail [y,5] c 2=[(y+c)%10+y%10,10+(y+c)/10,4] := by
  have hq : (y+c)/10≤1 := by omega
  have hm : (5+(y+c)/10)%10=5+(y+c)/10 := Nat.mod_eq_of_lt (by omega)
  have hd : (5+(y+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hs : 5+(y+c)/10+5=10+(y+c)/10 := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hm,hd,hs]

private theorem terminal_forces_zero (q e : Nat) (hq : q≤1) (he : e≤1)
    (h : 4+(10+q+e)/10+(10+q)%10=5) : q=0 := by
  have hd : (10+q+e)/10=1 := by omega
  have hm : (10+q)%10=q := by omega
  omega

private theorem y_forced (y c : Nat) (hy : y=9 ∨ y=10) (hc : c≤1)
    (h : (y+c)/10=0) : y=9 ∧ c=0 := by omega

private theorem even_fourteen (c : Nat) (hc : c≤1) :
    evenTail [18,10] c 0 4=[10,5] := by
  have hq : (18+c)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hq]

/-- An arbitrary complete phase12 source ending[14,4,10] or[15,4,10]
cannot satisfy the actual edges12 through18 at any spatial cut. -/
theorem phase_twelve_fourteen_fifteen_impossible
    (r : Nat) (R : Nat → List Nat) (P : List Nat) (a : Nat)
    (ha : a=14 ∨ a=15)
    (hsource : wordAt r 12++R 12=P++[a,4,10])
    (hsteps : ∀ t, 12≤t → t≤18 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t)
        (wordAt r (t+1)++R (t+1))) : False := by
  let X : Nat → List Nat := fun t => wordAt r t++R t
  have h12 := hsteps 12 (by decide) (by decide)
  have h13 := hsteps 13 (by decide) (by decide)
  have h14 := hsteps 14 (by decide) (by decide)
  have h15 := hsteps 15 (by decide) (by decide)
  have h16 := hsteps 16 (by decide) (by decide)
  have h17 := hsteps 17 (by decide) (by decide)
  have h18 := hsteps 18 (by decide) (by decide)
  have prefix_bound : ∀ t, 12≤t → t≤18 → ∀ Q T,
      X t=Q++T → exitCarry Q (lowInAt r t)≤1 := by
    intro t ht0 ht1 Q T hs
    exact exit_bound Q (lowInAt r t) (lowInAt_le r t) (by
      intro d hd
      apply (hsteps t ht0 ht1).1 d
      change d∈X t
      rw [hs]
      exact List.mem_append_left T hd)
  change X 12=P++[a,4,10] at hsource
  let c12 := exitCarry P (lowInAt r 12)
  have hc12 : c12≤1 := prefix_bound 12 (by decide) (by decide) P _ hsource
  let y := a-5
  have hy : y=9 ∨ y=10 := by dsimp only [y]; omega
  have hw12 := existingCorridorMiddleWindow12 r (X 12) (X 13) h12
  rw [hsource] at hw12
  obtain ⟨P13,hP13⟩ := even_window_split P [4,10] a
    (lowInAt r 12) 1 0 (highAAt r 12)
  have hs13 : X 13=P13++[y,5] := by
    have he := hP13.symm.trans (by simpa only [Nat.zero_add] using hw12)
    change P13++evenTail [a,4,10] c12 1 0=X 13++[2] at he
    rw [even_twelve a c12 ha hc12] at he
    have hh : (P13++[y,5])++[2]=X 13++[2] := by
      simpa only [y,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c13 := exitCarry P13 (lowInAt r 13)
  have hc13 : c13≤1 := prefix_bound 13 (by decide) (by decide) P13 _ hs13
  let q := (y+c13)/10
  have hq : q≤1 := by dsimp only [q]; omega
  let L := (y+c13)%10+y%10
  have hw13 := existingFourteenFourWindow13 r (X 13) (X 14) h13
  rw [hs13] at hw13
  obtain ⟨P14,hP14⟩ := odd_window_split P13 [y,5] (lowInAt r 13) 2
  have hs14 : X 14=P14++[L,10+q] := by
    have he := hP14.symm.trans hw13
    change P14++oddTail [y,5] c13 2=X 14++[4] at he
    rw [odd_thirteen y c13 hy hc13] at he
    have hh : (P14++[L,10+q])++[4]=X 14++[4] := by
      simpa only [L,q,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hs14cat : X 14=(P14++[L])++[10+q] := by
    simpa only [List.append_assoc,List.singleton_append] using hs14
  let e := exitCarry (P14++[L]) (lowInAt r 14)
  have he : e≤1 := prefix_bound 14 (by decide) (by decide) (P14++[L]) _ hs14cat
  have hw14last := existingFourteenFourWindow14 r (X 14) (X 15) h14
  rw [hs14cat] at hw14last
  have hlast := congrArg (fun A : List Nat => A.getLastD 0) hw14last
  have ht : 4+(10+q+e)/10+(10+q)%10=5 := by
    simpa only [existingEightOuterRawLast,Nat.add_zero,List.getLastD_concat,
      exit_append,exitCarry,e] using hlast
  have hq0 : q=0 := terminal_forces_zero q e hq he ht
  obtain ⟨hy9,hc130⟩ := y_forced y c13 hy hc13 hq0
  have hs14' : X 14=P14++[18,10] := by
    simpa only [L,hy9,hc130,hq0,Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using hs14
  let c14 := exitCarry P14 (lowInAt r 14)
  have hc14 : c14≤1 := prefix_bound 14 (by decide) (by decide) P14 _ hs14'
  have hw14 := existingFourteenFourWindow14 r (X 14) (X 15) h14
  rw [hs14'] at hw14
  obtain ⟨P15,hP15⟩ := even_window_split P14 [10] 18
    (lowInAt r 14) 0 4 (highAAt r 14)
  have hs15 : X 15=P15++[10] := by
    have hh := hP15.symm.trans hw14
    change P15++evenTail [18,10] c14 0 4=X 15++[5] at hh
    rw [even_fourteen c14 hc14] at hh
    have he' : (P15++[10])++[5]=X 15++[5] := by
      simpa only [List.append_assoc,List.singleton_append] using hh
    exact (List.append_cancel_right he').symm
  have hbad := EightBulkSecondCropPredecessor.second_crop_source_terminal r
    (R 15) (R 16) (R 17) (R 18) (R 19) P15 10 hs15 h15 h16 h17 h18
  rcases hbad with h2|h4|h6
  · exact (by decide : (10:Nat)≠2) h2.1
  · exact (by decide : (10:Nat)≠4) h4.1
  · exact (by decide : (10:Nat)≠6) h6.1

#print axioms phase_twelve_fourteen_fifteen_impossible
end NeutralNineCap.EightBulkFourteenFourTail
