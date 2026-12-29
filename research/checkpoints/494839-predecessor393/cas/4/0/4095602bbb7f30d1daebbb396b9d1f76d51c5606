import P196.W20ScalarT240.Terminal53NineAfterSeven
import P196.W20ScalarT240.Terminal49SevenExcluded

namespace W20ScalarT240.Terminal49NineSurvivor
open ExceptionalPrefix ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value := congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem source_selection (y z : Nat)
    (h : Terminal49FiveTwoLate.Selection y z 9) : y=9 ∧ z∈[0,4] := by
  simp [Terminal49FiveTwoLate.Selection] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

structure ActualProfile (rows : List (List Nat)) (base : Nat) : Prop where
  earlier49 : ∃ y z : Fin 19, ∃ a b c d e f g h : Fin 2,
    Terminal49FiveTwoLate.JoinedProfile rows base y z a b c d e f g h
  later53 : ∃ d : Fin 2, Terminal53TwoFourth.ActualProfile rows base 9 1 0 0 d
  later57 : ∃ x : Fin 19, ∃ a b c d : Fin 2,
    Terminal57Fourth.ActualProfile rows base 9 x a b c d
  fourth49_nine : (rows.getD (base+49) []).getD 3 0=9
  fifth49_values : (rows.getD (base+49) []).getD 4 0∈[0,4]
  prefix49 : (rows.getD (base+49) []).take 5=
    [10,6,5,9,(rows.getD (base+49) []).getD 4 0]
  prefix53 : (rows.getD (base+53) []).take 4=[12,10,2,9]
  prefix54 : (rows.getD (base+54) []).take 4=[5,1,6,9]
  prefix55 : (rows.getD (base+55) []).take 4=[7,6,7,15]
  prefix56 : (rows.getD (base+56) []).take 4=[14,12,15,10]
  prefix57 : (rows.getD (base+57) []).take 3=[8,9,7]
  cut53_one : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4=1
  cut54_zero : highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 4=0
  cut55_zero : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4=0

theorem caps_phase49_five_nine_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h49 : (rows.getD (base+49) []).getD 2 0=5) :
    ActualProfile rows base := by
  obtain ⟨y,z,a,b,c,d,e,f,g,h,joined⟩ :=
    Terminal49FiveTwoLate.caps_phase49_five_late_profile width rows hc base hb h49
  obtain ⟨x,A,B,C,D,p,_bad⟩ := joined.2.1
  have cover := Terminal49FiveTwoLate.caps_phase49_five_refined_fourth53
    width rows hc base hb h49
  have hx : x.val∈[2,4,6,7,9] := by simpa only [p.xval] using cover
  have q55 : (Terminal53TwoFourth.row55 x A B).take 2=[7,6] := by
    have cropped := congrArg (List.take 2) p.q55
    simp only [List.take_take,Nat.min_eq_left (by decide : 2≤4)] at cropped
    exact cropped.symm.trans p.trace53.2.2.1
  have q56 : (Terminal53TwoFourth.row56 x A B C).take 2=[14,12] := by
    have cropped := congrArg (List.take 2) p.q56
    simp only [List.take_take,Nat.min_eq_left (by decide : 2≤4)] at cropped
    exact cropped.symm.trans p.trace53.2.2.2
  have second57 : (Terminal53TwoFourth.row57 x A B C D).getD 1 0∈[2,7,9] := by
    rw [←take_value _ _ 3 1 (by decide) p.q57]
    exact p.second57
  have crop57 : (rows.getD (base+57) []).take 2=
      (Terminal53TwoFourth.row57 x A B C D).take 2 := by
    have cropped := congrArg (List.take 2) p.q57
    simpa only [List.take_take] using cropped
  have notSeven : (Terminal53TwoFourth.row57 x A B C D).take 2≠[8,7] := by
    intro h7
    exact Terminal49SevenExcluded.caps_phase49_five_seven_excluded
      width rows hc base hb h49 (crop57.trans h7)
  obtain ⟨x9,A1⟩ := Terminal53NineAfterSeven.certificate
    x A B C D hx p.gate55 q55 q56 second57 notSeven
  have ex : x=(9 : Fin 19) := Fin.ext x9
  have ea : A=(1 : Fin 2) := Fin.ext A1
  have p9 : Terminal53TwoFourth.ActualProfile rows base 9 1 B C D := by
    simpa only [ex,ea] using p
  have formulas := Terminal57NineThird.previous_rows B C D
  have q57raw : (rows.getD (base+57) []).take 3=[8,9,7+2*B.val+C.val] :=
    p9.q57.trans formulas.2.2.2
  have pair57 : (rows.getD (base+57) []).take 2=[8,9] := by
    have cropped := congrArg (List.take 2) q57raw
    simpa only [List.take_take] using cropped
  have third57 : (rows.getD (base+57) []).getD 2 0=7+2*B.val+C.val :=
    take_value _ _ 3 2 (by decide) q57raw
  have range57 : (rows.getD (base+57) []).getD 2 0∈[7,8,9,10] := by
    rw [third57]
    have hb2 := B.isLt
    have hc2 := C.isLt
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  have seven := Terminal57NineThird.caps_phase57_nine_third_seven
    width rows hc base hb pair57 range57
  have sum : 7+2*B.val+C.val=7 := third57.symm.trans seven
  have eb : B=(0 : Fin 2) := Fin.ext (by omega)
  have ec : C=(0 : Fin 2) := Fin.ext (by omega)
  have final53 : Terminal53TwoFourth.ActualProfile rows base 9 1 0 0 D := by
    simpa only [eb,ec] using p9
  have fixed := Terminal57NineThird.previous_rows (0 : Fin 2) (0 : Fin 2) D
  have final57 : (rows.getD (base+57) []).take 3=[8,9,7] :=
    final53.q57.trans fixed.2.2.2
  obtain ⟨v,I,J,K,L,future⟩ := Terminal57Fourth.caps_phase57_fourth_profile
    width rows hc base hb 9 (Or.inr rfl) final57
  have actual53 : (rows.getD (base+53) []).getD 3 0=9 := p.xval.symm.trans x9
  have selected49 : Terminal49FiveTwoLate.Selection y.val z.val 9 := by
    simpa only [actual53] using joined.2.2
  obtain ⟨y9,zcover⟩ := source_selection y.val z.val selected49
  exact {
    earlier49 := ⟨y,z,a,b,c,d,e,f,g,h,joined⟩
    later53 := ⟨D,final53⟩
    later57 := ⟨v,I,J,K,L,future⟩
    fourth49_nine := joined.1.prior.prior.yval.symm.trans y9
    fifth49_values := by simpa only [joined.1.zval] using zcover
    prefix49 := by simpa only [y9,joined.1.zval] using joined.1.q49
    prefix53 := final53.q53
    prefix54 := final53.q54.trans fixed.1
    prefix55 := final53.q55.trans fixed.2.1
    prefix56 := final53.q56.trans fixed.2.2.1
    prefix57 := final57
    cut53_one := final53.acut.symm
    cut54_zero := final53.bcut.symm
    cut55_zero := final53.ccut.symm
  }

#print axioms caps_phase49_five_nine_profile
end W20ScalarT240.Terminal49NineSurvivor
