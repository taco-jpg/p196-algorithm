import Lean
import P196.W20ScalarT240.Terminal56SixSixteenTwelveSixteenFourClosedAlgebra
import P196.W20ScalarT240.Terminal53IncomingBoundsAlgebra

namespace W20ScalarT240.Terminal56SixSixteenTwelveSixteenThirteenIncoming
open Terminal76Boundary Terminal56SixSixteenTwelveFifteenBackward
open Terminal56SixSixteenTwelveSixteenFourClosed Terminal53IncomingBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def ThirteenIncoming (y a t z n p q r : Nat) : Prop :=
  (y=8 ∧ a=0 ∧ t=16 ∧ z=8 ∧ n=4 ∧ p=1 ∧ q=0 ∧ r=1) ∨
  (y=7 ∧ a=1 ∧ t=16 ∧ z=8 ∧ (n=9 ∨ n=14) ∧ p=1 ∧ q=0 ∧ r=1)

theorem thirteen_incoming (y a t z : Nat) (n : Fin 19) (p q r : Fin 2)
    (source : SourcePort y a t z)
    (gate53 : (n.val+p.val)/10=a)
    (gate55 : (next55 t n.val p.val q.val+r.val)/10=if z=3 then 1 else 0)
    (future : next56 t n.val p.val q.val r.val=13) :
    ThirteenIncoming y a t z n.val p.val q.val r.val := by
  have checked : ∀ (i : Fin 6) (n : Fin 19) (p q r : Fin 2),
      let f := Families.getD i.val (0,0,0,0)
      (n.val+p.val)/10=f.2.1 →
      (next55 f.2.2.1 n.val p.val q.val+r.val)/10=(if f.2.2.2=3 then 1 else 0) →
      next56 f.2.2.1 n.val p.val q.val r.val=13 →
      ThirteenIncoming f.1 f.2.1 f.2.2.1 f.2.2.2 n.val p.val q.val r.val := by
    unfold ThirteenIncoming
    decide +kernel
  simp only [SourcePort,Families,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at source
  rcases source with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact checked 0 n p q r gate53 gate55 future
  · exact checked 1 n p q r gate53 gate55 future
  · exact checked 2 n p q r gate53 gate55 future
  · exact checked 3 n p q r gate53 gate55 future
  · exact checked 4 n p q r gate53 gate55 future
  · exact checked 5 n p q r gate53 gate55 future

theorem middle_eighth52 (w x y lo h : Nat)
    (hw : w=4 ∨ w=13) (hx : x=1 ∨ x=10)
    (hy : y≤18) (hl : lo≤1) (hh : h≤1)
    (image : reflected x y ((x+(w+lo)/10)/10) h=8) :
    y=7 ∨ y=16 := by
  have old_bound : (w+lo)/10≤1 := by
    rcases hw with rfl | rfl <;> omega
  have quotient_bound : (y+h)/10≤1 := by omega
  rcases hx with rfl | rfl
  · have low : (1+(w+lo)/10)/10=0 := by omega
    have high : (1+(y+h)/10)%10=1+(y+h)/10 :=
      Nat.mod_eq_of_lt (by omega)
    simp only [reflected,low,high,Nat.add_zero] at image
    omega
  · have low : (10+(w+lo)/10)/10=1 := by omega
    have high : (10+(y+h)/10)%10=(y+h)/10 := by omega
    simp only [reflected,low,high] at image
    omega

theorem middle_eighth53_lower (y z lo h : Nat)
    (hy : y=7 ∨ y=16) (hz : z≤18) (hh : h≤1) :
    6≤reflected y z lo h := by
  unfold reflected
  rcases hy with rfl | rfl <;> omega

theorem five_two_source (u v w e L : Nat)
    (hu : u=3 ∨ u=12) (hv : v=3 ∨ v=12)
    (hw : w≤18) (he : e≤1) (hL : L≤1)
    (image : reflected v w ((v+(u+L)/10)/10) e=2) :
    v=12 ∧ w=9 ∧ e=0 := by
  have old_bound : (u+L)/10≤1 := by
    rcases hu with rfl | rfl <;> omega
  have quotient_bound : (w+e)/10≤1 := by omega
  rcases hv with rfl | rfl
  · have low : (3+(u+L)/10)/10=0 := by omega
    have high : (3+(w+e)/10)%10=3+(w+e)/10 :=
      Nat.mod_eq_of_lt (by omega)
    simp only [reflected,low,high,Nat.add_zero] at image
    omega
  · have low : (12+(u+L)/10)/10=1 := by omega
    have high : (12+(w+e)/10)%10=2+(w+e)/10 := by omega
    simp only [reflected,low,high] at image
    have quotient_zero : (w+e)/10=0 := by omega
    have value : w=9 := by omega
    exact ⟨rfl,value,by omega⟩

theorem ten_six_source (u v w e L : Nat)
    (hu : u=4 ∨ u=13) (hv : v=7 ∨ v=16)
    (hw : w≤18) (he : e≤1) (hL : L≤1)
    (image : reflected v w ((v+(u+L)/10)/10) e=6) :
    v=16 ∧ w=9 ∧ e=0 := by
  have old_bound : (u+L)/10≤1 := by
    rcases hu with rfl | rfl <;> omega
  have quotient_bound : (w+e)/10≤1 := by omega
  rcases hv with rfl | rfl
  · have low : (7+(u+L)/10)/10=0 := by omega
    have high : (7+(w+e)/10)%10=7+(w+e)/10 :=
      Nat.mod_eq_of_lt (by omega)
    simp only [reflected,low,high,Nat.add_zero] at image
    omega
  · have low : (16+(u+L)/10)/10=1 := by omega
    have high : (16+(w+e)/10)%10=6+(w+e)/10 := by omega
    simp only [reflected,low,high] at image
    have quotient_zero : (w+e)/10=0 := by omega
    have value : w=9 := by omega
    exact ⟨rfl,value,by omega⟩

theorem seventh52_five (x f : Nat) (hx : x≤18) (hf : f≤1)
    (gate : (x+f)/10=0) (image : (x+1)%10+9=15) : x=5 := by omega

theorem eighth52_two_eleven (y h : Nat) (hy : y≤18) (hh : h≤1)
    (image : reflected 5 y 0 h=7) : y=2 ∨ y=11 := by
  have quotient_bound : (y+h)/10≤1 := by omega
  have high : (5+(y+h)/10)%10=5+(y+h)/10 :=
    Nat.mod_eq_of_lt (by omega)
  simp only [reflected,high,Nat.add_zero] at image
  omega

theorem eighth53_upper (y z lo h : Nat)
    (hy : y=2 ∨ y=11) (hz : z≤18) (hh : h≤1) :
    reflected y z lo h≤12 := by
  unfold reflected
  rcases hy with rfl | rfl <;> omega

theorem ninth52_seven_sixteen (y z h : Nat)
    (hy : y=2 ∨ y=11) (hz : z≤18) (hh : h≤1)
    (image : reflected y z (y/10) h=9) : z=7 ∨ z=16 := by
  have quotient_bound : (z+h)/10≤1 := by omega
  rcases hy with rfl | rfl
  · have high : (2+(z+h)/10)%10=2+(z+h)/10 :=
      Nat.mod_eq_of_lt (by omega)
    change z%10+(2+(z+h)/10)%10=9 at image
    rw [high] at image
    omega
  · have high : (11+(z+h)/10)%10=1+(z+h)/10 := by omega
    change (z+1)%10+(11+(z+h)/10)%10=9 at image
    rw [high] at image
    omega

elab "p196R13FiveSource" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal53IncomingBoundsAlgebra
    `W20ScalarT240.Terminal53IncomingBounds.five_source_of_image)
elab "p196R13TenSource" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal53IncomingBoundsAlgebra
    `W20ScalarT240.Terminal53IncomingBounds.ten_source_of_image)
elab "p196R13FiveFourth" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal53IncomingBoundsAlgebra
    `W20ScalarT240.Terminal53IncomingBounds.five_fourth_source)
elab "p196R13TenFourth" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal53IncomingBoundsAlgebra
    `W20ScalarT240.Terminal53IncomingBounds.ten_fourth_source)
elab "p196R13LowThree" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal53IncomingBoundsAlgebra
    `W20ScalarT240.Terminal53IncomingBounds.low3_bound)

private abbrev five_source := p196R13FiveSource
private abbrev ten_source := p196R13TenSource
private abbrev five_fourth := p196R13FiveFourth
private abbrev ten_fourth := p196R13TenFourth
private abbrev low_three := p196R13LowThree

elab "p196R13TakeValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal53IncomingBoundsAlgebra
    `W20ScalarT240.Terminal53IncomingBounds.take_value)
private abbrev take_value := p196R13TakeValue

theorem outer_prefix52 (s t u v w z f : Nat)
    (hsrc : Source52 s t) (hu : u≤18) (hv : v≤18)
    (hw : w≤18) (hz : z≤18) (hf : f≤1)
    (hp : (row53wide s t u v w z f).take 5=[12,10,5,6,2] ∨
      (row53wide s t u v w z f).take 5=[12,14,10,11,6]) :
    w=9 ∧ (z+f)/10=0 ∧
      (((u=3 ∨ u=12) ∧ v=12) ∨ ((u=4 ∨ u=13) ∧ v=16)) := by
  have hE : (z+f)/10≤1 := by omega
  have hD : cut5wide w z f≤1 := by unfold cut5wide; omega
  have hL := low_three s t hsrc
  rcases hp with first | second
  · have small : row53 s t u v (cut5wide w z f)=[12,10,5,6] := by
      simpa only [List.take_take,wide_four] using congrArg (List.take 4) first
    have h3 : (row53 s t u v (cut5wide w z f)).take 3=[12,10,5] := by
      simpa only [] using congrArg (List.take 3) small
    have selectedU := five_source s t u v (cut5wide w z f) hsrc hu hv hD h3
    have h4 := congrArg (fun q : List Nat => q.getD 3 0) small
    change (row53 s t u v (cut5wide w z f)).getD 3 0=6 at h4
    rw [(coordinate_image s t u v (cut5wide w z f)).2.2] at h4
    have selectedV := five_fourth u v (cut5wide w z f) (low3 s t)
      selectedU hv hD hL h4
    have h5 := take_value _ [12,10,5,6,2] 5 4 (by decide) first
    change (row53wide s t u v w z f).getD 4 0=2 at h5
    rw [wide_fifth] at h5
    have image : reflected v w ((v+(u+low3 s t)/10)/10) ((z+f)/10)=2 := by
      simpa only [reflected,cut5wide] using h5
    have out := five_two_source u v w ((z+f)/10) (low3 s t)
      selectedU selectedV hw hE hL image
    exact ⟨out.2.1,out.2.2,Or.inl ⟨selectedU,out.1⟩⟩
  · have small : row53 s t u v (cut5wide w z f)=[12,14,10,11] := by
      simpa only [List.take_take,wide_four] using congrArg (List.take 4) second
    have h3 : (row53 s t u v (cut5wide w z f)).take 3=[12,14,10] := by
      simpa only [] using congrArg (List.take 3) small
    have selectedU := ten_source s t u v (cut5wide w z f) hsrc hu hv hD h3
    have h4 := congrArg (fun q : List Nat => q.getD 3 0) small
    change (row53 s t u v (cut5wide w z f)).getD 3 0=11 at h4
    rw [(coordinate_image s t u v (cut5wide w z f)).2.2] at h4
    have selectedV := ten_fourth u v (cut5wide w z f) (low3 s t)
      selectedU hv hD hL h4
    have h5 := take_value _ [12,14,10,11,6] 5 4 (by decide) second
    change (row53wide s t u v w z f).getD 4 0=6 at h5
    rw [wide_fifth] at h5
    have image : reflected v w ((v+(u+low3 s t)/10)/10) ((z+f)/10)=6 := by
      simpa only [reflected,cut5wide] using h5
    have out := ten_six_source u v w ((z+f)/10) (low3 s t)
      selectedU selectedV hw hE hL image
    exact ⟨out.2.1,out.2.2,Or.inr ⟨selectedU,out.1⟩⟩

theorem outer_source52 (s t u v w z f : Nat)
    (hsrc : Source52 s t) (hu : u≤18) (hv : v≤18)
    (hw : w≤18) (hz : z≤18) (hf : f≤1)
    (hp : (row53wide s t u v w z f).take 5=[12,10,5,6,2] ∨
      (row53wide s t u v w z f).take 5=[12,14,10,11,6])
    (sixth : (row53wide s t u v w z f).getD 5 0=15) :
    w=9 ∧ z=5 ∧ (v+(u+low3 s t)/10)/10=1 ∧ (z+f)/10=0 ∧
      (((u=3 ∨ u=12) ∧ v=12) ∨ ((u=4 ∨ u=13) ∧ v=16)) := by
  have out := outer_prefix52 s t u v w z f hsrc hu hv hw hz hf hp
  have hL := low_three s t hsrc
  have low : (v+(u+low3 s t)/10)/10=1 := by
    rcases out.2.2 with first | second
    · rcases first with ⟨huv,rfl⟩
      rcases huv with rfl | rfl <;> omega
    · rcases second with ⟨huv,rfl⟩
      rcases huv with rfl | rfl <;> omega
  rw [wide_sixth,out.1,low,out.2.1] at sixth
  have image : (z+1)%10+9=15 := sixth
  have zfive := seventh52_five z f hz hf out.2.1 image
  exact ⟨out.1,zfive,low,out.2.1,out.2.2⟩

#print axioms thirteen_incoming
#print axioms middle_eighth52
#print axioms middle_eighth53_lower
#print axioms five_two_source
#print axioms ten_six_source
#print axioms seventh52_five
#print axioms eighth52_two_eleven
#print axioms eighth53_upper
#print axioms ninth52_seven_sixteen
#print axioms outer_prefix52
#print axioms outer_source52
end W20ScalarT240.Terminal56SixSixteenTwelveSixteenThirteenIncoming
