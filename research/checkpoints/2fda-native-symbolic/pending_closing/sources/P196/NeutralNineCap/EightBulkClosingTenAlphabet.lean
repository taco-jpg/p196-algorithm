import P196.NeutralNineCap.EightBulkClosingPair

/-! Intersect the genuine final two edges with the existing opening
alphabet. The original free cap and all independent rows are retained.
The second result exposes the actual middle suffix and its prefix carry;
it is a necessary condition, not an independently selectable carry. -/
namespace NeutralNineCap.EightBulkClosingTenAlphabet

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkClosingPairArithmetic

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- The two closing edges remove the three small branches of the
previously established six-value opening alphabet, at arbitrary width. -/
theorem returning_cap_ten_third_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (y : Nat) (hroot : R 0=P++[y,10,4]) :
    y=10 ∨ y=12 ∨ y=14 := by
  let H := word 0++P
  have hword : (word 0).length=8 := rfl
  have hH : H≠[] := by
    intro hz
    have he := congrArg List.length hz
    simp only [H,List.length_append,hword,List.length_nil] at he
    omega
  have hsplit : H=H.dropLast++[H.getLast hH] :=
    (List.dropLast_concat_getLast hH).symm
  have hfull : word 0++R 0=H.dropLast++[H.getLast hH,y,10,4] := by
    calc
      word 0++R 0=H++[y,10,4] := by
        simp only [hroot,H,List.append_assoc]
      _=(H.dropLast++[H.getLast hH])++[y,10,4] :=
        congrArg (fun L : List Nat => L++[y,10,4]) hsplit
      _=H.dropLast++[H.getLast hH,y,10,4] := by
        simp only [List.append_assoc,List.singleton_append]
  have hge := EightBulkClosingPair.returning_full_ten_third_ge_six
    k R hk h H.dropLast (H.getLast hH) y hfull
  have hold := EightBulkTail.returning_right_cap_root_ten_options
    k R hk h P y hroot
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hold
  omega

/-- In the actual odd closing suffix, an even surviving third coefficient
forces zero carry after the first middle coefficient. Both the fourth
coefficient and the remaining middle coefficients are then exact. -/
theorem odd_ten_even_third_inverse
    (A B C m x y : Nat)
    (hA : A≤18) (hB : B≤18) (hC : C≤18) (hm : m≤1)
    (hy : y=10 ∨ y=12 ∨ y=14)
    (ho : oddTail [A,B,C] m 2=[x,y,10,4]) :
    C=5 ∧ (B=5 ∨ B=6 ∨ B=7) ∧ y=2*B ∧
      A+m<10 ∧ x=2*A+m := by
  let p := (A+m)/10
  let q := (B+p)/10
  let r := (C+q)/10
  have hp : p≤1 := by dsimp only [p]; omega
  have hq : q≤1 := by dsimp only [q]; omega
  rw [odd_three_formula] at ho
  change
    [(A+m)%10+(A+(B+C/10)/10)%10,
     (B+p)%10+(B+C/10)%10,
     (C+q)%10+C%10,4+r]=[x,y,10,4] at ho
  simp only [List.cons.injEq,and_true] at ho
  obtain ⟨hx,hyout,hz,hborder⟩ := ho
  have hr0 : r=0 := by omega
  have hCq : C+q<10 := by
    have he : (C+q)/10=0 := hr0
    omega
  have hCm : C%10=C := Nat.mod_eq_of_lt (by omega)
  have hCqm : (C+q)%10=C+q := Nat.mod_eq_of_lt hCq
  have hC5 : C=5 := by omega
  have hq0 : q=0 := by omega
  have hBp : B+p<10 := by
    have he : (B+p)/10=0 := hq0
    omega
  have hBm : B%10=B := Nat.mod_eq_of_lt (by omega)
  have hBpm : (B+p)%10=B+p := Nat.mod_eq_of_lt hBp
  have hyout' : B+p+B=y := by
    simpa only [hC5,Nat.reduceDiv,Nat.add_zero,hBm,hBpm] using hyout
  have hp0 : p=0 := by omega
  have hBopts : B=5 ∨ B=6 ∨ B=7 := by omega
  have hAm : A+m<10 := by
    have he : (A+m)/10=0 := hp0
    omega
  have hAl : (A+m)%10=A+m := Nat.mod_eq_of_lt hAm
  have hAh : (A+(B+C/10)/10)%10=A := by
    have hBC : (B+C/10)/10=0 := by omega
    rw [hBC,Nat.add_zero]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨hC5,hBopts,?_,hAm,?_⟩
  · omega
  · rw [hAl,hAh] at hx
    omega

#print axioms returning_cap_ten_third_options
#print axioms odd_ten_even_third_inverse
end NeutralNineCap.EightBulkClosingTenAlphabet
