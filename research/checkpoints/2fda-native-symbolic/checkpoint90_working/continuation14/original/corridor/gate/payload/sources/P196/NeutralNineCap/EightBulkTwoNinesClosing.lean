import Lean.PrivateName
import P196.NeutralNineCap.EightBulkClosingSixFive
import P196.NeutralNineCap.EightBulkTwoNinesEntry

/-! The fixed root tail [0,7,9,9,5,5,1,4] has a correlated profile
in its two genuine predecessor rows. This is a necessary profile only.
The original returned family, final crop, pads, and actual prefix exits
remain in the physical wrapper. -/
namespace NeutralNineCap.EightBulkTwoNinesClosing
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkClosingPairArithmetic

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "twoNinesClosingTwelvePreimage" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkClosingSixFive
    `NeutralNineCap.EightBulkClosingSixFive.twelve_preimage))
macro "twoNinesClosingSaturatedPrefix" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkClosingSixFive
    `NeutralNineCap.EightBulkClosingSixFive.saturated_prefix_window))
macro "twoNinesClosingFourSuffix" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkClosingPair
    `NeutralNineCap.EightBulkClosingPair.four_suffix))
macro "twoNinesClosingFourSuffixEq" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkClosingPair
    `NeutralNineCap.EightBulkClosingPair.four_suffix_eq))

private theorem five_five_saturation
    (a b c d l A B C m : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hl : l≤1)
    (hA : A≤18) (hB : B≤18) (hC : C≤18) (hm : m≤1)
    (he : evenTail [a,b,c,d] l 1 0=[A,B,C,2])
    (ho : oddTail [A,B,C] m 2=[5,5,1,4]) :
    a=9 ∧ b=2 ∧ c=9 ∧ d=10 ∧ l=1 ∧
      A=12 ∧ B=12 ∧ C=0 ∧ m=0 := by
  obtain ⟨hC0,hB12,hcarry,hx⟩ :=
    existingClosingSmallOddInverse A B C m 5 2 hA hB hC hm (by decide) ho
  have hAB := existingClosingEvenZeroMiddle a b c d l A B
    ha hb hc hd hl (by omega) (by simpa only [hC0] using he)
  have hA9 : 9≤A := by omega
  have hA10 : 10≤A := by
    by_cases h9 : A=9
    · have hm1 : m=1 := by omega
      have he0 : (A+m)%10+(A+1)%10=0 := by
        simp only [h9,hm1,Nat.reduceAdd,Nat.reduceMod]
      omega
    · omega
  have hAm : (A+m)%10=A+m-10 := by omega
  have hA1 : (A+1)%10=A-9 := by omega
  have hA12 : A=12 := by omega
  have hm0 : m=0 := by omega
  obtain ⟨ha9,hb2,hc9,hd10,hl1⟩ :=
    twoNinesClosingTwelvePreimage a b c d l ha hb hc hd hl
      (by simpa only [hA12,hB12,hC0] using he)
  exact ⟨ha9,hb2,hc9,hd10,hl1,hA12,hB12,hC0,hm0⟩

private def oddFour (a b c d m : Nat) : List Nat :=
  [(a+m)%10+(a+(b+(c+(d+1)/10)/10)/10)%10,
   (b+(a+m)/10)%10+(b+(c+(d+1)/10)/10)%10,
   (c+(b+(a+m)/10)/10)%10+(c+(d+1)/10)%10,
   (d+(c+(b+(a+m)/10)/10)/10)%10+(d+1)%10]

private theorem odd_seven_image (a b c d m : Nat)
    (hz : exitCarry [a,b,c,d] m=0) :
    oddTail [a,b,c,d,12,12,0] m 2=
      oddFour a b c d m++[5,5,1,4] := by
  change (d+(c+(b+(a+m)/10)/10)/10)/10=0 at hz
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,oddFour,hz]

private theorem low_zero_nine (d n : Nat) (_hd : d≤18) (hn : n≤1)
    (hz : (d+n)/10=0)
    (he : (d+n)%10+(d+1)%10=9) :
    (d=4 ∧ n=0) ∨ (d=9 ∧ n=0) := by
  have hdn : d+n<10 := by omega
  have hmod : (d+n)%10=d+n := Nat.mod_eq_of_lt hdn
  by_cases h9 : d=9
  · exact Or.inr ⟨h9,by omega⟩
  · have hd8 : d≤8 := by omega
    have hnext : (d+1)%10=d+1 := Nat.mod_eq_of_lt (by omega)
    exact Or.inl ⟨by omega,by omega⟩

private theorem odd_four_options (a b c d m : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hm : m≤1)
    (hz : exitCarry [a,b,c,d] m=0)
    (he : oddFour a b c d m=[0,7,9,9]) :
    ([a,b,c,d]=[9,13,4,4] ∧ m=1) ∨
    ([a,b,c,d]=[10,3,4,9] ∧ m=0) ∨
    ([a,b,c,d]=[0,3,9,9] ∧ m=0) := by
  let p := (a+m)/10
  let q := (b+p)/10
  let r := (c+q)/10
  have hp : p≤1 := by dsimp only [p]; omega
  have hq : q≤1 := by dsimp only [q]; omega
  have hr : r≤1 := by dsimp only [r]; omega
  change (d+r)/10=0 at hz
  change
    [(a+m)%10+(a+(b+(c+(d+1)/10)/10)/10)%10,
     (b+p)%10+(b+(c+(d+1)/10)/10)%10,
     (c+q)%10+(c+(d+1)/10)%10,
     (d+r)%10+(d+1)%10]=[0,7,9,9] at he
  simp only [List.cons.injEq,and_true] at he
  obtain ⟨heA,heB,heC,heD⟩ := he
  rcases low_zero_nine d r hd hr hz heD with ⟨hd4,hr0⟩|⟨hd9,hr0⟩
  · have hcr : c+q<10 := by
      have hh : (c+q)/10=0 := hr0
      omega
    have hcm : (c+q)%10=c+q := Nat.mod_eq_of_lt hcr
    have hcmod : c%10=c := Nat.mod_eq_of_lt (by omega)
    have hC : 2*c+q=9 := by
      have hh := heC
      simp only [hd4,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,hcm,hcmod] at hh
      omega
    have hc4 : c=4 := by omega
    have hq1 : q=1 := by omega
    have hB : (b+p)%10+b%10=7 := by
      simpa only [hd4,hc4,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] using heB
    have hbp : 10≤b+p := by
      have hh : (b+p)/10=1 := hq1
      omega
    have hb10 : 10≤b := by
      by_cases h9 : b=9
      · have hp1 : p=1 := by omega
        simp only [h9,hp1,Nat.reduceAdd,Nat.reduceMod] at hB <;> omega
      · omega
    have hbm : b%10=b-10 := by omega
    have hbpm : (b+p)%10=b+p-10 := by omega
    have hb13 : b=13 := by omega
    have hp1 : p=1 := by omega
    have hA : (a+m)%10+(a+1)%10=0 := by
      simpa only [hd4,hc4,hb13,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] using heA
    have ham : 10≤a+m := by
      have hh : (a+m)/10=1 := hp1
      omega
    have ha9 : a=9 := by
      by_cases h9 : a=9
      · exact h9
      · have ha10 : 10≤a := by omega
        have hmod : (a+m)%10=a+m-10 := by omega
        have hnext : (a+1)%10=a-9 := by omega
        omega
    have hm1 : m=1 := by omega
    exact Or.inl ⟨by simp only [ha9,hb13,hc4,hd4],hm1⟩
  · have hC : (c+q)%10+(c+1)%10=9 := by
      simpa only [hd9,Nat.reduceAdd,Nat.reduceDiv] using heC
    have hcz : (c+q)/10=0 := hr0
    rcases low_zero_nine c q hc hq hcz hC with ⟨hc4,hq0⟩|⟨hc9,hq0⟩
    · have hbp : b+p<10 := by
        have hh : (b+p)/10=0 := hq0
        omega
      have hbpm : (b+p)%10=b+p := Nat.mod_eq_of_lt hbp
      have hbm : b%10=b := Nat.mod_eq_of_lt (by omega)
      have hB : 2*b+p=7 := by
        have hh := heB
        simp only [hd9,hc4,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,hbpm,hbm] at hh
        omega
      have hb3 : b=3 := by omega
      have hp1 : p=1 := by omega
      have hA : (a+m)%10+a%10=0 := by
        simpa only [hd9,hc4,hb3,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] using heA
      have ham : 10≤a+m := by
        have hh : (a+m)/10=1 := hp1
        omega
      have ha10 : 10≤a := by
        by_cases h9 : a=9
        · have hm1 : m=1 := by omega
          simp only [h9,hm1,Nat.reduceAdd,Nat.reduceMod] at hA <;> omega
        · omega
      have hmod : (a+m)%10=a+m-10 := by omega
      have hamod : a%10=a-10 := by omega
      have ha10' : a=10 := by omega
      have hm0 : m=0 := by omega
      exact Or.inr (Or.inl ⟨by simp only [ha10',hb3,hc4,hd9],hm0⟩)
    · have hbp : b+p<10 := by
        have hh : (b+p)/10=0 := hq0
        omega
      have hbpm : (b+p)%10=b+p := Nat.mod_eq_of_lt hbp
      have hB : (b+p)%10+(b+1)%10=7 := by
        simpa only [hd9,hc9,Nat.reduceAdd,Nat.reduceDiv] using heB
      have hb8 : b≤8 := by
        by_cases h9 : b=9
        · have hp0 : p=0 := by omega
          simp only [h9,hp0,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at hB <;> omega
        · omega
      have hnext : (b+1)%10=b+1 := Nat.mod_eq_of_lt (by omega)
      have hb3 : b=3 := by omega
      have hp0 : p=0 := by omega
      have hA : (a+m)%10+a%10=0 := by
        simpa only [hd9,hc9,hb3,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] using heA
      have ham : a+m<10 := by
        have hh : (a+m)/10=0 := hp0
        omega
      have hmod : (a+m)%10=a+m := Nat.mod_eq_of_lt ham
      have hamod : a%10=a := Nat.mod_eq_of_lt (by omega)
      have ha0 : a=0 := by omega
      have hm0 : m=0 := by omega
      exact Or.inr (Or.inr ⟨by simp only [ha0,hb3,hc9,hd9],hm0⟩)

private def zeroFour (a b c d l : Nat) : List Nat :=
  [(b+(a+l)/10)%10+(a+(b+(c+d/10)/10)/10)%10,
   (c+(b+(a+l)/10)/10)%10+(b+(c+d/10)/10)%10,
   (d+(c+(b+(a+l)/10)/10)/10)%10+(c+d/10)%10,
   d%10]

private theorem zero_pad_four_split (Q : List Nat) (a b c d J : Nat) :
    window (Q++[a,b,c,d]) 1 0 [0] [J] []=
      window Q 1 ((a+(b+(c+d/10)/10)/10)/10)
        [(a+exitCarry Q 1)%10] [J] []++
      zeroFour a b c d (exitCarry Q 1) := by
  let l := exitCarry Q 1
  let p := (a+l)/10
  let q := (b+p)/10
  let r := (c+q)/10
  let hi := (a+(b+(c+d/10)/10)/10)/10
  have hlo : digits (Q++[a,b,c,d]) 1=
      digits Q 1++[(a+l)%10,(b+p)%10,(c+q)%10,(d+r)%10] := by
    simp [digits_append,digits,l,p,q,r]
  have hhi : (digits (Q++[a,b,c,d]).reverse 0).reverse=
      (digits Q.reverse hi).reverse++
      [(a+(b+(c+d/10)/10)/10)%10,
       (b+(c+d/10)/10)%10,(c+d/10)%10,d%10] := by
    simp [List.reverse_append,digits_append,digits,exitCarry,hi]
  have hz := List.zipWith_append (f := fun x y : Nat => x+y)
    (l₁ := digits Q 1++[(a+l)%10])
    (l₂ := [J]++(digits Q.reverse hi).reverse)
    (l₁' := [(b+p)%10,(c+q)%10,(d+r)%10,0])
    (l₂' := [(a+(b+(c+d/10)/10)/10)%10,
      (b+(c+d/10)/10)%10,(c+d/10)%10,d%10])
    (by simp [digits_length,Nat.add_comm])
  have hz' : List.zipWith (·+·)
      (digits Q 1++[(a+l)%10,(b+p)%10,(c+q)%10,(d+r)%10,0])
      ([J]++((digits Q.reverse hi).reverse++
        [(a+(b+(c+d/10)/10)/10)%10,
         (b+(c+d/10)/10)%10,(c+d/10)%10,d%10])) =
      window Q 1 hi [(a+l)%10] [J] []++zeroFour a b c d l := by
    simpa only [window,zeroFour,p,q,r,List.append_nil,List.append_assoc,
      List.cons_append,List.nil_append,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.zero_add] using hz
  simpa only [window,hlo,hhi,List.append_nil,List.append_assoc,
    List.cons_append,List.nil_append,l,hi] using hz'

private theorem zero_four_nine_thirteen (a b c d l : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hl : l≤1)
    (hex : exitCarry [a,b,c,d] l=1)
    (he : zeroFour a b c d l=[9,13,4,4]) :
    (a=6 ∨ a=15) ∧ b=3 ∧ c=9 ∧ d=14 := by
  let p := (a+l)/10
  let q := (b+p)/10
  let r := (c+q)/10
  have hp : p≤1 := by dsimp only [p]; omega
  have hq : q≤1 := by dsimp only [q]; omega
  have hr : r≤1 := by dsimp only [r]; omega
  change (d+r)/10=1 at hex
  change
    [(b+p)%10+(a+(b+(c+d/10)/10)/10)%10,
     (c+q)%10+(b+(c+d/10)/10)%10,
     (d+r)%10+(c+d/10)%10,d%10]=[9,13,4,4] at he
  simp only [List.cons.injEq,and_true] at he
  obtain ⟨heA,heB,heC,heD⟩ := he
  have hd14 : d=14 := by omega
  have hddiv : d/10=1 := by omega
  have hdr : (d+r)%10=4+r := by omega
  have hC : r+(c+1)%10=0 := by
    have hh := heC
    rw [hddiv,hdr] at hh
    omega
  have hr0 : r=0 := by omega
  have hc9 : c=9 := by omega
  have hq0 : q=0 := by
    have hh : (c+q)/10=0 := hr0
    omega
  have hB : 9+(b+1)%10=13 := by
    simpa only [hc9,hq0,hddiv,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using heB
  have hb9 : b≤9 := by
    have hh : (b+p)/10=0 := hq0
    omega
  have hb3 : b=3 := by omega
  have hbp : (3+p)%10=3+p := Nat.mod_eq_of_lt (by omega)
  have hA : 3+p+a%10=9 := by
    simpa only [hc9,hddiv,hb3,Nat.reduceAdd,Nat.reduceDiv,
      Nat.add_zero,hbp] using heA
  have hopts : a=6 ∨ a=15 := by
    by_cases hp0 : p=0
    · have hal : a+l<10 := by
        have hh : (a+l)/10=0 := hp0
        omega
      have ham : a%10=a := Nat.mod_eq_of_lt (by omega)
      exact Or.inl (by omega)
    · have hp1 : p=1 := by omega
      have hal : 10≤a+l := by
        have hh : (a+l)/10=1 := hp1
        omega
      have ha10 : 10≤a := by
        by_cases h9 : a=9
        · have ham9 : a%10=9 := by omega
          omega
        · omega
      have ham : a%10=a-10 := by omega
      exact Or.inr (by omega)
  exact ⟨hopts,hb3,hc9,hd14⟩

private theorem zero_four_not_ten_three (a b c d l : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hl : l≤1)
    (hex : exitCarry [a,b,c,d] l=1)
    (he : zeroFour a b c d l=[10,3,4,9]) : False := by
  let p := (a+l)/10
  let q := (b+p)/10
  let r := (c+q)/10
  have hp : p≤1 := by dsimp only [p]; omega
  have hq : q≤1 := by dsimp only [q]; omega
  have hr : r≤1 := by dsimp only [r]; omega
  change (d+r)/10=1 at hex
  change
    [(b+p)%10+(a+(b+(c+d/10)/10)/10)%10,
     (c+q)%10+(b+(c+d/10)/10)%10,
     (d+r)%10+(c+d/10)%10,d%10]=[10,3,4,9] at he
  simp only [List.cons.injEq,and_true] at he
  obtain ⟨_,heB,heC,heD⟩ := he
  have hd9 : d=9 := by omega
  have hr1 : r=1 := by omega
  have hcm : c%10=4 := by
    simpa only [hd9,hr1,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.zero_add,Nat.add_zero] using heC
  have hc14 : c=14 := by
    have hh : (c+q)/10=1 := hr1
    omega
  have hmod : (14+q)%10=4+q := by omega
  have hB : 4+q+(b+1)%10=3 := by
    simpa only [hd9,hc14,Nat.reduceDiv,Nat.add_zero,hmod] using heB
  omega

private theorem zero_four_not_zero_three (a b c d l : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hl : l≤1)
    (hex : exitCarry [a,b,c,d] l=1)
    (he : zeroFour a b c d l=[0,3,9,9]) : False := by
  let p := (a+l)/10
  let q := (b+p)/10
  let r := (c+q)/10
  have hp : p≤1 := by dsimp only [p]; omega
  have hq : q≤1 := by dsimp only [q]; omega
  have hr : r≤1 := by dsimp only [r]; omega
  change (d+r)/10=1 at hex
  change
    [(b+p)%10+(a+(b+(c+d/10)/10)/10)%10,
     (c+q)%10+(b+(c+d/10)/10)%10,
     (d+r)%10+(c+d/10)%10,d%10]=[0,3,9,9] at he
  simp only [List.cons.injEq,and_true] at he
  obtain ⟨heA,heB,heC,heD⟩ := he
  have hd9 : d=9 := by omega
  have hr1 : r=1 := by omega
  have hcm : c%10=9 := by
    simpa only [hd9,hr1,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.zero_add,Nat.add_zero] using heC
  have hc9 : c=9 := by omega
  have hq1 : q=1 := by
    have hh : (c+q)/10=1 := hr1
    omega
  have hbm : b%10=3 := by
    simpa only [hd9,hc9,hq1,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.zero_add,Nat.add_zero] using heB
  have hb13 : b=13 := by
    have hh : (b+p)/10=1 := hq1
    omega
  have hmod : (13+p)%10=3+p := by omega
  have hA : 3+p+(a+1)%10=0 := by
    simpa only [hd9,hc9,hb13,Nat.reduceDiv,Nat.add_zero,hmod] using heA
  omega

/-- The three possible odd-window prefixes are intersected with the same
actual even-window prefix. Only one middle profile remains. -/
theorem closing_zero_seven_two_nines_profile
    (X Y Z P0 : List Nat) (J crop : Nat)
    (hXb : bounded X) (hYb : bounded Y) (hlen : 8≤X.length)
    (he : window X 1 1 [exitCarry X 1] [J] []=Y++[2])
    (ho : window Y 0 0 [2+exitCarry Y 0] [] [2]=[crop]++Z)
    (hz : Z=P0++[0,7,9,9,5,5,1,4]) :
    ∃ Q U a,
      X=Q++[a,3,9,14,9,2,9,10] ∧
      Y=U++[9,13,4,4,12,12,0] ∧
      (a=6 ∨ a=15) ∧ exitCarry U 0=1 ∧
      window Q 1 (a/10) [(a+exitCarry Q 1)%10] [J] []=U := by
  have hz4 : Z=(P0++[0,7,9,9])++[5,5,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hz
  obtain ⟨P,W,a,b,c,d,A,B,C,hX,hY,heT,hoT⟩ :=
    existingClosingSuffixPair X Y Z (P0++[0,7,9,9]) 1 0 J crop 5 5 1
      (by omega) he ho hz4
  have ha : a≤18 := hXb a (by rw [hX]; simp)
  have hb : b≤18 := hXb b (by rw [hX]; simp)
  have hc : c≤18 := hXb c (by rw [hX]; simp)
  have hd : d≤18 := hXb d (by rw [hX]; simp)
  have hA : A≤18 := hYb A (by rw [hY]; simp)
  have hB : B≤18 := hYb B (by rw [hY]; simp)
  have hC : C≤18 := hYb C (by rw [hY]; simp)
  have hPb : bounded P := fun t ht => hXb t (by
    rw [hX]
    exact List.mem_append_left _ ht)
  have hWb : bounded W := fun t ht => hYb t (by
    rw [hY]
    exact List.mem_append_left _ ht)
  have hPl : exitCarry P 1≤1 := exit_bound P 1 (by decide) hPb
  have hWl : exitCarry W 0≤1 := exit_bound W 0 (by decide) hWb
  obtain ⟨ha9,hb2,hc9,hd10,hP1,hA12,hB12,hC0,hW0⟩ :=
    five_five_saturation a b c d (exitCarry P 1) A B C (exitCarry W 0)
      ha hb hc hd hPl hA hB hC hWl heT hoT
  have hXs : X=P++[9,2,9,10] := by
    simpa only [ha9,hb2,hc9,hd10] using hX
  have hYs : Y=W++[12,12,0] := by
    simpa only [hA12,hB12,hC0] using hY
  have hP4 : 4≤P.length := by
    have hh := congrArg List.length hXs
    simp only [List.length_append,List.length_cons,List.length_nil] at hh
    omega
  have hPW : window P 1 0 [0] [J] []=W := by
    have hh : (window P 1 0 [0] [J] [])++[12,12,0,2]=W++[12,12,0,2] := by
      calc
        (window P 1 0 [0] [J] [])++[12,12,0,2] =
            window (P++[9,2,9,10]) 1 1
              [exitCarry (P++[9,2,9,10]) 1] [J] [] :=
          (twoNinesClosingSaturatedPrefix P J hP1).symm
        _=Y++[2] := by simpa only [hXs] using he
        _=W++[12,12,0,2] := by
          simp only [hYs,List.append_assoc,List.cons_append,List.nil_append]
    exact List.append_cancel_right hh
  have hWlen : W.length=P.length+1 := by
    rw [← hPW]
    simp [window,digits_length,Nat.add_comm]
  obtain ⟨U,A1,B1,C1,D1,hWU⟩ := twoNinesClosingFourSuffix W (by omega)
  have hUb : bounded U := fun t ht => hWb t (by
    rw [hWU]
    exact List.mem_append_left _ ht)
  have hA1 : A1≤18 := hWb A1 (by rw [hWU]; simp)
  have hB1 : B1≤18 := hWb B1 (by rw [hWU]; simp)
  have hC1 : C1≤18 := hWb C1 (by rw [hWU]; simp)
  have hD1 : D1≤18 := hWb D1 (by rw [hWU]; simp)
  let m := exitCarry U 0
  have hm : m≤1 := exit_bound U 0 (by decide) hUb
  have hzero4 : exitCarry [A1,B1,C1,D1] m=0 := by
    rw [hWU,exit_append] at hW0
    exact hW0
  have hY7 : Y=U++[A1,B1,C1,D1,12,12,0] := by
    simpa only [hWU,List.append_assoc,List.cons_append,List.nil_append] using hYs
  obtain ⟨V,hOdd⟩ := odd_window_split U [A1,B1,C1,D1,12,12,0] 0 2
  have hraw : V++(oddFour A1 B1 C1 D1 m++[5,5,1,4])=[crop]++Z := by
    have hh := hOdd.symm.trans (by simpa only [hY7] using ho)
    change V++oddTail [A1,B1,C1,D1,12,12,0] m 2=[crop]++Z at hh
    rw [odd_seven_image A1 B1 C1 D1 m hzero4] at hh
    exact hh
  have hraw4 : V++oddFour A1 B1 C1 D1 m=([crop]++P0)++[0,7,9,9] := by
    have hh : (V++oddFour A1 B1 C1 D1 m)++[5,5,1,4]=
        (([crop]++P0)++[0,7,9,9])++[5,5,1,4] := by
      simpa only [hz,List.append_assoc,List.cons_append,List.nil_append] using hraw
    exact List.append_cancel_right hh
  have hoddfour : oddFour A1 B1 C1 D1 m=[0,7,9,9] := by
    unfold oddFour
    apply twoNinesClosingFourSuffixEq V ([crop]++P0)
    exact hraw4
  have hopts := odd_four_options A1 B1 C1 D1 m hA1 hB1 hC1 hD1 hm hzero4 hoddfour
  obtain ⟨Q,e,f,g,j,hPQ⟩ := twoNinesClosingFourSuffix P hP4
  have hQb : bounded Q := fun t ht => hPb t (by
    rw [hPQ]
    exact List.mem_append_left _ ht)
  have he18 : e≤18 := hPb e (by rw [hPQ]; simp)
  have hf18 : f≤18 := hPb f (by rw [hPQ]; simp)
  have hg18 : g≤18 := hPb g (by rw [hPQ]; simp)
  have hj18 : j≤18 := hPb j (by rw [hPQ]; simp)
  let l := exitCarry Q 1
  have hl : l≤1 := exit_bound Q 1 (by decide) hQb
  have hlast1 : exitCarry [e,f,g,j] l=1 := by
    rw [hPQ,exit_append] at hP1
    exact hP1
  let T := window Q 1 ((e+(f+(g+j/10)/10)/10)/10)
    [(e+l)%10] [J] []
  have hTUraw : T++zeroFour e f g j l=U++[A1,B1,C1,D1] := by
    have hh := (zero_pad_four_split Q e f g j J).symm.trans
      (by simpa only [hPQ] using hPW)
    simpa only [T,l,hWU] using hh
  have hfour : zeroFour e f g j l=[A1,B1,C1,D1] := by
    unfold zeroFour
    apply twoNinesClosingFourSuffixEq T U
    exact hTUraw
  have hTU : T=U := by
    have hh : T++[A1,B1,C1,D1]=U++[A1,B1,C1,D1] := by
      simpa only [hfour] using hTUraw
    exact List.append_cancel_right hh
  rcases hopts with ⟨hvals,hm1⟩|⟨hvals,_⟩|⟨hvals,_⟩
  · have heq : zeroFour e f g j l=[9,13,4,4] := hfour.trans hvals
    obtain ⟨heopts,hf3,hg9,hj14⟩ :=
      zero_four_nine_thirteen e f g j l he18 hf18 hg18 hj18 hl hlast1 heq
    have hXfinal : X=Q++[e,3,9,14,9,2,9,10] := by
      simpa only [hPQ,hf3,hg9,hj14,List.append_assoc,
        List.cons_append,List.nil_append] using hXs
    have hYfinal : Y=U++[9,13,4,4,12,12,0] := by
      simpa only [hWU,hvals,List.append_assoc,
        List.cons_append,List.nil_append] using hYs
    have hwindow : window Q 1 (e/10) [(e+exitCarry Q 1)%10] [J] []=U := by
      simpa only [T,hf3,hg9,hj14,l,Nat.reduceDiv,Nat.reduceAdd,
        Nat.add_zero] using hTU
    exact ⟨Q,U,e,hXfinal,hYfinal,heopts,hm1,hwindow⟩
  · exact False.elim (zero_four_not_ten_three e f g j l
      he18 hf18 hg18 hj18 hl hlast1 (hfour.trans hvals))
  · exact False.elim (zero_four_not_zero_three e f g j l
      he18 hf18 hg18 hj18 hl hlast1 (hfour.trans hvals))

/-- The earlier actual opening result supplies the fixed zero-seven
entry. The closing profile uses rows304*k-2 and304*k-1 of the same return. -/
theorem returning_full_two_nines_closing_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (hroot : word 0++R 0=P0++[9,9,5,5,1,4]) :
    ∃ Q U a,
      word (304*k-2)++R (304*k-2)=Q++[a,3,9,14,9,2,9,10] ∧
      word (304*k-1)++R (304*k-1)=U++[9,13,4,4,12,12,0] ∧
      (a=6 ∨ a=15) ∧ exitCarry U 0=1 ∧
      window Q 1 (a/10) [(a+exitCarry Q 1)%10] [highA 302] []=U := by
  obtain ⟨P,hP⟩ :=
    EightBulkTwoNinesEntry.returning_full_two_nines_preceded_by_zero_seven
      k R hk h P0 hroot
  have hz : word 0++R 0=P++[0,7,9,9,5,5,1,4] := by
    simpa only [hP,List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨hXb,hYb,_,he,ho⟩ := existingClosingActualWindows k R hk h
  have hm : (304*k-2)%304=302 := by omega
  have hw : word (304*k-2)=[9,0,16,5,8,3,11,14] := by
    simp only [word,shift,phase,hm] <;> rfl
  have hlen : 8≤(word (304*k-2)++R (304*k-2)).length := by
    rw [hw]
    simp
  exact closing_zero_seven_two_nines_profile
    (word (304*k-2)++R (304*k-2)) (word (304*k-1)++R (304*k-1))
    (word 0++R 0) P (highA 302) 9 hXb hYb hlen he ho hz

theorem returning_cap_two_nines_closing_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (hroot : R 0=P0++[9,9,5,5,1,4]) :
    ∃ Q U a,
      word (304*k-2)++R (304*k-2)=Q++[a,3,9,14,9,2,9,10] ∧
      word (304*k-1)++R (304*k-1)=U++[9,13,4,4,12,12,0] ∧
      (a=6 ∨ a=15) ∧ exitCarry U 0=1 ∧
      window Q 1 (a/10) [(a+exitCarry Q 1)%10] [highA 302] []=U := by
  apply returning_full_two_nines_closing_profile k R hk h (word 0++P0)
  simp only [hroot,List.append_assoc]

#print axioms closing_zero_seven_two_nines_profile
#print axioms returning_full_two_nines_closing_profile
#print axioms returning_cap_two_nines_closing_profile
end NeutralNineCap.EightBulkTwoNinesClosing
