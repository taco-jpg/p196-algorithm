import P196.NeutralNineCap.EightBulkNineTenPredecessors
import P196.NeutralNineCap.EightBulkClosingThirdTen
import P196.NeutralNineCap.EightBulkNineThirteenTail

/-! The actual final pair selects an excluded predecessor before
[9,10,1,4]. The phase302 high pad remains4 until an explicit first-cell
comparison transfers its prefix exit to the existing reflected window. -/
namespace NeutralNineCap.EightBulkNineTenTail
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkClosingPairArithmetic
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "nineTenOddClosingInverse" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkClosingThirdTen
    `NeutralNineCap.EightBulkClosingThirdTen.odd_ten_one_inverse))
macro "nineTenEvenClosingGe" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkClosingThirdTen
    `NeutralNineCap.EightBulkClosingThirdTen.even_fifteen_zero_predecessor_ge))

private theorem last_source_options (a l : Nat)
    (ha : a≤18) (hl : l≤1) (he : 5+(a+l)/10+a%10=9) :
    a=4 ∨ a=13 := by
  by_cases hs : a≤8
  · have hd : (a+l)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : a%10=a := Nat.mod_eq_of_lt (by omega)
    left
    omega
  · by_cases hn : a=9
    · subst a
      omega
    · have hd : (a+l)/10=1 := by omega
      have hm : a%10=a-10 := by omega
      right
      omega

private theorem even_nine_fifteen_inverse
    (a b c d l : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hl : l≤1)
    (he : evenTail [a,b,c,d] l 1 0=[9,15,0,2]) :
    b=5 ∧ c=9 ∧ d=10 ∧ (a=4 ∨ a=13) := by
  let p := (a+l)/10
  let q := (b+p)/10
  let r := (c+q)/10
  have hp : p≤1 := by dsimp only [p]; omega
  have hq : q≤1 := by dsimp only [q]; omega
  have hr : r≤1 := by dsimp only [r]; omega
  rw [even_four_formula] at he
  change
    [(b+p)%10+(a+(b+(c+(d+1)/10)/10)/10)%10,
     (c+q)%10+(b+(c+(d+1)/10)/10)%10,
     (d+r)%10+(c+(d+1)/10)%10,
     (d+r)/10+(d+1)%10]=[9,15,0,2] at he
  simp only [List.cons.injEq,and_true] at he
  obtain ⟨hA,hB,hC,hD⟩ := he
  have hd10 : d=10 := by
    rcases thirdTenTerminalTwo d r hd hr hD with h1|h10
    · have hm : (d+r)%10=1+r := by
        rw [h1]
        exact Nat.mod_eq_of_lt (by omega)
      omega
    · exact h10
  have hlow : (d+r)%10=r := by omega
  have hhigh : (d+1)/10=1 := by omega
  have hcz : r+(c+1)%10=0 := by simpa only [hlow,hhigh] using hC
  have hr0 : r=0 := by omega
  have hc9 : c=9 := by omega
  have hq0 : q=0 := by
    have he : (c+q)/10=0 := hr0
    omega
  have hB' : 9+(b+1)%10=15 := by
    simpa only [hc9,hq0,hhigh,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using hB
  have hb9 : b≤9 := by
    have he : (b+p)/10=0 := hq0
    omega
  have hb5 : b=5 := by omega
  have hpm : (5+p)%10=5+p := Nat.mod_eq_of_lt (by omega)
  have hA' : 5+p+a%10=9 := by
    simpa only [hb5,hc9,hhigh,Nat.reduceAdd,Nat.reduceDiv,
      Nat.add_zero,hpm] using hA
  exact ⟨hb5,hc9,hd10,last_source_options a l ha hl hA'⟩

private theorem extended_even_image (z a e : Nat)
    (hz : z≤18) (he : e≤1) (ha : a=4 ∨ a=13) :
    evenTail [z,a,5,9,10] e 1 0=
      [(a+(z+e)/10)%10+(z+a/10)%10,9,15,0,2] := by
  have hp : (z+e)/10≤1 := by omega
  rcases ha with rfl|rfl
  · have hd : (4+(z+e)/10)/10=0 := Nat.div_eq_of_lt (by omega)
    simp [evenTail,digits,exitCarry,hd]
  · have hd : (13+(z+e)/10)/10=1 := by omega
    simp [evenTail,digits,exitCarry,hd]

private theorem extended_odd_image (D n : Nat) (hr : D+n<10) :
    oddTail [D,9,15,0] n 2=[D+n+(D+1)%10,9,10,1,4] := by
  have hd : (D+n)/10=0 := Nat.div_eq_of_lt hr
  have hm : (D+n)%10=D+n := Nat.mod_eq_of_lt hr
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm]

private theorem small_middle_first (D n s : Nat)
    (hn : n≤1) (hr : D+n<10)
    (hs : s=D+n+(D+1)%10) (hb : s≤9) (hne : s≠9) : D≤3 := by
  by_cases h9 : D=9
  · subst D
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hs
    omega
  · have hm : (D+1)%10=D+1 := Nat.mod_eq_of_lt (by omega)
    omega

private theorem preceding_selection (a z e n D s : Nat)
    (ha : a=4 ∨ a=13) (hz : z≤18) (he : e≤1) (hn : n≤1)
    (hD : D=(a+(z+e)/10)%10+(z+a/10)%10)
    (hr : D+n<10) (hs : s=D+n+(D+1)%10) (hb : s≤9) (hne : s≠9) :
    a=13 ∧ z=9 ∧ e=0 ∧ D=3 ∧ s=7+n := by
  have hsmall : D≤3 := small_middle_first D n s hn hr hs hb hne
  rcases ha with rfl|rfl
  · by_cases hz8 : z≤8
    · have hp : (z+e)/10=0 := Nat.div_eq_of_lt (by omega)
      have hm : z%10=z := Nat.mod_eq_of_lt (by omega)
      simp only [hp,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,hm] at hD
      omega
    · by_cases hz9 : z=9
      · subst z
        have hp : (9+e)/10=e := by omega
        have hm : (4+e)%10=4+e := Nat.mod_eq_of_lt (by omega)
        simp only [hp,hm,Nat.reduceDiv,Nat.add_zero,Nat.reduceMod] at hD
        omega
      · have hp : (z+e)/10=1 := by omega
        have hm : z%10=z-10 := by omega
        simp only [hp,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,hm] at hD
        omega
  · by_cases hz8 : z≤8
    · have hp : (z+e)/10=0 := Nat.div_eq_of_lt (by omega)
      have hm : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
      simp only [hp,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,hm] at hD
      omega
    · by_cases hz9 : z=9
      · subst z
        have hp : (9+e)/10=e := by omega
        have hm : (13+e)%10=3+e := by omega
        simp only [hp,hm,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hD
        have he0 : e=0 := by omega
        have hD3 : D=3 := by omega
        refine ⟨rfl,rfl,he0,hD3,?_⟩
        simp only [hD3,Nat.reduceAdd,Nat.reduceMod] at hs
        omega
      · have hp : (z+e)/10=1 := by omega
        have hm : (z+1)%10=z-9 := by omega
        simp only [hp,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hm] at hD
        omega

private theorem special_even_window (Q : List Nat) (J : Nat)
    (hzero : exitCarry Q 1=0) :
    window (Q++[9,13,5,9,10]) 1 1
        [exitCarry (Q++[9,13,5,9,10]) 1] [J] []=
      window Q 1 1 [9] [J] []++[3,9,15,0,2] := by
  have hx : exitCarry (Q++[9,13,5,9,10]) 1=1 := by
    simp [exit_append,exitCarry,hzero]
  have hlo : digits (Q++[9,13,5,9,10]) 1=
      digits Q 1++[9,3,6,9,0] := by
    simp [digits_append,digits,hzero]
  have hhi : (digits (Q++[9,13,5,9,10]).reverse 1).reverse=
      (digits Q.reverse 1).reverse++[0,3,6,0,1] := by
    simp [List.reverse_append,digits_append,exitCarry,digits]
  have hz := N76UniformCapGluing.zip_uniform_join
    (digits Q 1++[9]) ([J]++(digits Q.reverse 1).reverse)
    [3,6,9,0,1] [0,3,6,0,1] 0 0
    (by simp [digits_length,Nat.add_comm])
  have hz' : List.zipWith (·+·)
      (digits Q 1++[9,3,6,9,0,1])
      ([J]++((digits Q.reverse 1).reverse++[0,3,6,0,1])) =
      window Q 1 1 [9] [J] []++[3,9,15,0,2] := by
    simpa [window,List.append_assoc] using hz
  simpa only [window,hx,hlo,hhi,List.append_nil,List.append_assoc,
    List.cons_append,List.nil_append] using hz'

private theorem four_pad_prefix_exit_one (S : List Nat)
    (hQ : bounded (9::S)) (hzero : exitCarry (9::S) 1=0)
    (hfour : bounded (window (9::S) 1 1 [9] [4] [])) :
    exitCarry (window (9::S) 1 1 [9] [4] []) 0=1 := by
  let T := List.zipWith (·+·) (digits S 1++[9])
    (digits (9::S).reverse 1).reverse
  have h4 : window (9::S) 1 1 [9] [4] []=4::T := by
    simp only [window,List.append_nil]
    rfl
  have h9 : window (9::S) 1 1 [9] [9] []=9::T := by
    simp only [window,List.append_nil]
    rfl
  have hB9 : bounded (window (9::S) 1 1 [9] [9] []) := by
    intro z hz
    rw [h9] at hz
    rcases List.mem_cons.mp hz with hz|hz
    · subst z
      decide
    · apply hfour z
      rw [h4]
      exact List.mem_cons_of_mem 4 hz
  have he := EightBulkNineThirteenTail.neutral_prefix_window_exit_one
    (9::S) hQ hzero hB9
  have heq : exitCarry (window (9::S) 1 1 [9] [4] []) 0=
      exitCarry (window (9::S) 1 1 [9] [9] []) 0 := by
    rw [h4,h9]
    rfl
  exact heq.trans he

/-- The true final pair and the actual opening/crop edges exclude the
exceptional fourth9 before [10,1,4] at arbitrary cap width. -/
theorem returning_full_not_nine_ten_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (hroot : word 0++R 0=P0++[9,10,1,4]) : False := by
  obtain ⟨hXb,hYb,hlen,he,ho⟩ := thirdTenClosingWindows k R hk h
  let X := word (304*k-2)++R (304*k-2)
  let Y := word (304*k-1)++R (304*k-1)
  change window X 1 1 [exitCarry X 1] [highA 302] []=Y++[2] at he
  change window Y 0 0 [2+exitCarry Y 0] [] [2]=[9]++(word 0++R 0) at ho
  have hw : word (304*k-2)=[9,0,16,5,8,3,11,14] := by
    have hm : (304*k-2)%304=302 := by omega
    simp only [word,shift,phase,hm] <;> rfl
  have hlen8 : 8≤X.length := by
    dsimp only [X]
    rw [hw]
    simp
  have hxhead : X.headD 0=9 := by
    dsimp only [X]
    rw [hw]
    rfl
  have hJ : highA 302=4 := rfl
  obtain ⟨P,W,a,b,c,d,A,B,C,hX,hY,heT,hoT⟩ :=
    thirdTenActualSuffixPair X Y (word 0++R 0) P0 1 0 (highA 302) 9 9 10 1
      hlen he ho hroot
  have ha : a≤18 := hXb a (by change a∈X; rw [hX]; simp)
  have hb : b≤18 := hXb b (by change b∈X; rw [hX]; simp)
  have hc : c≤18 := hXb c (by change c∈X; rw [hX]; simp)
  have hd : d≤18 := hXb d (by change d∈X; rw [hX]; simp)
  have hA : A≤18 := hYb A (by change A∈Y; rw [hY]; simp)
  have hB : B≤18 := hYb B (by change B∈Y; rw [hY]; simp)
  have hC : C≤18 := hYb C (by change C∈Y; rw [hY]; simp)
  have hPb : bounded P := by
    intro z hz
    apply hXb z
    change z∈X
    rw [hX]
    exact List.mem_append_left _ hz
  have hWb : bounded W := by
    intro z hz
    apply hYb z
    change z∈Y
    rw [hY]
    exact List.mem_append_left _ hz
  have hl : exitCarry P 1≤1 := exit_bound P 1 (by decide) hPb
  have hm : exitCarry W 0≤1 := exit_bound W 0 (by decide) hWb
  obtain ⟨hB15,hC0,hAm,h9⟩ :=
    nineTenOddClosingInverse A B C (exitCarry W 0) 9 hA hB hC hm hoT
  have hA5 := nineTenEvenClosingGe a b c d (exitCarry P 1) A
    ha hb hc hd hl (by simpa only [hB15,hC0] using heT)
  have hA9 : A=9 := by
    by_cases h9' : A=9
    · exact h9'
    · have hmod : (A+exitCarry W 0)%10=A+exitCarry W 0 :=
        Nat.mod_eq_of_lt hAm
      have hmod1 : (A+1)%10=A+1 := Nat.mod_eq_of_lt (by omega)
      omega
  have hm0 : exitCarry W 0=0 := by omega
  obtain ⟨hb5,hc9,hd10,haopts⟩ := even_nine_fifteen_inverse
    a b c d (exitCarry P 1) ha hb hc hd hl
      (by simpa only [hA9,hB15,hC0] using heT)
  have hX' : X=P++[a,5,9,10] := by simpa only [hb5,hc9,hd10] using hX
  have hY' : Y=W++[9,15,0] := by simpa only [hA9,hB15,hC0] using hY
  have hPn : P≠[] := by
    intro hz
    have hh := congrArg List.length hX'
    simp only [hz,List.nil_append,List.length_cons,List.length_nil] at hh
    omega
  obtain ⟨Q,z,hP⟩ : ∃ Q z, P=Q++[z] := by
    rcases List.eq_nil_or_concat P with hz|⟨Q,z,hP⟩
    · exact False.elim (hPn hz)
    · exact ⟨Q,z,by simpa only [List.concat_eq_append] using hP⟩
  have hQb : bounded Q := by
    intro t ht
    apply hPb t
    rw [hP]
    exact List.mem_append_left _ ht
  have hz : z≤18 := hPb z (by rw [hP]; simp)
  let e := exitCarry Q 1
  have he1 : e≤1 := exit_bound Q 1 (by decide) hQb
  have hX5 : X=Q++[z,a,5,9,10] := by
    simpa only [hP,List.append_assoc,List.singleton_append] using hX'
  let D := (a+(z+e)/10)%10+(z+a/10)%10
  obtain ⟨V,hwE⟩ := even_window_split Q [a,5,9,10] z 1 1 0 (highA 302)
  have hY4 : Y=V++[D,9,15,0] := by
    have hh := hwE.symm.trans (by simpa only [hX5,Nat.zero_add] using he)
    change V++evenTail [z,a,5,9,10] e 1 0=Y++[2] at hh
    rw [extended_even_image z a e hz he1 haopts] at hh
    have hh' : (V++[D,9,15,0])++[2]=Y++[2] := by
      simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hWV : W=V++[D] := by
    have hh : W++[9,15,0]=(V++[D])++[9,15,0] := by
      simpa only [List.append_assoc,List.singleton_append] using hY'.symm.trans hY4
    exact List.append_cancel_right hh
  have hVb : bounded V := by
    intro t ht
    apply hYb t
    change t∈Y
    rw [hY4]
    exact List.mem_append_left _ ht
  let n := exitCarry V 0
  have hn : n≤1 := exit_bound V 0 (by decide) hVb
  have hreset : D+n<10 := by
    rw [hWV,exit_append] at hm0
    change (D+n)/10=0 at hm0
    omega
  have hbulk0 : (word 0).length=8 := rfl
  have hP0n : P0≠[] := by
    intro hz
    have hh := congrArg List.length hroot
    simp only [hz,List.nil_append,List.length_append,hbulk0,
      List.length_cons,List.length_nil] at hh
    omega
  obtain ⟨Q0,s,hP0⟩ : ∃ Q0 s, P0=Q0++[s] := by
    rcases List.eq_nil_or_concat P0 with hz|⟨Q0,s,hP0⟩
    · exact False.elim (hP0n hz)
    · exact ⟨Q0,s,by simpa only [List.concat_eq_append] using hP0⟩
  have hrootzero := EightBulkNineTenZero.returning_full_nine_ten_prefix_zero
    k R hk h P0 hroot
  have hsbound : s≤9 := by
    rw [hP0,exit_append] at hrootzero
    change (s+exitCarry Q0 1)/10=0 at hrootzero
    omega
  have hsne : s≠9 := by
    intro hs9
    apply EightBulkNineTenPredecessors.returning_full_not_nine_nine_ten_tail
      k R hk h Q0
    simpa only [hP0,hs9,List.append_assoc,List.singleton_append] using hroot
  obtain ⟨U,hwO⟩ := odd_window_split V [D,9,15,0] 0 2
  have hraw : U++[D+n+(D+1)%10,9,10,1,4]=[9]++(word 0++R 0) := by
    have hh := hwO.symm.trans (by simpa only [hY4] using ho)
    change U++oddTail [D,9,15,0] n 2=[9]++(word 0++R 0) at hh
    rw [extended_odd_image D n hreset] at hh
    exact hh
  have hs : s=D+n+(D+1)%10 := by
    have hh : (U++[D+n+(D+1)%10])++[9,10,1,4]=
        (([9]++Q0)++[s])++[9,10,1,4] := by
      simpa only [hroot,hP0,List.append_assoc,List.cons_append,List.nil_append]
        using hraw
    have hp := List.append_cancel_right hh
    have hl := congrArg (fun L : List Nat => L.getLastD 0) hp
    simpa only [List.getLastD_concat] using hl.symm
  obtain ⟨ha13,hz9,he0,hD3,hsn⟩ :=
    preceding_selection a z e n D s haopts hz he1 hn rfl hreset hs hsbound hsne
  have hXS : X=Q++[9,13,5,9,10] := by
    simpa only [ha13,hz9] using hX5
  have hYS : Y=V++[3,9,15,0] := by simpa only [hD3] using hY4
  have hQzero : exitCarry Q 1=0 := he0
  have hQlen : 3≤Q.length := by
    have hh := congrArg List.length hXS
    simp only [List.length_append,List.length_cons,List.length_nil] at hh
    omega
  have hQfirst : ∃ S, Q=9::S := by
    cases Q with
    | nil => simp only [List.length_nil] at hQlen; omega
    | cons q S =>
      have hq : q=9 := by
        rw [hXS] at hxhead
        change q=9 at hxhead
        exact hxhead
      exact ⟨S,by rw [hq]⟩
  have hVexact : window Q 1 1 [9] [highA 302] []=V := by
    have hh := he
    rw [hXS,hYS] at hh
    rw [special_even_window Q (highA 302) hQzero] at hh
    have hh' : (window Q 1 1 [9] [highA 302] [])++[3,9,15,0,2]=
        V++[3,9,15,0,2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact List.append_cancel_right hh'
  have hV4 : window Q 1 1 [9] [4] []=V := by simpa only [hJ] using hVexact
  have hB4 : bounded (window Q 1 1 [9] [4] []) := by
    simpa only [hV4] using hVb
  have hVe : exitCarry (window Q 1 1 [9] [4] []) 0=1 := by
    obtain ⟨S,hQ⟩ := hQfirst
    have heS := four_pad_prefix_exit_one S
      (by simpa only [hQ] using hQb)
      (by simpa only [hQ] using hQzero)
      (by simpa only [hQ] using hB4)
    simpa only [hQ] using heS
  have hn1 : n=1 := by
    dsimp only [n]
    simpa only [hV4] using hVe
  have hs8 : s=8 := by omega
  apply EightBulkNineTenPredecessors.returning_full_not_eight_nine_ten_tail
    k R hk h Q0
  simpa only [hP0,hs8,List.append_assoc,List.singleton_append] using hroot

/-- The free-cap statement retains the full eight-cell collar. -/
theorem returning_cap_not_nine_ten_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (hroot : R 0=P0++[9,10,1,4]) : False := by
  apply returning_full_not_nine_ten_tail k R hk h (word 0++P0)
  simp only [hroot,List.append_assoc]

#print axioms returning_full_not_nine_ten_tail
#print axioms returning_cap_not_nine_ten_tail
end NeutralNineCap.EightBulkNineTenTail
