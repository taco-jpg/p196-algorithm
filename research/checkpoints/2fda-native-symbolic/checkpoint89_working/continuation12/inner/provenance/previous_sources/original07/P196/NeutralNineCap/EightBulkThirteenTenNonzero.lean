import P196.NeutralNineCap.EightBulkFourteenTenPredecessors
import P196.NeutralNineCap.EightBulkNineThirteenTail

/-! The actual final two windows exclude a zero immediately before
[13,10,1,4]. The middle prefix is the same prefix in both windows.
The phase302 high pad remains4 until the existing first-cell comparison
transfers its exit to the reflected neutral-prefix window. -/
namespace NeutralNineCap.EightBulkThirteenTenNonzero
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkRotation
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "thirteenTenExtendedEven" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourteenTenPredecessors
    `NeutralNineCap.EightBulkFourteenTenPredecessors.extended_even_image))
private theorem four_pad_prefix_exit_one (S : List Nat)
    (hQ : bounded (9::S)) (hzero : exitCarry (9::S) 1=0)
    (hfour : bounded (window (9::S) 1 1 [9] [4] [])) :
    exitCarry (window (9::S) 1 1 [9] [4] []) 0=1 := by
  let T := List.zipWith (·+·) (digits S 1++[9])
    (digits (9::S).reverse 1).reverse
  have h4 : window (9::S) 1 1 [9] [4] []=4::T := by
    simp only [window,digits,List.cons_append,List.nil_append,List.append_nil,
      List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.zero_add,T]
  have h9 : window (9::S) 1 1 [9] [9] []=9::T := by
    simp only [window,digits,List.cons_append,List.nil_append,List.append_nil,
      List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.zero_add,T]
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

private theorem extended_odd_image (D n : Nat) (hr : D+n<10) :
    oddTail [D,6,15,0] n 2=[2*D+n,13,10,1,4] := by
  have hd : (D+n)/10=0 := Nat.div_eq_of_lt hr
  have hm : (D+n)%10=D+n := Nat.mod_eq_of_lt hr
  have hD : D%10=D := Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm,hD] <;> omega

private theorem zero_middle_inverse (a z l : Nat)
    (ha : a=1 ∨ a=10) (hz : z≤18) (hl : l≤1)
    (hzero : (a+(z+l)/10)%10+(z+a/10)%10=0) :
    a=10 ∧ z=9 ∧ l=0 := by
  have hp : (z+l)/10≤1 := by omega
  rcases ha with h1|h10
  · have hm : (1+(z+l)/10)%10=1+(z+l)/10 :=
      Nat.mod_eq_of_lt (by omega)
    simp only [h1,hm,Nat.reduceDiv,Nat.add_zero] at hzero
    omega
  · have hm : (10+(z+l)/10)%10=(z+l)/10 := by omega
    have hzmod : (z+1)%10=0 := by
      simp only [h10,hm,Nat.reduceDiv] at hzero
      omega
    have hz9 : z=9 := by omega
    have hl0 : l=0 := by
      simp only [h10,hm,Nat.reduceDiv] at hzero
      omega
    exact ⟨h10,hz9,hl0⟩

private theorem special_even_window (Q : List Nat) (J : Nat)
    (hzero : exitCarry Q 1=0) :
    window (Q++[9,10,5,9,10]) 1 1
        [exitCarry (Q++[9,10,5,9,10]) 1] [J] []=
      window Q 1 1 [9] [J] []++[0,6,15,0,2] := by
  have hx : exitCarry (Q++[9,10,5,9,10]) 1=1 := by
    simp [exit_append,exitCarry,hzero]
  have hlo : digits (Q++[9,10,5,9,10]) 1=
      digits Q 1++[9,0,6,9,0] := by
    simp [digits_append,digits,hzero]
  have hhi : (digits (Q++[9,10,5,9,10]).reverse 1).reverse=
      (digits Q.reverse 1).reverse++[0,0,6,0,1] := by
    simp [List.reverse_append,digits_append,exitCarry,digits]
  have hz := N76UniformCapGluing.zip_uniform_join
    (digits Q 1++[9]) ([J]++(digits Q.reverse 1).reverse)
    [0,6,9,0,1] [0,0,6,0,1] 0 0
    (by simp [digits_length,Nat.add_comm])
  have hz' : List.zipWith (·+·)
      (digits Q 1++[9,0,6,9,0,1])
      ([J]++((digits Q.reverse 1).reverse++[0,0,6,0,1])) =
      window Q 1 1 [9] [J] []++[0,6,15,0,2] := by
    simpa [window,List.append_assoc] using hz
  simpa only [window,hx,hlo,hhi,List.append_nil,List.append_assoc,
    List.cons_append,List.nil_append] using hz'

/-! Both final windows and the retained bulk refer to the original return. -/
theorem returning_full_not_zero_thirteen_ten_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat)
    (hroot : word 0++R 0=P0++[0,13,10,1,4]) : False := by
  obtain ⟨hXb,hYb,_,he,ho⟩ := tenProfileClosingWindows k R hk h
  let X := word (304*k-2)++R (304*k-2)
  let Y := word (304*k-1)++R (304*k-1)
  change window X 1 1 [exitCarry X 1] [highA 302] []=Y++[2] at he
  change window Y 0 0 [2+exitCarry Y 0] [] [2]=[9]++(word 0++R 0) at ho
  obtain ⟨P,W,a,hX,hY,haopts,hW0⟩ :=
    EightBulkTenClosingProfile.returning_full_nonexceptional_closing_profile
      k R hk h (P0++[0]) 0 (by decide) (by
        simpa only [Nat.add_zero,List.append_assoc,List.singleton_append] using hroot)
  change X=P++[a,5,9,10] at hX
  change Y=W++[6,15,0] at hY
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
  have hPb : bounded P := by
    intro t ht
    apply hXb t
    change t∈X
    rw [hX]
    exact List.mem_append_left _ ht
  have hPn : P≠[] := by
    intro hz
    have hh := congrArg List.length hX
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
  let l := exitCarry Q 1
  have hl : l≤1 := exit_bound Q 1 (by decide) hQb
  have hX5 : X=Q++[z,a,5,9,10] := by
    simpa only [hP,List.append_assoc,List.singleton_append] using hX
  let D := (a+(z+l)/10)%10+(z+a/10)%10
  obtain ⟨V,hwE⟩ := even_window_split Q [a,5,9,10] z 1 1 0 (highA 302)
  have hY4 : Y=V++[D,6,15,0] := by
    have hh := hwE.symm.trans (by simpa only [hX5,Nat.zero_add] using he)
    change V++evenTail [z,a,5,9,10] l 1 0=Y++[2] at hh
    rw [thirteenTenExtendedEven z a l hz hl haopts] at hh
    have hh' : (V++[D,6,15,0])++[2]=Y++[2] := by
      simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hWV : W=V++[D] := by
    have hh : W++[6,15,0]=(V++[D])++[6,15,0] := by
      simpa only [List.append_assoc,List.singleton_append] using hY.symm.trans hY4
    exact List.append_cancel_right hh
  have hVb : bounded V := by
    intro t ht
    apply hYb t
    change t∈Y
    rw [hY4]
    exact List.mem_append_left _ ht
  let n := exitCarry V 0
  have hreset : D+n<10 := by
    rw [hWV,exit_append] at hW0
    change (D+n)/10=0 at hW0
    omega
  obtain ⟨U,hwO⟩ := odd_window_split V [D,6,15,0] 0 2
  have hraw : U++[2*D+n,13,10,1,4]=[9]++(word 0++R 0) := by
    have hh := hwO.symm.trans (by simpa only [hY4] using ho)
    change U++oddTail [D,6,15,0] n 2=[9]++(word 0++R 0) at hh
    rw [extended_odd_image D n hreset] at hh
    exact hh
  have hs : 0=2*D+n := by
    have hh : (U++[2*D+n])++[13,10,1,4]=
        (([9]++P0)++[0])++[13,10,1,4] := by
      simpa only [hroot,List.append_assoc,List.cons_append,List.nil_append] using hraw
    have hp := List.append_cancel_right hh
    have hlast := congrArg (fun L : List Nat => L.getLastD 0) hp
    simpa only [List.getLastD_concat] using hlast.symm
  have hD0 : D=0 := by omega
  have hn0 : n=0 := by omega
  obtain ⟨ha10,hz9,hl0⟩ := zero_middle_inverse a z l haopts hz hl hD0
  have hXS : X=Q++[9,10,5,9,10] := by
    simpa only [ha10,hz9] using hX5
  have hYS : Y=V++[0,6,15,0] := by simpa only [hD0] using hY4
  have hQzero : exitCarry Q 1=0 := hl0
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
    have hh' : (window Q 1 1 [9] [highA 302] [])++[0,6,15,0,2]=
        V++[0,6,15,0,2] := by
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
  omega

theorem returning_cap_not_zero_thirteen_ten_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (hroot : R 0=P0++[0,13,10,1,4]) : False := by
  apply returning_full_not_zero_thirteen_ten_tail k R hk h (word 0++P0)
  simp only [hroot,List.append_assoc]

#print axioms returning_full_not_zero_thirteen_ten_tail
#print axioms returning_cap_not_zero_thirteen_ten_tail
end NeutralNineCap.EightBulkThirteenTenNonzero
