import P196.NeutralNineCap.EightBulkFourteenOneFifth
import P196.NeutralNineCap.EightBulkFourteenOneClosingProfile

/-! The actual final two windows and actual first opening window
restrict the next coefficient of the original fourteen branch.
The middle prefixes are identified by cancellation on the same rows. -/
namespace NeutralNineCap.EightBulkFourteenOneSixth
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkClosingPairArithmetic
open NeutralNineCap.EightBulkFourteenOneFifth
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def SixthOptions (v u : Nat) : Prop :=
  (v=3 ∧ u=9) ∨ (v=5 ∧ (u=4 ∨ u=5 ∨ u=9)) ∨
  (v=12 ∧ 15≤u ∧ u≤18) ∨ (v=14 ∧ 13≤u ∧ u≤18)

private def ClosingOptions (v u : Nat) : Prop :=
  (v=3 ∧ (u≤3 ∨ u=9)) ∨ (v=5 ∧ (u≤5 ∨ u=9)) ∨
  (v=12 ∧ 10≤u ∧ u≤18) ∨ (v=14 ∧ 12≤u ∧ u≤18)

private def middle (a p e : Nat) : Nat :=
  (a+(p+e)/10)%10+(p+a/10)%10

private theorem quotient_binary (a c : Nat) (ha : a≤18) (hc : c≤1) :
    (a+c)/10≤1 := by omega

private theorem closing_phase (k : Nat) (hk : 0<k) :
    (304*k-2)%304=302 := by omega

private theorem prefix_bounded (X P S : List Nat)
    (hX : bounded X) (hrow : X=P++S) : bounded P := by
  intro x hx
  apply hX x
  rw [hrow]
  exact List.mem_append_left S hx

private theorem real_predecessor (X P S : List Nat)
    (hX : 8≤X.length) (hrow : X=P++S) (hS : S.length<8) :
    ∃ Q a, P=Q++[a] := by
  have hne : P≠[] := by
    intro hz
    have hh := congrArg List.length hrow
    simp only [hz,List.nil_append] at hh
    omega
  rcases List.eq_nil_or_concat P with hz|⟨Q,a,hP⟩
  · exact False.elim (hne hz)
  · exact ⟨Q,a,by simpa only [List.concat_eq_append] using hP⟩

private theorem even_five (a l : Nat) (ha : a≤18) (hl : l≤1) :
    evenTail [a,0,7,9,10] l 1 0=
      [(a+l)/10+a%10,7,17,0,2] := by
  have hq := quotient_binary a l ha hl
  have hd : ((a+l)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : ((a+l)/10)%10=(a+l)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem odd_four (b n : Nat) (hc : (b+n)/10=0) :
    oddTail [b,7,17,0] n 2=[2*b+n,15,14,1,4] := by
  have hbn : b+n<10 := by omega
  have hb : b<10 := by omega
  have hbm := Nat.mod_eq_of_lt hb
  have hbnm := Nat.mod_eq_of_lt hbn
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hc,hbm,hbnm,
    Nat.two_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem fifth_halves (v b n : Nat) (hv : FifthOptions v)
    (hn : n≤1) (he : v=2*b+n) :
    (v=3 ∧ b=1 ∧ n=1) ∨ (v=5 ∧ b=2 ∧ n=1) ∨
    (v=12 ∧ b=6 ∧ n=0) ∨ (v=14 ∧ b=7 ∧ n=0) := by
  unfold FifthOptions at hv
  omega

private theorem half_le_seven (v b n : Nat) (hv : FifthOptions v)
    (hn : n≤1) (he : v=2*b+n) : b≤7 := by
  unfold FifthOptions at hv
  omega

private theorem source_options (a l b : Nat)
    (ha : a≤18) (hl : l≤1) (hb : b≤7)
    (he : b=(a+l)/10+a%10) : a=b ∨ a=b+9 := by
  by_cases hlow : a≤8
  · have hd : (a+l)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : a%10=a := Nat.mod_eq_of_lt (by omega)
    exact Or.inl (by omega)
  · by_cases h9 : a=9
    · have hm : a%10=9 := by omega
      omega
    · have hd : (a+l)/10=1 := by omega
      have hm : a%10=a-10 := by omega
      exact Or.inr (by omega)

private theorem even_six (p a e : Nat)
    (hp : p≤18) (ha : a≤18) (he : e≤1) :
    evenTail [p,a,0,7,9,10] e 1 0=
      [middle a p e,(a+(p+e)/10)/10+a%10,7,17,0,2] := by
  have hq := quotient_binary p e hp he
  have hr := quotient_binary a ((p+e)/10) ha hq
  have hd : ((a+(p+e)/10)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : ((a+(p+e)/10)/10)%10=(a+(p+e)/10)/10 :=
    Nat.mod_eq_of_lt (by omega)
  simp [evenTail,middle,digits,exitCarry,hd,hm]

private theorem odd_five (E b m : Nat)
    (hE : E≤18) (hb : b≤7) (hm : m≤1) :
    oddTail [E,b,7,17,0] m 2=
      [(E+m)%10+E%10,2*b+(E+m)/10,15,14,1,4] := by
  have hq := quotient_binary E m hE hm
  have hbm : b%10=b := Nat.mod_eq_of_lt (by omega)
  have hbd : b/10=0 := Nat.div_eq_of_lt (by omega)
  have hd : (b+(E+m)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hr : (b+(E+m)/10)%10=b+(E+m)/10 :=
    Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hbm,hbd,hd,hr,
    Nat.two_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem middle_one_upper (a p e : Nat)
    (ha : a=1 ∨ a=10) (hp : p≤18) (he : e≤1) : middle a p e≤11 := by
  have hq := quotient_binary p e hp he
  rcases ha with rfl|rfl
  · have hm : (1+(p+e)/10)%10=1+(p+e)/10 :=
      Nat.mod_eq_of_lt (by omega)
    have hr : p%10<10 := Nat.mod_lt _ (by decide)
    simp only [middle,Nat.reduceDiv,Nat.add_zero,hm]
    omega
  · have hm : (10+(p+e)/10)%10=(p+e)/10 := by omega
    have hr : (p+1)%10<10 := Nat.mod_lt _ (by decide)
    simp only [middle,Nat.reduceDiv,hm]
    omega

private theorem middle_two_upper (a p e : Nat)
    (ha : a=2 ∨ a=11) (hp : p≤18) (he : e≤1) : middle a p e≤12 := by
  have hq := quotient_binary p e hp he
  rcases ha with rfl|rfl
  · have hm : (2+(p+e)/10)%10=2+(p+e)/10 :=
      Nat.mod_eq_of_lt (by omega)
    have hr : p%10<10 := Nat.mod_lt _ (by decide)
    simp only [middle,Nat.reduceDiv,Nat.add_zero,hm]
    omega
  · have hm : (11+(p+e)/10)%10=1+(p+e)/10 := by omega
    have hr : (p+1)%10<10 := Nat.mod_lt _ (by decide)
    simp only [middle,Nat.reduceDiv,hm]
    omega

private theorem middle_six_lower (a p e : Nat)
    (ha : a=6 ∨ a=15) (hp : p≤18) (he : e≤1) : 5≤middle a p e := by
  have hq := quotient_binary p e hp he
  rcases ha with rfl|rfl
  · have hm : (6+(p+e)/10)%10=6+(p+e)/10 :=
      Nat.mod_eq_of_lt (by omega)
    simp only [middle,Nat.reduceDiv,Nat.add_zero,hm]
    omega
  · have hm : (15+(p+e)/10)%10=5+(p+e)/10 := by omega
    simp only [middle,Nat.reduceDiv,hm]
    omega

private theorem middle_seven_lower (a p e : Nat)
    (ha : a=7 ∨ a=16) (hp : p≤18) (he : e≤1) : 6≤middle a p e := by
  have hq := quotient_binary p e hp he
  rcases ha with rfl|rfl
  · have hm : (7+(p+e)/10)%10=7+(p+e)/10 :=
      Nat.mod_eq_of_lt (by omega)
    simp only [middle,Nat.reduceDiv,Nat.add_zero,hm]
    omega
  · have hm : (16+(p+e)/10)%10=6+(p+e)/10 := by omega
    simp only [middle,Nat.reduceDiv,hm]
    omega

private theorem odd_small (E m q : Nat)
    (hE : E≤q+10) (hm : m≤1) (hc : (E+m)/10=1) :
    (E+m)%10+E%10≤2*q+1 ∨ (E+m)%10+E%10=9 := by
  have hlo : 9≤E := by omega
  by_cases h9 : E=9
  · have hm1 : m=1 := by omega
    right
    simp only [h9,hm1,Nat.reduceAdd,Nat.reduceMod]
  · have hr : (E+m)%10=E+m-10 := by omega
    have hr' : E%10=E-10 := by omega
    left
    omega

private theorem odd_zero_range (E m q : Nat)
    (hE : q≤E) (hm : m≤1) (hc : (E+m)/10=0) :
    2*q≤(E+m)%10+E%10 ∧ (E+m)%10+E%10≤18 := by
  have hlt : E+m<10 := by omega
  have hr : (E+m)%10=E+m := Nat.mod_eq_of_lt hlt
  have hr' : E%10=E := Nat.mod_eq_of_lt (by omega)
  omega

private theorem closing_scalar
    (a p b E l e m n v u : Nat)
    (ha : a≤18) (hp : p≤18) (hl : l≤1) (he : e≤1)
    (hm : m≤1) (hn : n≤1) (hv : FifthOptions v)
    (hb : b=(a+l)/10+a%10) (hE : E=middle a p e)
    (hnE : n=(E+m)/10) (hvE : v=2*b+n)
    (huE : u=(E+m)%10+E%10) : ClosingOptions v u := by
  have hb7 := half_le_seven v b n hv hn hvE
  have hao := source_options a l b ha hl hb7 hb
  rcases fifth_halves v b n hv hn hvE with h3|h5|h12|h14
  · obtain ⟨hv3,hb1,hn1⟩ := h3
    have ha1 : a=1 ∨ a=10 := by simpa only [hb1,Nat.reduceAdd] using hao
    have hEu : E≤11 := by rw [hE]; exact middle_one_upper a p e ha1 hp he
    have hout := odd_small E m 1 hEu hm (hnE.symm.trans hn1)
    exact Or.inl ⟨hv3,by simpa only [←huE,Nat.reduceMul,Nat.reduceAdd] using hout⟩
  · obtain ⟨hv5,hb2,hn1⟩ := h5
    have ha2 : a=2 ∨ a=11 := by simpa only [hb2,Nat.reduceAdd] using hao
    have hEu : E≤12 := by rw [hE]; exact middle_two_upper a p e ha2 hp he
    have hout := odd_small E m 2 hEu hm (hnE.symm.trans hn1)
    exact Or.inr (Or.inl ⟨hv5,by
      simpa only [←huE,Nat.reduceMul,Nat.reduceAdd] using hout⟩)
  · obtain ⟨hv12,hb6,hn0⟩ := h12
    have ha6 : a=6 ∨ a=15 := by simpa only [hb6,Nat.reduceAdd] using hao
    have hEl : 5≤E := by rw [hE]; exact middle_six_lower a p e ha6 hp he
    have hout := odd_zero_range E m 5 hEl hm (hnE.symm.trans hn0)
    exact Or.inr (Or.inr (Or.inl ⟨hv12,by
      simpa only [←huE,Nat.reduceMul] using hout⟩))
  · obtain ⟨hv14,hb7',hn0⟩ := h14
    have ha7 : a=7 ∨ a=16 := by simpa only [hb7',Nat.reduceAdd] using hao
    have hEl : 6≤E := by rw [hE]; exact middle_seven_lower a p e ha7 hp he
    have hout := odd_zero_range E m 6 hEl hm (hnE.symm.trans hn0)
    exact Or.inr (Or.inr (Or.inr ⟨hv14,by
      simpa only [←huE,Nat.reduceMul] using hout⟩))

private theorem actual_closing_sixth
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (u v : Nat) (hv : FifthOptions v)
    (hroot : word 0++R 0=P0++[u,v,15,14,1,4]) :
    ClosingOptions v u := by
  obtain ⟨hXb,hYb,_,he,ho⟩ := thirdTenClosingWindows k R hk h
  let X := word (304*k-2)++R (304*k-2)
  let Y := word (304*k-1)++R (304*k-1)
  change window X 1 1 [exitCarry X 1] [highA 302] []=Y++[2] at he
  change window Y 0 0 [2+exitCarry Y 0] [] [2]=[9]++(word 0++R 0) at ho
  obtain ⟨_,P,W,hX4,hY3,hW0⟩ :=
    EightBulkFourteenOneClosingProfile.returning_full_fourteen_one_closing_profile
      k R hk h (P0++[u,v]) 15 (by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot)
  change X=P++[0,7,9,10] at hX4
  change Y=W++[7,17,0] at hY3
  have hw : word (304*k-2)=[9,0,16,5,8,3,11,14] := by
    have hh := closing_phase k hk
    simp only [word,shift,phase,hh] <;> rfl
  have hlen8 : 8≤X.length := by
    dsimp only [X]
    rw [hw]
    simp
  obtain ⟨Q,a,hP⟩ := real_predecessor X P [0,7,9,10] hlen8 hX4 (by decide)
  have hX5 : X=Q++[a,0,7,9,10] := by
    simpa only [hP,List.append_assoc,List.singleton_append] using hX4
  have hQb : bounded Q := prefix_bounded X Q _ hXb hX5
  have ha : a≤18 := hXb a (by change a∈X; rw [hX5]; simp)
  let l := exitCarry Q 1
  have hl : l≤1 := exit_bound Q 1 (by decide) hQb
  let b := (a+l)/10+a%10
  obtain ⟨V,he5⟩ := even_window_split Q [0,7,9,10] a 1 1 0 (highA 302)
  have hY4 : Y=V++[b,7,17,0] := by
    have hh := he5.symm.trans (by simpa only [hX5,Nat.zero_add] using he)
    change V++evenTail [a,0,7,9,10] l 1 0=Y++[2] at hh
    rw [even_five a l ha hl] at hh
    have hh' : (V++[b,7,17,0])++[2]=Y++[2] := by
      simpa only [b,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hWV : W=V++[b] := by
    have hh : W++[7,17,0]=(V++[b])++[7,17,0] := by
      simpa only [List.append_assoc,List.singleton_append] using hY3.symm.trans hY4
    exact List.append_cancel_right hh
  have hVb : bounded V := prefix_bounded Y V _ hYb hY4
  let n := exitCarry V 0
  have hn : n≤1 := exit_bound V 0 (by decide) hVb
  have hbn0 : (b+n)/10=0 := by
    rw [hWV,exit_append] at hW0
    exact hW0
  obtain ⟨Z,ho4⟩ := odd_window_split V [b,7,17,0] 0 2
  have hraw4 : Z++[2*b+n,15,14,1,4]=[9]++(word 0++R 0) := by
    have hh := ho4.symm.trans (by simpa only [hY4] using ho)
    change Z++oddTail [b,7,17,0] n 2=[9]++(word 0++R 0) at hh
    rw [odd_four b n hbn0] at hh
    exact hh
  have hvE : v=2*b+n := by
    have hh : (Z++[2*b+n])++[15,14,1,4]=
        ((([9]++P0)++[u])++[v])++[15,14,1,4] := by
      simpa only [hroot,List.append_assoc,List.cons_append,List.nil_append] using hraw4
    have ht := congrArg (fun L : List Nat => L.getLastD 0)
      (List.append_cancel_right hh)
    simpa only [List.getLastD_concat] using ht.symm
  have hb7 := half_le_seven v b n hv hn hvE
  obtain ⟨S,p,hQ⟩ := real_predecessor X Q [a,0,7,9,10] hlen8 hX5 (by change 5 < 8; decide)
  have hX6 : X=S++[p,a,0,7,9,10] := by
    simpa only [hQ,List.append_assoc,List.singleton_append] using hX5
  have hSb : bounded S := prefix_bounded X S _ hXb hX6
  have hp : p≤18 := hXb p (by change p∈X; rw [hX6]; simp)
  let e := exitCarry S 1
  have he0 : e≤1 := exit_bound S 1 (by decide) hSb
  have hlp : l=(p+e)/10 := by
    change exitCarry Q 1=(p+exitCarry S 1)/10
    rw [hQ,exit_append]
    rfl
  let E := middle a p e
  obtain ⟨U,he6⟩ := even_window_split S [a,0,7,9,10] p 1 1 0 (highA 302)
  have hY5 : Y=U++[E,b,7,17,0] := by
    have hh := he6.symm.trans (by simpa only [hX6,Nat.zero_add] using he)
    change U++evenTail [p,a,0,7,9,10] e 1 0=Y++[2] at hh
    rw [even_six p a e hp ha he0,←hlp] at hh
    have hh' : (U++[E,b,7,17,0])++[2]=Y++[2] := by
      simpa only [E,b,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hVU : V=U++[E] := by
    have hh : V++[b,7,17,0]=(U++[E])++[b,7,17,0] := by
      simpa only [List.append_assoc,List.singleton_append] using hY4.symm.trans hY5
    exact List.append_cancel_right hh
  have hUb : bounded U := prefix_bounded Y U _ hYb hY5
  have hE : E≤18 := hYb E (by change E∈Y; rw [hY5]; simp)
  let m := exitCarry U 0
  have hm : m≤1 := exit_bound U 0 (by decide) hUb
  have hnE : n=(E+m)/10 := by
    change exitCarry V 0=(E+exitCarry U 0)/10
    rw [hVU,exit_append]
    rfl
  obtain ⟨Z0,ho5⟩ := odd_window_split U [E,b,7,17,0] 0 2
  have hraw5 : Z0++[(E+m)%10+E%10,v,15,14,1,4]=[9]++(word 0++R 0) := by
    have hh := ho5.symm.trans (by simpa only [hY5] using ho)
    change Z0++oddTail [E,b,7,17,0] m 2=[9]++(word 0++R 0) at hh
    rw [odd_five E b m hE hb7 hm,←hnE,←hvE] at hh
    exact hh
  have huE : u=(E+m)%10+E%10 := by
    have hh : (Z0++[(E+m)%10+E%10])++[v,15,14,1,4]=
        (([9]++P0)++[u])++[v,15,14,1,4] := by
      simpa only [hroot,List.append_assoc,List.cons_append,List.nil_append] using hraw5
    have ht := congrArg (fun L : List Nat => L.getLastD 0)
      (List.append_cancel_right hh)
    simpa only [List.getLastD_concat] using ht.symm
  exact closing_scalar a p b E l e m n v u
    ha hp hl he0 hm hn hv rfl rfl hnE hvE huE

private theorem opening_prefix_bound
    (X : Nat → List Nat) (C J : Nat → Nat) (h : OpeningWindows X C J)
    (t : Nat) (ht : t<7) (P S : List Nat) (hs : X t=P++S) :
    exitCarry P (C t)≤1 :=
  exit_bound P (C t) (h.low_binary t ht)
    (prefix_bounded (X t) P S (h.source_bounded t ht) hs)

private theorem opening_six (u v c : Nat)
    (hu : u≤18) (hv : FifthOptions v) (hc : c≤1) :
    evenTail [u,v,15,14,1,4] c 1 0=
      [(v+(u+c)/10)%10+(u+(v+1)/10)%10,
       5+v/10+(v+1)%10,11,6,5,5] := by
  have hq := quotient_binary u c hu hc
  rcases hv with rfl|rfl|rfl|rfl
  · have hd : (3+(u+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (3+(u+c)/10)%10=3+(u+c)/10 :=
      Nat.mod_eq_of_lt (by omega)
    simp [evenTail,digits,exitCarry,hd,hm]
  · have hd : (5+(u+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (5+(u+c)/10)%10=5+(u+c)/10 :=
      Nat.mod_eq_of_lt (by omega)
    simp [evenTail,digits,exitCarry,hd,hm]
  · have hd : (12+(u+c)/10)/10=1 := by omega
    have hm : (12+(u+c)/10)%10=2+(u+c)/10 := by omega
    simp [evenTail,digits,exitCarry,hd,hm]
  · have hd : (14+(u+c)/10)/10=1 := by omega
    have hm : (14+(u+c)/10)%10=4+(u+c)/10 := by omega
    simp [evenTail,digits,exitCarry,hd,hm]

private theorem opening_three (u c e : Nat)
    (hc : c≤1) (he : e≤1) (hu : u≤3 ∨ u=9)
    (hcarry : (((3+(u+c)/10)%10+u%10)+e)/10=1) : u=9 := by
  rcases hu with hsmall|h9
  · have hd : (u+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : u%10=u := Nat.mod_eq_of_lt (by omega)
    simp only [hd,Nat.add_zero,Nat.reduceMod,hm] at hcarry
    omega
  · exact h9

private theorem opening_five (u c e : Nat)
    (hc : c≤1) (he : e≤1) (hu : u≤5 ∨ u=9)
    (hcarry : (((5+(u+c)/10)%10+u%10)+e)/10=1) :
    u=4 ∨ u=5 ∨ u=9 := by
  rcases hu with hsmall|h9
  · have hd : (u+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : u%10=u := Nat.mod_eq_of_lt (by omega)
    simp only [hd,Nat.add_zero,Nat.reduceMod,hm] at hcarry
    omega
  · exact Or.inr (Or.inr h9)

private theorem opening_twelve (u c e : Nat)
    (hc : c≤1) (he : e≤1) (hlo : 10≤u) (hhi : u≤18)
    (hcarry : (((12+(u+c)/10)%10+(u+1)%10)+e)/10=1) :
    15≤u ∧ u≤18 := by
  have hd : (u+c)/10=1 := by omega
  have hm : (u+1)%10=u-9 := by omega
  simp only [hd,Nat.reduceAdd,Nat.reduceMod,hm] at hcarry
  omega

private theorem opening_fourteen (u c e : Nat)
    (hc : c≤1) (he : e≤1) (hlo : 12≤u) (hhi : u≤18)
    (hcarry : (((14+(u+c)/10)%10+(u+1)%10)+e)/10=1) :
    13≤u ∧ u≤18 := by
  have hd : (u+c)/10=1 := by omega
  have hm : (u+1)%10=u-9 := by omega
  simp only [hd,Nat.reduceAdd,Nat.reduceMod,hm] at hcarry
  omega

private theorem intersect_actual (v u c e : Nat)
    (hc : c≤1) (he : e≤1) (hclose : ClosingOptions v u)
    (hcarry : (((v+(u+c)/10)%10+(u+(v+1)/10)%10)+e)/10=1) :
    SixthOptions v u := by
  rcases hclose with ⟨rfl,hu⟩|⟨rfl,hu⟩|⟨rfl,hlo,hhi⟩|⟨rfl,hlo,hhi⟩
  · exact Or.inl ⟨rfl,opening_three u c e hc he hu (by
      simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] using hcarry)⟩
  · exact Or.inr (Or.inl ⟨rfl,opening_five u c e hc he hu (by
      simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] using hcarry)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl,opening_twelve u c e hc he hlo hhi (by
      simpa only [Nat.reduceAdd,Nat.reduceDiv] using hcarry)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl,opening_fourteen u c e hc he hlo hhi (by
      simpa only [Nat.reduceAdd,Nat.reduceDiv] using hcarry)⟩))

/-- Both restrictions are applied to the same actual original root. -/
theorem returning_full_fourteen_one_sixth_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (u v : Nat)
    (hroot : word 0++R 0=P++[u,v,15,14,1,4]) : SixthOptions v u := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) := existingClosingOpeningWindows k R hk h
  have hshort : word 0++R 0=(P++[u])++[v,15,14,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  have hfifth := returning_full_fourteen_one_fifth_profile k R hk h (P++[u]) v hshort
  change FifthProfile X C v at hfifth
  obtain ⟨hv,P1,_,_,H,_,_,h1,_,hP11,_,_,_,_,_,_⟩ := hfifth
  have hclose := actual_closing_sixth k R hk h P u v hv hroot
  have h0 : X 0=P++[u,v,15,14,1,4] := hroot
  have hu : u≤18 := hW.source_bounded 0 (by decide) u (by rw [h0]; simp)
  let c := exitCarry P (C 0)
  have hc : c≤1 := opening_prefix_bound X C _ hW 0 (by decide) P _ h0
  let F := (v+(u+c)/10)%10+(u+(v+1)/10)%10
  let K := 5+v/10+(v+1)%10
  obtain ⟨Q,hw0⟩ := even_window_split P [v,15,14,1,4] u (C 0) 1 0 9
  have h1long : X 1=Q++[F,K,11,6,5] := by
    have hh := hw0.symm.trans (by simpa only [h0,Nat.zero_add] using hW.window0)
    change Q++evenTail [u,v,15,14,1,4] c 1 0=X 1++[5] at hh
    rw [opening_six u v c hu hv hc] at hh
    have hh' : (Q++[F,K,11,6,5])++[5]=X 1++[5] := by
      simpa only [F,K,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hprefix : P1++[H]=(Q++[F])++[K] := by
    have hh : (P1++[H])++[11,6,5]=((Q++[F])++[K])++[11,6,5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append]
        using h1.symm.trans h1long
    exact List.append_cancel_right hh
  have hHK : H=K := by
    have ht := congrArg (fun L : List Nat => L.getLastD 0) hprefix
    simpa only [List.getLastD_concat] using ht
  have hP1 : P1=Q++[F] := by
    have hh : P1++[K]=(Q++[F])++[K] := by simpa only [hHK] using hprefix
    exact List.append_cancel_right hh
  let e := exitCarry Q (C 1)
  have he : e≤1 := opening_prefix_bound X C _ hW 1 (by decide) Q _ h1long
  have hcarry : (F+e)/10=1 := by
    rw [hP1,exit_append] at hP11
    exact hP11
  exact intersect_actual v u c e hc he hclose hcarry

theorem returning_cap_fourteen_one_sixth_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (u v : Nat)
    (hroot : R 0=P++[u,v,15,14,1,4]) : SixthOptions v u := by
  apply returning_full_fourteen_one_sixth_options k R hk h (word 0++P) u v
  simp only [hroot,List.append_assoc]

/-- The retained full bulk supplies the next coefficient. -/
theorem returning_full_fourteen_one_sixth_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (v : Nat)
    (hroot : word 0++R 0=P0++[v,15,14,1,4]) :
    ∃ P u, P0=P++[u] ∧ SixthOptions v u := by
  have hlen8 : 8≤(word 0++R 0).length := by
    have hbulk : (word 0).length=8 := by rfl
    simp only [List.length_append,hbulk]
    exact Nat.le_add_right 8 (R 0).length
  obtain ⟨P,u,hP⟩ := real_predecessor (word 0++R 0) P0 [v,15,14,1,4]
    hlen8 hroot (by change 5 < 8; decide)
  have hroot6 : word 0++R 0=P++[u,v,15,14,1,4] := by
    simpa only [hP,List.append_assoc,List.singleton_append] using hroot
  exact ⟨P,u,hP,returning_full_fourteen_one_sixth_options k R hk h P u v hroot6⟩

#print axioms returning_full_fourteen_one_sixth_options
#print axioms returning_cap_fourteen_one_sixth_options
#print axioms returning_full_fourteen_one_sixth_predecessor
end NeutralNineCap.EightBulkFourteenOneSixth
