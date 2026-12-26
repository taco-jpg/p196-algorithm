import P196.NeutralNineCap.EightBulkOneEighteenClosing
import P196.NeutralNineCap.EightBulkOneEighteenSixth
import P196.NeutralNineCap.EightBulkSixSixCorridor
import P196.NeutralNineCap.EightBulkCorridorMiddle
import P196.NeutralNineCap.EightBulkWidth

/-! The original three-one-eighteen suffix has incompatible closing and
opening prefixes. Every extracted coefficient belongs to the given full
row, and the phase5 contradiction uses the actual cut-zero corridor. -/
namespace NeutralNineCap.EightBulkThreeOneEighteenExclusion
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkClosingPairArithmetic
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem binary_quotient (x c : Nat) (hx : x≤18) (hc : c≤1) :
    (x+c)/10≤1 := by omega

private theorem bounded_prefix
    (X P S : List Nat) (hX : bounded X) (hrow : X=P++S) : bounded P := by
  intro x hx
  apply hX x
  rw [hrow]
  exact List.mem_append_left S hx

private theorem split_prefix (X P S : List Nat)
    (hX : 8≤X.length) (hrow : X=P++S) (hS : S.length<8) :
    ∃ Q a, P=Q++[a] := by
  have hne : P≠[] := by
    intro hnil
    have hh := congrArg List.length hrow
    simp only [hnil,List.nil_append] at hh
    omega
  rcases List.eq_nil_or_concat P with hnil|⟨Q,a,hP⟩
  · exact False.elim (hne hnil)
  · exact ⟨Q,a,by simpa only [List.concat_eq_append] using hP⟩

private theorem closing_even_six (w z a c : Nat)
    (hw : w≤18) (hc : c≤1)
    (hz : z=8 ∨ z=17) (ha : a=2 ∨ a=11) :
    evenTail [w,z,a,6,9,10] c 1 0=
      [(z+(w+c)/10)%10+(w+z/10)%10,10,8,16,0,2] := by
  have hq := binary_quotient w c hw hc
  rcases hz with rfl|rfl
  · have hd : (8+(w+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (8+(w+c)/10)%10=8+(w+c)/10 :=
      Nat.mod_eq_of_lt (by omega)
    rcases ha with rfl|rfl
    · simp [evenTail,digits,exitCarry,hd,hm]
    · simp [evenTail,digits,exitCarry,hd,hm]
  · have hd : (17+(w+c)/10)/10=1 := by omega
    have hm : (17+(w+c)/10)%10=7+(w+c)/10 := by omega
    rcases ha with rfl|rfl
    · simp [evenTail,digits,exitCarry,hd,hm]
    · simp [evenTail,digits,exitCarry,hd,hm]

private theorem closing_odd_five (E m : Nat) (hc : (E+m)/10=1) :
    oddTail [E,10,8,16,0] m 2=
      [(E+m)%10+(E+1)%10,1,18,12,1,4] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hc]

private theorem full_length (t : Nat) (P : List Nat) :
    8≤(word t++P).length := by
  have hw : (word t).length=8 := by
    simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero]
      using (EightBulkWidth.wordAt_length 0 t)
  simp only [List.length_append,hw]
  omega

private theorem middle_three_selection (E m : Nat)
    (hE : E≤18) (hm : m≤1) (hc : (E+m)/10=1)
    (he : 3=(E+m)%10+(E+1)%10) : E=11 ∧ m=0 := by
  have hlo : 9≤E := by omega
  by_cases h9 : E=9
  · have hr : (E+1)%10=0 := by omega
    have hm1 : m=1 := by omega
    have hr' : (E+m)%10=0 := by omega
    omega
  · have hr : (E+m)%10=E+m-10 := by omega
    have hr' : (E+1)%10=E-9 := by omega
    omega

private theorem source_three_or_twelve (z w c : Nat)
    (hz : z=8 ∨ z=17) (hw : w≤18) (hc : c≤1)
    (he : 11=(z+(w+c)/10)%10+(w+z/10)%10) :
    w=3 ∨ w=12 := by
  have hq := binary_quotient w c hw hc
  rcases hz with rfl|rfl
  · have hm : (8+(w+c)/10)%10=8+(w+c)/10 :=
      Nat.mod_eq_of_lt (by omega)
    simp only [Nat.reduceDiv,Nat.add_zero,hm] at he
    by_cases hlo : w≤8
    · have hd : (w+c)/10=0 := Nat.div_eq_of_lt (by omega)
      have hr : w%10=w := Nat.mod_eq_of_lt (by omega)
      exact Or.inl (by omega)
    · by_cases h9 : w=9
      · have hr : w%10=9 := by omega
        omega
      · have hd : (w+c)/10=1 := by omega
        have hr : w%10=w-10 := by omega
        exact Or.inr (by omega)
  · have hm : (17+(w+c)/10)%10=7+(w+c)/10 := by omega
    simp only [Nat.reduceDiv,hm] at he
    by_cases hlo : w≤8
    · have hd : (w+c)/10=0 := Nat.div_eq_of_lt (by omega)
      have hr : (w+1)%10=w+1 := Nat.mod_eq_of_lt (by omega)
      exact Or.inl (by omega)
    · by_cases h9 : w=9
      · have hr : (w+1)%10=0 := by omega
        omega
      · have hd : (w+c)/10=1 := by omega
        have hr : (w+1)%10=w-9 := by omega
        exact Or.inr (by omega)

private theorem middle_lower (w p c : Nat)
    (hw : w=3 ∨ w=12) (hp : p≤18) (hc : c≤1) :
    2≤(w+(p+c)/10)%10+(p+w/10)%10 := by
  have hq := binary_quotient p c hp hc
  rcases hw with rfl|rfl
  · have hm : (3+(p+c)/10)%10=3+(p+c)/10 :=
      Nat.mod_eq_of_lt (by omega)
    simp only [Nat.reduceDiv,Nat.add_zero,hm]
    omega
  · have hm : (12+(p+c)/10)%10=2+(p+c)/10 := by omega
    simp only [Nat.reduceDiv,hm]
    omega

private theorem closing_even_seven (p w z a c : Nat)
    (hp : p≤18) (hc : c≤1)
    (hw : w=3 ∨ w=12) (hz : z=8 ∨ z=17) (ha : a=2 ∨ a=11) :
    evenTail [p,w,z,a,6,9,10] c 1 0=
      [(w+(p+c)/10)%10+(p+w/10)%10,11,10,8,16,0,2] := by
  have hq := binary_quotient p c hp hc
  rcases hw with rfl|rfl
  · have hd : (3+(p+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (3+(p+c)/10)%10=3+(p+c)/10 :=
      Nat.mod_eq_of_lt (by omega)
    rcases hz with rfl|rfl <;> rcases ha with rfl|rfl <;>
      simp [evenTail,digits,exitCarry,hd,hm]
  · have hd : (12+(p+c)/10)/10=1 := by omega
    have hm : (12+(p+c)/10)%10=2+(p+c)/10 := by omega
    rcases hz with rfl|rfl <;> rcases ha with rfl|rfl <;>
      simp [evenTail,digits,exitCarry,hd,hm]

private theorem closing_odd_six (T n : Nat) (hc : (T+n)/10=0) :
    oddTail [T,11,10,8,16,0] n 2=
      [(T+n)%10+(T+1)%10,3,1,18,12,1,4] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hc]

private theorem odd_root_lower (T n : Nat)
    (hT : 2≤T) (hn : n≤1) (hc : (T+n)/10=0) :
    5≤(T+n)%10+(T+1)%10 := by
  have hh : T+n<10 := by omega
  have hr : (T+n)%10=T+n := Nat.mod_eq_of_lt hh
  by_cases h9 : T=9
  · have hr' : (T+1)%10=0 := by omega
    omega
  · have hr' : (T+1)%10=T+1 := Nat.mod_eq_of_lt (by omega)
    omega

private theorem odd_ten_selection (T n : Nat)
    (hn : n≤1) (hc : (T+n)/10=0)
    (he : 10=(T+n)%10+(T+1)%10) : T=4 ∧ n=1 := by
  have hh : T+n<10 := by omega
  have hr : (T+n)%10=T+n := Nat.mod_eq_of_lt hh
  by_cases h9 : T=9
  · have hr' : (T+1)%10=0 := by omega
    omega
  · have hr' : (T+1)%10=T+1 := Nat.mod_eq_of_lt (by omega)
    omega

private theorem closing_odd_seven (S r : Nat) (hc : (S+r)/10=1) :
    oddTail [S,4,11,10,8,16,0] r 2=
      [(S+r)%10+S%10,10,3,1,18,12,1,4] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hc]

private theorem preceding_root_upper (S r : Nat)
    (hS : S≤18) (hr : r≤1) (hc : (S+r)/10=1) :
    (S+r)%10+S%10≤17 := by
  have hlo : 9≤S := by omega
  by_cases h9 : S=9
  · have hr1 : r=1 := by omega
    simpa only [h9,hr1,Nat.reduceAdd,Nat.reduceMod] using
      (by decide : 9≤(17:Nat))
  · have hm : (S+r)%10=S+r-10 := by omega
    have hm' : S%10=S-10 := by omega
    omega

private theorem closing_prefix_bounds
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (t u : Nat)
    (hroot : word 0++R 0=P0++[t,u,3,1,18,12,1,4]) :
    5≤u ∧ (u=10 → t≤17) := by
  obtain ⟨hXb,hYb,_,he,ho⟩ := thirdTenClosingWindows k R hk h
  let X := word (304*k-2)++R (304*k-2)
  let Y := word (304*k-1)++R (304*k-1)
  change window X 1 1 [exitCarry X 1] [highA 302] []=Y++[2] at he
  change window Y 0 0 [2+exitCarry Y 0] [] [2]=[9]++(word 0++R 0) at ho
  obtain ⟨Q,V,a,z,hX5,hY4,haopts,hzopts,hV1⟩ :=
    EightBulkOneEighteenClosing.returning_full_one_eighteen_closing_profile
      k R hk h (P0++[t,u,3]) (by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot)
  change X=Q++[z,a,6,9,10] at hX5
  change Y=V++[10,8,16,0] at hY4
  have hlenX : 8≤X.length := full_length (304*k-2) (R (304*k-2))
  have hlenY : 8≤Y.length := full_length (304*k-1) (R (304*k-1))
  obtain ⟨Q0,w,hQ⟩ := split_prefix X Q [z,a,6,9,10]
    hlenX hX5 (by decide)
  have hX6 : X=Q0++[w,z,a,6,9,10] := by
    simpa only [hQ,List.append_assoc,List.singleton_append] using hX5
  have hQ0b : bounded Q0 := bounded_prefix X Q0 _ hXb hX6
  have hw : w≤18 := hXb w (by
    change w∈X
    rw [hX6]
    simp)
  let l := exitCarry Q0 1
  have hl : l≤1 := exit_bound Q0 1 (by decide) hQ0b
  let E := (z+(w+l)/10)%10+(w+z/10)%10
  obtain ⟨U,hwE⟩ := even_window_split Q0 [z,a,6,9,10] w 1 1 0 (highA 302)
  have hY5 : Y=U++[E,10,8,16,0] := by
    have hh := hwE.symm.trans (by simpa only [hX6,Nat.zero_add] using he)
    change U++evenTail [w,z,a,6,9,10] l 1 0=Y++[2] at hh
    rw [closing_even_six w z a l hw hl hzopts haopts] at hh
    have hh' : (U++[E,10,8,16,0])++[2]=Y++[2] := by
      simpa only [E,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hVU : V=U++[E] := by
    have hh : V++[10,8,16,0]=(U++[E])++[10,8,16,0] := by
      simpa only [List.append_assoc,List.singleton_append] using hY4.symm.trans hY5
    exact List.append_cancel_right hh
  have hUb : bounded U := bounded_prefix Y U _ hYb hY5
  have hE : E≤18 := hYb E (by
    change E∈Y
    rw [hY5]
    simp)
  let m := exitCarry U 0
  have hm : m≤1 := exit_bound U 0 (by decide) hUb
  have hEcarry : (E+m)/10=1 := by
    simpa only [hVU,exit_append,exitCarry] using hV1
  obtain ⟨Z,hwO⟩ := odd_window_split U [E,10,8,16,0] 0 2
  have hraw : Z++[(E+m)%10+(E+1)%10,1,18,12,1,4]=
      [9]++(word 0++R 0) := by
    have hh := hwO.symm.trans (by simpa only [hY5] using ho)
    change Z++oddTail [E,10,8,16,0] m 2=[9]++(word 0++R 0) at hh
    rw [closing_odd_five E m hEcarry] at hh
    exact hh
  have hthree : 3=(E+m)%10+(E+1)%10 := by
    have hh : (Z++[(E+m)%10+(E+1)%10])++[1,18,12,1,4]=
        ((([9]++P0)++[t,u])++[3])++[1,18,12,1,4] := by
      simpa only [hroot,List.append_assoc,List.cons_append,List.nil_append] using hraw
    have hpref := List.append_cancel_right hh
    have hlast := congrArg (fun L : List Nat => L.getLastD 0) hpref
    simpa only [List.getLastD_concat] using hlast.symm
  obtain ⟨hE11,hm0⟩ := middle_three_selection E m hE hm hEcarry hthree
  have hwopts : w=3 ∨ w=12 := source_three_or_twelve z w l hzopts hw hl (by
    change 11=E
    exact hE11.symm)
  have hY5eleven : Y=U++[11,10,8,16,0] := by
    simpa only [hE11] using hY5
  obtain ⟨S,p,hQ0⟩ := split_prefix X Q0 [w,z,a,6,9,10]
    hlenX hX6 (by decide)
  have hX7 : X=S++[p,w,z,a,6,9,10] := by
    simpa only [hQ0,List.append_assoc,List.singleton_append] using hX6
  have hSb : bounded S := bounded_prefix X S _ hXb hX7
  have hp : p≤18 := hXb p (by
    change p∈X
    rw [hX7]
    simp)
  let e := exitCarry S 1
  have he0 : e≤1 := exit_bound S 1 (by decide) hSb
  let T := (w+(p+e)/10)%10+(p+w/10)%10
  have hTlo : 2≤T := middle_lower w p e hwopts hp he0
  obtain ⟨U0,hwE'⟩ := even_window_split S [w,z,a,6,9,10] p 1 1 0 (highA 302)
  have hY6 : Y=U0++[T,11,10,8,16,0] := by
    have hh := hwE'.symm.trans (by simpa only [hX7,Nat.zero_add] using he)
    change U0++evenTail [p,w,z,a,6,9,10] e 1 0=Y++[2] at hh
    rw [closing_even_seven p w z a e hp he0 hwopts hzopts haopts] at hh
    have hh' : (U0++[T,11,10,8,16,0])++[2]=Y++[2] := by
      simpa only [T,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hUU0 : U=U0++[T] := by
    have hh : U++[11,10,8,16,0]=(U0++[T])++[11,10,8,16,0] := by
      simpa only [List.append_assoc,List.singleton_append] using hY5eleven.symm.trans hY6
    exact List.append_cancel_right hh
  have hU0b : bounded U0 := bounded_prefix Y U0 _ hYb hY6
  let n := exitCarry U0 0
  have hn : n≤1 := exit_bound U0 0 (by decide) hU0b
  have hTcarry : (T+n)/10=0 := by
    have hU0 : exitCarry U 0=0 := hm0
    simpa only [hUU0,exit_append,exitCarry] using hU0
  obtain ⟨Z0,hwO'⟩ := odd_window_split U0 [T,11,10,8,16,0] 0 2
  have hraw' : Z0++[(T+n)%10+(T+1)%10,3,1,18,12,1,4]=
      [9]++(word 0++R 0) := by
    have hh := hwO'.symm.trans (by simpa only [hY6] using ho)
    change Z0++oddTail [T,11,10,8,16,0] n 2=[9]++(word 0++R 0) at hh
    rw [closing_odd_six T n hTcarry] at hh
    exact hh
  have hu : u=(T+n)%10+(T+1)%10 := by
    have hh : (Z0++[(T+n)%10+(T+1)%10])++[3,1,18,12,1,4]=
        ((([9]++P0)++[t])++[u])++[3,1,18,12,1,4] := by
      simpa only [hroot,List.append_assoc,List.cons_append,List.nil_append] using hraw'
    have hpref := List.append_cancel_right hh
    have hlast := congrArg (fun L : List Nat => L.getLastD 0) hpref
    simpa only [List.getLastD_concat] using hlast.symm
  have hulo : 5≤u := by
    rw [hu]
    exact odd_root_lower T n hTlo hn hTcarry
  refine ⟨hulo,?_⟩
  intro hu10
  have he10 : 10=(T+n)%10+(T+1)%10 := by
    simpa only [hu10] using hu
  obtain ⟨hT4,hn1⟩ := odd_ten_selection T n hn hTcarry he10
  have hY6four : Y=U0++[4,11,10,8,16,0] := by
    simpa only [hT4] using hY6
  obtain ⟨L,S0,hU0⟩ := split_prefix Y U0 [4,11,10,8,16,0]
    hlenY hY6four (by decide)
  have hY7 : Y=L++[S0,4,11,10,8,16,0] := by
    simpa only [hU0,List.append_assoc,List.singleton_append] using hY6four
  have hLb : bounded L := bounded_prefix Y L _ hYb hY7
  have hS0 : S0≤18 := hYb S0 (by
    change S0∈Y
    rw [hY7]
    simp)
  let r := exitCarry L 0
  have hr : r≤1 := exit_bound L 0 (by decide) hLb
  have hS0carry : (S0+r)/10=1 := by
    have hU01 : exitCarry U0 0=1 := hn1
    simpa only [hU0,exit_append,exitCarry] using hU01
  obtain ⟨Z1,hwO''⟩ := odd_window_split L [S0,4,11,10,8,16,0] 0 2
  have hraw'' : Z1++[(S0+r)%10+S0%10,10,3,1,18,12,1,4]=
      [9]++(word 0++R 0) := by
    have hh := hwO''.symm.trans (by simpa only [hY7] using ho)
    change Z1++oddTail [S0,4,11,10,8,16,0] r 2=[9]++(word 0++R 0) at hh
    rw [closing_odd_seven S0 r hS0carry] at hh
    exact hh
  have ht : t=(S0+r)%10+S0%10 := by
    have hh : (Z1++[(S0+r)%10+S0%10])++[10,3,1,18,12,1,4]=
        (([9]++P0)++[t])++[10,3,1,18,12,1,4] := by
      simpa only [hroot,hu10,List.append_assoc,List.cons_append,List.nil_append]
        using hraw''
    have hpref := List.append_cancel_right hh
    have hlast := congrArg (fun L : List Nat => L.getLastD 0) hpref
    simpa only [List.getLastD_concat] using hlast.symm
  calc
    t=(S0+r)%10+S0%10 := ht
    _≤17 := preceding_root_upper S0 r hS0 hr hS0carry

private theorem opening_prefix_bound
    (X : Nat → List Nat) (C J : Nat → Nat) (h : OpeningWindows X C J)
    (t : Nat) (ht : t<7) (P S : List Nat) (hs : X t=P++S) :
    exitCarry P (C t)≤1 :=
  exit_bound P (C t) (h.low_binary t ht) (by
    intro z hz
    apply h.source_bounded t ht z
    rw [hs]
    exact List.mem_append_left S hz)

private theorem binary_options (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem root_three_image (c : Nat) (hc : c≤1) :
    evenTail [3,1,18,12,1,4] c 1 0=[4,10,12,4,5,5] := by
  have hd : (3+c)/10=0 := Nat.div_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd]

private theorem four_short_odd (c : Nat) (hc : c≤1) :
    oddTail [4,10,12,4,5] c 5=[9+c,1,5,9,10,10] := by
  have hd : (4+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (4+c)%10=4+c := Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm] <;> omega

private theorem ten_short_even (c : Nat) (hc : c≤1) :
    evenTail [10,1,5,9,10] c 1 0=[2,6,15,0,2] := by
  have hd : (10+c)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hd]

private theorem nine_short_even (c : Nat) (hc : c≤1) :
    evenTail [9,1,5,9,10] c 1 0=[10+c,6,15,0,2] := by
  have hd : (9+c)/10=c := by omega
  have hq : (1+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (1+c)%10=1+c := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hq,hm] <;> omega

private theorem ten_carry_zero (d c : Nat)
    (hd : d=9 ∨ d=10) (he : d=10+c) : c=0 := by omega

private theorem root_u_image (u c : Nat) (hu : u≤18) (hc : c≤1) :
    evenTail [u,3,1,18,12,1,4] c 1 0=
      [3+(u+c)/10+u%10,4,10,12,4,5,5] := by
  have hq := binary_quotient u c hu hc
  have hd : (3+(u+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (3+(u+c)/10)%10=3+(u+c)/10 :=
    Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem leading_four_odd (A e : Nat) (hz : (A+e)/10=0) :
    oddTail [A,4,10,12,4,5] e 5=
      [(A+e)%10+A%10,9,1,5,9,10,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hz]

private theorem two_resets_small (A e n : Nat)
    (hA : (A+e)/10=0)
    (hB : ((A+e)%10+A%10+n)/10=0) : A≤4 := by
  have ha : A+e<10 := by omega
  have hm : (A+e)%10=A+e := Nat.mod_eq_of_lt ha
  have hm' : A%10=A := Nat.mod_eq_of_lt (by omega)
  omega

private theorem u_ten (u c : Nat)
    (hu : u≤18) (hlo : 5≤u) (hc : c≤1)
    (he : 3+(u+c)/10+u%10≤4) : u=10 := by
  by_cases hsmall : u≤8
  · have hm : u%10=u := Nat.mod_eq_of_lt (by omega)
    omega
  · by_cases h9 : u=9
    · have hm : u%10=9 := by omega
      omega
    · have hd : (u+c)/10=1 := by omega
      have hm : u%10=u-10 := by omega
      omega

private theorem root_t_image (t c : Nat) (ht : t≤17) (hc : c≤1) :
    evenTail [t,10,3,1,18,12,1,4] c 1 0=
      [(t+c)/10+(t+1)%10,4,4,10,12,4,5,5] := by
  have hq : (t+c)/10≤1 := by omega
  have hd : (10+(t+c)/10)/10=1 := by omega
  have hm : (10+(t+c)/10)%10=(t+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem first_b_bound (t c : Nat) (ht : t≤17) (hc : c≤1) :
    (t+c)/10+(t+1)%10≤9 := by
  by_cases hlo : t≤8
  · have hd : (t+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (t+1)%10=t+1 := Nat.mod_eq_of_lt (by omega)
    omega
  · by_cases h9 : t=9
    · have hd : (t+c)/10=c := by omega
      have hm : (t+1)%10=0 := by omega
      omega
    · have hd : (t+c)/10=1 := by omega
      have hm : (t+1)%10=t-9 := by omega
      omega

private theorem two_four_odd (e : Nat) (he : e≤1) :
    oddTail [4,4,10,12,4,5] e 5=[8+e,9,1,5,9,10,10] := by
  have hd : (4+e)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (4+e)%10=4+e := Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm] <;> omega

private theorem reset_nine_even (B e : Nat) (hz : (B+e)/10=0) :
    evenTail [B,9,1,5,9,10] e 1 0=[9+B,10,6,15,0,2] := by
  have hb : B<10 := by omega
  have hm : B%10=B := Nat.mod_eq_of_lt hb
  simp [evenTail,digits,exitCarry,hz,hm]

private theorem high_opening_odd (e n : Nat) (he : e≤1) (hn : n≤1) :
    oddTail [17+e,10,6,15,0] n 2=
      [15+2*e+n,1,14,10,1,4] := by
  have hd : (17+e+n)/10=1 := by omega
  have hm : (17+e+n)%10=7+e+n := by omega
  have hm' : (17+e+1)%10=8+e := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm,hm'] <;> omega

private theorem high_opening_even (e n c : Nat)
    (he : e≤1) (hn : n≤1) (hc : c≤1) :
    evenTail [15+2*e+n,1,14,10,1] c 0 4=
      [7+2*e+n,6,6,2,5] := by
  have hd : (15+2*e+n+c)/10=1 := by omega
  have hm : (15+2*e+n)%10=5+2*e+n := by omega
  simp [evenTail,digits,exitCarry,hd,hm] <;> omega

private theorem corridor_coefficient_bounds (e n : Nat)
    (he : e≤1) (hn : n≤1) : 7≤7+2*e+n ∧ 7+2*e+n≤10 := by omega

private theorem corridor_carries (e n : Nat)
    (he : e≤1) (hn : n≤1) (h : 7+2*e+n=9) : e=1 ∧ n=0 := by omega

private theorem small_exit_one (b c : Nat)
    (hb : b≤9) (hc : c≤1) (he : (b+c)/10=1) : b=9 ∧ c=1 := by omega

private theorem nine_zero_input (c : Nat) (hc : c≤1)
    (he : (9+c)/10=0) : c=0 := by omega

private theorem long_nine_odd :
    oddTail [9,4,4,10,12,4,5] 1 5=[9,9,9,1,5,9,10,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry]

private theorem long_nines_even :
    evenTail [9,9,9,1,5,9,10] 0 1 0=[18,18,10,6,15,0,2] := by
  simp [evenTail,digits,exitCarry]

private theorem eighteen_exit_nonzero (c : Nat) : (18+c)/10≠0 := by omega

private theorem opening_resets
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat)
    (hroot : word 0++R 0=P0++[3,1,18,12,1,4]) :
    ∃ V1 V2,
      word 1++R 1=V1++[4,10,12,4,5] ∧ exitCarry V1 0=0 ∧
      word 2++R 2=V2++[9,1,5,9,10] ∧ exitCarry V2 1=0 := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingClosingOpeningWindows k R hk h
  have h0 : X 0=P0++[3,1,18,12,1,4] := hroot
  let c0 := exitCarry P0 (C 0)
  have hc0 : c0≤1 := opening_prefix_bound X C _ hW 0 (by decide) P0 _ h0
  obtain ⟨P1,hw0⟩ := even_window_split P0 [1,18,12,1,4] 3 (C 0) 1 0 9
  have h1 : X 1=P1++[4,10,12,4,5] := by
    have hh := hw0.symm.trans (by simpa only [h0,Nat.zero_add] using hW.window0)
    change P1++evenTail [3,1,18,12,1,4] c0 1 0=X 1++[5] at hh
    rw [root_three_image c0 hc0] at hh
    have hh' : (P1++[4,10,12,4,5])++[5]=X 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hr := EightBulkOneEighteenSixth.returning_full_one_eighteen_sixth_route
    k R hk h P0 3 hroot
  change EightBulkOneEighteenSixth.Route X C 3 at hr
  obtain ⟨_,V3,_,_,d,_,_,_,_,hroute3,_,_,hcases⟩ := hr
  have hdopts : d=9 ∨ d=10 := by
    rcases hcases with hlo|hhi
    · rcases hlo with ⟨_,_,_,_,_,hlo⟩
      exact False.elim ((by decide : ¬EightBulkOneEighteenSixth.LowOptions 3) hlo)
    · exact hhi.2.2.2.1
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := opening_prefix_bound X C _ hW 1 (by decide) P1 _ h1
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [4,10,12,4,5] (C 1) 5
  have h2 : X 2=P2++[9+c1,1,5,9,10] := by
    have hh := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change P2++oddTail [4,10,12,4,5] c1 5=X 2++[10] at hh
    rw [four_short_odd c1 hc1] at hh
    have hh' : (P2++[9+c1,1,5,9,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := opening_prefix_bound X C _ hW 2 (by decide) P2 _ h2
  have hc10 : c1=0 := by
    rcases binary_options c1 hc1 with hz|ho
    · exact hz
    · have h2ten : X 2=P2++[10,1,5,9,10] := by
        simpa only [ho,Nat.reduceAdd] using h2
      obtain ⟨Q3,hw2⟩ := even_window_split P2 [1,5,9,10] 10 (C 2) 1 0 9
      have h3bad : X 3=Q3++[2,6,15,0] := by
        have hh := hw2.symm.trans (by simpa only [h2ten,Nat.zero_add] using hW.window2)
        change Q3++evenTail [10,1,5,9,10] c2 1 0=X 3++[2] at hh
        rw [ten_short_even c2 hc2] at hh
        have hh' : (Q3++[2,6,15,0])++[2]=X 3++[2] := by
          simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
        exact (List.append_cancel_right hh').symm
      have hh : (V3++[d])++[6,15,0]=(Q3++[2])++[6,15,0] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append]
          using hroute3.symm.trans h3bad
      have hd2 : d=2 := by
        have hlast := congrArg (fun L : List Nat => L.getLastD 0)
          (List.append_cancel_right hh)
        simpa only [List.getLastD_concat] using hlast
      have hbad : (2:Nat)=9 ∨ (2:Nat)=10 := by simpa only [hd2] using hdopts
      exact False.elim ((by decide : ¬((2:Nat)=9 ∨ (2:Nat)=10)) hbad)
  have h2nine : X 2=P2++[9,1,5,9,10] := by
    simpa only [hc10,Nat.add_zero] using h2
  obtain ⟨Q3,hw2⟩ := even_window_split P2 [1,5,9,10] 9 (C 2) 1 0 9
  have h3 : X 3=Q3++[10+c2,6,15,0] := by
    have hh := hw2.symm.trans (by simpa only [h2nine,Nat.zero_add] using hW.window2)
    change Q3++evenTail [9,1,5,9,10] c2 1 0=X 3++[2] at hh
    rw [nine_short_even c2 hc2] at hh
    have hh' : (Q3++[10+c2,6,15,0])++[2]=X 3++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hd : d=10+c2 := by
    have hh : (V3++[d])++[6,15,0]=(Q3++[10+c2])++[6,15,0] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroute3.symm.trans h3
    have hlast := congrArg (fun L : List Nat => L.getLastD 0)
      (List.append_cancel_right hh)
    simpa only [List.getLastD_concat] using hlast
  have hc20 : c2=0 := ten_carry_zero d c2 hdopts hd
  exact ⟨P1,P2,h1,hc10,h2nine,hc20⟩

private theorem opening_u_ten
    (X : Nat → List Nat) (C : Nat → Nat)
    (hW : OpeningWindows X C (fun _ => 9))
    (P V1 V2 : List Nat) (u : Nat) (hulo : 5≤u)
    (h0 : X 0=P++[u,3,1,18,12,1,4])
    (hr1 : X 1=V1++[4,10,12,4,5]) (hc1 : exitCarry V1 (C 1)=0)
    (hr2 : X 2=V2++[9,1,5,9,10]) (hc2 : exitCarry V2 (C 2)=0) :
    u=10 := by
  have hu : u≤18 := hW.source_bounded 0 (by decide) u (by rw [h0]; simp)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := opening_prefix_bound X C _ hW 0 (by decide) P _ h0
  let A := 3+(u+c0)/10+u%10
  obtain ⟨P1,hw0⟩ := even_window_split P [3,1,18,12,1,4] u (C 0) 1 0 9
  have h1 : X 1=P1++[A,4,10,12,4,5] := by
    have hh := hw0.symm.trans (by simpa only [h0,Nat.zero_add] using hW.window0)
    change P1++evenTail [u,3,1,18,12,1,4] c0 1 0=X 1++[5] at hh
    rw [root_u_image u c0 hu hc0] at hh
    have hh' : (P1++[A,4,10,12,4,5])++[5]=X 1++[5] := by
      simpa only [A,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hV1 : V1=P1++[A] := by
    have hh : V1++[4,10,12,4,5]=(P1++[A])++[4,10,12,4,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hr1.symm.trans h1
    exact List.append_cancel_right hh
  let e1 := exitCarry P1 (C 1)
  have hAcarry : (A+e1)/10=0 := by
    simpa only [hV1,exit_append,exitCarry] using hc1
  let B := (A+e1)%10+A%10
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [A,4,10,12,4,5] (C 1) 5
  have h2 : X 2=P2++[B,9,1,5,9,10] := by
    have hh := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change P2++oddTail [A,4,10,12,4,5] e1 5=X 2++[10] at hh
    rw [leading_four_odd A e1 hAcarry] at hh
    have hh' : (P2++[B,9,1,5,9,10])++[10]=X 2++[10] := by
      simpa only [B,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hV2 : V2=P2++[B] := by
    have hh : V2++[9,1,5,9,10]=(P2++[B])++[9,1,5,9,10] := by
      simpa only [List.append_assoc,List.singleton_append] using hr2.symm.trans h2
    exact List.append_cancel_right hh
  let e2 := exitCarry P2 (C 2)
  have hBcarry : (B+e2)/10=0 := by
    simpa only [hV2,exit_append,exitCarry] using hc2
  have hA : A≤4 := two_resets_small A e1 e2 hAcarry hBcarry
  exact u_ten u c0 hu hulo hc0 hA

private theorem nine_eight (e : Nat) : 9+(8+e)=17+e := by omega

/-- The two final windows force the actual seventh coefficient to10 and
bound its predecessor. The opening rows then give incompatible exits of
the very same phase3 prefix. -/
theorem returning_full_not_three_one_eighteen_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat)
    (hroot : word 0++R 0=P0++[3,1,18,12,1,4]) : False := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingClosingOpeningWindows k R hk h
  have hlen : 8≤(X 0).length := full_length 0 (R 0)
  obtain ⟨P7,u,hP0⟩ := split_prefix (X 0) P0 [3,1,18,12,1,4]
    hlen hroot (by decide)
  have h7 : X 0=P7++[u,3,1,18,12,1,4] := by
    simpa only [hP0,List.append_assoc,List.singleton_append] using hroot
  obtain ⟨P,t,hP7⟩ := split_prefix (X 0) P7 [u,3,1,18,12,1,4]
    hlen h7 (by decide)
  have h8 : X 0=P++[t,u,3,1,18,12,1,4] := by
    simpa only [hP7,List.append_assoc,List.singleton_append] using h7
  obtain ⟨hulo,htif⟩ := closing_prefix_bounds k R hk h P t u h8
  obtain ⟨V1,V2,hr1,hcV1,hr2,hcV2⟩ := opening_resets k R hk h P0 hroot
  change X 1=V1++[4,10,12,4,5] at hr1
  change X 2=V2++[9,1,5,9,10] at hr2
  change exitCarry V1 (C 1)=0 at hcV1
  change exitCarry V2 (C 2)=0 at hcV2
  have hu10 : u=10 := opening_u_ten X C hW P7 V1 V2 u hulo h7 hr1 hcV1 hr2 hcV2
  have ht : t≤17 := htif hu10
  have h0 : X 0=P++[t,10,3,1,18,12,1,4] := by simpa only [hu10] using h8
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := opening_prefix_bound X C _ hW 0 (by decide) P _ h0
  let b := (t+c0)/10+(t+1)%10
  have hb : b≤9 := first_b_bound t c0 ht hc0
  obtain ⟨P1,hw0⟩ := even_window_split P [10,3,1,18,12,1,4] t (C 0) 1 0 9
  have h1 : X 1=P1++[b,4,4,10,12,4,5] := by
    have hh := hw0.symm.trans (by simpa only [h0,Nat.zero_add] using hW.window0)
    change P1++evenTail [t,10,3,1,18,12,1,4] c0 1 0=X 1++[5] at hh
    rw [root_t_image t c0 ht hc0] at hh
    have hh' : (P1++[b,4,4,10,12,4,5])++[5]=X 1++[5] := by
      simpa only [b,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  let Q1 := P1++[b]
  have h1short : X 1=Q1++[4,4,10,12,4,5] := by
    simpa only [Q1,List.append_assoc,List.singleton_append] using h1
  let e1 := exitCarry Q1 (C 1)
  have he1 : e1≤1 := opening_prefix_bound X C _ hW 1 (by decide) Q1 _ h1short
  obtain ⟨Q2,hw1⟩ := odd_window_split Q1 [4,4,10,12,4,5] (C 1) 5
  have h2 : X 2=Q2++[8+e1,9,1,5,9,10] := by
    have hh := hw1.symm.trans (by simpa only [h1short] using hW.window1)
    change Q2++oddTail [4,4,10,12,4,5] e1 5=X 2++[10] at hh
    rw [two_four_odd e1 he1] at hh
    have hh' : (Q2++[8+e1,9,1,5,9,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hV2 : V2=Q2++[8+e1] := by
    have hh : V2++[9,1,5,9,10]=(Q2++[8+e1])++[9,1,5,9,10] := by
      simpa only [List.append_assoc,List.singleton_append] using hr2.symm.trans h2
    exact List.append_cancel_right hh
  let e2 := exitCarry Q2 (C 2)
  have he2 : e2≤1 := opening_prefix_bound X C _ hW 2 (by decide) Q2 _ h2
  have hBcarry : (8+e1+e2)/10=0 := by
    simpa only [hV2,exit_append,exitCarry] using hcV2
  obtain ⟨Q3,hw2⟩ := even_window_split Q2 [9,1,5,9,10] (8+e1) (C 2) 1 0 9
  have h3 : X 3=Q3++[17+e1,10,6,15,0] := by
    have hh := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change Q3++evenTail [8+e1,9,1,5,9,10] e2 1 0=X 3++[2] at hh
    rw [reset_nine_even (8+e1) e2 hBcarry] at hh
    have hh' : (Q3++[17+e1,10,6,15,0])++[2]=X 3++[2] := by
      simpa only [nine_eight,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  let e3 := exitCarry Q3 (C 3)
  have he3 : e3≤1 := opening_prefix_bound X C _ hW 3 (by decide) Q3 _ h3
  obtain ⟨Q4,hw3⟩ := odd_window_split Q3 [17+e1,10,6,15,0] (C 3) 2
  have h4 : X 4=Q4++[15+2*e1+e3,1,14,10,1] := by
    have hh := hw3.symm.trans (by simpa only [h3] using hW.window3)
    change Q4++oddTail [17+e1,10,6,15,0] e3 2=X 4++[4] at hh
    rw [high_opening_odd e1 e3 he1 he3] at hh
    have hh' : (Q4++[15+2*e1+e3,1,14,10,1])++[4]=X 4++[4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  let e4 := exitCarry Q4 (C 4)
  have he4 : e4≤1 := opening_prefix_bound X C _ hW 4 (by decide) Q4 _ h4
  obtain ⟨Q5,hw4⟩ := even_window_split Q4 [1,14,10,1] (15+2*e1+e3) (C 4) 0 4 9
  have h5 : X 5=Q5++[7+2*e1+e3,6,6,2] := by
    have hh := hw4.symm.trans (by simpa only [h4] using hW.window4)
    change Q5++evenTail [15+2*e1+e3,1,14,10,1] e4 0 4=X 5++[5] at hh
    rw [high_opening_even e1 e3 e4 he1 he3 he4] at hh
    have hh' : (Q5++[7+2*e1+e3,6,6,2])++[5]=X 5++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hs5 : wordAt 0 5++R 5=Q5++[7+2*e1+e3,6,6,2] := by
    change X 5=Q5++[7+2*e1+e3,6,6,2]
    exact h5
  have hsteps : ∀ t, 5≤t → t<15 →
      Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t)
        (wordAt 0 (t+1)++R (t+1)) := by
    intro t _ ht'
    simpa only [wordAt_time,right_frame_time,cutShift,Nat.mul_zero,
      Nat.zero_mod,Nat.add_zero] using
      (existingCorridorMiddleEdge k R hk h t (Nat.lt_trans ht' (by decide : 15<19)))
  have hd9 : 7+2*e1+e3=9 :=
    (EightBulkSixSixCorridor.phase5_small_six_six_corridor
      0 R Q5 (7+2*e1+e3) (corridor_coefficient_bounds e1 e3 he1 he3) hs5 hsteps).1
  obtain ⟨he11,he30⟩ := corridor_carries e1 e3 he1 he3 hd9
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := opening_prefix_bound X C _ hW 1 (by decide) P1 _ h1
  have hfirst : (b+c1)/10=1 := by
    have hh : exitCarry (P1++[b]) (C 1)=1 := he11
    simpa only [exit_append,exitCarry] using hh
  obtain ⟨hb9,hc11⟩ := small_exit_one b c1 hb hc1 hfirst
  have h1nine : X 1=P1++[9,4,4,10,12,4,5] := by
    simpa only [hb9] using h1
  obtain ⟨U2,hw1long⟩ := odd_window_split P1 [9,4,4,10,12,4,5] (C 1) 5
  have h2long : X 2=U2++[9,9,9,1,5,9,10] := by
    have hh := hw1long.symm.trans (by simpa only [h1nine] using hW.window1)
    change U2++oddTail [9,4,4,10,12,4,5] c1 5=X 2++[10] at hh
    rw [hc11,long_nine_odd] at hh
    have hh' : (U2++[9,9,9,1,5,9,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have h2nine : X 2=Q2++[9,9,1,5,9,10] := by
    simpa only [he11,Nat.reduceAdd] using h2
  have hQ2 : Q2=U2++[9] := by
    have hh : Q2++[9,9,1,5,9,10]=(U2++[9])++[9,9,1,5,9,10] := by
      simpa only [List.append_assoc,List.singleton_append] using h2nine.symm.trans h2long
    exact List.append_cancel_right hh
  have he20 : e2=0 := nine_zero_input e2 he2 (by
    simpa only [he11,Nat.reduceAdd] using hBcarry)
  let f2 := exitCarry U2 (C 2)
  have hf2 : f2≤1 := opening_prefix_bound X C _ hW 2 (by decide) U2 _ h2long
  have hreset : (9+f2)/10=0 := by
    have hh : exitCarry Q2 (C 2)=0 := he20
    simpa only [hQ2,exit_append,exitCarry] using hh
  have hf20 : f2=0 := nine_zero_input f2 hf2 hreset
  obtain ⟨U3,hw2long⟩ := even_window_split U2 [9,9,1,5,9,10] 9 (C 2) 1 0 9
  have h3long : X 3=U3++[18,18,10,6,15,0] := by
    have hh := hw2long.symm.trans (by simpa only [h2long,Nat.zero_add] using hW.window2)
    change U3++evenTail [9,9,9,1,5,9,10] f2 1 0=X 3++[2] at hh
    rw [hf20,long_nines_even] at hh
    have hh' : (U3++[18,18,10,6,15,0])++[2]=X 3++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have h3eighteen : X 3=Q3++[18,10,6,15,0] := by
    simpa only [he11,Nat.reduceAdd] using h3
  have hQ3 : Q3=U3++[18] := by
    have hh : Q3++[18,10,6,15,0]=(U3++[18])++[18,10,6,15,0] := by
      simpa only [List.append_assoc,List.singleton_append] using h3eighteen.symm.trans h3long
    exact List.append_cancel_right hh
  have hbad : (18+exitCarry U3 (C 3))/10=0 := by
    have hh : exitCarry Q3 (C 3)=0 := he30
    simpa only [hQ3,exit_append,exitCarry] using hh
  exact eighteen_exit_nonzero (exitCarry U3 (C 3)) hbad

theorem returning_cap_not_three_one_eighteen_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat)
    (hroot : R 0=P0++[3,1,18,12,1,4]) : False := by
  apply returning_full_not_three_one_eighteen_tail k R hk h (word 0++P0)
  simp only [hroot,List.append_assoc]

#print axioms returning_full_not_three_one_eighteen_tail
#print axioms returning_cap_not_three_one_eighteen_tail
end NeutralNineCap.EightBulkThreeOneEighteenExclusion
