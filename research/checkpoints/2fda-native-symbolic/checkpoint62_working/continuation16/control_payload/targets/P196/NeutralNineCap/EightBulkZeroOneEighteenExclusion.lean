import P196.NeutralNineCap.EightBulkOneEighteenClosing
import P196.NeutralNineCap.EightBulkOneEighteenSixth

/-! In the original [0,1,18,12,1,4] branch, the same two closing
windows bound its next predecessor by4. The original first three
opening windows force an incompatible carry at that same root prefix.
All rows remain in the given positive 304*k returned family. -/
namespace NeutralNineCap.EightBulkZeroOneEighteenExclusion
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkClosingPairArithmetic
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem binary_quotient (x c : Nat) (hx : x≤18) (hc : c≤1) :
    (x+c)/10≤1 := by omega

private theorem closing_phase (k : Nat) (hk : 0<k) :
    (304*k-2)%304=302 := by omega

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

private theorem middle_zero_selection (E m : Nat)
    (hE : E≤18) (hm : m≤1) (hc : (E+m)/10=1)
    (he : 0=(E+m)%10+(E+1)%10) : E=9 ∧ m=1 := by
  have hlo : 9≤E := by omega
  by_cases h9 : E=9
  · exact ⟨h9,by omega⟩
  · have hr : (E+m)%10=E+m-10 := by omega
    have hr' : (E+1)%10=E-9 := by omega
    omega

private theorem source_one_or_ten (z w c : Nat)
    (hz : z=8 ∨ z=17) (hw : w≤18) (hc : c≤1)
    (he : 9=(z+(w+c)/10)%10+(w+z/10)%10) :
    w=1 ∨ w=10 := by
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
      · have hd : (w+c)/10=c := by omega
        have hr : w%10=9 := by omega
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
      · have hd : (w+c)/10=c := by omega
        have hr : (w+1)%10=0 := by omega
        omega
      · have hd : (w+c)/10=1 := by omega
        have hr : (w+1)%10=w-9 := by omega
        exact Or.inr (by omega)

private theorem small_middle_bound (w p c : Nat)
    (hw : w=1 ∨ w=10) (hp : p≤18) (hc : c≤1) :
    (w+(p+c)/10)%10+(p+w/10)%10≤11 := by
  have hq := binary_quotient p c hp hc
  rcases hw with rfl|rfl
  · have hm : (1+(p+c)/10)%10=1+(p+c)/10 :=
      Nat.mod_eq_of_lt (by omega)
    have hr : p%10<10 := Nat.mod_lt _ (by decide)
    simp only [Nat.reduceDiv,Nat.add_zero,hm]
    omega
  · have hm : (10+(p+c)/10)%10=(p+c)/10 := by omega
    have hr : (p+1)%10<10 := Nat.mod_lt _ (by decide)
    simp only [Nat.reduceDiv,hm]
    omega

private theorem closing_even_seven (p w z a c : Nat)
    (hp : p≤18) (hc : c≤1)
    (hw : w=1 ∨ w=10) (hz : z=8 ∨ z=17) (ha : a=2 ∨ a=11) :
    evenTail [p,w,z,a,6,9,10] c 1 0=
      [(w+(p+c)/10)%10+(p+w/10)%10,9,10,8,16,0,2] := by
  have hq := binary_quotient p c hp hc
  rcases hw with rfl|rfl
  · have hd : (1+(p+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (1+(p+c)/10)%10=1+(p+c)/10 :=
      Nat.mod_eq_of_lt (by omega)
    rcases hz with rfl|rfl <;> rcases ha with rfl|rfl <;>
      simp [evenTail,digits,exitCarry,hd,hm]
  · have hd : (10+(p+c)/10)/10=1 := by omega
    have hm : (10+(p+c)/10)%10=(p+c)/10 := by omega
    rcases hz with rfl|rfl <;> rcases ha with rfl|rfl <;>
      simp [evenTail,digits,exitCarry,hd,hm]

private theorem closing_odd_six (T n : Nat) (hc : (T+n)/10=1) :
    oddTail [T,9,10,8,16,0] n 2=
      [(T+n)%10+(T+1)%10,0,1,18,12,1,4] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hc]

private theorem odd_first_le_four (T n : Nat)
    (hT : T≤11) (hn : n≤1) (hc : (T+n)/10=1) :
    (T+n)%10+(T+1)%10≤4 := by
  have hlo : 9≤T := by omega
  by_cases h9 : T=9
  · have hn1 : n=1 := by omega
    simpa only [h9,hn1,Nat.reduceAdd,Nat.reduceMod] using
      (by decide : 0≤(4:Nat))
  · have hr : (T+n)%10=T+n-10 := by omega
    have hr' : (T+1)%10=T-9 := by omega
    omega

/-- Closing alone bounds the actual seventh coefficient before this
six-cell suffix. The two middle prefixes are identified on the same row. -/
theorem returning_full_zero_one_eighteen_predecessor_le_four
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (u : Nat)
    (hroot : word 0++R 0=P0++[u,0,1,18,12,1,4]) : u≤4 := by
  obtain ⟨hXb,hYb,_,he,ho⟩ := thirdTenClosingWindows k R hk h
  let X := word (304*k-2)++R (304*k-2)
  let Y := word (304*k-1)++R (304*k-1)
  change window X 1 1 [exitCarry X 1] [highA 302] []=Y++[2] at he
  change window Y 0 0 [2+exitCarry Y 0] [] [2]=[9]++(word 0++R 0) at ho
  obtain ⟨Q,V,a,z,hX5,hY4,haopts,hzopts,hV1⟩ :=
    EightBulkOneEighteenClosing.returning_full_one_eighteen_closing_profile
      k R hk h (P0++[u,0]) (by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot)
  change X=Q++[z,a,6,9,10] at hX5
  change Y=V++[10,8,16,0] at hY4
  have hwbulk : word (304*k-2)=[9,0,16,5,8,3,11,14] := by
    have hm := closing_phase k hk
    simp only [word,shift,phase,hm] <;> rfl
  have hlen8 : 8≤X.length := by
    dsimp only [X]
    rw [hwbulk]
    simp
  obtain ⟨Q0,w,hQ⟩ := split_prefix X Q [z,a,6,9,10]
    hlen8 hX5 (by decide)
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
  have hzero : 0=(E+m)%10+(E+1)%10 := by
    have hh : (Z++[(E+m)%10+(E+1)%10])++[1,18,12,1,4]=
        ((([9]++P0)++[u])++[0])++[1,18,12,1,4] := by
      simpa only [hroot,List.append_assoc,List.cons_append,List.nil_append] using hraw
    have hpref := List.append_cancel_right hh
    have hlast := congrArg (fun L : List Nat => L.getLastD 0) hpref
    simpa only [List.getLastD_concat] using hlast.symm
  obtain ⟨hE9,hm1⟩ := middle_zero_selection E m hE hm hEcarry hzero
  have hwopts : w=1 ∨ w=10 := source_one_or_ten z w l hzopts hw hl (by
    change 9=E
    exact hE9.symm)
  have hY5nine : Y=U++[9,10,8,16,0] := by
    simpa only [hE9] using hY5
  obtain ⟨S,p,hQ0⟩ := split_prefix X Q0 [w,z,a,6,9,10]
    hlen8 hX6 (by decide)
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
  have hT : T≤11 := small_middle_bound w p e hwopts hp he0
  obtain ⟨U0,hwE'⟩ := even_window_split S [w,z,a,6,9,10] p 1 1 0 (highA 302)
  have hY6 : Y=U0++[T,9,10,8,16,0] := by
    have hh := hwE'.symm.trans (by simpa only [hX7,Nat.zero_add] using he)
    change U0++evenTail [p,w,z,a,6,9,10] e 1 0=Y++[2] at hh
    rw [closing_even_seven p w z a e hp he0 hwopts hzopts haopts] at hh
    have hh' : (U0++[T,9,10,8,16,0])++[2]=Y++[2] := by
      simpa only [T,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hUU0 : U=U0++[T] := by
    have hh : U++[9,10,8,16,0]=(U0++[T])++[9,10,8,16,0] := by
      simpa only [List.append_assoc,List.singleton_append] using hY5nine.symm.trans hY6
    exact List.append_cancel_right hh
  have hU0b : bounded U0 := bounded_prefix Y U0 _ hYb hY6
  let n := exitCarry U0 0
  have hn : n≤1 := exit_bound U0 0 (by decide) hU0b
  have hTcarry : (T+n)/10=1 := by
    have hU1 : exitCarry U 0=1 := hm1
    simpa only [hUU0,exit_append,exitCarry] using hU1
  obtain ⟨Z0,hwO'⟩ := odd_window_split U0 [T,9,10,8,16,0] 0 2
  have hraw' : Z0++[(T+n)%10+(T+1)%10,0,1,18,12,1,4]=
      [9]++(word 0++R 0) := by
    have hh := hwO'.symm.trans (by simpa only [hY6] using ho)
    change Z0++oddTail [T,9,10,8,16,0] n 2=[9]++(word 0++R 0) at hh
    rw [closing_odd_six T n hTcarry] at hh
    exact hh
  have hu : u=(T+n)%10+(T+1)%10 := by
    have hh : (Z0++[(T+n)%10+(T+1)%10])++[0,1,18,12,1,4]=
        (([9]++P0)++[u])++[0,1,18,12,1,4] := by
      simpa only [hroot,List.append_assoc,List.cons_append,List.nil_append] using hraw'
    have hpref := List.append_cancel_right hh
    have hlast := congrArg (fun L : List Nat => L.getLastD 0) hpref
    simpa only [List.getLastD_concat] using hlast.symm
  calc
    u=(T+n)%10+(T+1)%10 := hu
    _≤4 := odd_first_le_four T n hT hn hTcarry

private theorem opening_prefix_bound
    (X : Nat → List Nat) (C J : Nat → Nat) (h : OpeningWindows X C J)
    (t : Nat) (ht : t<7) (P S : List Nat) (hs : X t=P++S) :
    exitCarry P (C t)≤1 :=
  exit_bound P (C t) (h.low_binary t ht) (by
    intro z hz
    apply h.source_bounded t ht z
    rw [hs]
    exact List.mem_append_left S hz)

private theorem root_prefix_six_nonempty (P R0 : List Nat)
    (hroot : word 0++R0=P++[0,1,18,12,1,4]) : P≠[] := by
  intro hnil
  have hlen := congrArg List.length hroot
  have hbulk : (word 0).length=8 := by rfl
  simp only [hnil,List.length_append,hbulk,List.length_cons,List.length_nil] at hlen
  omega

private theorem opening_image0 (u c : Nat) (hu : u≤4) (hc : c≤1) :
    evenTail [u,0,1,18,12,1,4] c 1 0=
      [u,1,10,12,4,5,5] := by
  have hd : (u+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : u%10=u := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm] <;> omega

private theorem opening_image1 (c : Nat) (hc : c≤1) :
    oddTail [1,10,12,4,5] c 5=[3+c,1,5,9,10,10] := by
  have hd : (1+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (1+c)%10=1+c := Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm] <;> omega

private theorem opening_image2 (c d : Nat) (hc : c≤1) (hd : d≤1) :
    evenTail [3+c,1,5,9,10] d 1 0=[4+c,6,15,0,2] := by
  have hq : (3+c+d)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (3+c)%10=3+c := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hq,hm] <;> omega

private theorem first_carry_one (c : Nat) (hc : c≤1)
    (hd : 4+c=0 ∨ 4+c=1 ∨ 4+c=5 ∨ 4+c=6) : c=1 := by omega

private theorem small_prefix_exit (u e : Nat) (hu : u≤4) (he : e≤1) :
    (u+e)/10=0 := Nat.div_eq_of_lt (by omega)

/-- The closing predecessor bound and the original opening carry
contradict each other for this whole original suffix. -/
theorem returning_full_not_zero_one_eighteen
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat)
    (hroot : word 0++R 0=P0++[0,1,18,12,1,4]) : False := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingClosingOpeningWindows k R hk h
  have hroute := EightBulkOneEighteenSixth.returning_full_one_eighteen_sixth_route
    k R hk h P0 0 hroot
  change EightBulkOneEighteenSixth.Route X C 0 at hroute
  obtain ⟨V1,V3,_,H,d,_,_,hroute1,_,hroute3,_,_,hcases⟩ := hroute
  have hdopts : d=0 ∨ d=1 ∨ d=5 ∨ d=6 := by
    rcases hcases with hlo|hhi
    · exact hlo.2.2.2.1
    · rcases hhi with ⟨_,_,_,_,_,_,hhi⟩
      have hnot : ¬EightBulkOneEighteenSixth.HighOptions 0 := by decide
      exact False.elim (hnot hhi)
  have hPne := root_prefix_six_nonempty P0 (R 0) hroot
  obtain ⟨P,u,hP⟩ : ∃ P u, P0=P++[u] := by
    rcases List.eq_nil_or_concat P0 with hnil|⟨P,u,hP⟩
    · exact False.elim (hPne hnil)
    · exact ⟨P,u,by simpa only [List.concat_eq_append] using hP⟩
  have hroot7 : word 0++R 0=P++[u,0,1,18,12,1,4] := by
    simpa only [hP,List.append_assoc,List.singleton_append] using hroot
  have hu : u≤4 :=
    returning_full_zero_one_eighteen_predecessor_le_four k R hk h P u hroot7
  have h0 : X 0=P++[u,0,1,18,12,1,4] := hroot7
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := opening_prefix_bound X C _ hW 0 (by decide) P _ h0
  obtain ⟨Q1,hw0⟩ := even_window_split P [0,1,18,12,1,4] u (C 0) 1 0 9
  have h1long : X 1=Q1++[u,1,10,12,4,5] := by
    have he := hw0.symm.trans (by simpa only [h0,Nat.zero_add] using hW.window0)
    change Q1++evenTail [u,0,1,18,12,1,4] c0 1 0=X 1++[5] at he
    rw [opening_image0 u c0 hu hc0] at he
    have hh : (Q1++[u,1,10,12,4,5])++[5]=X 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hpref1 : V1++[H]=(Q1++[u])++[1] := by
    have he : (V1++[H])++[10,12,4,5]=
        ((Q1++[u])++[1])++[10,12,4,5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append]
        using hroute1.symm.trans h1long
    exact List.append_cancel_right he
  have hH1 : H=1 := by
    have hh := congrArg (fun L : List Nat => L.getLastD 0) hpref1
    simpa only [List.getLastD_concat] using hh
  have hV1 : V1=Q1++[u] := by
    have hh : V1++[1]=(Q1++[u])++[1] := by
      simpa only [hH1] using hpref1
    exact List.append_cancel_right hh
  have h1one : X 1=V1++[1,10,12,4,5] := by
    simpa only [hH1] using hroute1
  let c1 := exitCarry V1 (C 1)
  have hc1 : c1≤1 := opening_prefix_bound X C _ hW 1 (by decide) V1 _ h1one
  obtain ⟨P2,hw1⟩ := odd_window_split V1 [1,10,12,4,5] (C 1) 5
  have h2 : X 2=P2++[3+c1,1,5,9,10] := by
    have he := hw1.symm.trans (by simpa only [h1one] using hW.window1)
    change P2++oddTail [1,10,12,4,5] c1 5=X 2++[10] at he
    rw [opening_image1 c1 hc1] at he
    have hh : (P2++[3+c1,1,5,9,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := opening_prefix_bound X C _ hW 2 (by decide) P2 _ h2
  obtain ⟨P3,hw2⟩ := even_window_split P2 [1,5,9,10] (3+c1) (C 2) 1 0 9
  have h3 : X 3=P3++[4+c1,6,15,0] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change P3++evenTail [3+c1,1,5,9,10] c2 1 0=X 3++[2] at he
    rw [opening_image2 c1 c2 hc1 hc2] at he
    have hh : (P3++[4+c1,6,15,0])++[2]=X 3++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hd : d=4+c1 := by
    have he : (V3++[d])++[6,15,0]=(P3++[4+c1])++[6,15,0] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append]
        using hroute3.symm.trans h3
    have hpref := List.append_cancel_right he
    have hh := congrArg (fun L : List Nat => L.getLastD 0) hpref
    simpa only [List.getLastD_concat] using hh
  have hc11 : c1=1 := first_carry_one c1 hc1 (by simpa only [hd] using hdopts)
  have hQ1 : exitCarry Q1 (C 1)≤1 :=
    opening_prefix_bound X C _ hW 1 (by decide) Q1 _ h1long
  have hc10 : c1=0 := by
    change exitCarry V1 (C 1)=0
    rw [hV1,exit_append]
    change (u+exitCarry Q1 (C 1))/10=0
    exact small_prefix_exit u (exitCarry Q1 (C 1)) hu hQ1
  exact Nat.one_ne_zero (hc11.symm.trans hc10)

theorem returning_cap_not_zero_one_eighteen
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (hroot : R 0=P0++[0,1,18,12,1,4]) : False := by
  apply returning_full_not_zero_one_eighteen k R hk h (word 0++P0)
  simp only [hroot,List.append_assoc]

#print axioms returning_full_zero_one_eighteen_predecessor_le_four
#print axioms returning_full_not_zero_one_eighteen
#print axioms returning_cap_not_zero_one_eighteen
end NeutralNineCap.EightBulkZeroOneEighteenExclusion
