import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyFiveFortyNineSevenOneTerminal

/-! A finite terminal-pair restriction for the SAME next1 ten-arm words.
The complete phase44 padded equation and the reviewed phase49 terminal
pullback are joined through the actual Q45 suffix. No caller premise or
independently chosen carry is added. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseFortyThreeSevenLaterSources
open PhaseFortyTwoFortyFiveSevenOneFollowing
open PhaseFortyFiveFortyNineSevenOneFollowing
open PhaseFortyFiveFortyNineSevenOneTerminal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeFortyFiveSevenOneTerminalPairs

abbrev EightAlignedTerminalRows (g m : Nat) : Prop :=
  (g=1 ∧ m=9) ∨ (g=4 ∧ m=12) ∨
  (g=6 ∧ m=14) ∨ (g=8 ∧ m=16) ∨
  (g=10 ∧ m=9) ∨ (g=13 ∧ m=12) ∨
  (g=15 ∧ m=14) ∨ (g=17 ∧ m=16)

abbrev EightInputTerminalRows (b x m : Nat) : Prop :=
  (b=0 ∧ x=1 ∧ m=9) ∨ (b=2 ∧ x=0 ∧ m=12) ∨
  (b=3 ∧ x=0 ∧ m=14) ∨ (b=4 ∧ x=0 ∧ m=16) ∨
  (b=5 ∧ x=0 ∧ m=9) ∨ (b=6 ∧ x=1 ∧ m=12) ∨
  (b=7 ∧ x=1 ∧ m=14) ∨ (b=8 ∧ x=1 ∧ m=16)

abbrev SevenOneTailPairRows (b a x m : Nat) : Prop :=
  (a=4 ∧ EightInputTerminalRows b x m) ∨
  (a=8 ∧ 10≤b ∧ EightInputTerminalRows (b-10) x m)

/-- The complete terminal16 cell and the actual zero outlet restrict
the last source coefficient. Only scalar carry bits occur here. -/
private theorem terminal16_zero_outlet
    (a x y : Nat) (ha : a≤18) (hx : x≤1) (hy : y≤1)
    (hout : (a+x)/10=0)
    (ht : 8+(((a+x)%10+a%10)+y)/10+((a+x)%10+a%10)%10=16) :
    (a=4 ∧ x=0) ∨ (a=8 ∧ x=1) := by
  have hax : a+x<10 := by omega
  have ha10 : a<10 := by omega
  have hm0 : (a+x)%10=a+x := Nat.mod_eq_of_lt hax
  have hm1 : a%10=a := Nat.mod_eq_of_lt ha10
  have he : a+x+a=2*a+x := by omega
  rw [hm0,hm1,he] at ht
  have hn : 2*a+x≤18 := by omega
  by_cases hlo : 2*a+x<10
  · have hm : (2*a+x)%10=2*a+x := Nat.mod_eq_of_lt hlo
    rw [hm] at ht
    have hsmall : 2*a+x≤8 := by omega
    have hd : (2*a+x+y)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hd] at ht
    exact Or.inl ⟨by omega,by omega⟩
  · have hhi : 10≤2*a+x := by omega
    have hd : (2*a+x+y)/10=1 := by omega
    have hm : (2*a+x)%10=2*a+x-10 := by omega
    rw [hd,hm] at ht
    exact Or.inr ⟨by omega,by omega⟩

/-- The two actual terminal forms give the same eight correlated
aligned-cell/output pairs. The carry y remains the actual prefix exit. -/
private theorem terminal_output_rows
    (g y m : Nat) (hg : g≤18) (hy : y≤1)
    (hform : m=8+(g+y)/10+g%10 ∨
      m=7+(g+y)/10+(g+1)%10)
    (hm : m=9 ∨ m=12 ∨ m=14 ∨ m=16) :
    EightAlignedTerminalRows g m := by
  by_cases hlo : g<9
  · have hd : (g+y)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm0 : g%10=g := Nat.mod_eq_of_lt (by omega)
    have hm1 : (g+1)%10=g+1 := Nat.mod_eq_of_lt (by omega)
    rw [hd,hm0,hm1] at hform
    unfold EightAlignedTerminalRows
    rcases hm with hm | hm | hm | hm <;> omega
  · by_cases h9 : g=9
    · have hycases : y=0 ∨ y=1 := by omega
      rcases hycases with hy0 | hy1
      · simp only [h9,hy0,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hform
        omega
      · simp only [h9,hy1,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hform
        omega
    · have hhi : 10≤g := by omega
      have hd : (g+y)/10=1 := by omega
      have hm0 : g%10=g-10 := by omega
      have hm1 : (g+1)%10=g-9 := by omega
      rw [hd,hm0,hm1] at hform
      unfold EightAlignedTerminalRows
      rcases hm with hm | hm | hm | hm <;> omega

/-- Only the linear row equation enters this arithmetic split. -/
private theorem terminal_input_linear_rows
    (b x m : Nat) (hx : x≤1)
    (hrows : EightAlignedTerminalRows (2*b+x) m) :
    EightInputTerminalRows b x m := by
  unfold EightAlignedTerminalRows at hrows
  unfold EightInputTerminalRows
  rcases hrows with h | h | h | h | h | h | h | h <;> omega

private theorem terminal_pair_scalar
    (b a x y t m : Nat) (hb : b≤18) (hx : x≤1) (hy : y≤1)
    (hcase : (a=4 ∧ (b+x)/10=0 ∧ t=8) ∨
      (a=8 ∧ (b+x)/10=1 ∧ t=17))
    (hform : m=(t+(((b+x)%10+b%10)+y)/10)%10+
      (((b+x)%10+b%10)+t/10)%10)
    (hm : m=9 ∨ m=12 ∨ m=14 ∨ m=16) :
    SevenOneTailPairRows b a x m := by
  let g := (b+x)%10+b%10
  have hg : g≤18 := by
    have h0 := Nat.mod_lt (b+x) (by decide : 0<10)
    have h1 := Nat.mod_lt b (by decide : 0<10)
    dsimp only [g]
    omega
  have hydiv : (g+y)/10≤1 := by omega
  change m=(t+(g+y)/10)%10+(g+t/10)%10 at hform
  rcases hcase with ⟨ha4,hout,ht8⟩ | ⟨ha8,hout,ht17⟩
  · have hax : b+x<10 := by omega
    have hb10 : b<10 := by omega
    have hlin : g=2*b+x := by
      dsimp only [g]
      rw [Nat.mod_eq_of_lt hax,Nat.mod_eq_of_lt hb10]
      omega
    have hmod : (8+(g+y)/10)%10=8+(g+y)/10 :=
      Nat.mod_eq_of_lt (by omega)
    have hform0 : m=8+(g+y)/10+g%10 := by
      simpa only [ht8,hmod,Nat.reduceDiv,Nat.add_zero] using hform
    have hrows := terminal_output_rows g y m hg hy (Or.inl hform0) hm
    refine Or.inl ⟨ha4,?_⟩
    rw [hlin] at hrows
    exact terminal_input_linear_rows b x m hx hrows
  · have hmod : (17+(g+y)/10)%10=7+(g+y)/10 := by omega
    have hform1 : m=7+(g+y)/10+(g+1)%10 := by
      simpa only [ht17,hmod,Nat.reduceDiv] using hform
    have hrows := terminal_output_rows g y m hg hy (Or.inr hform1) hm
    have hb9 : 9≤b := by omega
    have hb10 : 10≤b := by
      by_contra hnot
      have hbEq : b=9 := by omega
      have hx1 : x=1 := by omega
      have hg9 : g=9 := by
        simp only [g,hbEq,hx1,Nat.reduceAdd,Nat.reduceMod]
      unfold EightAlignedTerminalRows at hrows
      omega
    have hm0 : (b+x)%10=b+x-10 := by omega
    have hm1 : b%10=b-10 := by omega
    have hlin : g=2*(b-10)+x := by
      dsimp only [g]
      rw [hm0,hm1]
      omega
    refine Or.inr ⟨ha8,hb10,?_⟩
    rw [hlin] at hrows
    exact terminal_input_linear_rows (b-10) x m hx hrows

/-- A full two-cell suffix factor. The prefix Z is the complete zip of
the actual forward prefix and reflected prefix, not an independent word. -/
private theorem padded_two_suffix
    (A : List Nat) (n t i j p q : Nat) :
    ∃ Z : List Nat,
      paddedScan (A++[n,t]) i j p q =
        Z++[(t+(n+exitCarry A i)/10)%10+(n+(t+j)/10)%10,
          q+(t+(n+exitCarry A i)/10)/10+(t+j)%10] := by
  let Z := List.zipWith (·+·)
    (digits A i++[(n+exitCarry A i)%10])
    (p::(digits A.reverse ((n+(t+j)/10)/10)).reverse)
  have hleft :
      digits (A++[n,t]) i++[q+exitCarry (A++[n,t]) i] =
        (digits A i++[(n+exitCarry A i)%10])++
          [(t+(n+exitCarry A i)/10)%10,
            q+(t+(n+exitCarry A i)/10)/10] := by
    simp only [digits_append,digits,exit_append,exitCarry,
      List.append_assoc,List.cons_append,List.nil_append]
  have hright :
      p::(digits (A++[n,t]).reverse j).reverse =
        (p::(digits A.reverse ((n+(t+j)/10)/10)).reverse)++
          [(n+(t+j)/10)%10,(t+j)%10] := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,digits,List.cons_append,
      List.append_assoc]
  have hlen :
      (digits A i++[(n+exitCarry A i)%10]).length =
        (p::(digits A.reverse ((n+(t+j)/10)/10)).reverse).length := by
    simp only [List.length_append,List.length_cons,List.length_nil,
      List.length_reverse,digits_length]
  refine ⟨Z,?_⟩
  unfold paddedScan
  rw [hleft,hright,List.zipWith_append hlen]
  rfl

private theorem phase44_last_source
    (R T S : List Nat) (alpha : Nat)
    (hR : bounded R) (hRne : R≠[]) (hRf : exitCarry R 1=0)
    (hTword : T=aligned R 1 0) (hT : bounded T)
    (hmap : paddedScan T 1 0 alpha 8=S++[16]) :
    ∃ (A : List Nat) (a t : Nat), bounded A ∧
      R=A++[a] ∧ T=aligned A 1 0++[t] ∧
      ((a=4 ∧ exitCarry A 1=0 ∧ t=8) ∨
       (a=8 ∧ exitCarry A 1=1 ∧ t=17)) := by
  obtain ⟨A,a,hRword⟩ := ffba_next1_tail_split_last R hRne
  have hA : bounded A := by
    intro v hv
    apply hR v
    rw [hRword]
    exact List.mem_append.mpr (Or.inl hv)
  have ha : a≤18 := by
    apply hR a
    rw [hRword]
    exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
  let x := exitCarry A 1
  have hx : x≤1 := exit_bound A 1 (by decide) hA
  have hout : (a+x)/10=0 := by
    rw [hRword,exit_append] at hRf
    simpa only [exitCarry,x] using hRf
  have ha10 : a<10 := by omega
  have hadiv : a/10=0 := Nat.div_eq_of_lt ha10
  let t := (a+x)%10+a%10
  let Z := aligned A 1 0
  have hTsplit : T=Z++[t] := by
    rw [hTword,hRword,aligned_append]
    have hport : exitCarry [a].reverse 0=0 := by
      simpa only [List.reverse_cons,List.reverse_nil,List.nil_append,
        exitCarry,Nat.add_zero] using hadiv
    rw [hport]
    rfl
  have hZ : bounded Z := by
    intro v hv
    apply hT v
    rw [hTsplit]
    exact List.mem_append.mpr (Or.inl hv)
  let y := exitCarry Z 1
  have hy : y≤1 := exit_bound Z 1 (by decide) hZ
  have hlast : 8+(t+y)/10+t%10=16 := by
    have he := congrArg (fun L : List Nat => L.getLastD 0) hmap
    rw [hTsplit] at he
    simpa only [paddedScan,ffba_next1_tail_full_zip_last,
      List.getLastD_concat,exit_append,exitCarry,Nat.add_zero,y] using he
  have hcases := terminal16_zero_outlet a x y ha hx hy hout hlast
  refine ⟨A,a,t,hA,hRword,hTsplit,?_⟩
  rcases hcases with ⟨ha4,hx0⟩ | ⟨ha8,hx1⟩
  · refine Or.inl ⟨ha4,hx0,?_⟩
    simp only [t,ha4,hx0,Nat.reduceAdd,Nat.reduceMod]
  · refine Or.inr ⟨ha8,hx1,?_⟩
    simp only [t,ha8,hx1,Nat.reduceAdd,Nat.reduceMod]

/-- The full actual phase44 residual and phase49 terminal rows leave
exactly sixteen possible last-two-cell/carry/output states for R.
The actual prefix exit is retained in the result. -/
theorem seven_one_phase44_terminal_pairs
    (R T S : List Nat) (r : Nat)
    (hR : bounded R) (hRne : R≠[]) (hRf : exitCarry R 1=0)
    (hTword : T=aligned R 1 0) (hT : bounded T) (hr : r≤1)
    (hmap : paddedScan T 1 0
      ((9+2*r+exitCarry R.reverse 0+exitCarry T.reverse 0)%10) 8=S++[16])
    (hLast : S.getLastD 0=9 ∨ S.getLastD 0=12 ∨
      S.getLastD 0=14 ∨ S.getLastD 0=16) :
    ∃ (A : List Nat) (b a : Nat), bounded A ∧
      R=A++[b,a] ∧ SevenOneTailPairRows b a (exitCarry A 1) (S.getLastD 0) := by
  obtain ⟨P,a,t,hP,hRword,hTsplit,hcases⟩ :=
    phase44_last_source R T S
      ((9+2*r+exitCarry R.reverse 0+exitCarry T.reverse 0)%10)
      hR hRne hRf hTword hT hmap
  have hPne : P≠[] := by
    intro hnil
    rcases hcases with ⟨ha4,hp0,ht8⟩ | ⟨ha8,hp1,ht17⟩
    · have hbad : (1:Nat)=0 := by simpa only [hnil,exitCarry] using hp0
      exact (by decide : (1:Nat)≠0) hbad
    · have hRone : R=[8] := by
        simpa only [hnil,ha8,List.nil_append] using hRword
      have hTone : T=[17] := by
        simpa only [hnil,ht17,aligned,digits,List.reverse_nil,
          List.zipWith_nil_left,List.nil_append] using hTsplit
      rw [hRone,hTone] at hmap
      have hrCases : r=0 ∨ r=1 := by omega
      rcases hrCases with rfl | rfl
      · change ([8]++[16]:List Nat)=S++[16] at hmap
        have hS := List.append_cancel_right hmap
        rw [←hS] at hLast
        change (8:Nat)=9 ∨ 8=12 ∨ 8=14 ∨ 8=16 at hLast
        omega
      · change ([10]++[16]:List Nat)=S++[16] at hmap
        have hS := List.append_cancel_right hmap
        rw [←hS] at hLast
        change (10:Nat)=9 ∨ 10=12 ∨ 10=14 ∨ 10=16 at hLast
        omega
  obtain ⟨A,b,hPword⟩ := ffba_next1_tail_split_last P hPne
  have hA : bounded A := by
    intro v hv
    apply hP v
    rw [hPword]
    exact List.mem_append.mpr (Or.inl hv)
  have hb : b≤18 := by
    apply hP b
    rw [hPword]
    exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
  let x := exitCarry A 1
  have hx : x≤1 := exit_bound A 1 (by decide) hA
  let g := (b+x)%10+b%10
  let Z := aligned A 1 (b/10)
  have hTpair : T=Z++[g,t] := by
    rw [hTsplit,hPword,aligned_append]
    change (Z++[g])++[t]=Z++[g,t]
    rw [List.append_assoc]
    rfl
  have hZ : bounded Z := by
    intro v hv
    apply hT v
    rw [hTpair]
    exact List.mem_append.mpr (Or.inl hv)
  let y := exitCarry Z 1
  have hy : y≤1 := exit_bound Z 1 (by decide) hZ
  have hg : g≤18 := by
    have h0 := Nat.mod_lt (b+x) (by decide : 0<10)
    have h1 := Nat.mod_lt b (by decide : 0<10)
    dsimp only [g]
    omega
  have hydiv : (g+y)/10≤1 := by omega
  have hPexit : exitCarry P 1=(b+x)/10 := by
    rw [hPword,exit_append]
    rfl
  have hcase :
      (a=4 ∧ (b+x)/10=0 ∧ t=8) ∨
      (a=8 ∧ (b+x)/10=1 ∧ t=17) := by
    simpa only [hPexit] using hcases
  have htcase : t=8 ∨ t=17 := by
    rcases hcase with h | h
    · exact Or.inl h.2.2
    · exact Or.inr h.2.2
  have hterminal : 8+(t+(g+y)/10)/10+t%10=16 := by
    rcases htcase with ht8 | ht17
    · have hd : (8+(g+y)/10)/10=0 := Nat.div_eq_of_lt (by omega)
      simp only [ht8,hd,Nat.reduceMod,Nat.reduceAdd]
    · have hd : (17+(g+y)/10)/10=1 := by omega
      simp only [ht17,hd,Nat.reduceMod,Nat.reduceAdd]
  let alpha := (9+2*r+exitCarry R.reverse 0+exitCarry T.reverse 0)%10
  let m := (t+(g+y)/10)%10+(g+t/10)%10
  obtain ⟨V,hfactor⟩ := padded_two_suffix Z g t 1 0 alpha 8
  have hfactor16 :
      paddedScan (Z++[g,t]) 1 0 alpha 8=V++[m,16] := by
    simpa only [Nat.add_zero,y,hterminal,m] using hfactor
  have he : (V++[m])++[16]=S++[16] := by
    calc
      (V++[m])++[16]=V++[m,16] := by
        rw [List.append_assoc]
        rfl
      _=paddedScan (Z++[g,t]) 1 0 alpha 8 := hfactor16.symm
      _=S++[16] := by simpa only [hTpair,alpha] using hmap
  have hS : V++[m]=S := List.append_cancel_right he
  have hlast : S.getLastD 0=m := by rw [←hS,List.getLastD_concat]
  have hmlast : m=9 ∨ m=12 ∨ m=14 ∨ m=16 := by
    simpa only [hlast] using hLast
  have hrows := terminal_pair_scalar b a x y t m hb hx hy hcase rfl hmlast
  have hRpair : R=A++[b,a] := by
    rw [hRword,hPword,List.append_assoc]
    rfl
  refine ⟨A,b,a,hA,hRpair,?_⟩
  simpa only [hlast,x] using hrows

abbrev SevenOneFortyThreeTerminalPairs (Q : Nat → List Nat) : Prop :=
  ∃ (R T S A : List Nat) (b a r q z w : Nat),
    bounded R ∧ bounded T ∧ bounded S ∧ bounded A ∧
    r≤1 ∧ q=exitCarry R.reverse 0 ∧ z=exitCarry T.reverse 0 ∧ w≤4 ∧
    exitCarry R 1=0 ∧ T=aligned R 1 0 ∧ R=A++[b,a] ∧
    Q 43=6::7::9::11::14::(14+r)::R ∧
    Q 44=12::15::9::3::10::(9+2*r+q)::T ∧
    Q 45=8::9::5::13::4::w::S ∧
    paddedScan T 1 0 ((9+2*r+q+z)%10) 8=S++[16] ∧
    SevenOneTailPairRows b a (exitCarry A 1) (S.getLastD 0) ∧
    2≤R.length

/-- Equality of the complete Q45 word joins the new terminal information
to the original phase43/44 witnesses. The entire old trace is retained. -/
theorem seven_one_actual_terminal_pairs
    (Q : Nat → List Nat) (W : List Nat)
    (hCurrent : SevenOneFortyFiveFollowingBounds Q W)
    (hTen : (Q 37).tail.tail.tail.tail.tail.headD 0=10)
    (hLastQ : (Q 45).getLastD 0=9 ∨ (Q 45).getLastD 0=12 ∨
      (Q 45).getLastD 0=14 ∨ (Q 45).getLastD 0=16) :
    SevenOneFortyFiveFollowingBounds Q W ∧
      SevenOneFortyThreeTerminalPairs Q := by
  have hSaved := hCurrent
  obtain ⟨C,H,R,T,S,r,q,z,w,hC,hCne,hCf,hrdef,hr,hHdef,hH,hHne,hHlen,
    h42word,h43word,hR,hRne,hRf,h42Residual,hRlen,hqdef,hq,hTdef,hT,hTne,
    hTlen,h44word,hzdef,hz,h45word,hS,hSne,h44Residual,hTail,hSlen,hw,
    hwUpper,hCellRows,h45six⟩ := hCurrent.2 hTen
  have hLastEq : (Q 45).getLastD 0=S.getLastD 0 := by
    rw [h45word]
    cases S with
    | nil => exact False.elim (hSne rfl)
    | cons a A => simp only [List.getLastD_cons]
  have hLast : S.getLastD 0=9 ∨ S.getLastD 0=12 ∨
      S.getLastD 0=14 ∨ S.getLastD 0=16 := by
    simpa only [hLastEq] using hLastQ
  have hMap :
      paddedScan T 1 0
        ((9+2*r+exitCarry R.reverse 0+exitCarry T.reverse 0)%10) 8=S++[16] := by
    simpa only [hqdef,hzdef] using hTail
  obtain ⟨A,b,a,hA,hRpair,hRows⟩ :=
    seven_one_phase44_terminal_pairs R T S r hR hRne hRf hTdef hT hr hMap hLast
  have hRtwo : 2≤R.length := by
    rw [hRpair,List.length_append]
    simpa only [List.length_cons,List.length_nil,Nat.reduceAdd] using
      (Nat.le_add_left 2 A.length)
  exact ⟨hSaved,R,T,S,A,b,a,r,q,z,w,hR,hT,hS,hA,hr,hqdef,hzdef,hwUpper,
    hRf,hTdef,hRpair,h43word,h44word,h45word,hTail,hRows,hRtwo⟩

theorem seven_one_actual_phase43_length
    (Q : Nat → List Nat) (hPairs : SevenOneFortyThreeTerminalPairs Q) :
    8≤(Q 43).length := by
  obtain ⟨R,T,S,A,b,a,r,q,z,w,_,_,_,_,_,_,_,_,_,_,_,
    h43word,_,_,_,_,hRtwo⟩ := hPairs
  rw [h43word]
  simpa only [List.length_cons] using
    Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ hRtwo)))))

/-- The complete reviewed terminal return remains first, literally.
The same ten-arm condition is handled internally; no physical premise
is added, and the inherited phase42/44/46/48 pads stay present. -/
theorem returning_phase39_seven_one_terminal_pairs
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (W : List Nat)
    (hPrefix : Q 39=11::6::10::13::7::1::W) :
    (((SevenOneFortyFiveFollowingBounds Q W ∧
      ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
        SevenContinuationTrace Q ∧
        (Q 47).headD 0=16 ∧ (Q 48).headD 0=14 ∧
        (Q 49).headD 0=7 ∧ exitCarry (Q 49).tail.reverse 0=0)) ∧
      ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
        SevenOneFortyNineWords Q)) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
      SevenOneTerminalTailTrace Q ∧
      ((Q 45).getLastD 0=9 ∨ (Q 45).getLastD 0=12 ∨
       (Q 45).getLastD 0=14 ∨ (Q 45).getLastD 0=16))) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
      SevenOneFortyThreeTerminalPairs Q ∧ 8≤(Q 43).length) := by
  have hKeep := returning_phase39_seven_one_terminal_sources Q h W hPrefix
  refine ⟨hKeep,?_⟩
  intro hTen
  have hPairs := (seven_one_actual_terminal_pairs Q W hKeep.1.1.1 hTen
    (hKeep.2 hTen).2).2
  exact ⟨hPairs,seven_one_actual_phase43_length Q hPairs⟩

#print axioms seven_one_phase44_terminal_pairs
#print axioms seven_one_actual_terminal_pairs
#print axioms seven_one_actual_phase43_length
#print axioms returning_phase39_seven_one_terminal_pairs

end PhaseFortyThreeFortyFiveSevenOneTerminalPairs
end UniformCapLeftTailDynamics
