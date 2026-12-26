import Lean.PrivateName
import P196.NeutralNineCap.EightBulkFifteenFiveFiveExclusion
import P196.NeutralNineCap.EightBulkNineThirteenTail
import P196.NeutralNineCap.EightBulkFirstCropFive
import P196.NeutralNineCap.EightBulkCorridorMiddle

/-! A necessary extension of the original three-fives root.
The final actual prefix excludes the boundary predecessor4. The opening
prefix forces the next coefficient into10..13, and the actual first
crop excludes11. All prefixes belong to the original returned family. -/
namespace NeutralNineCap.EightBulkThreeFivesPredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkFiveFivePredecessors
open NeutralNineCap.EightBulkFiveFiveClosing

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingThreeFivesPaddedWindow" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFifteenFiveFiveExclusion
    `NeutralNineCap.EightBulkFifteenFiveFiveExclusion.padded_window_append))
macro "existingThreeFivesAlignedReset" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFifteenFiveFiveExclusion
    `NeutralNineCap.EightBulkFifteenFiveFiveExclusion.aligned_zero_reset_last))

private theorem image0 (c : Nat) (hc : c≤1) :
    evenTail [5,5,5,1,4] c 1 0=[10,10,6,5,5] := by
  have hq : (5+c)/10=0 := Nat.div_eq_of_lt (by omega)
  rw [existingFifteenFiveFiveImageZero 5 c (by decide) hc]
  simp only [hq,Nat.reduceMod,Nat.reduceAdd]

private theorem image1 (c : Nat) (hc : c≤1) :
    oddTail [10,10,6,5] c 5=[1+c,1,13,10,10] := by
  have hq : (10+c)/10=1 := by omega
  have hm : (10+c)%10=c := by omega
  have he : c+1=1+c := Nat.add_comm c 1
  rw [existingFifteenFiveFiveImageOne 10 c hq]
  simp only [hm,Nat.reduceMod,he]

private theorem image2 (c e : Nat) (hc : c≤1) (he : e≤1) :
    evenTail [1+c,1,13,10] e 1 0=[2+c,5,5,2] := by
  have hq : (1+c+e)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (1+c)%10=1+c := Nat.mod_eq_of_lt (by omega)
  have heq : 1+0+(1+c)=2+c := by omega
  rw [existingFifteenFiveFiveImageTwo (1+c) e (by omega) he]
  simp only [hq,hm]
  rw [heq]

private theorem third_selection (c b d : Nat) (hc : c≤1)
    (he : 2+c=b) (hb : ThirdOptions b d) : c=0 := by
  rcases hb with h2|h4|h6|h7 <;> omega

private theorem opening_prefix_zero
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[5,5,5,1,4]) :
    ∃ Q1 : List Nat,
      word 1++R 1=Q1++[10,10,6,5] ∧ exitCarry Q1 0=0 := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hprofile := (returning_full_five_five_predecessor_options
    k R hk h P 5 hroot).2.2
  obtain ⟨Q3,_,_,b,_,_,hQ3,hb,_,_,_,_,_,_,_⟩ := hprofile
  change X 0=P++[5,5,5,1,4] at hroot
  change X 3=Q3++[b,5,5] at hQ3
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 :=
    existingGeneralFiveFivePrefixBound X C _ hW 0 (by decide) P _ hroot
  obtain ⟨P1,hw0⟩ := even_window_split P [5,5,1,4] 5 (C 0) 1 0 9
  have h1 : X 1=P1++[10,10,6,5] := by
    have he := hw0.symm.trans (by simpa only [hroot,Nat.zero_add] using hW.window0)
    change P1++evenTail [5,5,5,1,4] c0 1 0=X 1++[5] at he
    rw [image0 c0 hc0] at he
    have hh : (P1++[10,10,6,5])++[5]=X 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 :=
    existingGeneralFiveFivePrefixBound X C _ hW 1 (by decide) P1 _ h1
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [10,10,6,5] (C 1) 5
  have h2 : X 2=P2++[1+c1,1,13,10] := by
    have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change P2++oddTail [10,10,6,5] c1 5=X 2++[10] at he
    rw [image1 c1 hc1] at he
    have hh : (P2++[1+c1,1,13,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 :=
    existingGeneralFiveFivePrefixBound X C _ hW 2 (by decide) P2 _ h2
  obtain ⟨P3,hw2⟩ := even_window_split P2 [1,13,10] (1+c1) (C 2) 1 0 9
  have h3 : X 3=P3++[2+c1,5,5] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change P3++evenTail [1+c1,1,13,10] c2 1 0=X 3++[2] at he
    rw [image2 c1 c2 hc1 hc2] at he
    have hh : (P3++[2+c1,5,5])++[2]=X 3++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hsame : P3++[2+c1]=Q3++[b] := by
    have hh : (P3++[2+c1])++[5,5]=(Q3++[b])++[5,5] := by
      simpa only [List.append_assoc,List.singleton_append] using h3.symm.trans hQ3
    exact List.append_cancel_right hh
  have he : 2+c1=b := by
    have hh := congrArg (fun L : List Nat => L.getLastD 0) hsame
    simpa only [List.getLastD_concat] using hh
  have hc10 := third_selection c1 b (exitCarry Q3 0) hc1 he hb
  exact ⟨P1,h1,hc10⟩

private def headRest (A : List Nat) : List Nat :=
  List.zipWith (· + ·) (digits A 1++[9])
    (digits (9::A).reverse 1).reverse

private theorem head_window (A : List Nat) (J : Nat) :
    window (9::A) 1 1 [9] [J] []=J::headRest A := by
  simp only [window,headRest,digits,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
    List.cons_append,List.singleton_append,List.append_nil,List.nil_append,
    List.zipWith_cons_cons,Nat.zero_add]

private theorem leading_nine_neutral_exit (P : List Nat) (J : Nat)
    (hhead : ∃ A, P=9::A) (hJ : J≤9)
    (hP : bounded P) (hzero : exitCarry P 1=0)
    (hB : bounded (window P 1 1 [9] [J] [])) :
    exitCarry (window P 1 1 [9] [J] []) 0=1 := by
  rcases hhead with ⟨A,rfl⟩
  have hrest : bounded (headRest A) := by
    intro x hx
    apply hB x
    rw [head_window]
    exact List.mem_cons_of_mem J hx
  have hB9 : bounded (window (9::A) 1 1 [9] [9] []) := by
    rw [head_window]
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with h9|hx
    · omega
    · exact hrest x hx
  have hn := EightBulkNineThirteenTail.neutral_prefix_window_exit_one
    (9::A) hP hzero hB9
  have hJ0 : J/10=0 := Nat.div_eq_of_lt (by omega)
  simpa only [head_window,exitCarry,Nat.add_zero,hJ0,Nat.reduceDiv] using hn

private theorem five_closing_values (a q n : Nat)
    (h : ClosingOptions 5 a q n) : a=12 ∧ n=0 := by
  rcases h with h5|h6|h7|h9a|h9b|h14|h15|h16|h18 <;> omega

private theorem twelve_mod (q : Nat) (hq : q≤1) :
    (12+q)%10=2+q := by omega

private theorem equal_extended_lengths (p u v : Nat)
    (hp : 3≤p) (hv : v=u+1) (he : v=1+p) : 3≤u := by omega

private theorem root_prefix_length (R0 P : List Nat)
    (hroot : word 0++R0=P++[5,5,5,1,4]) : 3≤P.length := by
  have hbulk : (word 0).length=8 := by rfl
  have hl := congrArg List.length hroot
  simp only [List.length_append,hbulk,List.length_cons,List.length_nil] at hl
  omega

private theorem four_boundary (q m e : Nat)
    (h : 2*(2+q+m)+e=4) : q=0 ∧ m=0 ∧ e=0 := by omega

private theorem last_nine (t : Nat) (ht : t≤18)
    (hm : (t+1)%10=0) : t=9 := by
  by_cases hl : t<9
  · have he : (t+1)%10=t+1 := Nat.mod_eq_of_lt (by omega)
    rw [he] at hm
    omega
  · have he : (t+1)%10=t+1-10 := by omega
    rw [he] at hm
    omega

private theorem nine_reset (c : Nat) (hc : c≤1)
    (hz : (9+c)/10=0) : c=0 := by omega

private theorem double_two_lower (q m e : Nat) :
    4≤2*(2+q+m)+e := by omega

private theorem strict_four (u : Nat) (hu : 4≤u) (hne : u≠4) : 5≤u := by omega

private theorem closing_phase (k : Nat) (hk : 0<k) :
    (304*k-2)%304=302 := by omega

private theorem closing_predecessor_large
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[5,5,5,1,4]) :
    ∃ P0 : List Nat, ∃ u : Nat,
      word 0++R 0=P0++[u,5,5,5,1,4] ∧ 5≤u := by
  obtain ⟨U,V,a,hX,_,hY,_,hV,hprefix,hopts⟩ :=
    returning_full_five_five_extended_closing k R hk h P 5 hroot
  obtain ⟨ha12,hn0⟩ :=
    five_closing_values a (exitCarry U 1) (exitCarry V 0) hopts
  subst a
  obtain ⟨hXb,hYb,_,_,_⟩ := existingClosingActualWindows k R hk h
  have hUb : bounded U := fun z hz => hXb z (by
    rw [hX]
    exact List.mem_append_left _ hz)
  have hVb : bounded V := fun z hz => hYb z (by
    rw [hY]
    exact List.mem_append_left _ hz)
  let q := exitCarry U 1
  have hq : q≤1 := exit_bound U 1 (by decide) hUb
  change V=window U 1 1 [(12+q)%10] [highA 302] [] at hV
  rw [twelve_mod q hq] at hV
  have hprefix' : aligned V 0 0=[9]++P := by
    simpa only [Nat.reduceMod,Nat.reduceAdd,Nat.reduceDiv] using hprefix
  have hPlen : 3≤P.length := root_prefix_length (R 0) P hroot
  have hVlen : V.length=U.length+1 := by
    rw [hV]
    simp [window,digits_length,Nat.add_comm]
  have hVPlen : V.length=1+P.length := by
    have hh := congrArg List.length hprefix'
    simpa [NeutralRunInverse.aligned,digits_length,Nat.add_comm] using hh
  have hUlen : 3≤U.length :=
    equal_extended_lengths P.length U.length V.length hPlen hVlen hVPlen
  have hUne : U≠[] := by
    intro hz
    simp only [hz,List.length_nil] at hUlen
    exact (by decide : ¬(3≤0)) hUlen
  have hPne : P≠[] := by
    intro hz
    simp only [hz,List.length_nil] at hPlen
    exact (by decide : ¬(3≤0)) hPlen
  rcases List.eq_nil_or_concat U with hz|⟨S,t,hU⟩
  · exact False.elim (hUne hz)
  · rw [List.concat_eq_append] at hU
    let T := window S 1 ((t+1)/10)
      [(t+exitCarry S 1)%10] [highA 302] []
    let D := 2+q+(t+1)%10
    have hVT : V=T++[D] := by
      calc
        V=window U 1 1 [2+q] [highA 302] [] := hV
        _=window (S++[t]) 1 1 [2+q] [highA 302] [] := by rw [hU]
        _=T++[D] := existingThreeFivesPaddedWindow S t 1 (2+q) (highA 302)
    have hreset : (D+exitCarry T 0)/10=0 := by
      have hh := hn0
      rw [hVT,exit_append] at hh
      simpa only [exitCarry] using hh
    have hrootimage : aligned T 0 0++[2*D+exitCarry T 0]=[9]++P := by
      calc
        aligned T 0 0++[2*D+exitCarry T 0] =
            aligned (T++[D]) 0 0 :=
          (existingThreeFivesAlignedReset T D hreset).symm
        _=aligned V 0 0 := by rw [hVT]
        _=[9]++P := hprefix'
    rcases List.eq_nil_or_concat P with hz|⟨P0,u,hP⟩
    · exact False.elim (hPne hz)
    · rw [List.concat_eq_append] at hP
      have heq : aligned T 0 0++[2*D+exitCarry T 0]=([9]++P0)++[u] := by
        simpa only [hP,List.append_assoc] using hrootimage
      have hu : 2*D+exitCarry T 0=u := by
        have hh := congrArg (fun L : List Nat => L.getLastD 0) heq
        simpa only [List.getLastD_concat] using hh
      have hu4 : 4≤u := by
        rw [←hu]
        exact double_two_lower q ((t+1)%10) (exitCarry T 0)
      have hne4 : u≠4 := by
        intro hu_eq
        have hf : 2*(2+q+(t+1)%10)+exitCarry T 0=4 := by
          simpa only [D,hu_eq] using hu
        obtain ⟨hq0,htmod,hT0⟩ := four_boundary q ((t+1)%10) (exitCarry T 0) hf
        have ht18 : t≤18 := hUb t (by rw [hU]; simp)
        have ht9 : t=9 := last_nine t ht18 htmod
        have hSb : bounded S := fun x hx => hUb x (by
          rw [hU]
          exact List.mem_append_left _ hx)
        have hSc : exitCarry S 1≤1 := exit_bound S 1 (by decide) hSb
        have hScarry : (9+exitCarry S 1)/10=0 := by
          have hh : exitCarry U 1=0 := hq0
          rw [hU,exit_append] at hh
          simpa only [ht9,exitCarry] using hh
        have hS0 : exitCarry S 1=0 := nine_reset _ hSc hScarry
        have hT : T=window S 1 1 [9] [highA 302] [] := by
          dsimp only [T]
          simp only [ht9,hS0,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,Nat.reduceMod]
        have hXs : word (304*k-2)++R (304*k-2)=S++[9,12,9,2,9,10] := by
          simpa only [hU,ht9,List.append_assoc,List.singleton_append] using hX
        have hw : word (304*k-2)=[9,0,16,5,8,3,11,14] := by
          have hr : (304*k-2)%304=302 := closing_phase k hk
          simp only [word,shift,phase,hr] <;> rfl
        have hSne : S≠[] := by
          intro hs
          have hh := hUlen
          simp only [hU,hs,List.nil_append,List.length_cons,List.length_nil] at hh
          exact (by decide : ¬(3≤1)) hh
        have hhead : ∃ A, S=9::A := by
          cases S with
          | nil => exact False.elim (hSne rfl)
          | cons b bs =>
            have hh : 9::([0,16,5,8,3,11,14]++R (304*k-2))=
                b::(bs++[9,12,9,2,9,10]) := by
              simpa only [hw,List.cons_append] using hXs
            have hb : 9=b := (List.cons.inj hh).1
            exact ⟨bs,by rw [←hb]⟩
        have hTb : bounded T := fun x hx => hVb x (by
          rw [hVT]
          exact List.mem_append_left _ hx)
        have hB : bounded (window S 1 1 [9] [highA 302] []) := by
          rw [←hT]
          exact hTb
        have hcontra := leading_nine_neutral_exit S (highA 302)
          hhead (by decide) hSb hS0 hB
        rw [←hT] at hcontra
        exact Nat.noConfusion (hT0.symm.trans hcontra)
      refine ⟨P0,u,?_,strict_four u hu4 hne4⟩
      simpa only [hP,List.append_assoc,List.singleton_append] using hroot

private theorem extended_first_image (u c : Nat) (hu : u≤18) (hc : c≤1) :
    evenTail [u,5,5,5,1,4] c 1 0=
      [5+(u+c)/10+u%10,10,10,6,5,5] := by
  have hq : (u+c)/10≤1 := by omega
  have hm : (5+(u+c)/10)%10=5+(u+c)/10 :=
    Nat.mod_eq_of_lt (by omega)
  have hd : (5+(u+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hm,hd]

private theorem source_interval (u c : Nat)
    (hu : 5≤u) (hu18 : u≤18) (hc : c≤1)
    (he : 5+(u+c)/10+u%10≤9) : 10≤u ∧ u≤13 := by
  by_cases hsmall : u<10
  · have hm : u%10=u := Nat.mod_eq_of_lt hsmall
    rw [hm] at he
    omega
  · have hq : (u+c)/10=1 := by omega
    have hm : u%10=u-10 := by omega
    rw [hq,hm] at he
    omega

private theorem eleven_image0 (c : Nat) (hc : c≤1) :
    evenTail [11,5,5,5,1,4] c 1 0=[7,10,10,6,5,5] := by
  have hq : (11+c)/10=1 := by omega
  rw [extended_first_image 11 c (by decide) hc]
  simp only [hq,Nat.reduceMod,Nat.reduceAdd]

private theorem eleven_image1 (c : Nat) (hc : c≤1) :
    oddTail [7,10,10,6,5] c 5=[15+c,1,1,13,10,10] := by
  have hq : (7+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (7+c)%10=7+c := Nat.mod_eq_of_lt (by omega)
  have he : 7+c+8=15+c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq,hm,he]

private theorem eleven_image2 (c e : Nat) (hc : c≤1) (he : e≤1) :
    evenTail [15+c,1,1,13,10] e 1 0=[7+c,2,5,5,2] := by
  have hq : (15+c+e)/10=1 := by omega
  have hm : (15+c)%10=5+c := by omega
  have hf : 2+(5+c)=7+c := by omega
  simp [evenTail,digits,exitCarry,hq,hm,hf]

private theorem eleven_image3 (c e : Nat) (hc : c≤1) (he : e≤1) :
    oddTail [7+c,2,5,5] e 2=[14+2*c+e,4,10,10,4] := by
  have hq : (7+c+e)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (7+c+e)%10=7+c+e := Nat.mod_eq_of_lt (by omega)
  have hm' : (7+c)%10=7+c := Nat.mod_eq_of_lt (by omega)
  have hf : 7+c+e+(7+c)=14+2*c+e := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq,hm,hm',hf]

private theorem eleven_image4 (c e f : Nat) (hc : c≤1) (he : e≤1) (hf : f≤1) :
    evenTail [14+2*c+e,4,10,10] f 0 4=[9+2*c+e,5,2,5] := by
  have hq : (14+2*c+e+f)/10=1 := by omega
  have hm : (14+2*c+e)%10=4+2*c+e := by omega
  have heq : 5+(4+2*c+e)=9+2*c+e := by omega
  simp [evenTail,digits,exitCarry,hq,hm,heq]

private theorem fifth_five_reset (c : Nat) (h : FifthOptions 5 c) : c=0 := by
  rcases h with h0|h1|h5|h6 <;> omega

private theorem nine_reset_profile (c e f : Nat)
    (h : (9+2*c+e+f)/10=0) : c=0 ∧ e=0 ∧ f=0 := by omega

private theorem eleven_image5 :
    oddTail [9,5,2] 0 5=[18,10,4,10] := by rfl

private theorem eleven_image6 (c : Nat) (hc : c≤1) :
    evenTail [18,10,4] c 1 0=[10,5,5] := by
  have hq : (18+c)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hq]

private theorem no_ten_at_first_crop (a c : Nat) (ha : 10=a)
    (h : (a=2 ∧ c=0) ∨ (a=4 ∧ c=1) ∨ (a=6 ∧ c=1)) : False := by
  rcases h with h2|h4|h6 <;> omega

private theorem no_eleven_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[11,5,5,5,1,4]) : False := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hshort : word 0++R 0=(P++[11])++[5,5,5,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  have hprofile := (returning_full_five_five_predecessor_options
    k R hk h (P++[11]) 5 hshort).2.2
  obtain ⟨_,Q5,_,_,e,_,_,_,_,hQ5,heopts,_,_,_,_⟩ := hprofile
  change X 0=P++[11,5,5,5,1,4] at hroot
  change X 5=Q5++[e,2] at hQ5
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 :=
    existingGeneralFiveFivePrefixBound X C _ hW 0 (by decide) P _ hroot
  obtain ⟨P1,hw0⟩ := even_window_split P [5,5,5,1,4] 11 (C 0) 1 0 9
  have h1 : X 1=P1++[7,10,10,6,5] := by
    have he := hw0.symm.trans (by simpa only [hroot,Nat.zero_add] using hW.window0)
    change P1++evenTail [11,5,5,5,1,4] c0 1 0=X 1++[5] at he
    rw [eleven_image0 c0 hc0] at he
    have hh : (P1++[7,10,10,6,5])++[5]=X 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 :=
    existingGeneralFiveFivePrefixBound X C _ hW 1 (by decide) P1 _ h1
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [7,10,10,6,5] (C 1) 5
  have h2 : X 2=P2++[15+c1,1,1,13,10] := by
    have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change P2++oddTail [7,10,10,6,5] c1 5=X 2++[10] at he
    rw [eleven_image1 c1 hc1] at he
    have hh : (P2++[15+c1,1,1,13,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 :=
    existingGeneralFiveFivePrefixBound X C _ hW 2 (by decide) P2 _ h2
  obtain ⟨P3,hw2⟩ := even_window_split P2 [1,1,13,10] (15+c1) (C 2) 1 0 9
  have h3 : X 3=P3++[7+c1,2,5,5] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change P3++evenTail [15+c1,1,1,13,10] c2 1 0=X 3++[2] at he
    rw [eleven_image2 c1 c2 hc1 hc2] at he
    have hh : (P3++[7+c1,2,5,5])++[2]=X 3++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 :=
    existingGeneralFiveFivePrefixBound X C _ hW 3 (by decide) P3 _ h3
  obtain ⟨P4,hw3⟩ := odd_window_split P3 [7+c1,2,5,5] (C 3) 2
  have h4 : X 4=P4++[14+2*c1+c3,4,10,10] := by
    have he := hw3.symm.trans (by simpa only [h3] using hW.window3)
    change P4++oddTail [7+c1,2,5,5] c3 2=X 4++[4] at he
    rw [eleven_image3 c1 c3 hc1 hc3] at he
    have hh : (P4++[14+2*c1+c3,4,10,10])++[4]=X 4++[4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 :=
    existingGeneralFiveFivePrefixBound X C _ hW 4 (by decide) P4 _ h4
  obtain ⟨P5,hw4⟩ := even_window_split P4 [4,10,10] (14+2*c1+c3) (C 4) 0 4 9
  have h5 : X 5=P5++[9+2*c1+c3,5,2] := by
    have he := hw4.symm.trans (by simpa only [h4] using hW.window4)
    change P5++evenTail [14+2*c1+c3,4,10,10] c4 0 4=X 5++[5] at he
    rw [eleven_image4 c1 c3 c4 hc1 hc3 hc4] at he
    have hh : (P5++[9+2*c1+c3,5,2])++[5]=X 5++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hsame : (P5++[9+2*c1+c3])++[5]=Q5++[e] := by
    have hh : ((P5++[9+2*c1+c3])++[5])++[2]=(Q5++[e])++[2] := by
      simpa only [List.append_assoc,List.singleton_append] using h5.symm.trans hQ5
    exact List.append_cancel_right hh
  have he5 : 5=e := by
    have hh := congrArg (fun L : List Nat => L.getLastD 0) hsame
    simpa only [List.getLastD_concat] using hh
  have hQzero : exitCarry Q5 0=0 :=
    fifth_five_reset (exitCarry Q5 0) (by simpa only [←he5] using heopts)
  have hprefix : Q5=P5++[9+2*c1+c3] := by
    rw [←he5] at hsame
    exact (List.append_cancel_right hsame).symm
  let c5 := exitCarry P5 (C 5)
  have hreset : (9+2*c1+c3+c5)/10=0 := by
    rw [hprefix,exit_append] at hQzero
    simpa only [exitCarry] using hQzero
  obtain ⟨hc10,hc30,hc50⟩ := nine_reset_profile c1 c3 c5 hreset
  have h5' : X 5=P5++[9,5,2] := by
    simpa only [hc10,hc30,Nat.mul_zero,Nat.add_zero] using h5
  obtain ⟨P6,hw5⟩ := odd_window_split P5 [9,5,2] (C 5) 5
  have h6 : X 6=P6++[18,10,4] := by
    have he := hw5.symm.trans (by simpa only [h5'] using hW.window5)
    change P6++oddTail [9,5,2] c5 5=X 6++[10] at he
    rw [hc50,eleven_image5] at he
    have hh : (P6++[18,10,4])++[10]=X 6++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c6 := exitCarry P6 (C 6)
  have hc6 : c6≤1 :=
    existingGeneralFiveFivePrefixBound X C _ hW 6 (by decide) P6 _ h6
  obtain ⟨P7,hw6⟩ := even_window_split P6 [10,4] 18 (C 6) 1 0 9
  have h7 : X 7=P7++[10,5] := by
    have he := hw6.symm.trans (by simpa only [h6,Nat.zero_add] using hW.window6)
    change P7++evenTail [18,10,4] c6 1 0=X 7++[5] at he
    rw [eleven_image6 c6 hc6] at he
    have hh : (P7++[10,5])++[5]=X 7++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hsteps (t : Nat) (ht : t<19) :
      Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t)
        (wordAt 0 (t+1)++R (t+1)) := by
    simpa only [wordAt_time,right_frame_time,cutShift,Nat.mul_zero,
      Nat.zero_mod,Nat.add_zero] using existingCorridorMiddleEdge k R hk h t ht
  have h7cut : wordAt 0 7++R 7=(P7++[10])++[5] := by
    change word 7++R 7=P7++[10,5] at h7
    simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero,
      List.append_assoc,List.singleton_append] using h7
  obtain ⟨Q7,a,_,_,_,_,_,hA,hAo,_,_,_,_⟩ :=
    EightBulkFirstCropFive.first_crop_five_extension 0
      (R 7) (R 8) (R 9) (R 10) (R 11) (R 12) (R 13)
      (P7++[10]) h7cut
      (hsteps 7 (by decide)) (hsteps 8 (by decide)) (hsteps 9 (by decide))
      (hsteps 10 (by decide)) (hsteps 11 (by decide)) (hsteps 12 (by decide))
  have hs : P7++[10]=Q7++[a] := by
    have hh : (P7++[10])++[5]=(Q7++[a])++[5] := by
      simpa only [List.append_assoc,List.singleton_append] using h7cut.symm.trans hA
    exact List.append_cancel_right hh
  have ha10 : 10=a := by
    have hh := congrArg (fun L : List Nat => L.getLastD 0) hs
    simpa only [List.getLastD_concat] using hh
  exact no_ten_at_first_crop a (exitCarry Q7 (lowInAt 0 7)) ha10 hAo

private theorem reset_first_bound (a c : Nat) (h : (a+c)/10=0) : a≤9 := by omega

private theorem remove_eleven (u : Nat) (hlo : 10≤u) (hhi : u≤13)
    (hne : u≠11) : u=10 ∨ u=12 ∨ u=13 := by omega

/-- The original three-fives root can only be preceded by10,12,13.
The boundary4 is excluded by its actual closing prefix;11 is excluded
by the first actual crop. No return at another spatial cut is assumed. -/
theorem returning_full_three_fives_predecessor_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (u : Nat)
    (hroot : word 0++R 0=P++[u,5,5,5,1,4]) : u=10 ∨ u=12 ∨ u=13 := by
  have hshort : word 0++R 0=(P++[u])++[5,5,5,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  obtain ⟨Q,v,hv,hv5⟩ := closing_predecessor_large k R hk h (P++[u]) hshort
  have hpair : P++[u]=Q++[v] := by
    have hh : (P++[u])++[5,5,5,1,4]=(Q++[v])++[5,5,5,1,4] := by
      simpa only [List.append_assoc,List.singleton_append] using hroot.symm.trans hv
    exact List.append_cancel_right hh
  have huv : u=v := by
    have hh := congrArg (fun L : List Nat => L.getLastD 0) hpair
    simpa only [List.getLastD_concat] using hh
  have hu5 : 5≤u := by simpa only [huv] using hv5
  obtain ⟨Q1,hQ1,hQzero⟩ := opening_prefix_zero k R hk h (P++[u]) hshort
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 0=P++[u,5,5,5,1,4] at hroot
  change X 1=Q1++[10,10,6,5] at hQ1
  have hu18 : u≤18 := hW.source_bounded 0 (by decide) u (by rw [hroot]; simp)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 :=
    existingGeneralFiveFivePrefixBound X C _ hW 0 (by decide) P _ hroot
  let A := 5+(u+c0)/10+u%10
  obtain ⟨P1,hw0⟩ := even_window_split P [5,5,5,1,4] u (C 0) 1 0 9
  have h1 : X 1=P1++[A,10,10,6,5] := by
    have he := hw0.symm.trans (by simpa only [hroot,Nat.zero_add] using hW.window0)
    change P1++evenTail [u,5,5,5,1,4] c0 1 0=X 1++[5] at he
    rw [extended_first_image u c0 hu18 hc0] at he
    have hh : (P1++[A,10,10,6,5])++[5]=X 1++[5] := by
      simpa only [A,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hprefix : Q1=P1++[A] := by
    have hh : Q1++[10,10,6,5]=(P1++[A])++[10,10,6,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ1.symm.trans h1
    exact List.append_cancel_right hh
  have hreset : (A+exitCarry P1 0)/10=0 := by
    rw [hprefix,exit_append] at hQzero
    simpa only [exitCarry] using hQzero
  have hA9 := reset_first_bound A (exitCarry P1 0) hreset
  obtain ⟨hlo,hhi⟩ := source_interval u c0 hu5 hu18 hc0 hA9
  have hne : u≠11 := by
    intro hu
    have hs : word 0++R 0=P++[11,5,5,5,1,4] := by
      simpa only [hu] using hroot
    exact no_eleven_predecessor k R hk h P hs
  exact remove_eleven u hlo hhi hne

theorem returning_cap_three_fives_predecessor_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (u : Nat)
    (hroot : R 0=P++[u,5,5,5,1,4]) : u=10 ∨ u=12 ∨ u=13 := by
  apply returning_full_three_fives_predecessor_options k R hk h (word 0++P) u
  simp only [hroot,List.append_assoc]

/-- The complete original bulk supplies the preceding cell even when
the free cap ends at the three-fives suffix itself. -/
theorem returning_full_three_fives_predecessor_exists
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[5,5,5,1,4]) :
    ∃ Q : List Nat, ∃ u : Nat,
      word 0++R 0=Q++[u,5,5,5,1,4] ∧ (u=10 ∨ u=12 ∨ u=13) := by
  have hlen : 3≤P.length := root_prefix_length (R 0) P hroot
  have hne : P≠[] := by
    intro hz
    simp only [hz,List.length_nil] at hlen
    exact (by decide : ¬(3≤0)) hlen
  rcases List.eq_nil_or_concat P with hz|⟨Q,u,hQ⟩
  · exact False.elim (hne hz)
  · rw [List.concat_eq_append] at hQ
    have hs : word 0++R 0=Q++[u,5,5,5,1,4] := by
      simpa only [hQ,List.append_assoc,List.singleton_append] using hroot
    exact ⟨Q,u,hs,returning_full_three_fives_predecessor_options k R hk h Q u hs⟩

#print axioms returning_full_three_fives_predecessor_options
#print axioms returning_cap_three_fives_predecessor_options
#print axioms returning_full_three_fives_predecessor_exists
end NeutralNineCap.EightBulkThreeFivesPredecessors
