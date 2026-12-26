import Lean.PrivateName
import P196.NeutralNineCap.EightBulkOddTenThreeFivesClosing

/-! The actual closing prefix before [8,6,10,5,5,5,1,4] forces its
preceding coefficient at least4. The original opening then selects10,
whose genuine reverse inlet produces a phase3 coefficient at least17
before the same coefficient14/reset0. Thus the w6 predecessor is17. -/
namespace NeutralNineCap.EightBulkEightSixTenThreeFivesExclusion
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkFiveFiveClosing
open NeutralNineCap.EightBulkOddTenThreeFivesClosing
open NeutralNineCap.EightBulkFirstCropTenFourPrefix
open NeutralNineCap.EightBulkSevenSixOpeningPrefix

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingEightSixClosingShortProfile" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSevenSixOpeningPrefix
    `NeutralNineCap.EightBulkSevenSixOpeningPrefix.phase_one_seven_profile))

macro "existingEightSixClosingThirdBounds" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSevenSixOpeningPrefix
    `NeutralNineCap.EightBulkSevenSixOpeningPrefix.third_bounds))

macro "existingEightSixClosingSelection" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSevenSixOpeningPrefix
    `NeutralNineCap.EightBulkSevenSixOpeningPrefix.extended_selection))

macro "existingEightSixClosingImage1" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSevenSixOpeningPrefix
    `NeutralNineCap.EightBulkSevenSixOpeningPrefix.extended_image1))

macro "existingEightSixClosingImage2" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSevenSixOpeningPrefix
    `NeutralNineCap.EightBulkSevenSixOpeningPrefix.extended_image2))

macro "existingEightSixClosingImage3" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSevenSixOpeningPrefix
    `NeutralNineCap.EightBulkSevenSixOpeningPrefix.extended_image3))

macro "existingEightSixClosingImage4" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSevenSixOpeningPrefix
    `NeutralNineCap.EightBulkSevenSixOpeningPrefix.extended_image4))

macro "existingEightSixClosingImage5" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSevenSixOpeningPrefix
    `NeutralNineCap.EightBulkSevenSixOpeningPrefix.extended_image5))

macro "existingEightSixClosingImage6" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSevenSixOpeningPrefix
    `NeutralNineCap.EightBulkSevenSixOpeningPrefix.extended_image6))

private theorem prefix_bound (X : Nat → List Nat) (C J : Nat → Nat)
    (h : OpeningWindows X C J) (t : Nat) (ht : t<7)
    (P S : List Nat) (hs : X t=P++S) : exitCarry P (C t)≤1 :=
  exit_bound P (C t) (h.low_binary t ht) (fun a ha => by
    apply h.source_bounded t ht a
    rw [hs]
    exact List.mem_append_left S ha)

private theorem last_cell_eq (P Q : List Nat) (a b : Nat)
    (h : P++[a]=Q++[b]) : a=b := by
  have hh := congrArg (fun L : List Nat => L.getLastD 0) h
  simpa only [List.getLastD_concat] using hh

private theorem twelve_mod (q : Nat) (hq : q≤1) : (12+q)%10=2+q := by omega

private theorem two_prefix_length (p u v : Nat)
    (hv : v=u+1) (he : v=1+(p+2)) : 2≤u := by omega

private theorem ten_select (d e : Nat) (he : e≤1) (h : 2*d+e=10) :
    d=5 ∧ e=0 := by omega

private theorem closing_five_options (t p : Nat) (ht : t≤18) (hp : p≤1)
    (h : 2+(t+p)/10+(t+1)%10=5) : t=2 ∨ t=11 := by
  by_cases hsmall : t≤8
  · have hd : (t+p)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (t+1)%10=t+1 := Nat.mod_eq_of_lt (by omega)
    rw [hd,hm] at h
    exact Or.inl (by omega)
  · by_cases hnine : t=9
    · have hm : (t+1)%10=0 := by rw [hnine]
      have hd : (t+p)/10≤1 := by omega
      rw [hm] at h
      omega
    · have hlo : 10≤t := by omega
      have hd : (t+p)/10=1 := by omega
      have hm : (t+1)%10=t-9 := by omega
      rw [hd,hm] at h
      exact Or.inr (by omega)

private theorem prefix_nonempty_length (w p n : Nat)
    (hn : n=w+1) (hp : n=p+2) : 1≤w := by omega

private theorem root_prefix_nonempty (R0 P : List Nat) (a : Nat) (A : List Nat)
    (ha : a≠0) (h : word 0++R0=P++a::A) : P≠[] := by
  intro hp
  have hw : word 0=[0,16,5,8,3,11,14,9] := by rfl
  have hh : 0::([16,5,8,3,11,14,9]++R0)=a::A := by
    simpa only [hw,hp,List.nil_append,List.cons_append] using h
  have he : (0 : Nat)=a := (List.cons.inj hh).1
  exact ha he.symm

private theorem six_reset_select (e c : Nat) (hc : c≤1)
    (h : 2*e+c=6) : e=3 ∧ c=0 := by omega

private theorem eight_reset_select (f c : Nat) (hc : c≤1)
    (h : 2*f+c=8) : f=4 ∧ c=0 := by omega

private theorem two_three_select (x c : Nat) (hx : x≤18) (hc : c≤1)
    (h : (2+(x+c)/10)%10+x%10=3) : x=1 ∨ x=10 := by
  have hq : (x+c)/10≤1 := by omega
  have hqmod : (2+(x+c)/10)%10=2+(x+c)/10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hqmod] at h
  by_cases hs : x<10
  · have hm : x%10=x := Nat.mod_eq_of_lt hs
    rw [hm] at h
    have hx1 : x≤1 := by omega
    have hd : (x+c)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hd] at h
    exact Or.inl (by omega)
  · have hd : (x+c)/10=1 := by omega
    have hm : x%10=x-10 := by omega
    rw [hd,hm] at h
    exact Or.inr (by omega)

private theorem eleven_three_select (x c : Nat) (hx : x≤18) (hc : c≤1)
    (h : (11+(x+c)/10)%10+(x+1)%10=3) : x=1 ∨ x=10 := by
  have hq : (x+c)/10≤1 := by omega
  have hqmod : (11+(x+c)/10)%10=1+(x+c)/10 := by omega
  rw [hqmod] at h
  by_cases hs : x≤8
  · have hd : (x+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by omega)
    rw [hd,hm] at h
    exact Or.inl (by omega)
  · by_cases hn : x=9
    · have hm : (x+1)%10=0 := by rw [hn]
      rw [hm] at h
      omega
    · have hd : (x+c)/10=1 := by omega
      have hm : (x+1)%10=x-9 := by omega
      rw [hd,hm] at h
      exact Or.inr (by omega)

private theorem three_select (t x c : Nat) (hx : x≤18) (hc : c≤1)
    (ht : t=2 ∨ t=11)
    (h : (t+(x+c)/10)%10+(x+(t+1)/10)%10=3) : x=1 ∨ x=10 := by
  rcases ht with rfl|rfl
  · apply two_three_select x c hx hc
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] using h
  · apply eleven_three_select x c hx hc
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using h

private theorem reverse_inlet (t x : Nat) (ht : t=2 ∨ t=11)
    (hx : x=1 ∨ x=10) : (x+(t+1)/10)/10=x/10 := by
  rcases ht with rfl|rfl <;> rcases hx with rfl|rfl <;> decide

private theorem low_pad_one (y c : Nat) (hy : y≤18) (hc : c≤1)
    (h : (1+(y+c)/10)%10+y%10=4) : 2≤(y+c)%10 := by
  have hq : (y+c)/10≤1 := by omega
  have ham : (1+(y+c)/10)%10=1+(y+c)/10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [ham] at h
  by_cases hs : y≤8
  · have hd : (y+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : y%10=y := Nat.mod_eq_of_lt (by omega)
    have hmc : (y+c)%10=y+c := Nat.mod_eq_of_lt (by omega)
    rw [hd,hm] at h
    rw [hmc]
    omega
  · by_cases hn : y=9
    · have hm : y%10=9 := by rw [hn]
      rw [hm] at h
      omega
    · have hd : (y+c)/10=1 := by omega
      have hm : y%10=y-10 := by omega
      have hmc : (y+c)%10=y+c-10 := by omega
      rw [hd,hm] at h
      rw [hmc]
      omega

private theorem low_pad_ten (y c : Nat) (hy : y≤18) (hc : c≤1)
    (h : (10+(y+c)/10)%10+(y+1)%10=4) : 2≤(y+c)%10 := by
  have hq : (y+c)/10≤1 := by omega
  have ham : (10+(y+c)/10)%10=(y+c)/10 := by omega
  rw [ham] at h
  by_cases hs : y≤8
  · have hd : (y+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (y+1)%10=y+1 := Nat.mod_eq_of_lt (by omega)
    have hmc : (y+c)%10=y+c := Nat.mod_eq_of_lt (by omega)
    rw [hd,hm] at h
    rw [hmc]
    omega
  · by_cases hn : y=9
    · have hm : (y+1)%10=0 := by rw [hn]
      rw [hm] at h
      omega
    · have hd : (y+c)/10=1 := by omega
      have hm : (y+1)%10=y-9 := by omega
      have hmc : (y+c)%10=y+c-10 := by omega
      rw [hd,hm] at h
      rw [hmc]
      omega

private theorem low_pad_bound (x y c : Nat) (hy : y≤18) (hc : c≤1)
    (hx : x=1 ∨ x=10)
    (h : (x+(y+c)/10)%10+(y+x/10)%10=4) :
    2≤(y+c)%10 := by
  rcases hx with rfl|rfl
  · apply low_pad_one y c hy hc
    simpa only [Nat.reduceDiv,Nat.add_zero] using h
  · apply low_pad_ten y c hy hc
    simpa only [Nat.reduceDiv] using h

private theorem lower_pad_sum (a b : Nat) (ha : 2≤a) : 2≤a+b := by omega

private theorem closing_lower (g c z : Nat) (hg : 2≤g)
    (hz : 2*g+c=z) : 4≤z := by omega

private theorem closing_predecessor_lower
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (z : Nat)
    (hroot : word 0++R 0=P++[z,8,6,10,5,5,5,1,4]) :
    4≤z := by
  let P0 := P++[z]
  let Q := P0++[8]
  have hroot' : word 0++R 0=Q++[6,10,5,5,5,1,4] := by
    simpa only [P0,Q,List.append_assoc,List.cons_append,List.nil_append] using hroot
  have hshort : word 0++R 0=(Q++[6,10])++[5,5,5,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot'
  obtain ⟨U,V,a,hX,_,hY,_,hV,hprefix,hopts⟩ :=
    returning_full_five_five_extended_closing k R hk h (Q++[6,10]) 5 hshort
  obtain ⟨ha12,hn0⟩ :=
    existingOddTenClosingFive a (exitCarry U 1) (exitCarry V 0) hopts
  subst a
  obtain ⟨hXb,hYb,_,_,_⟩ := existingOddTenActualClosingWindows k R hk h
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
  have hprefix' : aligned V 0 0=[9]++(Q++[6,10]) := hprefix
  have hVlen : V.length=U.length+1 := by
    rw [hV]
    simp [window,digits_length,Nat.add_comm]
  have hVPlen : V.length=1+(Q.length+2) := by
    have hh := congrArg List.length hprefix'
    simpa [NeutralRunInverse.aligned,digits_length,Nat.add_comm,
      Nat.add_left_comm,Nat.add_assoc] using hh
  have hU2 : 2≤U.length := two_prefix_length Q.length U.length V.length hVlen hVPlen
  rcases List.eq_nil_or_concat U with hu0|⟨S,t,hU⟩
  · rw [hu0] at hU2
    exact False.elim ((by decide : ¬(2≤0)) hU2)
  · rw [List.concat_eq_append] at hU
    have ht18 : t≤18 := hUb t (by rw [hU]; simp)
    have hSb : bounded S := fun z hz => hUb z (by
      rw [hU]
      exact List.mem_append_left _ hz)
    let p := exitCarry S 1
    have hp : p≤1 := exit_bound S 1 (by decide) hSb
    let T := window S 1 ((t+1)/10) [(t+p)%10] [highA 302] []
    let D := 2+q+(t+1)%10
    have hVT : V=T++[D] := by
      calc
        V=window U 1 1 [2+q] [highA 302] [] := hV
        _=window (S++[t]) 1 1 [2+q] [highA 302] [] := by rw [hU]
        _=T++[D] := existingThreeFivesPaddedWindow S t 1 (2+q) (highA 302)
    have hTb : bounded T := fun z hz => hVb z (by
      rw [hVT]
      exact List.mem_append_left _ hz)
    have he : exitCarry T 0≤1 := exit_bound T 0 (by decide) hTb
    have hreset : (D+exitCarry T 0)/10=0 := by
      have hh := hn0
      rw [hVT,exit_append] at hh
      change (D+exitCarry T 0)/10=0 at hh
      exact hh
    have hrootimage : aligned T 0 0++[2*D+exitCarry T 0]=
        (([9]++Q)++[6])++[10] := by
      have hh : aligned T 0 0++[2*D+exitCarry T 0]=[9]++(Q++[6,10]) := by
        calc
          aligned T 0 0++[2*D+exitCarry T 0]=aligned (T++[D]) 0 0 :=
            (existingThreeFivesAlignedReset T D hreset).symm
          _=aligned V 0 0 := by rw [hVT]
          _=[9]++(Q++[6,10]) := hprefix'
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    have hD10 : 2*D+exitCarry T 0=10 := last_cell_eq _ _ _ _ hrootimage
    obtain ⟨hD5,hT0⟩ := ten_select D (exitCarry T 0) he hD10
    have hTprefix : aligned T 0 0=([9]++Q)++[6] := by
      have hh : aligned T 0 0++[10]=((([9]++Q)++[6])++[10]) := by
        simpa only [hD10] using hrootimage
      exact List.append_cancel_right hh
    have hqt : q=(t+p)/10 := by
      change exitCarry U 1=(t+exitCarry S 1)/10
      simp only [hU,exit_append,exitCarry]
    have htchoice : t=2 ∨ t=11 := by
      have hh : 2+q+(t+1)%10=5 := hD5
      rw [hqt] at hh
      exact closing_five_options t p ht18 hp hh
    rcases List.eq_nil_or_concat S with hs0|⟨Z,x,hS⟩
    · have hh : 2≤([]++[t]).length := by simpa only [hU,hs0] using hU2
      exact False.elim ((by decide : ¬(2≤1)) hh)
    · rw [List.concat_eq_append] at hS
      have hx18 : x≤18 := hSb x (by rw [hS]; simp)
      have hZb : bounded Z := fun z hz => hSb z (by
        rw [hS]
        exact List.mem_append_left _ hz)
      have hZc : exitCarry Z 1≤1 := exit_bound Z 1 (by decide) hZb
      let K := window Z 1 ((x+(t+1)/10)/10)
        [(x+exitCarry Z 1)%10] [highA 302] []
      let E := (t+p)%10+(x+(t+1)/10)%10
      have hTK : T=K++[E] := by
        calc
          T=window S 1 ((t+1)/10) [(t+p)%10] [highA 302] [] := rfl
          _=window (Z++[x]) 1 ((t+1)/10) [(t+p)%10] [highA 302] [] := by rw [hS]
          _=K++[E] := existingThreeFivesPaddedWindow Z x ((t+1)/10)
            ((t+p)%10) (highA 302)
      have hKb : bounded K := fun z hz => hTb z (by
        rw [hTK]
        exact List.mem_append_left _ hz)
      have hEreset : (E+exitCarry K 0)/10=0 := by
        have hh := hT0
        rw [hTK,exit_append] at hh
        change (E+exitCarry K 0)/10=0 at hh
        exact hh
      have hEimage : aligned K 0 0++[2*E+exitCarry K 0]=([9]++Q)++[6] := by
        calc
          aligned K 0 0++[2*E+exitCarry K 0]=aligned (K++[E]) 0 0 :=
            (existingThreeFivesAlignedReset K E hEreset).symm
          _=aligned T 0 0 := by rw [hTK]
          _=([9]++Q)++[6] := hTprefix
      have hwvalue : 2*E+exitCarry K 0=6 := last_cell_eq _ _ _ _ hEimage
      have hKc : exitCarry K 0≤1 := exit_bound K 0 (by decide) hKb
      obtain ⟨hE3,hK0⟩ := six_reset_select E (exitCarry K 0) hKc hwvalue
      have hKprefix : aligned K 0 0=([9]++P0)++[8] := by
        have hh : aligned K 0 0++[6]=((([9]++P0)++[8])++[6]) := by
          simpa only [hwvalue,Q,List.append_assoc] using hEimage
        exact List.append_cancel_right hh
      have hpc : p=(x+exitCarry Z 1)/10 := by
        change exitCarry S 1=(x+exitCarry Z 1)/10
        simp only [hS,exit_append,exitCarry]
      have hEformula : (t+(x+exitCarry Z 1)/10)%10+(x+(t+1)/10)%10=3 := by
        have hh : (t+p)%10+(x+(t+1)/10)%10=3 := hE3
        rw [hpc] at hh
        exact hh
      have hxchoice : x=1 ∨ x=10 :=
        three_select t x (exitCarry Z 1) hx18 hZc htchoice hEformula
      have hKlen : K.length=Z.length+1 := by
        dsimp only [K]
        simp [window,digits_length,Nat.add_comm]
      have hKPlen : K.length=P0.length+2 := by
        have hh := congrArg List.length hKprefix
        simpa [NeutralRunInverse.aligned,digits_length,Nat.add_comm,
          Nat.add_left_comm,Nat.add_assoc] using hh
      have hZ1 : 1≤Z.length :=
        prefix_nonempty_length Z.length P0.length K.length hKlen hKPlen
      let A := (x+exitCarry Z 1)%10
      rcases List.eq_nil_or_concat Z with hz0|⟨W,y,hZ⟩
      · have hh : 1≤0 := by simpa only [hz0,List.length_nil] using hZ1
        exact False.elim ((by decide : ¬(1≤0)) hh)
      · rw [List.concat_eq_append] at hZ
        have hy18 : y≤18 := hZb y (by rw [hZ]; simp)
        have hWb : bounded W := fun a ha => hZb a (by
          rw [hZ]
          exact List.mem_append_left _ ha)
        have hWc : exitCarry W 1≤1 := exit_bound W 1 (by decide) hWb
        let rin := (x+(t+1)/10)/10
        let L := window W 1 ((y+rin)/10) [(y+exitCarry W 1)%10] [highA 302] []
        let F := A+(y+rin)%10
        have hKL : K=L++[F] := by
          calc
            K=window Z 1 rin [A] [highA 302] [] := rfl
            _=window (W++[y]) 1 rin [A] [highA 302] [] := by rw [hZ]
            _=L++[F] := existingThreeFivesPaddedWindow W y rin A (highA 302)
        have hLb : bounded L := fun a ha => hKb a (by
          rw [hKL]
          exact List.mem_append_left _ ha)
        have hLc : exitCarry L 0≤1 := exit_bound L 0 (by decide) hLb
        have hFcarry : (F+exitCarry L 0)/10=0 := by
          have hh := hK0
          rw [hKL,exit_append] at hh
          change (F+exitCarry L 0)/10=0 at hh
          exact hh
        have hFimage : aligned L 0 0++[2*F+exitCarry L 0]=([9]++P0)++[8] := by
          calc
            aligned L 0 0++[2*F+exitCarry L 0]=aligned (L++[F]) 0 0 :=
              (existingThreeFivesAlignedReset L F hFcarry).symm
            _=aligned K 0 0 := by rw [hKL]
            _=([9]++P0)++[8] := hKprefix
        have hvvalue : 2*F+exitCarry L 0=8 := last_cell_eq _ _ _ _ hFimage
        obtain ⟨hF4,hL0⟩ := eight_reset_select F (exitCarry L 0) hLc hvvalue
        have hLprefix : aligned L 0 0=[9]++P0 := by
          have hh : aligned L 0 0++[8]=([9]++P0)++[8] := by
            simpa only [hvvalue] using hFimage
          exact List.append_cancel_right hh
        have hZcarry : exitCarry Z 1=(y+exitCarry W 1)/10 := by
          simp only [hZ,exit_append,exitCarry]
        have hrin : rin=x/10 := reverse_inlet t x htchoice hxchoice
        have hfour : (x+(y+exitCarry W 1)/10)%10+(y+x/10)%10=4 := by
          have hh : (x+exitCarry Z 1)%10+(y+rin)%10=4 := hF4
          rw [hZcarry,hrin] at hh
          exact hh
        have hpad : 2≤(y+exitCarry W 1)%10 :=
          low_pad_bound x y (exitCarry W 1) hy18 hWc hxchoice hfour
        have hLlen : L.length=W.length+1 := by
          dsimp only [L]
          simp [window,digits_length,Nat.add_comm]
        have hLPlen : L.length=P.length+2 := by
          have hh := congrArg List.length hLprefix
          simpa [NeutralRunInverse.aligned,digits_length,P0,Nat.add_comm,
            Nat.add_left_comm,Nat.add_assoc] using hh
        have hW1 : 1≤W.length :=
          prefix_nonempty_length W.length P.length L.length hLlen hLPlen
        rcases List.eq_nil_or_concat W with hw0|⟨O,b,hWsplit⟩
        · have hh : 1≤0 := by simpa only [hw0,List.length_nil] using hW1
          exact False.elim ((by decide : ¬(1≤0)) hh)
        · rw [List.concat_eq_append] at hWsplit
          let M := window O 1 ((b+(y+rin)/10)/10)
            [(b+exitCarry O 1)%10] [highA 302] []
          let G := (y+exitCarry W 1)%10+(b+(y+rin)/10)%10
          have hLM : L=M++[G] := by
            calc
              L=window W 1 ((y+rin)/10) [(y+exitCarry W 1)%10] [highA 302] [] := rfl
              _=window (O++[b]) 1 ((y+rin)/10)
                  [(y+exitCarry W 1)%10] [highA 302] [] := by rw [hWsplit]
              _=M++[G] := existingThreeFivesPaddedWindow O b ((y+rin)/10)
                ((y+exitCarry W 1)%10) (highA 302)
          have hG2 : 2≤G :=
            lower_pad_sum ((y+exitCarry W 1)%10) ((b+(y+rin)/10)%10) hpad
          have hGreset : (G+exitCarry M 0)/10=0 := by
            have hh := hL0
            rw [hLM,exit_append] at hh
            change (G+exitCarry M 0)/10=0 at hh
            exact hh
          have hGimage : aligned M 0 0++[2*G+exitCarry M 0]=([9]++P)++[z] := by
            calc
              aligned M 0 0++[2*G+exitCarry M 0]=aligned (M++[G]) 0 0 :=
                (existingThreeFivesAlignedReset M G hGreset).symm
              _=aligned L 0 0 := by rw [hLM]
              _=[9]++P0 := hLprefix
              _=([9]++P)++[z] := by simp only [P0,List.append_assoc]
          have hzvalue : 2*G+exitCarry M 0=z := last_cell_eq _ _ _ _ hGimage
          exact closing_lower G (exitCarry M 0) z hG2 hzvalue

private theorem phase_one_seven_fourteen_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P1 : List Nat) (H : Nat)
    (hroot : word 1++R 1=P1++[H,7,6,10,10,6,5]) :
    ∃ P3 : List Nat, word 3++R 3=P3++[14,10,5,2,5,5] ∧
      exitCarry P3 0=0 := by
  have hshort : word 1++R 1=(P1++[H])++[7,6,10,10,6,5] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  obtain ⟨hcarry,Q3,Q5,hQ3,hc3Q,hQ5,hc5Q⟩ :=
    existingEightSixClosingShortProfile k R hk h (P1++[H]) hshort
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have h1 : X 1=P1++[H,7,6,10,10,6,5] := hroot
  let c1 := exitCarry P1 (C 1)
  have hHcarry : (H+c1)/10=1 := by
    rw [exit_append] at hcarry
    change (H+c1)/10=1 at hcarry
    exact hcarry
  let I := (H+c1)%10+H%10
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [H,7,6,10,10,6,5] (C 1) 5
  have h2 : X 2=P2++[I,15,13,1,1,13,10] := by
    have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change P2++oddTail [H,7,6,10,10,6,5] c1 5=X 2++[10] at he
    rw [existingEightSixClosingImage1 H c1 hHcarry] at he
    have hh : (P2++[I,15,13,1,1,13,10])++[10]=X 2++[10] := by
      simpa only [I,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hI : I≤18 := hW.source_bounded 2 (by decide) I (by rw [h2]; simp)
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := prefix_bound X C _ hW 2 (by decide) P2 _ h2
  let J := 5+(I+c2)/10+(I+1)%10
  have hJ15 : J≤15 := (existingEightSixClosingThirdBounds I c2 hI hc2).2
  obtain ⟨P3,hw2⟩ := even_window_split P2 [15,13,1,1,13,10] I (C 2) 1 0 9
  have h3 : X 3=P3++[J,10,5,2,5,5] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change P3++evenTail [I,15,13,1,1,13,10] c2 1 0=X 3++[2] at he
    rw [existingEightSixClosingImage2 I c2 hI hc2] at he
    have hh : (P3++[J,10,5,2,5,5])++[2]=X 3++[2] := by
      simpa only [J,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hsame3 : Q3=P3++[J] := by
    have hh : Q3++[10,5,2,5,5]=(P3++[J])++[10,5,2,5,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ3.symm.trans h3
    exact List.append_cancel_right hh
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := prefix_bound X C _ hW 3 (by decide) P3 _ h3
  have hJreset : (J+c3)/10=1 := by
    have hh := hc3Q
    rw [hsame3,exit_append] at hh
    change (J+c3)/10=1 at hh
    exact hh
  let K := (J+c3)%10+(J+1)%10
  obtain ⟨P4,hw3⟩ := odd_window_split P3 [J,10,5,2,5,5] (C 3) 2
  have h4 : X 4=P4++[K,1,11,4,10,10] := by
    have he := hw3.symm.trans (by simpa only [h3] using hW.window3)
    change P4++oddTail [J,10,5,2,5,5] c3 2=X 4++[4] at he
    rw [existingEightSixClosingImage3 J c3 hJreset] at he
    have hh : (P4++[K,1,11,4,10,10])++[4]=X 4++[4] := by
      simpa only [K,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hK18 : K≤18 := hW.source_bounded 4 (by decide) K (by rw [h4]; simp)
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := prefix_bound X C _ hW 4 (by decide) P4 _ h4
  let L := 1+(K+c4)/10+K%10
  obtain ⟨P5,hw4⟩ := even_window_split P4 [1,11,4,10,10] K (C 4) 0 4 9
  have h5 : X 5=P5++[L,3,6,5,2] := by
    have he := hw4.symm.trans (by simpa only [h4] using hW.window4)
    change P5++evenTail [K,1,11,4,10,10] c4 0 4=X 5++[5] at he
    rw [existingEightSixClosingImage4 K c4 hK18 hc4] at he
    have hh : (P5++[L,3,6,5,2])++[5]=X 5++[5] := by
      simpa only [L,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hsame5 : Q5=P5++[L] := by
    have hh : Q5++[3,6,5,2]=(P5++[L])++[3,6,5,2] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ5.symm.trans h5
    exact List.append_cancel_right hh
  let c5 := exitCarry P5 (C 5)
  have hc5 : c5≤1 := prefix_bound X C _ hW 5 (by decide) P5 _ h5
  have hLreset : (L+c5)/10=1 := by
    have hh := hc5Q
    rw [hsame5,exit_append] at hh
    change (L+c5)/10=1 at hh
    exact hh
  let M := (L+c5)%10+L%10
  obtain ⟨P6,hw5⟩ := odd_window_split P5 [L,3,6,5,2] (C 5) 5
  have h6 : X 6=P6++[M,7,12,10,4] := by
    have he := hw5.symm.trans (by simpa only [h5] using hW.window5)
    change P6++oddTail [L,3,6,5,2] c5 5=X 6++[10] at he
    rw [existingEightSixClosingImage5 L c5 hLreset] at he
    have hh : (P6++[M,7,12,10,4])++[10]=X 6++[10] := by
      simpa only [M,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hM18 : M≤18 := hW.source_bounded 6 (by decide) M (by rw [h6]; simp)
  let c6 := exitCarry P6 (C 6)
  have hc6 : c6≤1 := prefix_bound X C _ hW 6 (by decide) P6 _ h6
  let N := 7+(M+c6)/10+M%10
  obtain ⟨P7,hw6⟩ := even_window_split P6 [7,12,10,4] M (C 6) 1 0 9
  have h7 : X 7=P7++[N,10,4,5] := by
    have he := hw6.symm.trans (by simpa only [h6,Nat.zero_add] using hW.window6)
    change P7++evenTail [M,7,12,10,4] c6 1 0=X 7++[5] at he
    rw [existingEightSixClosingImage6 M c6 hM18 hc6] at he
    have hh : (P7++[N,10,4,5])++[5]=X 7++[5] := by
      simpa only [N,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hsteps (t : Nat) (ht : t<19) :
      Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t)
        (wordAt 0 (t+1)++R (t+1)) := by
    simpa only [wordAt_time,right_frame_time,cutShift,Nat.mul_zero,
      Nat.zero_mod,Nat.add_zero] using existingCorridorMiddleEdge k R hk h t ht
  have h7cut : wordAt 0 7++R 7=P7++[N,10,4,5] := by
    simpa only [X,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h7
  let c7 := exitCarry P7 (lowInAt 0 7)
  have hopts : TenFourOptions N c7 :=
    phase7_ten_four_prefix_options 0
      (R 7) (R 8) (R 9) (R 10) (R 11) (R 12) (R 13) (R 14) (R 15)
      P7 N h7cut
      (hsteps 7 (by decide)) (hsteps 8 (by decide)) (hsteps 9 (by decide))
      (hsteps 10 (by decide)) (hsteps 11 (by decide)) (hsteps 12 (by decide))
      (hsteps 13 (by decide)) (hsteps 14 (by decide))
  have hselected := existingEightSixClosingSelection J c3 c4 c5 c6 c7
    hJ15 hc3 hc4 hc5 hc6 hJreset hLreset hopts
  refine ⟨P3,?_,?_⟩
  · simpa only [hselected.1] using h3
  · change c3=0
    exact hselected.2.1

private theorem root_extended_image (z c : Nat) (hz : z≤18) (hc : c≤1) :
    evenTail [z,8,6,10,5,5,5,1,4] c 1 0=
      [8+(z+c)/10+z%10,14,7,6,10,10,6,5,5] := by
  have hq : (z+c)/10≤1 := by omega
  have hd : (8+(z+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (8+(z+c)/10)%10=8+(z+c)/10 :=
    Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem fourteen_reset (c : Nat)
    (h : (14=14 ∧ c=0) ∨ (14=18 ∧ c=1)) : c=0 := by
  rcases h with h0|h1
  · exact h0.2
  · exact False.elim ((by decide : (14 : Nat) ≠ 18) h1.1)

private theorem zero_exit_upper (b c : Nat) (h : (b+c)/10=0) : b≤9 := by omega

private theorem opening_intersection (z c : Nat) (hz : z≤18) (hc : c≤1)
    (h : 8+(z+c)/10+z%10≤9) (hz4 : 4≤z) : z=10 := by
  by_cases hs : z<10
  · have hm : z%10=z := Nat.mod_eq_of_lt hs
    rw [hm] at h
    omega
  · have hd : (z+c)/10=1 := by omega
    have hm : z%10=z-10 := by omega
    rw [hd,hm] at h
    omega

private theorem ten_first_image (c : Nat) (hc : c≤1) :
    8+(10+c)/10+10%10=9 := by
  have hd : (10+c)/10=1 := by omega
  rw [hd]
  rfl

private theorem nine_zero_reset (c : Nat) (h : (9+c)/10=0) : c=0 := by omega

/-- The reverse carry from14 into9 is1. -/
private theorem opening_image1 :
    oddTail [9,14,7,6,10,10,6,5] 0 5=
      [9,8,15,13,1,1,13,10,10] := by rfl

private theorem opening_image2 (c : Nat) (hc : c≤1) :
    evenTail [9,8,15,13,1,1,13,10] c 1 0=
      [17+(9+c)/10,14,10,5,2,5,5,2] := by
  have hc01 : c=0 ∨ c=1 := by omega
  rcases hc01 with rfl|rfl <;> rfl

private theorem third_lower (c : Nat) : 17≤17+(9+c)/10 := by omega

private theorem large_zero_impossible (a c : Nat)
    (ha : 17≤a) (h : (a+c)/10=0) : False := by omega

private theorem opening_closing_incompatible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (z : Nat)
    (hroot : word 0++R 0=P++[z,8,6,10,5,5,5,1,4])
    (hz4 : 4≤z) : False := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 0=P++[z,8,6,10,5,5,5,1,4] at hroot
  have hz : z≤18 := hW.source_bounded 0 (by decide) z (by rw [hroot]; simp)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := prefix_bound X C _ hW 0 (by decide) P _ hroot
  let B := 8+(z+c0)/10+z%10
  obtain ⟨P1,hw0⟩ := even_window_split P [8,6,10,5,5,5,1,4] z (C 0) 1 0 9
  have h1 : X 1=P1++[B,14,7,6,10,10,6,5] := by
    have he := hw0.symm.trans (by simpa only [hroot,Nat.zero_add] using hW.window0)
    change P1++evenTail [z,8,6,10,5,5,5,1,4] c0 1 0=X 1++[5] at he
    rw [root_extended_image z c0 hz hc0] at he
    have hh : (P1++[B,14,7,6,10,10,6,5])++[5]=X 1++[5] := by
      simpa only [B,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hshort : word 1++R 1=(P1++[B])++[14,7,6,10,10,6,5] := by
    simpa only [X,List.append_assoc,List.singleton_append] using h1
  have hchoice := returning_full_phase_one_seven_predecessor k R hk h (P1++[B]) 14 hshort
  have hzero : exitCarry (P1++[B]) 0=0 :=
    fourteen_reset (exitCarry (P1++[B]) 0) hchoice
  obtain ⟨Q3,hQ3,hcQ3⟩ := phase_one_seven_fourteen_profile k R hk h (P1++[B]) 14 hshort
  let c1 := exitCarry P1 (C 1)
  have hBreset : (B+c1)/10=0 := by
    rw [exit_append] at hzero
    change (B+c1)/10=0 at hzero
    exact hzero
  have hB9 : B≤9 := zero_exit_upper B c1 hBreset
  have hz10 : z=10 := opening_intersection z c0 hz hc0 hB9 hz4
  have hBvalue : B=9 := by
    dsimp only [B]
    rw [hz10]
    exact ten_first_image c0 hc0
  have hc1zero : c1=0 := by
    apply nine_zero_reset c1
    simpa only [hBvalue] using hBreset
  have h1' : X 1=P1++[9,14,7,6,10,10,6,5] := by
    simpa only [hBvalue] using h1
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [9,14,7,6,10,10,6,5] (C 1) 5
  have h2 : X 2=P2++[9,8,15,13,1,1,13,10] := by
    have he := hw1.symm.trans (by simpa only [h1'] using hW.window1)
    change P2++oddTail [9,14,7,6,10,10,6,5] c1 5=X 2++[10] at he
    rw [hc1zero,opening_image1] at he
    have hh : (P2++[9,8,15,13,1,1,13,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := prefix_bound X C _ hW 2 (by decide) P2 _ h2
  obtain ⟨P3,hw2⟩ := even_window_split P2 [8,15,13,1,1,13,10] 9 (C 2) 1 0 9
  have h3 : X 3=P3++[17+(9+c2)/10,14,10,5,2,5,5] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change P3++evenTail [9,8,15,13,1,1,13,10] c2 1 0=X 3++[2] at he
    rw [opening_image2 c2 hc2] at he
    have hh : (P3++[17+(9+c2)/10,14,10,5,2,5,5])++[2]=X 3++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hsame : Q3=P3++[17+(9+c2)/10] := by
    have hh : Q3++[14,10,5,2,5,5]=(P3++[17+(9+c2)/10])++[14,10,5,2,5,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ3.symm.trans h3
    exact List.append_cancel_right hh
  have hbad : (17+(9+c2)/10+exitCarry P3 0)/10=0 := by
    have hh := hcQ3
    rw [hsame,exit_append] at hh
    change (17+(9+c2)/10+exitCarry P3 0)/10=0 at hh
    exact hh
  exact large_zero_impossible (17+(9+c2)/10) (exitCarry P3 0) (third_lower c2) hbad

theorem returning_full_eight_six_ten_three_fives_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : word 0++R 0=P++[8,6,10,5,5,5,1,4]) : False := by
  have hPne : P≠[] :=
    root_prefix_nonempty (R 0) P 8 [6,10,5,5,5,1,4] (by decide) hroot
  rcases List.eq_nil_or_concat P with hp0|⟨Q,z,hP⟩
  · exact hPne hp0
  · rw [List.concat_eq_append] at hP
    have hzroot : word 0++R 0=Q++[z,8,6,10,5,5,5,1,4] := by
      simpa only [hP,List.append_assoc,List.singleton_append] using hroot
    exact opening_closing_incompatible k R hk h Q z hzroot
      (closing_predecessor_lower k R hk h Q z hzroot)

theorem returning_cap_eight_six_ten_three_fives_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[8,6,10,5,5,5,1,4]) : False := by
  have hfull : word 0++R 0=(word 0++P)++[8,6,10,5,5,5,1,4] := by
    calc
      word 0++R 0=word 0++(P++[8,6,10,5,5,5,1,4]) :=
        congrArg (fun Q : List Nat => word 0++Q) hroot
      _=(word 0++P)++[8,6,10,5,5,5,1,4] :=
        (List.append_assoc (word 0) P [8,6,10,5,5,5,1,4]).symm
  exact returning_full_eight_six_ten_three_fives_impossible k R hk h (word 0++P) hfull

theorem returning_full_six_ten_three_fives_seventeen_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (v : Nat)
    (hroot : word 0++R 0=P++[v,6,10,5,5,5,1,4]) : v=17 := by
  rcases returning_full_six_or_fifteen_ten_three_fives_predecessor
      k R hk h P v 6 (Or.inl rfl) hroot with hv8|hv17
  · have h8root : word 0++R 0=P++[8,6,10,5,5,5,1,4] := by
      simpa only [hv8] using hroot
    exact False.elim (returning_full_eight_six_ten_three_fives_impossible k R hk h P h8root)
  · exact hv17

theorem returning_cap_six_ten_three_fives_seventeen_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (v : Nat) (hroot : R 0=P++[v,6,10,5,5,5,1,4]) : v=17 := by
  have hfull : word 0++R 0=(word 0++P)++[v,6,10,5,5,5,1,4] := by
    calc
      word 0++R 0=word 0++(P++[v,6,10,5,5,5,1,4]) :=
        congrArg (fun Q : List Nat => word 0++Q) hroot
      _=(word 0++P)++[v,6,10,5,5,5,1,4] :=
        (List.append_assoc (word 0) P [v,6,10,5,5,5,1,4]).symm
  exact returning_full_six_ten_three_fives_seventeen_predecessor k R hk h (word 0++P) v hfull

#print axioms returning_full_eight_six_ten_three_fives_impossible
#print axioms returning_cap_eight_six_ten_three_fives_impossible
#print axioms returning_full_six_ten_three_fives_seventeen_predecessor
#print axioms returning_cap_six_ten_three_fives_seventeen_predecessor
end NeutralNineCap.EightBulkEightSixTenThreeFivesExclusion
