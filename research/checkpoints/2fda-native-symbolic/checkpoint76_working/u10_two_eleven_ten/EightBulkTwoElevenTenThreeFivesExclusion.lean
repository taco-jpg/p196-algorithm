import P196.NeutralNineCap.EightBulkElevenTenThreeFivesPredecessors

/-! The actual closing alphabet before [2,11,10,5,5,5,1,4] conflicts
with the phase3 reset in the original opening. This removes v2 and
leaves v6 as the necessary predecessor of the original w11 root. -/
namespace NeutralNineCap.EightBulkTwoElevenTenThreeFivesExclusion
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkFiveFiveClosing
open NeutralNineCap.EightBulkOddTenThreeFivesClosing
open NeutralNineCap.EightBulkElevenTenThreeFivesPredecessors

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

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

private theorem aligned_zero_last (L : List Nat) (f : Nat) :
    aligned (L++[f]) 0 0=aligned L 0 (f/10)++
      [(f+exitCarry L 0)%10+f%10] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry]

private theorem bit_options (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem aligned_one_last (M : List Nat) (g : Nat) :
    aligned (M++[g]) 0 1=aligned M 0 ((g+1)/10)++
      [(g+exitCarry M 0)%10+(g+1)%10] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry]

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

private theorem eleven_reset_select (e c : Nat) (hc : c≤1)
    (h : 2*e+c=11) : e=5 ∧ c=1 := by omega

private theorem two_five_select (x c : Nat) (hx : x≤18) (hc : c≤1)
    (h : (2+(x+c)/10)%10+x%10=5) : x=3 ∨ x=12 := by
  have hq : (x+c)/10≤1 := by omega
  have hqmod : (2+(x+c)/10)%10=2+(x+c)/10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hqmod] at h
  by_cases hs : x<10
  · have hm : x%10=x := Nat.mod_eq_of_lt hs
    rw [hm] at h
    have hx3 : x≤3 := by omega
    have hd : (x+c)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hd] at h
    exact Or.inl (by omega)
  · have hd : (x+c)/10=1 := by omega
    have hm : x%10=x-10 := by omega
    rw [hd,hm] at h
    exact Or.inr (by omega)

private theorem eleven_five_select (x c : Nat) (hx : x≤18) (hc : c≤1)
    (h : (11+(x+c)/10)%10+(x+1)%10=5) : x=3 ∨ x=12 := by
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

private theorem five_select (t x c : Nat) (hx : x≤18) (hc : c≤1)
    (ht : t=2 ∨ t=11)
    (h : (t+(x+c)/10)%10+(x+(t+1)/10)%10=5) : x=3 ∨ x=12 := by
  rcases ht with rfl|rfl
  · apply two_five_select x c hx hc
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] using h
  · apply eleven_five_select x c hx hc
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using h

private theorem eleven_select (f c : Nat) (hf : f≤18) (hc : c≤1)
    (hq : (f+c)/10=1) (h : (f+c)%10+f%10=2) : f=11 ∧ c=0 := by
  by_cases hs : f≤9
  · have hf9 : f=9 := by omega
    have hc1 : c=1 := by omega
    subst f
    subst c
    simp only [Nat.reduceAdd,Nat.reduceMod] at h
    omega
  · have hm : (f+c)%10=f+c-10 := by omega
    have hfmod : f%10=f-10 := by omega
    rw [hm,hfmod] at h
    omega

private theorem reverse_inlet (t x : Nat) (ht : t=2 ∨ t=11)
    (hx : x=3 ∨ x=12) : (x+(t+1)/10)/10=x/10 := by
  rcases ht with rfl|rfl <;> rcases hx with rfl|rfl <;> decide

private theorem low_pad_three (y c : Nat) (hy : y≤18) (hc : c≤1)
    (h : (3+(y+c)/10)%10+y%10=11) : 7≤(y+c)%10 := by
  have hq : (y+c)/10≤1 := by omega
  have ham : (3+(y+c)/10)%10=3+(y+c)/10 :=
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

private theorem low_pad_twelve (y c : Nat) (hy : y≤18) (hc : c≤1)
    (h : (12+(y+c)/10)%10+(y+1)%10=11) : 7≤(y+c)%10 := by
  have hq : (y+c)/10≤1 := by omega
  have ham : (12+(y+c)/10)%10=2+(y+c)/10 := by omega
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
    (hx : x=3 ∨ x=12)
    (h : (x+(y+c)/10)%10+(y+x/10)%10=11) :
    7≤(y+c)%10 := by
  rcases hx with rfl|rfl
  · apply low_pad_three y c hy hc
    simpa only [Nat.reduceDiv,Nat.add_zero] using h
  · apply low_pad_twelve y c hy hc
    simpa only [Nat.reduceDiv] using h

private theorem lower_pad_sum (a b : Nat) (ha : 7≤a) : 7≤a+b := by omega

private theorem closing_options (g c z : Nat) (hg : 7≤g) (hc : c≤1)
    (hq : (g+c)/10=0)
    (hz : (g+c)%10+(g+1)%10=z) :
    z=9 ∨ z=15 ∨ z=16 ∨ z=17 ∨ z=18 := by
  have hchoices : g=7 ∨ g=8 ∨ g=9 := by omega
  rcases hchoices with rfl|rfl|rfl <;>
    rcases bit_options c hc with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hq hz <;> omega

private theorem closing_predecessor_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (z : Nat)
    (hroot : word 0++R 0=P++[z,2,11,10,5,5,5,1,4]) :
    z=9 ∨ z=15 ∨ z=16 ∨ z=17 ∨ z=18 := by
  let P0 := P++[z]
  let Q := P0++[2]
  have hroot' : word 0++R 0=Q++[11,10,5,5,5,1,4] := by
    simpa only [P0,Q,List.append_assoc,List.cons_append,List.nil_append] using hroot
  have hshort : word 0++R 0=(Q++[11,10])++[5,5,5,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot'
  obtain ⟨U,V,a,hX,_,hY,_,hV,hprefix,hopts⟩ :=
    returning_full_five_five_extended_closing k R hk h (Q++[11,10]) 5 hshort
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
  have hprefix' : aligned V 0 0=[9]++(Q++[11,10]) := hprefix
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
        (([9]++Q)++[11])++[10] := by
      have hh : aligned T 0 0++[2*D+exitCarry T 0]=[9]++(Q++[11,10]) := by
        calc
          aligned T 0 0++[2*D+exitCarry T 0]=aligned (T++[D]) 0 0 :=
            (existingThreeFivesAlignedReset T D hreset).symm
          _=aligned V 0 0 := by rw [hVT]
          _=[9]++(Q++[11,10]) := hprefix'
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    have hD10 : 2*D+exitCarry T 0=10 := last_cell_eq _ _ _ _ hrootimage
    obtain ⟨hD5,hT0⟩ := ten_select D (exitCarry T 0) he hD10
    have hTprefix : aligned T 0 0=([9]++Q)++[11] := by
      have hh : aligned T 0 0++[10]=((([9]++Q)++[11])++[10]) := by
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
      have hEimage : aligned K 0 0++[2*E+exitCarry K 0]=([9]++Q)++[11] := by
        calc
          aligned K 0 0++[2*E+exitCarry K 0]=aligned (K++[E]) 0 0 :=
            (existingThreeFivesAlignedReset K E hEreset).symm
          _=aligned T 0 0 := by rw [hTK]
          _=([9]++Q)++[11] := hTprefix
      have hwvalue : 2*E+exitCarry K 0=11 := last_cell_eq _ _ _ _ hEimage
      have hKc : exitCarry K 0≤1 := exit_bound K 0 (by decide) hKb
      obtain ⟨hE5,hK1⟩ := eleven_reset_select E (exitCarry K 0) hKc hwvalue
      have hKprefix : aligned K 0 0=([9]++P0)++[2] := by
        have hh : aligned K 0 0++[11]=((([9]++P0)++[2])++[11]) := by
          simpa only [hwvalue,Q,List.append_assoc] using hEimage
        exact List.append_cancel_right hh
      have hpc : p=(x+exitCarry Z 1)/10 := by
        change exitCarry S 1=(x+exitCarry Z 1)/10
        simp only [hS,exit_append,exitCarry]
      have hEformula : (t+(x+exitCarry Z 1)/10)%10+(x+(t+1)/10)%10=5 := by
        have hh : (t+p)%10+(x+(t+1)/10)%10=5 := hE5
        rw [hpc] at hh
        exact hh
      have hxchoice : x=3 ∨ x=12 :=
        five_select t x (exitCarry Z 1) hx18 hZc htchoice hEformula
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
        have hF18 : F≤18 := hKb F (by rw [hKL]; simp)
        have hLc : exitCarry L 0≤1 := exit_bound L 0 (by decide) hLb
        have hFcarry : (F+exitCarry L 0)/10=1 := by
          have hh := hK1
          rw [hKL,exit_append] at hh
          change (F+exitCarry L 0)/10=1 at hh
          exact hh
        have hFimage : aligned L 0 (F/10)++
            [(F+exitCarry L 0)%10+F%10]=([9]++P0)++[2] := by
          calc
            aligned L 0 (F/10)++[(F+exitCarry L 0)%10+F%10]=
                aligned (L++[F]) 0 0 := (aligned_zero_last L F).symm
            _=aligned K 0 0 := by rw [hKL]
            _=([9]++P0)++[2] := hKprefix
        have hvvalue : (F+exitCarry L 0)%10+F%10=2 :=
          last_cell_eq _ _ _ _ hFimage
        obtain ⟨hF11,hL0⟩ := eleven_select F (exitCarry L 0)
          hF18 hLc hFcarry hvvalue
        have hLprefix : aligned L 0 1=[9]++P0 := by
          have hh := hFimage
          rw [hvvalue] at hh
          have hh' : aligned L 0 1++[2]=([9]++P0)++[2] := by
            simpa only [hF11,Nat.reduceDiv] using hh
          exact List.append_cancel_right hh'
        have hZcarry : exitCarry Z 1=(y+exitCarry W 1)/10 := by
          simp only [hZ,exit_append,exitCarry]
        have hrin : rin=x/10 := reverse_inlet t x htchoice hxchoice
        have heleven : (x+(y+exitCarry W 1)/10)%10+(y+x/10)%10=11 := by
          have hh : (x+exitCarry Z 1)%10+(y+rin)%10=11 := hF11
          rw [hZcarry,hrin] at hh
          exact hh
        have hpad : 7≤(y+exitCarry W 1)%10 :=
          low_pad_bound x y (exitCarry W 1) hy18 hWc hxchoice heleven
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
          have hMb : bounded M := fun a ha => hLb a (by
            rw [hLM]
            exact List.mem_append_left _ ha)
          have hMc : exitCarry M 0≤1 := exit_bound M 0 (by decide) hMb
          have hG7 : 7≤G :=
            lower_pad_sum ((y+exitCarry W 1)%10) ((b+(y+rin)/10)%10) hpad
          have hGreset : (G+exitCarry M 0)/10=0 := by
            have hh := hL0
            rw [hLM,exit_append] at hh
            change (G+exitCarry M 0)/10=0 at hh
            exact hh
          have hGimage : aligned M 0 ((G+1)/10)++
              [(G+exitCarry M 0)%10+(G+1)%10]=([9]++P)++[z] := by
            calc
              aligned M 0 ((G+1)/10)++[(G+exitCarry M 0)%10+(G+1)%10]=
                  aligned (M++[G]) 0 1 := (aligned_one_last M G).symm
              _=aligned L 0 1 := by rw [hLM]
              _=[9]++P0 := hLprefix
              _=([9]++P)++[z] := by simp only [P0,List.append_assoc]
          have hzvalue : (G+exitCarry M 0)%10+(G+1)%10=z :=
            last_cell_eq _ _ _ _ hGimage
          exact closing_options G (exitCarry M 0) z hG7 hMc hGreset hzvalue

private theorem root_extended_image (z c : Nat) (hz : z≤18) (hc : c≤1) :
    evenTail [z,2,11,10,5,5,5,1,4] c 1 0=
      [2+(z+c)/10+z%10,4,3,6,10,10,6,5,5] := by
  have hq : (z+c)/10≤1 := by omega
  have hd : (2+(z+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (2+(z+c)/10)%10=2+(z+c)/10 :=
    Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem four_reset (c : Nat)
    (h : (4=4 ∧ c=0) ∨ (4=8 ∧ c=1)) : c=0 := by
  rcases h with h0|h1
  · exact h0.2
  · exact False.elim ((by decide : (4 : Nat) ≠ 8) h1.1)

private theorem zero_exit_upper (b c : Nat) (h : (b+c)/10=0) : b≤9 := by omega

private theorem opening_intersection (z c : Nat) (hc : c≤1)
    (h : 2+(z+c)/10+z%10≤9)
    (hz : z=9 ∨ z=15 ∨ z=16 ∨ z=17 ∨ z=18) : z=15 ∨ z=16 := by
  rcases hz with rfl|rfl|rfl|rfl|rfl <;>
    rcases bit_options c hc with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at h <;> omega

private theorem first_lower (z c : Nat) (hc : c≤1)
    (hz : z=15 ∨ z=16) : 8≤2+(z+c)/10+z%10 := by
  rcases hz with rfl|rfl <;> rcases bit_options c hc with rfl|rfl <;> decide

private theorem opening_image1 (b c : Nat) (hq : (b+c)/10=0) :
    oddTail [b,4,3,6,10,10,6,5] c 5=
      [(b+c)%10+b%10,8,6,13,1,1,13,10,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem doubled_lower (b c : Nat) (hb : 8≤b)
    (hq : (b+c)/10=0) : 16≤(b+c)%10+b%10 := by
  have hm : (b+c)%10=b+c := Nat.mod_eq_of_lt (by omega)
  have hn : b%10=b := Nat.mod_eq_of_lt (by omega)
  rw [hm,hn]
  omega

private theorem opening_image2 (a c : Nat)
    (ha : 16≤a) (hb : a≤18) (hc : c≤1) :
    evenTail [a,8,6,13,1,1,13,10] c 1 0=
      [9+a%10,14,10,5,2,5,5,2] := by
  have hq : (a+c)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hq]

private theorem third_lower (a : Nat) (ha : 16≤a) (hb : a≤18) :
    15≤9+a%10 := by
  have hm : a%10=a-10 := by omega
  rw [hm]
  omega

private theorem large_zero_impossible (a c : Nat)
    (ha : 15≤a) (h : (a+c)/10=0) : False := by omega

private theorem opening_closing_incompatible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (z : Nat)
    (hroot : word 0++R 0=P++[z,2,11,10,5,5,5,1,4])
    (hzchoice : z=9 ∨ z=15 ∨ z=16 ∨ z=17 ∨ z=18) : False := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 0=P++[z,2,11,10,5,5,5,1,4] at hroot
  have hz : z≤18 := hW.source_bounded 0 (by decide) z (by rw [hroot]; simp)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := prefix_bound X C _ hW 0 (by decide) P _ hroot
  let B := 2+(z+c0)/10+z%10
  obtain ⟨P1,hw0⟩ := even_window_split P [2,11,10,5,5,5,1,4] z (C 0) 1 0 9
  have h1 : X 1=P1++[B,4,3,6,10,10,6,5] := by
    have he := hw0.symm.trans (by simpa only [hroot,Nat.zero_add] using hW.window0)
    change P1++evenTail [z,2,11,10,5,5,5,1,4] c0 1 0=X 1++[5] at he
    rw [root_extended_image z c0 hz hc0] at he
    have hh : (P1++[B,4,3,6,10,10,6,5])++[5]=X 1++[5] := by
      simpa only [B,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hshort : word 1++R 1=(P1++[B])++[4,3,6,10,10,6,5] := by
    simpa only [X,List.append_assoc,List.singleton_append] using h1
  obtain ⟨hchoice,Q3,hQ3,hcQ3⟩ :=
    returning_full_phase_one_three_six_predecessor k R hk h (P1++[B]) 4 hshort
  have hzero : exitCarry (P1++[B]) 0=0 :=
    four_reset (exitCarry (P1++[B]) 0) hchoice
  let c1 := exitCarry P1 (C 1)
  have hBreset : (B+c1)/10=0 := by
    rw [exit_append] at hzero
    change (B+c1)/10=0 at hzero
    exact hzero
  have hB9 : B≤9 := zero_exit_upper B c1 hBreset
  have hzfifteen : z=15 ∨ z=16 := opening_intersection z c0 hc0 hB9 hzchoice
  have hB8 : 8≤B := first_lower z c0 hc0 hzfifteen
  let I := (B+c1)%10+B%10
  have hI16 : 16≤I := doubled_lower B c1 hB8 hBreset
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [B,4,3,6,10,10,6,5] (C 1) 5
  have h2 : X 2=P2++[I,8,6,13,1,1,13,10] := by
    have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change P2++oddTail [B,4,3,6,10,10,6,5] c1 5=X 2++[10] at he
    rw [opening_image1 B c1 hBreset] at he
    have hh : (P2++[I,8,6,13,1,1,13,10])++[10]=X 2++[10] := by
      simpa only [I,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hI18 : I≤18 := hW.source_bounded 2 (by decide) I (by rw [h2]; simp)
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := prefix_bound X C _ hW 2 (by decide) P2 _ h2
  obtain ⟨P3,hw2⟩ := even_window_split P2 [8,6,13,1,1,13,10] I (C 2) 1 0 9
  have h3 : X 3=P3++[9+I%10,14,10,5,2,5,5] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change P3++evenTail [I,8,6,13,1,1,13,10] c2 1 0=X 3++[2] at he
    rw [opening_image2 I c2 hI16 hI18 hc2] at he
    have hh : (P3++[9+I%10,14,10,5,2,5,5])++[2]=X 3++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hsame : Q3=P3++[9+I%10] := by
    have hh : Q3++[14,10,5,2,5,5]=(P3++[9+I%10])++[14,10,5,2,5,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ3.symm.trans h3
    exact List.append_cancel_right hh
  have hbad : (9+I%10+exitCarry P3 0)/10=0 := by
    have hh := hcQ3
    rw [hsame,exit_append] at hh
    change (9+I%10+exitCarry P3 0)/10=0 at hh
    exact hh
  exact large_zero_impossible (9+I%10) (exitCarry P3 0)
    (third_lower I hI16 hI18) hbad

/-- The v2 case of the original w11 branch is impossible. -/
theorem returning_full_two_eleven_ten_three_fives_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : word 0++R 0=P++[2,11,10,5,5,5,1,4]) : False := by
  have hPne : P≠[] :=
    root_prefix_nonempty (R 0) P 2 [11,10,5,5,5,1,4] (by decide) hroot
  rcases List.eq_nil_or_concat P with hp0|⟨Q,z,hP⟩
  · exact hPne hp0
  · rw [List.concat_eq_append] at hP
    have hzroot : word 0++R 0=Q++[z,2,11,10,5,5,5,1,4] := by
      simpa only [hP,List.append_assoc,List.singleton_append] using hroot
    exact opening_closing_incompatible k R hk h Q z hzroot
      (closing_predecessor_options k R hk h Q z hzroot)

theorem returning_cap_two_eleven_ten_three_fives_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[2,11,10,5,5,5,1,4]) : False := by
  have hfull : word 0++R 0=(word 0++P)++[2,11,10,5,5,5,1,4] := by
    calc
      word 0++R 0=word 0++(P++[2,11,10,5,5,5,1,4]) :=
        congrArg (fun Q : List Nat => word 0++Q) hroot
      _=(word 0++P)++[2,11,10,5,5,5,1,4] :=
        (List.append_assoc (word 0) P [2,11,10,5,5,5,1,4]).symm
  exact returning_full_two_eleven_ten_three_fives_impossible k R hk h (word 0++P) hfull

/-- Any genuine preceding coefficient of the original w11 root is6.
This leaves that v6 branch open. -/
theorem returning_full_eleven_ten_three_fives_six_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (v : Nat)
    (hroot : word 0++R 0=P++[v,11,10,5,5,5,1,4]) : v=6 := by
  rcases returning_full_eleven_ten_three_fives_predecessor k R hk h P v hroot with hv2|hv6
  · have h2root : word 0++R 0=P++[2,11,10,5,5,5,1,4] := by
      simpa only [hv2] using hroot
    exact False.elim (returning_full_two_eleven_ten_three_fives_impossible k R hk h P h2root)
  · exact hv6

theorem returning_cap_eleven_ten_three_fives_six_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (v : Nat) (hroot : R 0=P++[v,11,10,5,5,5,1,4]) : v=6 := by
  have hfull : word 0++R 0=(word 0++P)++[v,11,10,5,5,5,1,4] := by
    calc
      word 0++R 0=word 0++(P++[v,11,10,5,5,5,1,4]) :=
        congrArg (fun Q : List Nat => word 0++Q) hroot
      _=(word 0++P)++[v,11,10,5,5,5,1,4] :=
        (List.append_assoc (word 0) P [v,11,10,5,5,5,1,4]).symm
  exact returning_full_eleven_ten_three_fives_six_predecessor k R hk h (word 0++P) v hfull

#print axioms returning_full_two_eleven_ten_three_fives_impossible
#print axioms returning_cap_two_eleven_ten_three_fives_impossible
#print axioms returning_full_eleven_ten_three_fives_six_predecessor
#print axioms returning_cap_eleven_ten_three_fives_six_predecessor
end NeutralNineCap.EightBulkTwoElevenTenThreeFivesExclusion
