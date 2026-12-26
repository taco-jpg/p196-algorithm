import Lean.PrivateName
import P196.NeutralNineCap.EightBulkOddTenThreeFivesClosing

/-! The surviving original w11/v6 root fixes a correlated entire closing
prefix, not only independent last coefficients. The real phase304*k-2 source
has tail [9,3,t,12,9,2,9,10], t=2 or11, and its preceding prefix exits1.
The same phase304*k-1 prefix is the zero-pad window of that source prefix;
its aligned image with reverse inlet1 is exactly the original prefix. -/
namespace NeutralNineCap.EightBulkSixElevenTenThreeFivesClosing
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkFiveFiveClosing
open NeutralNineCap.EightBulkOddTenThreeFivesClosing

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def ClosingPrefixProfile (k : Nat) (R : Nat → List Nat) (P : List Nat) : Prop :=
  ∃ W L : List Nat, ∃ t : Nat,
    (t=2 ∨ t=11) ∧
    word (304*k-2)++R (304*k-2)=W++[9,3,t,12,9,2,9,10] ∧
    exitCarry W 1=1 ∧
    word (304*k-1)++R (304*k-1)=L++[13,5,5,2,12,12,0] ∧
    exitCarry L 0=0 ∧
    L=window W 1 0 [0] [highA 302] [] ∧
    aligned L 0 1=[9]++P ∧
    W.length=P.length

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

private theorem aligned_zero_last (L : List Nat) (f : Nat) :
    aligned (L++[f]) 0 0=aligned L 0 (f/10)++
      [(f+exitCarry L 0)%10+f%10] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry]

private theorem reverse_inlet (t x : Nat) (ht : t=2 ∨ t=11)
    (hx : x=3 ∨ x=12) : (x+(t+1)/10)/10=x/10 := by
  rcases ht with rfl|rfl <;> rcases hx with rfl|rfl <;> decide

private theorem prefix_nonempty_length (w p n : Nat)
    (hn : n=w+1) (hp : n=p+2) : 1≤w := by omega

private theorem thirteen_select (f c : Nat) (hf : f≤18) (hc : c≤1)
    (hq : (f+c)/10=1) (h : (f+c)%10+f%10=6) : f=13 ∧ c=0 := by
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

private theorem three_thirteen_source (y c : Nat) (hy : y≤18) (hc : c≤1)
    (h : (3+(y+c)/10)%10+y%10=13) : y=9 ∧ c=1 := by
  by_cases hlo : y≤8
  · have hq : (y+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : y%10=y := Nat.mod_eq_of_lt (by omega)
    rw [hq,hm] at h
    simp only [Nat.add_zero,Nat.reduceMod] at h
    omega
  · by_cases he : y=9
    · subst y
      have hbits : c=0 ∨ c=1 := by omega
      rcases hbits with rfl|rfl
      · simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at h
        omega
      · exact ⟨rfl,rfl⟩
    · have hq : (y+c)/10=1 := by omega
      have hm : y%10=y-10 := by omega
      rw [hq,hm] at h
      simp only [Nat.reduceAdd,Nat.reduceMod] at h
      omega

private theorem twelve_thirteen_impossible (y c : Nat) (hy : y≤18) (hc : c≤1)
    (h : (12+(y+c)/10)%10+(y+1)%10=13) : False := by
  by_cases hlo : y≤8
  · have hq : (y+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (y+1)%10=y+1 := Nat.mod_eq_of_lt (by omega)
    rw [hq,hm] at h
    simp only [Nat.add_zero,Nat.reduceMod] at h
    omega
  · by_cases he : y=9
    · subst y
      have hbits : c=0 ∨ c=1 := by omega
      rcases hbits with rfl|rfl <;>
        simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at h <;> omega
    · have hq : (y+c)/10=1 := by omega
      have hm : (y+1)%10=y-9 := by omega
      rw [hq,hm] at h
      simp only [Nat.reduceAdd,Nat.reduceMod] at h
      omega

private theorem source_thirteen_select (x y c : Nat)
    (hx : x=3 ∨ x=12) (hy : y≤18) (hc : c≤1)
    (h : (x+(y+c)/10)%10+(y+x/10)%10=13) :
    x=3 ∧ y=9 ∧ c=1 := by
  rcases hx with rfl|rfl
  · have hh : (3+(y+c)/10)%10+y%10=13 := by
      simpa only [Nat.reduceDiv,Nat.add_zero] using h
    exact ⟨rfl,three_thirteen_source y c hy hc hh⟩
  · have hh : (12+(y+c)/10)%10+(y+1)%10=13 := by
      simpa only [Nat.reduceDiv] using h
    exact False.elim (twelve_thirteen_impossible y c hy hc hh)

private theorem equal_prefix_lengths (w p l : Nat)
    (hw : l=w+1) (hp : l=p+1) : w=p := by omega

theorem returning_full_six_eleven_closing
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : word 0++R 0=P++[6,11,10,5,5,5,1,4]) :
    ClosingPrefixProfile k R P := by
  let Q := P++[6]
  have hroot' : word 0++R 0=Q++[11,10,5,5,5,1,4] := by
    simpa only [Q,List.append_assoc,List.cons_append,List.nil_append] using hroot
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
      have hKprefix : aligned K 0 0=([9]++P)++[6] := by
        have hh : aligned K 0 0++[11]=((([9]++P)++[6])++[11]) := by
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
      have hKPlen : K.length=P.length+2 := by
        have hh := congrArg List.length hKprefix
        simpa [NeutralRunInverse.aligned,digits_length,Nat.add_comm,
          Nat.add_left_comm,Nat.add_assoc] using hh
      have hZ1 : 1≤Z.length :=
        prefix_nonempty_length Z.length P.length K.length hKlen hKPlen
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
            [(F+exitCarry L 0)%10+F%10]=([9]++P)++[6] := by
          calc
            aligned L 0 (F/10)++[(F+exitCarry L 0)%10+F%10]=
                aligned (L++[F]) 0 0 := (aligned_zero_last L F).symm
            _=aligned K 0 0 := by rw [hKL]
            _=([9]++P)++[6] := hKprefix
        have hvvalue : (F+exitCarry L 0)%10+F%10=6 :=
          last_cell_eq _ _ _ _ hFimage
        obtain ⟨hF13,hL0⟩ := thirteen_select F (exitCarry L 0)
          hF18 hLc hFcarry hvvalue
        have hLprefix : aligned L 0 1=[9]++P := by
          have hh := hFimage
          rw [hvvalue] at hh
          have hh' : aligned L 0 1++[6]=([9]++P)++[6] := by
            simpa only [hF13,Nat.reduceDiv] using hh
          exact List.append_cancel_right hh'
        have hZcarry : exitCarry Z 1=(y+exitCarry W 1)/10 := by
          simp only [hZ,exit_append,exitCarry]
        have hrin : rin=x/10 := reverse_inlet t x htchoice hxchoice
        have hthirteen : (x+(y+exitCarry W 1)/10)%10+(y+x/10)%10=13 := by
          have hh : (x+exitCarry Z 1)%10+(y+rin)%10=13 := hF13
          rw [hZcarry,hrin] at hh
          exact hh
        obtain ⟨hx3,hy9,hW1⟩ :=
          source_thirteen_select x y (exitCarry W 1) hxchoice hy18 hWc hthirteen
        have hXfull : word (304*k-2)++R (304*k-2)=
            W++[9,3,t,12,9,2,9,10] := by
          simpa only [hU,hS,hZ,hx3,hy9,List.append_assoc,
            List.cons_append,List.nil_append] using hX
        have hYfull : word (304*k-1)++R (304*k-1)=
            L++[13,5,5,2,12,12,0] := by
          simpa only [hVT,hTK,hKL,hD5,hE5,hF13,Nat.reduceMod,
            List.append_assoc,List.cons_append,List.nil_append] using hY
        have hLwindow : L=window W 1 0 [0] [highA 302] [] := by
          dsimp only [L]
          rw [hrin,hx3,hy9,hW1]
        have hLlen : L.length=W.length+1 := by
          rw [hLwindow]
          simp [window,digits_length,Nat.add_comm]
        have hLPlen : L.length=P.length+1 := by
          have hh := congrArg List.length hLprefix
          simpa [NeutralRunInverse.aligned,digits_length,Nat.add_comm,
            Nat.add_left_comm,Nat.add_assoc] using hh
        exact ⟨W,L,t,htchoice,hXfull,hW1,hYfull,hL0,hLwindow,hLprefix,
          equal_prefix_lengths W.length P.length L.length hLlen hLPlen⟩

theorem returning_cap_six_eleven_closing
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[6,11,10,5,5,5,1,4]) :
    ClosingPrefixProfile k R (word 0++P) := by
  have hfull : word 0++R 0=(word 0++P)++[6,11,10,5,5,5,1,4] := by
    calc
      word 0++R 0=word 0++(P++[6,11,10,5,5,5,1,4]) :=
        congrArg (fun Q : List Nat => word 0++Q) hroot
      _=(word 0++P)++[6,11,10,5,5,5,1,4] :=
        (List.append_assoc (word 0) P [6,11,10,5,5,5,1,4]).symm
  exact returning_full_six_eleven_closing k R hk h (word 0++P) hfull

#print axioms returning_full_six_eleven_closing
#print axioms returning_cap_six_eleven_closing
end NeutralNineCap.EightBulkSixElevenTenThreeFivesClosing
