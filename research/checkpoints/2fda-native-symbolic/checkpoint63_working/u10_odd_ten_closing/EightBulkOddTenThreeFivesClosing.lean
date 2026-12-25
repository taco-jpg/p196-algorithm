import Lean.PrivateName
import P196.NeutralNineCap.EightBulkClosingPair
import P196.NeutralNineCap.EightBulkThreeFivesPredecessors
import P196.NeutralNineCap.EightBulkSevenSixOpeningPrefix

/-! A uniform restriction on the actual two coefficients preceding the
u10 suffix. Odd w at least5 forces v at most9 or v+4 at mostw.
The physical proof retains three original closing-prefix decompositions. -/
namespace NeutralNineCap.EightBulkOddTenThreeFivesClosing
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkFiveFiveClosing
open NeutralNineCap.EightBulkSevenSixOpeningPrefix

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingOddTenActualClosingWindows" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkClosingPair
    `NeutralNineCap.EightBulkClosingPair.actual_closing_windows))

macro "existingOddTenClosingFive" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThreeFivesPredecessors
    `NeutralNineCap.EightBulkThreeFivesPredecessors.five_closing_values))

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

private theorem closing_phase (k : Nat) (hk : 0<k) : (304*k-2)%304=302 := by omega

private theorem seven_tail_impossible (n : Nat) (h : 8+n=7) : False := by omega

private theorem odd_reset (e c w : Nat) (hc : c≤1)
    (hw : 5≤w) (hodd : w%2=1) (hvalue : 2*e+c=w) :
    c=1 ∧ 2≤e := by omega

private theorem two_pad_gap (x c : Nat) (hx : x≤18) (hc : c≤1) :
    (x+c)%10+1≤(2+(x+c)/10)%10+(x+(2+1)/10)%10 := by
  simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero]
  by_cases hs : x≤8
  · have hd : (x+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (x+c)%10=x+c := Nat.mod_eq_of_lt (by omega)
    have hxmod : x%10=x := Nat.mod_eq_of_lt (by omega)
    rw [hd,hm,hxmod]
    simp only [Nat.add_zero,Nat.reduceMod]
    omega
  · by_cases hn : x=9
    · have hbits : c=0 ∨ c=1 := by omega
      rcases hbits with rfl|rfl <;> subst x <;> decide
    · have hlo : 10≤x := by omega
      have hd : (x+c)/10=1 := by omega
      have hm : (x+c)%10=x+c-10 := by omega
      have hxmod : x%10=x-10 := by omega
      rw [hd,hm,hxmod]
      simp only [Nat.reduceAdd,Nat.reduceMod]
      omega

private theorem eleven_pad_gap (x c : Nat) (hx : x≤18) (hc : c≤1)
    (he : 2≤(11+(x+c)/10)%10+(x+(11+1)/10)%10) :
    (x+c)%10+1≤(11+(x+c)/10)%10+(x+(11+1)/10)%10 := by
  simp only [Nat.reduceAdd,Nat.reduceDiv] at he ⊢
  by_cases hs : x≤8
  · have hd : (x+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (x+c)%10=x+c := Nat.mod_eq_of_lt (by omega)
    have hxmod : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by omega)
    rw [hd,hm,hxmod]
    simp only [Nat.add_zero,Nat.reduceMod]
    omega
  · by_cases hn : x=9
    · have hbits : c=0 ∨ c=1 := by omega
      rcases hbits with rfl|rfl
      · subst x
        simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at he
        omega
      · subst x
        decide
    · have hlo : 10≤x := by omega
      have hd : (x+c)/10=1 := by omega
      have hm : (x+c)%10=x+c-10 := by omega
      have hxmod : (x+1)%10=x-9 := by omega
      rw [hd,hm,hxmod]
      simp only [Nat.reduceAdd,Nat.reduceMod]
      omega

private theorem closing_pad_gap (t x c : Nat) (hx : x≤18) (hc : c≤1)
    (ht : t=2 ∨ t=11)
    (he : 2≤(t+(x+c)/10)%10+(x+(t+1)/10)%10) :
    (x+c)%10+1≤(t+(x+c)/10)%10+(x+(t+1)/10)%10 := by
  rcases ht with rfl|rfl
  · exact two_pad_gap x c hx hc
  · exact eleven_pad_gap x c hx hc he

private theorem pad_sum_bound (a e r : Nat) (hgap : a+1≤e) (hr : r<10) :
    a+r≤e+8 := by omega

private theorem aligned_zero_last (L : List Nat) (f : Nat) :
    aligned (L++[f]) 0 0=aligned L 0 (f/10)++
      [(f+exitCarry L 0)%10+f%10] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry]

private theorem odd_predecessor_bound (f c e : Nat)
    (hc : c≤1) (hf : f≤18) (hfe : f≤e+8) (hq : (f+c)/10=1) :
    (f+c)%10+f%10≤9 ∨ (f+c)%10+f%10+4≤2*e+1 := by
  by_cases hs : f≤9
  · have hf9 : f=9 := by omega
    have hc1 : c=1 := by omega
    subst f
    subst c
    exact Or.inl (by decide)
  · have hlo : 10≤f := by omega
    have hm : (f+c)%10=f+c-10 := by omega
    have hfmod : f%10=f-10 := by omega
    rw [hm,hfmod]
    exact Or.inr (by omega)

private theorem fifteen_select (v : Nat) (h : v=8 ∨ v=17)
    (hb : v≤9 ∨ v+4≤15) : v=8 := by omega

/-- At the original closing clock, an odd w at least5 restricts the
genuine coefficient immediately before it. Both actual closing rows,
their inherited carries, and the reverse inlet into the third prefix
are retained. -/
theorem returning_full_odd_ten_three_fives_predecessor_bound
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (v w : Nat) (hw : 5≤w) (hodd : w%2=1)
    (hroot : word 0++R 0=P++[v,w,10,5,5,5,1,4]) :
    v≤9 ∨ v+4≤w := by
  let Q := P++[v]
  have hroot' : word 0++R 0=Q++[w,10,5,5,5,1,4] := by
    simpa only [Q,List.append_assoc,List.cons_append,List.nil_append] using hroot
  have hshort : word 0++R 0=(Q++[w,10])++[5,5,5,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot'
  obtain ⟨U,V,a,hX,_,hY,_,hV,hprefix,hopts⟩ :=
    returning_full_five_five_extended_closing k R hk h (Q++[w,10]) 5 hshort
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
  have hprefix' : aligned V 0 0=[9]++(Q++[w,10]) := hprefix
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
        (([9]++Q)++[w])++[10] := by
      have hh : aligned T 0 0++[2*D+exitCarry T 0]=[9]++(Q++[w,10]) := by
        calc
          aligned T 0 0++[2*D+exitCarry T 0]=aligned (T++[D]) 0 0 :=
            (existingThreeFivesAlignedReset T D hreset).symm
          _=aligned V 0 0 := by rw [hVT]
          _=[9]++(Q++[w,10]) := hprefix'
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    have hD10 : 2*D+exitCarry T 0=10 := last_cell_eq _ _ _ _ hrootimage
    obtain ⟨hD5,hT0⟩ := ten_select D (exitCarry T 0) he hD10
    have hTprefix : aligned T 0 0=([9]++Q)++[w] := by
      have hh : aligned T 0 0++[10]=((([9]++Q)++[w])++[10]) := by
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
      have hEimage : aligned K 0 0++[2*E+exitCarry K 0]=([9]++Q)++[w] := by
        calc
          aligned K 0 0++[2*E+exitCarry K 0]=aligned (K++[E]) 0 0 :=
            (existingThreeFivesAlignedReset K E hEreset).symm
          _=aligned T 0 0 := by rw [hTK]
          _=([9]++Q)++[w] := hTprefix
      have hwvalue : 2*E+exitCarry K 0=w := last_cell_eq _ _ _ _ hEimage

      have hKc : exitCarry K 0≤1 := exit_bound K 0 (by decide) hKb
      obtain ⟨hK1,hE2⟩ := odd_reset E (exitCarry K 0) w hKc hw hodd hwvalue
      have hKprefix : aligned K 0 0=([9]++P)++[v] := by
        have hh : aligned K 0 0++[w]=((([9]++P)++[v])++[w]) := by
          simpa only [hwvalue,Q,List.append_assoc] using hEimage
        exact List.append_cancel_right hh
      have hpc : p=(x+exitCarry Z 1)/10 := by
        change exitCarry S 1=(x+exitCarry Z 1)/10
        simp only [hS,exit_append,exitCarry]
      let A := (x+exitCarry Z 1)%10
      have hgap : A+1≤E := by
        change (x+exitCarry Z 1)%10+1≤(t+p)%10+(x+(t+1)/10)%10
        rw [hpc]
        exact closing_pad_gap t x (exitCarry Z 1) hx18 hZc htchoice
          (by simpa only [E,hpc] using hE2)
      have hXs : word (304*k-2)++R (304*k-2)=Z++[x,t,12,9,2,9,10] := by
        simpa only [hU,hS,List.append_assoc,List.cons_append,List.nil_append] using hX
      have hword : word (304*k-2)=[9,0,16,5,8,3,11,14] := by
        have hr : (304*k-2)%304=302 := closing_phase k hk
        simp only [word,shift,EightBulkRotation.phase,hr] <;> rfl
      have hZne : Z≠[] := by
        intro hz
        have hh := congrArg List.length hXs
        have hn : 8+(R (304*k-2)).length=7 := by
          simpa only [hword,hz,List.length_append,List.length_cons,
            List.length_nil,Nat.zero_add,Nat.reduceAdd] using hh
        exact seven_tail_impossible (R (304*k-2)).length hn
      rcases List.eq_nil_or_concat Z with hz0|⟨W,y,hZ⟩
      · exact False.elim (hZne hz0)
      · rw [List.concat_eq_append] at hZ
        let rin := (x+(t+1)/10)/10
        let L := window W 1 ((y+rin)/10) [(y+exitCarry W 1)%10] [highA 302] []
        let F := A+(y+rin)%10
        have hKL : K=L++[F] := by
          calc
            K=window Z 1 rin [A] [highA 302] [] := rfl
            _=window (W++[y]) 1 rin [A] [highA 302] [] := by rw [hZ]
            _=L++[F] := existingThreeFivesPaddedWindow W y rin A (highA 302)
        have hLb : bounded L := fun z hz => hKb z (by
          rw [hKL]
          exact List.mem_append_left _ hz)
        have hF18 : F≤18 := hKb F (by rw [hKL]; simp)
        have hLc : exitCarry L 0≤1 := exit_bound L 0 (by decide) hLb
        have hFupper : F≤E+8 :=
          pad_sum_bound A E ((y+rin)%10) hgap (Nat.mod_lt _ (by decide))
        have hFcarry : (F+exitCarry L 0)/10=1 := by
          have hh := hK1
          rw [hKL,exit_append] at hh
          change (F+exitCarry L 0)/10=1 at hh
          exact hh
        have hFimage : aligned L 0 (F/10)++
            [(F+exitCarry L 0)%10+F%10]=([9]++P)++[v] := by
          calc
            aligned L 0 (F/10)++[(F+exitCarry L 0)%10+F%10]=
                aligned (L++[F]) 0 0 := (aligned_zero_last L F).symm
            _=aligned K 0 0 := by rw [hKL]
            _=([9]++P)++[v] := hKprefix
        have hvvalue : (F+exitCarry L 0)%10+F%10=v :=
          last_cell_eq _ _ _ _ hFimage
        have hwvalue' : w=2*E+1 := by rw [←hwvalue,hK1]
        rw [←hvvalue,hwvalue']
        exact odd_predecessor_bound F (exitCarry L 0) E hLc hF18 hFupper hFcarry

/-- The actual opening alternatives8 and17 intersect the uniform odd
closing bound at8 when the next coefficient is15. -/
theorem returning_full_fifteen_ten_three_fives_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (v : Nat)
    (hroot : word 0++R 0=P++[v,15,10,5,5,5,1,4]) : v=8 := by
  have hop := returning_full_six_or_fifteen_ten_three_fives_predecessor
    k R hk h P v 15 (Or.inr rfl) hroot
  have hclose := returning_full_odd_ten_three_fives_predecessor_bound
    k R hk h P v 15 (by decide) (by decide) hroot
  exact fifteen_select v hop hclose

/-- The same necessary predecessor restriction for the original free
cap. The complete fixed bulk remains in the proof. -/
theorem returning_cap_fifteen_ten_three_fives_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (v : Nat)
    (hroot : R 0=P++[v,15,10,5,5,5,1,4]) : v=8 := by
  apply returning_full_fifteen_ten_three_fives_predecessor k R hk h (word 0++P) v
  rw [hroot,List.append_assoc]

#print axioms returning_full_odd_ten_three_fives_predecessor_bound
#print axioms returning_full_fifteen_ten_three_fives_predecessor
#print axioms returning_cap_fifteen_ten_three_fives_predecessor
end NeutralNineCap.EightBulkOddTenThreeFivesClosing
