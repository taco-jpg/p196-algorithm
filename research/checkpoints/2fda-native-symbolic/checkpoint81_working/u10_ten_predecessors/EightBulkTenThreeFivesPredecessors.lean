import Lean.PrivateName
import P196.NeutralNineCap.EightBulkClosingPair
import P196.NeutralNineCap.EightBulkThreeFivesPredecessors
import P196.NeutralNineCap.EightBulkTwoTensThreeFivesExclusion

/-! The actual final prefix of the original u10 branch gives a strict
lower bound for the next coefficient. The boundary2 is excluded by the
same leading-nine prefix at the original closing clock. -/
namespace NeutralNineCap.EightBulkTenThreeFivesPredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkFiveFiveClosing

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingTenThreeFivesActualClosingWindows" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkClosingPair
    `NeutralNineCap.EightBulkClosingPair.actual_closing_windows))

macro "existingTenThreeFivesClosingFive" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThreeFivesPredecessors
    `NeutralNineCap.EightBulkThreeFivesPredecessors.five_closing_values))
macro "existingTenThreeFivesNeutralExit" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThreeFivesPredecessors
    `NeutralNineCap.EightBulkThreeFivesPredecessors.leading_nine_neutral_exit))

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

private theorem pad_lower (t p : Nat) (hp : p≤1) (ht : t=2 ∨ t=11) :
    1≤(t+p)%10 := by
  rcases ht with rfl|rfl
  · have hm : (2+p)%10=2+p := Nat.mod_eq_of_lt (by omega)
    rw [hm]
    omega
  · have hm : (11+p)%10=1+p := by omega
    rw [hm]
    omega

private theorem sum_lower (a b : Nat) (ha : 1≤a) : 1≤a+b := by omega
private theorem double_lower (a b : Nat) (ha : 1≤a) : 2≤2*a+b := by omega
private theorem two_select (a b : Nat) (ha : 1≤a) (h : 2*a+b=2) :
    a=1 ∧ b=0 := by omega

private theorem one_forces_boundary (t p x : Nat)
    (hp : p≤1) (hx : x≤18) (ht : t=2 ∨ t=11)
    (h : (t+p)%10+(x+(t+1)/10)%10=1) :
    t=11 ∧ p=0 ∧ x=9 := by
  rcases ht with ht2|ht11
  · have hm : (t+p)%10=2+p := by
      rw [ht2]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hm] at h
    omega
  · have hm : (t+p)%10=1+p := by rw [ht11]; omega
    have hd : (t+1)/10=1 := by rw [ht11]
    rw [hm,hd] at h
    have hp0 : p=0 := by omega
    have hx0 : (x+1)%10=0 := by omega
    have hx9 : x=9 := by omega
    exact ⟨ht11,hp0,hx9⟩

private theorem nine_reset (c : Nat) (hc : c≤1) (h : (9+c)/10=0) : c=0 := by omega
private theorem strict_two (w : Nat) (hw : 2≤w) (hne : w≠2) : 3≤w := by omega
private theorem closing_phase (k : Nat) (hk : 0<k) : (304*k-2)%304=302 := by omega
private theorem seven_tail_impossible (n : Nat) (h : 8+n=7) : False := by omega
private theorem six_tail_impossible (n : Nat) (h : 8+n=6) : False := by omega

private theorem closing_lower_bound
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (w : Nat)
    (hroot : word 0++R 0=P++[w,10,5,5,5,1,4]) : 3≤w := by
  have hshort : word 0++R 0=(P++[w,10])++[5,5,5,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨U,V,a,hX,_,hY,_,hV,hprefix,hopts⟩ :=
    returning_full_five_five_extended_closing k R hk h (P++[w,10]) 5 hshort
  obtain ⟨ha12,hn0⟩ :=
    existingTenThreeFivesClosingFive a (exitCarry U 1) (exitCarry V 0) hopts
  subst a
  obtain ⟨hXb,hYb,_,_,_⟩ := existingTenThreeFivesActualClosingWindows k R hk h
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
  have hprefix' : aligned V 0 0=[9]++(P++[w,10]) := by
    simpa only [Nat.reduceMod,Nat.reduceAdd,Nat.reduceDiv] using hprefix
  have hVlen : V.length=U.length+1 := by
    rw [hV]
    simp [window,digits_length,Nat.add_comm]
  have hVPlen : V.length=1+(P.length+2) := by
    have hh := congrArg List.length hprefix'
    simpa [NeutralRunInverse.aligned,digits_length,Nat.add_comm,
      Nat.add_left_comm,Nat.add_assoc] using hh
  have hU2 : 2≤U.length := two_prefix_length P.length U.length V.length hVlen hVPlen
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
        (([9]++P)++[w])++[10] := by
      have hh : aligned T 0 0++[2*D+exitCarry T 0]=[9]++(P++[w,10]) := by
        calc
          aligned T 0 0++[2*D+exitCarry T 0]=aligned (T++[D]) 0 0 :=
            (existingThreeFivesAlignedReset T D hreset).symm
          _=aligned V 0 0 := by rw [hVT]
          _=[9]++(P++[w,10]) := hprefix'
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    have hD10 : 2*D+exitCarry T 0=10 := last_cell_eq _ _ _ _ hrootimage
    obtain ⟨hD5,hT0⟩ := ten_select D (exitCarry T 0) he hD10
    have hTprefix : aligned T 0 0=([9]++P)++[w] := by
      have hh : aligned T 0 0++[10]=((([9]++P)++[w])++[10]) := by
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
      have hEimage : aligned K 0 0++[2*E+exitCarry K 0]=([9]++P)++[w] := by
        calc
          aligned K 0 0++[2*E+exitCarry K 0]=aligned (K++[E]) 0 0 :=
            (existingThreeFivesAlignedReset K E hEreset).symm
          _=aligned T 0 0 := by rw [hTK]
          _=([9]++P)++[w] := hTprefix
      have hwvalue : 2*E+exitCarry K 0=w := last_cell_eq _ _ _ _ hEimage
      have hElow : 1≤E :=
        sum_lower ((t+p)%10) ((x+(t+1)/10)%10) (pad_lower t p hp htchoice)
      have hw2 : 2≤w := by
        rw [←hwvalue]
        exact double_lower E (exitCarry K 0) hElow
      have hne : w≠2 := by
        intro hw_eq
        have hh : 2*E+exitCarry K 0=2 := hwvalue.trans hw_eq
        obtain ⟨hE1,hK0⟩ := two_select E (exitCarry K 0) hElow hh
        obtain ⟨ht11,hp0,hx9⟩ :=
          one_forces_boundary t p x hp hx18 htchoice hE1
        have hZ0 : exitCarry Z 1=0 := by
          have hh : exitCarry S 1=0 := hp0
          rw [hS,exit_append] at hh
          change (x+exitCarry Z 1)/10=0 at hh
          rw [hx9] at hh
          exact nine_reset (exitCarry Z 1) hZc hh
        have hK : K=window Z 1 1 [9] [highA 302] [] := by
          simp only [K,ht11,hx9,hZ0,Nat.reduceAdd,Nat.reduceDiv,
            Nat.add_zero,Nat.reduceMod]
        have hXs : word (304*k-2)++R (304*k-2)=Z++[9,11,12,9,2,9,10] := by
          simpa only [hU,hS,ht11,hx9,List.append_assoc,List.cons_append,
            List.nil_append] using hX
        have hw : word (304*k-2)=[9,0,16,5,8,3,11,14] := by
          have hr : (304*k-2)%304=302 := closing_phase k hk
          simp only [word,shift,phase,hr] <;> rfl
        have hZne : Z≠[] := by
          intro hz
          have hh := congrArg List.length hXs
          have hn : 8+(R (304*k-2)).length=7 := by
            simpa only [hw,hz,List.length_append,List.length_cons,
              List.length_nil,Nat.zero_add,Nat.reduceAdd] using hh
          exact seven_tail_impossible (R (304*k-2)).length hn
        have hhead : ∃ A, Z=9::A := by
          cases Z with
          | nil => exact False.elim (hZne rfl)
          | cons z zs =>
              have hh : 9::([0,16,5,8,3,11,14]++R (304*k-2))=
                  z::(zs++[9,11,12,9,2,9,10]) := by
                simpa only [hw,List.cons_append] using hXs
              have hz : 9=z := (List.cons.inj hh).1
              exact ⟨zs,by rw [←hz]⟩
        have hB : bounded (window Z 1 1 [9] [highA 302] []) := by
          rw [←hK]
          exact hKb
        have hcontr := existingTenThreeFivesNeutralExit Z (highA 302)
          hhead (by decide) hZb hZ0 hB
        rw [←hK] at hcontr
        exact Nat.noConfusion (hK0.symm.trans hcontr)
      exact strict_two w hw2 hne

/-- The actual u10 root has a predecessor at least3, at most18, and
different from10. The original full family and its closing inlet remain
unchanged. This is a necessary restriction, not an exclusion of u10. -/
theorem returning_full_ten_three_fives_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (w : Nat)
    (hroot : word 0++R 0=P++[w,10,5,5,5,1,4]) :
    3≤w ∧ w≤18 ∧ w≠10 := by
  have hW := existingSevenTailOpeningWindows k R hk h
  have hbound : bounded (word 0++R 0) := hW.source_bounded 0 (by decide)
  have hw18 : w≤18 := hbound w (by rw [hroot]; simp)
  have hne : w≠10 := by
    intro hw
    apply EightBulkTwoTensThreeFivesExclusion.returning_full_two_tens_three_fives_impossible
      k R hk h P
    simpa only [hw] using hroot
  exact ⟨closing_lower_bound k R hk h P w hroot,hw18,hne⟩

theorem returning_cap_ten_three_fives_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (w : Nat)
    (hroot : R 0=P++[w,10,5,5,5,1,4]) :
    3≤w ∧ w≤18 ∧ w≠10 := by
  have hfull : word 0++R 0=(word 0++P)++[w,10,5,5,5,1,4] := by
    calc
      word 0++R 0=word 0++(P++[w,10,5,5,5,1,4]) :=
        congrArg (fun Q : List Nat => word 0++Q) hroot
      _=(word 0++P)++[w,10,5,5,5,1,4] :=
        (List.append_assoc (word 0) P [w,10,5,5,5,1,4]).symm
  exact returning_full_ten_three_fives_predecessor k R hk h (word 0++P) w hfull

theorem returning_full_ten_three_fives_predecessor_exists
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[10,5,5,5,1,4]) :
    ∃ Q : List Nat, ∃ w : Nat,
      word 0++R 0=Q++[w,10,5,5,5,1,4] ∧ 3≤w ∧ w≤18 ∧ w≠10 := by
  have hPne : P≠[] := by
    intro hp
    have hl := congrArg List.length hroot
    have hbulk : (word 0).length=8 := by rfl
    have hn : 8+(R 0).length=6 := by
      simpa only [hp,List.length_append,List.length_cons,List.length_nil,
        hbulk,Nat.zero_add,Nat.reduceAdd] using hl
    exact six_tail_impossible (R 0).length hn
  rcases List.eq_nil_or_concat P with hz|⟨Q,w,hP⟩
  · exact False.elim (hPne hz)
  · rw [List.concat_eq_append] at hP
    have hfull : word 0++R 0=Q++[w,10,5,5,5,1,4] := by
      simpa only [hP,List.append_assoc,List.singleton_append] using hroot
    exact ⟨Q,w,hfull,returning_full_ten_three_fives_predecessor k R hk h Q w hfull⟩

#print axioms returning_full_ten_three_fives_predecessor
#print axioms returning_cap_ten_three_fives_predecessor
#print axioms returning_full_ten_three_fives_predecessor_exists
end NeutralNineCap.EightBulkTenThreeFivesPredecessors
