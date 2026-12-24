import P196.NeutralNineBoundaryClock.GainOne

/-! Physical predecessor forced by at least two neutral absorptions.
This is a consumer of the accepted actual odd Route/normalization and the
even shifted window. It retains arbitrary9 holds, the original crop and
all independent228 rows. No projected walk is asserted to be a cap. -/
namespace NeutralNineBoundaryClock.GainTwo

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge NeutralNineLeftCharge NeutralNineTailBudget

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Retain the original coefficient feeding the high digit before the
special shifted defect. This is one more use of the existing window_cons,
not a replacement of the arbitrary prefix by a freely chosen digit. -/
private theorem even_two_raw (E : List Nat) (w x n l b : Nat)
    (hE : bounded E) (hw : w≤18) (hx : x=4 ∨ x=14)
    (hl : l≤1) (hb : b≤9) :
    let a := exitCarry E l
    let c := (x+(w+a)/10)/10
    ∃ B, B.length=E.length+1 ∧
      window (E++w::x::List.replicate n 9) l (1-c) [9*(1-c)] [b] [] =
        B++[(x+(w+a)/10)%10+(w+c)%10,oppositeBand x]++
          List.replicate n 9 := by
  let a := exitCarry E l
  let d := (w+a)/10
  let c := (x+d)/10
  change ∃ B, B.length=E.length+1 ∧
    window (E++w::x::List.replicate n 9) l (1-c) [9*(1-c)] [b] [] =
      B++[(x+d)%10+(w+c)%10,oppositeBand x]++List.replicate n 9
  have ha : a≤1 := exit_bound E l hl hE
  have hd : d≤1 := by dsimp [d]; omega
  have hxb : x≤18 := by omega
  have hxn : x≠9 := by omega
  have hs := oppositeBand_scalar x d hxb hxn hd
  have hc : c≤1 := hs.1
  have hh : 1-c≤1 := by omega
  have hrev : exitCarry (x::List.replicate n 9).reverse (1-c)=c := by
    rw [List.reverse_cons,List.reverse_replicate,exit_append,nine_exit n (1-c) hh]
    change (x+(1-c))/10=c
    dsimp [c]
    omega
  obtain ⟨B,v,hB,hv,hraw⟩ := Neighbor.even_prefix_split_digit
    E (w::x::List.replicate n 9) l (1-c) (9*(1-c)) b hb
  rw [NeutralEvenBarrier.window_cons,hrev,
    even_tail_window x d c n ((w+c)%10) hc rfl,hs.2.1] at hraw
  refine ⟨B++[(w+a)%10+v],?_,?_⟩
  · simp only [List.length_append,List.length_cons,List.length_nil,hB]
  · simpa only [List.append_assoc,List.cons_append,List.nil_append] using hraw

/-- The formula is compared after the true physical crop. Both target
coefficients in this statement are explicitly inside the free target. -/
private theorem even_predecessor_value (P P' E D : List Nat)
    (w x z r r' t : Nat)
    (hp : P=E++[w,x]++List.replicate r 9)
    (hp' : P'=D++[z,oppositeBand x]++List.replicate r' 9)
    (hx : x=4 ∨ x=14) (he : t%2=0)
    (hRun : r'+1=r+move t)
    (h : Accept (leftFrameAt t (leftCarry P t)) (P++[9,9]) (P'++[9,9])) :
    z=(x+(w+exitCarry E (tableFrame (t%76)).lowIn)/10)%10+
      (w+leftCarry P t)%10 := by
  let f := tableFrame (t%76)
  let c := leftCarry P t
  let j := exitCarry (P++[9,9]).reverse (1-c)
  have hf := N76UniformCapGluing.table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hH : (highPrefix f j).length=1 := by
    simpa only [he,if_pos rfl] using high_prefix_length t j
  obtain ⟨b,hb⟩ := List.length_eq_one_iff.mp hH
  have hb9 : b≤9 := Neighbor.high_prefix_digit t j b hb
  have hHL : f.highLeft0.length=1 := by
    simpa only [parity76,he,if_pos rfl] using (table_facts t).2.1
  have hR : f.highRight0.length=0 := by
    have hs : f.highLeft0.length+f.highRight0.length=1 := hf.highSum
    omega
  have hQ : P++[9,9]=E++w::x::List.replicate (r+2) 9 := by
    rw [hp]
    have hn : List.replicate r 9++[9,9]=List.replicate (r+2) 9 := by
      change List.replicate r 9++List.replicate 2 9=_
      exact List.replicate_append_replicate
    simp only [List.append_assoc,hn,List.cons_append,List.nil_append]
  have hE : bounded E := by
    intro u hu
    exact h.1 u (by rw [hQ]; exact List.mem_append_left _ hu)
  have hw : w≤18 := h.1 w (by rw [hQ]; simp)
  have ha := exit_bound E f.lowIn hf.lowIn hE
  have hd : (w+exitCarry E f.lowIn)/10≤1 := by omega
  have hc0 : (x+(w+exitCarry E f.lowIn)/10)/10≤1 := by omega
  have hcarry : (x+(w+exitCarry E f.lowIn)/10)/10=c := by
    change _=exitCarry (P++[9,9]) f.lowIn
    rw [hQ,exit_append]
    change _=exitCarry (List.replicate (r+2) 9)
      ((x+(w+exitCarry E f.lowIn)/10)/10)
    exact (nine_exit (r+2) _ hc0).symm
  have hwin : window (P++[9,9]) f.lowIn (1-c) [9*(1-c)]
      (highPrefix f j) (List.replicate f.highRight0.length (9*c))=
        targetWord t P' := by
    simpa only [f,c,j,frameWindow,leftFrameAt,PeriodicCapGluing.leftFrame,
      highPrefix,ite_self,targetWord] using h.2.2.1
  rw [hb,hR,List.replicate_zero] at hwin
  obtain ⟨B,hB,hraw⟩ := even_two_raw E w x (r+2) f.lowIn b hE hw hx hf.lowIn hb9
  rw [hcarry] at hraw
  rw [hQ,hraw] at hwin
  let z0 := (x+(w+exitCarry E f.lowIn)/10)%10+(w+c)%10
  change B++[z0,oppositeBand x]++List.replicate (r+2) 9=targetWord t P' at hwin
  have hm := move_bound t
  have hcount : r'+(3-move t)=r+2 := by omega
  have htarget : targetWord t P'=
      (f.targetLeft++D++[z,oppositeBand x])++
        List.replicate (r'+(3-move t)) 9 := by
    calc
      _ = f.targetLeft++(D++[z,oppositeBand x]++List.replicate r' 9)++
          List.replicate (3-move t) 9 := by
        rw [target_as_nines]
        exact congrArg (fun W : List Nat =>
          f.targetLeft++W++List.replicate (3-move t) 9) hp'
      _ = _ := by simp only [List.append_assoc,List.replicate_append_replicate]
  have hfull : (B++[z0,oppositeBand x])++List.replicate (r+2) 9=
      (f.targetLeft++D++[z,oppositeBand x])++List.replicate (r+2) 9 := by
    calc
      _ = targetWord t P' := by simpa only [List.append_assoc] using hwin
      _ = _ := by rw [htarget,hcount]
  have hprefix := (List.append_left_inj (List.replicate (r+2) 9)).mp hfull
  have hlast : (B++[z0])++[oppositeBand x]=
      (f.targetLeft++D++[z])++[oppositeBand x] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hprefix
  have hpre := (List.append_left_inj [oppositeBand x]).mp hlast
  change z=z0
  simpa using (congrArg List.getLast? hpre).symm

/-- The existing neutral-cell arithmetic at the two specified actual ports. -/
private theorem second_ports_scalar (z a c : Nat) (hz : z≤18)
    (ha : a≤1) (hc : c≤1) (hlow : (z+a)/10=c)
    (hy : (z+a)%10+(z+c)%10=9) :
    z=4+10*c ∧ a=1-c := by
  have hc01 : c=0 ∨ c=1 := by omega
  rcases hc01 with rfl | rfl <;> omega

/-- The original preceding coefficient is retained in both digit terms. -/
private theorem preceding_scalar (w x a e c : Nat) (hw : w≤18)
    (hx : x=4 ∨ x=14) (ha : a≤1) (he : e≤1) (hc : c≤1)
    (hflip : c=1-e) (hspecial : oppositeBand x=4+10*c)
    (hval : 4+10*c=(x+(w+a)/10)%10+(w+e)%10) :
    w=9 ∧ a=c := by
  have hd : (w+a)/10≤1 := by omega
  rcases hx with rfl | rfl
  · have hc1 : c=1 := by
      simp only [oppositeBand,if_pos (by decide : 4<9)] at hspecial
      omega
    have he0 : e=0 := by omega
    subst c
    subst e
    have hd01 : (w+a)/10=0 ∨ (w+a)/10=1 := by omega
    rcases hd01 with hd0 | hd1
    · rw [hd0] at hval
      change 14=4+w%10 at hval
      omega
    · rw [hd1] at hval
      change 14=5+w%10 at hval
      omega
  · have hc0 : c=0 := by
      simp only [oppositeBand,if_neg (by decide : ¬14<9)] at hspecial
      omega
    have he1 : e=1 := by omega
    subst c
    subst e
    have hd01 : (w+a)/10=0 ∨ (w+a)/10=1 := by omega
    rcases hd01 with hd0 | hd1
    · rw [hd0] at hval
      change 4=4+(w+1)%10 at hval
      omega
    · rw [hd1] at hval
      change 4=5+(w+1)%10 at hval
      omega

/-- A second absorbed cell has its two actual carry ports specified.
The permitted9 holds elsewhere in the existing inverse Route are not
deleted or forbidden. -/
private theorem second_absorbed (P P' D : List Nat) (z r t : Nat)
    (hp : P=(D++[z])++[4+10*leftCarry P t]++List.replicate r 9)
    (hpre : exitCarry (D++[z]) (tableFrame (t%76)).lowIn=leftCarry P t)
    (ho : t%2=1)
    (h : Accept (leftFrameAt t (leftCarry P t)) (P++[9,9]) (P'++[9,9]))
    (hgain : r+move t+2≤tailNines P') :
    z=4+10*leftCarry P t ∧
      exitCarry D (tableFrame (t%76)).lowIn=1-leftCarry P t := by
  let f := tableFrame (t%76)
  let c := leftCarry P t
  let a := exitCarry D f.lowIn
  let B := NeutralRunInverse.aligned D f.lowIn ((z+c)/10)
  let y := (z+a)%10+(z+c)%10
  have hc : c≤1 := exit_bound (P++[9,9]) _ (low_in_bound t) h.1
  have hD : bounded D := by
    intro u hu
    apply h.1 u
    rw [hp]
    simp [hu]
  have hz : z≤18 := h.1 z (by rw [hp]; simp)
  have ha : a≤1 := exit_bound D f.lowIn (low_in_bound t) hD
  have hlow : (z+a)/10=c := by
    rw [exit_append] at hpre
    exact hpre
  have hraw := odd_defect_raw P P' (D++[z]) (4+10*c) r t hp ho h
  change targetWord t P'=
    NeutralRunInverse.aligned (D++[z]) f.lowIn ((4+10*c+(1-c))/10)++
      [(4+10*c+exitCarry (D++[z]) f.lowIn)%10+(4+10*c+(1-c))%10]++
        List.replicate (r+3) 9 at hraw
  have hh : (4+10*c+(1-c))/10=c := by omega
  have hd : (4+10*c+exitCarry (D++[z]) f.lowIn)%10+
      (4+10*c+(1-c))%10=9 := by
    change exitCarry (D++[z]) f.lowIn=c at hpre
    rw [hpre]
    omega
  rw [hh,hd] at hraw
  have hsplit : NeutralRunInverse.aligned (D++[z]) f.lowIn c=B++[y] := by
    rw [aligned_append]
    simp [NeutralRunInverse.aligned,digits,exitCarry,B,y,a]
  rw [hsplit] at hraw
  have hrep : [9]++List.replicate (r+3) 9=List.replicate (r+4) 9 := by
    rw [show r+4=(r+3)+1 by omega,List.replicate_succ]
    rfl
  have hfull : targetWord t P'=(B++[y])++List.replicate (r+4) 9 := by
    simpa only [List.append_assoc,hrep] using hraw
  have hm := move_bound t
  have hpref := tailNines_prefix_min f.targetLeft P'
  have htail : tailNines (targetWord t P')=
      3-move t+tailNines (f.targetLeft++P') := target_tail t P'
  have hmore : r+4<tailNines (targetWord t P') := by omega
  have hy : y=9 := by
    by_cases hy : y=9
    · exact hy
    · have ht : tailNines (targetWord t P')=r+4 := by
        rw [hfull]
        exact tailNines_last_nonnine B y (r+4) hy
      omega
  change z=4+10*c ∧ a=1-c
  change (z+a)%10+(z+c)%10=9 at hy
  exact second_ports_scalar z a c hz ha hc hlow hy

/-- Every actual odd absorption of at least two cells forces a genuine9
immediately before the previous even row's last non-nine. Its actual
prefix carry is pinned as well. No odd carry-period premise is needed. -/
theorem left20_two_gain_previous_nine (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (t : Nat) (ht : t<228) (ho : t%2=1)
    (hgain : tailNines (P t)+move t+2≤tailNines (P ((t+1)%228))) :
    ∃ E x, (x=4 ∨ x=14) ∧
      P (t-1)=E++[9,x]++List.replicate (tailNines (P (t-1))) 9 ∧
      oppositeBand x=4+10*leftCarry (P t) t ∧
      exitCarry E (tableFrame ((t-1)%76)).lowIn=leftCarry (P t) t := by
  have ht0 : 0<t := by omega
  let i := t-1
  let j := (t+1)%228
  have hi : i<228 := by dsimp [i]; omega
  have hj : j<228 := Nat.mod_lt _ (by decide)
  have he : i%2=0 := by dsimp [i]; omega
  have hi1 : i+1=t := by dsimp [i]; omega
  have him : (i+1)%228=t := by rw [hi1,Nat.mod_eq_of_lt ht]
  have hfirst : Accept (leftFrameAt i (leftCarry (P i) i))
      (P i++[9,9]) (P t++[9,9]) := by
    simpa only [him] using hL i hi
  have hsecond : Accept (leftFrameAt t (leftCarry (P t) t))
      (P t++[9,9]) (P j++[9,9]) := hL t ht
  let c := leftCarry (P t) t
  let r := tailNines (P t)
  let q := tailNines (P i)
  have hc : c≤1 := exit_bound (P t++[9,9]) _ (low_in_bound t) hsecond.1
  have hrj := NonSaturation.tail_at_most_nineteen P hw hL j hj
  have hr : r≤17 := by
    change r+move t+2≤tailNines (P j) at hgain
    omega
  have hpositive : tailNines (P t)+move t<tailNines (P j) := by
    change r+move t<tailNines (P j)
    change r+move t+2≤tailNines (P j) at hgain
    omega
  have hq := NonSaturation.tail_at_most_nineteen P hw hL i hi
  obtain ⟨A,x,hxn,hp⟩ : ∃ A x, x≠9 ∧ P i=A++[x]++List.replicate q 9 := by
    rcases tailNines_decompose (P i) with hall | hh
    · have hn := congrArg List.length hall
      simp only [hw i hi,List.length_replicate] at hn
      omega
    · exact hh
  obtain ⟨A',hmid,hRun,hFlip⟩ :=
    even_defect_transport (P i) (P t) A x q i (hw i hi) (hw t ht)
      hp hxn he hfirst hsecond.1
  change r+1=q+move i at hRun
  obtain ⟨A0,hp0,hlen0,hpre0⟩ := NeutralNineOddAbsorption.odd_positive_gain
    (P t) (P j) t (hw t ht) (hw j hj) ho hsecond hpositive
  have hpeq : (A'++[oppositeBand x])++List.replicate r 9=
      (A0++[4+10*c])++List.replicate r 9 := hmid.symm.trans hp0
  have hlast := (List.append_left_inj (List.replicate r 9)).mp hpeq
  have hspecial : oppositeBand x=4+10*c := by
    simpa using congrArg List.getLast? hlast
  have hxb : x≤18 := hfirst.1 x (by rw [hp]; simp)
  have hx : x=4 ∨ x=14 := by
    unfold oppositeBand at hspecial
    split at hspecial <;> omega
  have hmi := move_bound i
  have hlen := congrArg List.length hp
  simp only [hw i hi,List.length_append,List.length_cons,List.length_nil,
    List.length_replicate] at hlen
  have hApos : 0<A.length := by omega
  obtain ⟨E,w,hA⟩ : ∃ E w, A=E++[w] := by
    cases hrev : A.reverse with
    | nil =>
        have hn : A=[] := by simpa using congrArg List.reverse hrev
        simp only [hn,List.length_nil] at hApos
        omega
    | cons w R =>
        exact ⟨R.reverse,w,by
          simpa only [List.reverse_reverse,List.reverse_cons] using
            congrArg List.reverse hrev⟩
  have hpw : P i=E++[w,x]++List.replicate q 9 := by
    simpa only [hA,List.append_assoc,List.cons_append,List.nil_append] using hp
  obtain ⟨D,z,hz4,hz14,hmid'⟩ := Neighbor.even_special_neighbor
    (P i) (P t) A x q i (hw i hi) (hw t ht) hp hx he
      hfirst hsecond.1 (by omega)
  have hpnew : P t=(D++[z])++[4+10*c]++List.replicate r 9 := by
    simpa only [hspecial,List.append_assoc,List.cons_append,List.nil_append] using hmid'
  have hprefix : D++[z]=A0 := by
    have hh := (List.append_left_inj (List.replicate r 9)).mp (hpnew.symm.trans hp0)
    exact (List.append_left_inj [4+10*c]).mp hh
  have hpre : exitCarry (D++[z]) (tableFrame (t%76)).lowIn=c := by
    rw [hprefix]
    exact hpre0
  have habs := second_absorbed (P t) (P j) D z r t hpnew hpre ho hsecond hgain
  have hval := even_predecessor_value (P i) (P t) E D w x z q r i
    hpw hmid' hx he hRun hfirst
  let a := exitCarry E (tableFrame (i%76)).lowIn
  let e := leftCarry (P i) i
  have hE : bounded E := by
    intro u hu
    exact hfirst.1 u (by rw [hpw]; simp [hu])
  have hw0 : w≤18 := hfirst.1 w (by rw [hpw]; simp)
  have ha : a≤1 := exit_bound E _ (low_in_bound i) hE
  have hec : e≤1 := exit_bound (P i++[9,9]) _ (low_in_bound i) hfirst.1
  have hflip : c=1-e := by simpa only [hi1] using hFlip
  have hd : (w+a)/10≤1 := by omega
  change z=(x+(w+a)/10)%10+(w+e)%10 at hval
  have hneed : w=9 ∧ a=c := by
    apply preceding_scalar w x a e c hw0 hx ha hec hc hflip hspecial
    exact habs.1.symm.trans hval
  refine ⟨E,x,hx,?_,hspecial,?_⟩
  · simpa only [hneed.1] using hpw
  · exact hneed.2

/-- Under the actual same-carry odd-edge hypothesis, the checked absence
of unit gain makes the same predecessor9 condition necessary for every
positive odd gain. This is not a dense-nonneutral assumption. -/
theorem left20_positive_gain_previous_nine (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (hC : ∀ t, t<228 → t%2=1 →
      leftCarry (P ((t+1)%228)) ((t+1)%228)=leftCarry (P t) t)
    (t : Nat) (ht : t<228) (ho : t%2=1)
    (hgain : tailNines (P t)+move t<tailNines (P ((t+1)%228))) :
    ∃ E x, (x=4 ∨ x=14) ∧
      P (t-1)=E++[9,x]++List.replicate (tailNines (P (t-1))) 9 ∧
      oppositeBand x=4+10*leftCarry (P t) t ∧
      exitCarry E (tableFrame ((t-1)%76)).lowIn=leftCarry (P t) t := by
  have hunit := GainOne.left20_no_unit_odd_gain P hw hL hC t ht ho
  apply left20_two_gain_previous_nine P hw hL t ht ho
  omega

#print axioms left20_two_gain_previous_nine
#print axioms left20_positive_gain_previous_nine
end NeutralNineBoundaryClock.GainTwo
