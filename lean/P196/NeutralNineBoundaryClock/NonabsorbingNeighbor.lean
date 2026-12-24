import P196.NeutralNineBoundaryClock.GainOne

/-! Two actual edges constrain the coefficient before a nonabsorbing
even defect. Both digit terms retain the same source coefficient.
This refines existing window_cons and Neighbor extraction, with the
actual carries, moving crop, and all228 independent rows unchanged. -/
namespace NeutralNineBoundaryClock.NonabsorbingNeighbor

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge NeutralNineLeftCharge NeutralNineTailBudget
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def Selected (x : Nat) : Prop := x=5 ∨ x=7 ∨ x=11 ∨ x=13

def PredecessorRange (x w : Nat) : Prop :=
  (x=5 ∧ ((4≤w ∧ w≤9) ∨ 13≤w)) ∨
  (x=7 ∧ (w≤2 ∨ (10≤w ∧ w≤11))) ∨
  (x=11 ∧ ((7≤w ∧ w≤8) ∨ 16≤w)) ∨
  (x=13 ∧ (w≤5 ∨ (9≤w ∧ w≤14)))

/-- General non-nine instance of the same retained two-cell calculation
used in GainTwo. Existing window_cons and even_tail_window are reused;
no universal reset of9 or freely chosen high digit replaces the prefix. -/
private theorem even_pair_raw (E : List Nat) (w x n l b : Nat)
    (hE : bounded E) (hw : w≤18) (hx : x≤18) (hn : x≠9)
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
  have hs := oppositeBand_scalar x d hx hn hd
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

/-- Both specified target cells remain inside the physical free target. -/
theorem even_pair_formula (P P' E D : List Nat)
    (w x z r r' t : Nat)
    (hp : P=E++[w,x]++List.replicate r 9)
    (hp' : P'=D++[z,oppositeBand x]++List.replicate r' 9)
    (hn : x≠9) (he : t%2=0)
    (hRun : r'+1=r+move t)
    (h : Accept (leftFrameAt t (leftCarry P t)) (P++[9,9]) (P'++[9,9])) :
    leftCarry P t=(x+(w+exitCarry E (tableFrame (t%76)).lowIn)/10)/10 ∧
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
  have hx : x≤18 := h.1 x (by rw [hQ]; simp)
  have ha := exit_bound E f.lowIn hf.lowIn hE
  have hd : (w+exitCarry E f.lowIn)/10≤1 := by omega
  have hc0 : (x+(w+exitCarry E f.lowIn)/10)/10≤1 := by omega
  have hcarry : (x+(w+exitCarry E f.lowIn)/10)/10=c := by
    change _=exitCarry (P++[9,9]) f.lowIn
    rw [hQ,exit_append]
    change _=exitCarry (List.replicate (r+2) 9)
      ((x+(w+exitCarry E f.lowIn)/10)/10)
    exact (nine_exit (r+2) _ hc0).symm
  refine ⟨hcarry.symm,?_⟩
  have hwin : window (P++[9,9]) f.lowIn (1-c) [9*(1-c)]
      (highPrefix f j) (List.replicate f.highRight0.length (9*c))=
        targetWord t P' := by
    simpa only [f,c,j,frameWindow,leftFrameAt,PeriodicCapGluing.leftFrame,
      highPrefix,ite_self,targetWord] using h.2.2.1
  rw [hb,hR,List.replicate_zero] at hwin
  obtain ⟨B,hB,hraw⟩ := even_pair_raw E w x (r+2) f.lowIn b hE hw hx hn hf.lowIn hb9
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

/-- The neighboring output's true low carry is constrained by the next
strict defect band. Decimal quotient cases remain explicit. -/
private theorem predecessor_scalar (w x a b z e c : Nat)
    (hw : w≤18) (hx : Selected x) (ha : a≤1) (hb : b≤1)
    (he : e=(x+(w+a)/10)/10) (hflip : c=1-e)
    (hz : z=(x+(w+a)/10)%10+(w+e)%10)
    (hu : (z+b)/10≤1)
    (hband :
      (c=0 ∧ 4≤(oppositeBand x+(z+b)/10)%10+(oppositeBand x+(1-c))%10 ∧
        (oppositeBand x+(z+b)/10)%10+(oppositeBand x+(1-c))%10≤7) ∨
      (c=1 ∧ 11≤(oppositeBand x+(z+b)/10)%10+(oppositeBand x+(1-c))%10 ∧
        (oppositeBand x+(z+b)/10)%10+(oppositeBand x+(1-c))%10≤14)) :
    PredecessorRange x w := by
  have hd : (w+a)/10≤1 := by omega
  have hd01 : (w+a)/10=0 ∨ (w+a)/10=1 := by omega
  rcases hx with rfl | rfl | rfl | rfl
  · have he0 : e=0 := by omega
    have hc1 : c=1 := by omega
    subst e
    subst c
    simp only [oppositeBand,if_pos (by decide : 5<9)] at hband
    have hz9 : 9≤z := by omega
    apply Or.inl
    refine ⟨rfl,?_⟩
    rcases hd01 with hd0 | hd1
    · rw [hd0] at hz
      change z=5+w%10 at hz
      omega
    · rw [hd1] at hz
      change z=6+w%10 at hz
      omega
  · have he0 : e=0 := by omega
    have hc1 : c=1 := by omega
    subst e
    subst c
    simp only [oppositeBand,if_pos (by decide : 7<9)] at hband
    have hz9 : z≤9 := by omega
    apply Or.inr
    apply Or.inl
    refine ⟨rfl,?_⟩
    rcases hd01 with hd0 | hd1
    · rw [hd0] at hz
      change z=7+w%10 at hz
      omega
    · rw [hd1] at hz
      change z=8+w%10 at hz
      omega
  · have he1 : e=1 := by omega
    have hc0 : c=0 := by omega
    subst e
    subst c
    simp only [oppositeBand,if_neg (by decide : ¬11<9)] at hband
    have hz9 : 9≤z := by omega
    apply Or.inr
    apply Or.inr
    apply Or.inl
    refine ⟨rfl,?_⟩
    rcases hd01 with hd0 | hd1
    · rw [hd0] at hz
      change z=1+(w+1)%10 at hz
      omega
    · rw [hd1] at hz
      change z=2+(w+1)%10 at hz
      omega
  · have he1 : e=1 := by omega
    have hc0 : c=0 := by omega
    subst e
    subst c
    simp only [oppositeBand,if_neg (by decide : ¬13<9)] at hband
    have hz9 : z≤9 := by omega
    apply Or.inr
    apply Or.inr
    apply Or.inr
    refine ⟨rfl,?_⟩
    rcases hd01 with hd0 | hd1
    · rw [hd0] at hz
      change z=3+(w+1)%10 at hz
      omega
    · rw [hd1] at hz
      change z=4+(w+1)%10 at hz
      omega

/-- Actual returning LEFT20 caps obey these preceding-cell restrictions
at every selected even defect, including the pair226-to227-to0.
The prefix may be empty; its carry is the original physical inlet. -/
theorem left20_nonabsorbing_predecessor (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (hC : ∀ t, t<228 → t%2=1 →
      leftCarry (P ((t+1)%228)) ((t+1)%228)=leftCarry (P t) t)
    (t : Nat) (ht : t<228) (he : t%2=0)
    (E : List Nat) (w x r : Nat)
    (hp : P t=E++[w,x]++List.replicate r 9) (hx : Selected x) :
    w≤18 ∧ PredecessorRange x w := by
  have hxn : x≠9 := by rcases hx with rfl | rfl | rfl | rfl <;> decide
  have hxb : x≤18 := by rcases hx with rfl | rfl | rfl | rfl <;> decide
  have h1 : t+1<228 := by omega
  have hm1 : (t+1)%228=t+1 := Nat.mod_eq_of_lt h1
  let j := (t+2)%228
  have hj : j<228 := Nat.mod_lt _ (by decide)
  have ho : (t+1)%2=1 := by omega
  have hm2 : ((t+2)%228)%76=(t+2)%76 :=
    Nat.mod_mod_of_dvd (t+2) (by decide : 76∣228)
  have hfirst : Accept (leftFrameAt t (leftCarry (P t) t))
      (P t++[9,9]) (P (t+1)++[9,9]) := by
    simpa only [hm1] using hL t ht
  have hsecond : Accept (leftFrameAt (t+1) (leftCarry (P (t+1)) (t+1)))
      (P (t+1)++[9,9]) (P j++[9,9]) := by
    simpa only [j,Nat.add_assoc] using hL (t+1) h1
  have hsame : leftCarry (P j) (t+2)=leftCarry (P (t+1)) (t+1) := by
    simpa only [j,Nat.add_assoc,leftCarry,hm2] using hC (t+1) h1 ho
  have hps : P t=(E++[w])++[x]++List.replicate r 9 := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hp
  obtain ⟨A1,hp1,hRun,hFlip⟩ := even_defect_transport
    (P t) (P (t+1)) (E++[w]) x r t (hw t ht) (hw (t+1) h1)
      hps hxn he hfirst hsecond.1
  have hlen0 := congrArg List.length hp
  simp only [hw t ht,List.length_append,List.length_cons,List.length_nil,
    List.length_replicate] at hlen0
  have hm := move_bound t
  have hr1 : tailNines (P (t+1))≤18 := by omega
  have hlen1 := congrArg List.length hp1
  simp only [hw (t+1) h1,List.length_append,List.length_cons,List.length_nil,
    List.length_replicate] at hlen1
  obtain ⟨D,z,hA1⟩ : ∃ D z, A1=D++[z] := by
    cases hrev : A1.reverse with
    | nil =>
        have hn : A1=[] := by simpa using congrArg List.reverse hrev
        simp only [hn,List.length_nil] at hlen1
        omega
    | cons z R =>
        exact ⟨R.reverse,z,by
          simpa only [List.reverse_reverse,List.reverse_cons] using
            congrArg List.reverse hrev⟩
  have hpair : P (t+1)=D++[z,oppositeBand x]++
      List.replicate (tailNines (P (t+1))) 9 := by
    simpa only [hA1,List.append_assoc,List.cons_append,List.nil_append] using hp1
  have hformula := even_pair_formula (P t) (P (t+1)) E D w x z r
    (tailNines (P (t+1))) t hp hpair hxn he hRun hfirst
  let a := exitCarry E (tableFrame (t%76)).lowIn
  let b := exitCarry D (tableFrame ((t+1)%76)).lowIn
  let e := leftCarry (P t) t
  let c := leftCarry (P (t+1)) (t+1)
  have hE : bounded E := by
    intro u hu
    exact hfirst.1 u (by rw [hp]; simp [hu])
  have hD : bounded D := by
    intro u hu
    exact hsecond.1 u (by rw [hpair]; simp [hu])
  have hwB : w≤18 := hfirst.1 w (by rw [hp]; simp)
  have ha : a≤1 := exit_bound E _ (low_in_bound t) hE
  have hb : b≤1 := exit_bound D _ (low_in_bound (t+1)) hD
  have hc : c≤1 := exit_bound (P (t+1)++[9,9]) _ (low_in_bound (t+1)) hsecond.1
  have hother : oppositeBand x≠4+10*c := by
    rcases hx with rfl | rfl | rfl | rfl <;> unfold oppositeBand <;> split <;> omega
  have hopn := (oppositeBand_scalar x 0 hxb hxn (by decide)).2.2.1
  have hpodd : P (t+1)=(D++[z])++[oppositeBand x]++
      List.replicate (tailNines (P (t+1))) 9 := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hpair
  have hsame' : leftCarry (P j) ((t+1)+1)=c := by
    simpa only [Nat.add_assoc] using hsame
  have htr := odd_defect_transition (P (t+1)) (P j) (D++[z])
    (oppositeBand x) (tailNines (P (t+1))) (t+1)
    (hw (t+1) h1) (hw j hj) hpodd hopn ho hsecond hsame'
    (NonSaturation.no_nine_row P hw hL j hj)
  dsimp only at htr
  rcases htr with hbad | ⟨hnot,hRt,hu,hquot,hy,B,hout⟩
  · exact False.elim (hother hbad.1)
  · have hin : exitCarry (D++[z]) (tableFrame ((t+1)%76)).lowIn=(z+b)/10 := by
      rw [exit_append]
      rfl
    rw [hin] at hu hquot hy hout
    have hej : j%2=0 := by
      dsimp [j]
      rw [Nat.mod_mod_of_dvd (t+2) (by decide : 2∣228)]
      omega
    obtain ⟨A2,y2,hn2,hp2,hband⟩ := StrictBands.left20_strict_bands P hw hL hC j hj hej
    have hprefix := (List.append_left_inj (List.replicate (tailNines (P j)) 9)).mp
      (hout.symm.trans hp2)
    have hy2 : (oppositeBand x+(z+b)/10)%10+(oppositeBand x+(1-c))%10=y2 := by
      simpa using congrArg List.getLast? hprefix
    have hcj : leftCarry (P j) j=c := by
      simpa only [j,Nat.add_assoc] using hC (t+1) h1 ho
    rw [hcj,← hy2] at hband
    change e=(x+(w+a)/10)/10 ∧ z=(x+(w+a)/10)%10+(w+e)%10 at hformula
    have hflip : c=1-e := hFlip
    exact ⟨hwB,predecessor_scalar w x a b z e c hwB hx ha hb
      hformula.1 hflip hformula.2 hu hband⟩

#print axioms even_pair_formula
#print axioms left20_nonabsorbing_predecessor
end NeutralNineBoundaryClock.NonabsorbingNeighbor
