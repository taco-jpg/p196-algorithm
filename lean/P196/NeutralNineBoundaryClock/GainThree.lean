import P196.NeutralNineBoundaryClock.GainTwo

/-! A deeper actual predecessor constraint for neutral absorption.
The second preceding source coefficient retains its actual prefix carry.
Neutral9 holds and the alternative4/14 branch are both retained. -/
namespace NeutralNineBoundaryClock.GainThree

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge NeutralNineLeftCharge NeutralNineTailBudget

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- One further exact use of the existing shifted-window recursion. -/
private theorem even_three_raw (E : List Nat) (u w x n l b : Nat)
    (hE : bounded E) (hu : u≤18) (hw : w≤18) (hx : x≤18)
    (hxn : x≠9) (hl : l≤1) (hb : b≤9) :
    let a := exitCarry E l
    let k := (u+a)/10
    let d := (w+k)/10
    let c := (x+d)/10
    ∃ B, window (E++u::w::x::List.replicate n 9)
        l (1-c) [9*(1-c)] [b] [] =
      B++[(w+k)%10+(u+(w+c)/10)%10,
        (x+d)%10+(w+c)%10,oppositeBand x]++List.replicate n 9 := by
  let a := exitCarry E l
  let k := (u+a)/10
  let d := (w+k)/10
  let c := (x+d)/10
  change ∃ B, window (E++u::w::x::List.replicate n 9)
      l (1-c) [9*(1-c)] [b] [] =
    B++[(w+k)%10+(u+(w+c)/10)%10,
      (x+d)%10+(w+c)%10,oppositeBand x]++List.replicate n 9
  have ha : a≤1 := exit_bound E l hl hE
  have hk : k≤1 := by dsimp [k]; omega
  have hd : d≤1 := by dsimp [d]; omega
  have hs := oppositeBand_scalar x d hx hxn hd
  have hc : c≤1 := hs.1
  have hh : 1-c≤1 := by omega
  have hxc : (x+(1-c))/10=c := by
    by_cases hsmall : x<9
    · have hc0 : c=0 := by dsimp [c]; omega
      rw [hc0]
      omega
    · have hc1 : c=1 := by dsimp [c]; omega
      rw [hc1]
      omega
  have hrevx : exitCarry (x::List.replicate n 9).reverse (1-c)=c := by
    rw [List.reverse_cons,List.reverse_replicate,exit_append,nine_exit n (1-c) hh]
    exact hxc
  have hrevw : exitCarry (w::x::List.replicate n 9).reverse (1-c)=(w+c)/10 := by
    rw [List.reverse_cons,exit_append,hrevx]
    rfl
  obtain ⟨B,v,hB,hv,hraw⟩ := Neighbor.even_prefix_split_digit
    E (u::w::x::List.replicate n 9) l (1-c) (9*(1-c)) b hb
  rw [NeutralEvenBarrier.window_cons,hrevw,
    NeutralEvenBarrier.window_cons,hrevx,
    even_tail_window x d c n ((w+c)%10) hc rfl,hs.2.1] at hraw
  refine ⟨B++[(u+a)%10+v],?_⟩
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using hraw

/-- All three displayed output coefficients are inside the actual free
target supplied in the hypotheses. The full physical crop is retained. -/
theorem even_triple_formula (P P' E D : List Nat)
    (u w x y z r r' t : Nat)
    (hp : P=E++[u,w,x]++List.replicate r 9)
    (hp' : P'=D++[y,z,oppositeBand x]++List.replicate r' 9)
    (hxn : x≠9) (he : t%2=0) (hRun : r'+1=r+move t)
    (h : Accept (leftFrameAt t (leftCarry P t)) (P++[9,9]) (P'++[9,9])) :
    let a := exitCarry E (tableFrame (t%76)).lowIn
    let k := (u+a)/10
    let d := (w+k)/10
    let c := leftCarry P t
    c=(x+d)/10 ∧ z=(x+d)%10+(w+c)%10 ∧
      y=(w+k)%10+(u+(w+c)/10)%10 := by
  let f := tableFrame (t%76)
  let a := exitCarry E f.lowIn
  let k := (u+a)/10
  let d := (w+k)/10
  let c := leftCarry P t
  let j := exitCarry (P++[9,9]).reverse (1-c)
  change c=(x+d)/10 ∧ z=(x+d)%10+(w+c)%10 ∧
    y=(w+k)%10+(u+(w+c)/10)%10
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
  have hQ : P++[9,9]=E++u::w::x::List.replicate (r+2) 9 := by
    rw [hp]
    have hn : List.replicate r 9++[9,9]=List.replicate (r+2) 9 := by
      change List.replicate r 9++List.replicate 2 9=_
      exact List.replicate_append_replicate
    simp only [List.append_assoc,hn,List.cons_append,List.nil_append]
  have hE : bounded E := by
    intro v hv
    exact h.1 v (by rw [hQ]; exact List.mem_append_left _ hv)
  have hu : u≤18 := h.1 u (by rw [hQ]; simp)
  have hw : w≤18 := h.1 w (by rw [hQ]; simp)
  have hx : x≤18 := h.1 x (by rw [hQ]; simp)
  have ha : a≤1 := exit_bound E f.lowIn hf.lowIn hE
  have hk : k≤1 := by dsimp [k]; omega
  have hd : d≤1 := by dsimp [d]; omega
  have hc0 : (x+d)/10≤1 := by omega
  have hcarry : (x+d)/10=c := by
    change _=exitCarry (P++[9,9]) f.lowIn
    rw [hQ,exit_append]
    change _=exitCarry (List.replicate (r+2) 9) ((x+d)/10)
    exact (nine_exit (r+2) _ hc0).symm
  have hwin : window (P++[9,9]) f.lowIn (1-c) [9*(1-c)]
      (highPrefix f j) (List.replicate f.highRight0.length (9*c))=
        targetWord t P' := by
    simpa only [f,c,j,frameWindow,leftFrameAt,PeriodicCapGluing.leftFrame,
      highPrefix,ite_self,targetWord] using h.2.2.1
  rw [hb,hR,List.replicate_zero] at hwin
  obtain ⟨B,hraw⟩ := even_three_raw E u w x (r+2) f.lowIn b
    hE hu hw hx hxn hf.lowIn hb9
  rw [hcarry] at hraw
  rw [hQ,hraw] at hwin
  let y0 := (w+k)%10+(u+(w+c)/10)%10
  let z0 := (x+d)%10+(w+c)%10
  change B++[y0,z0,oppositeBand x]++List.replicate (r+2) 9=targetWord t P' at hwin
  have hm := move_bound t
  have hcount : r'+(3-move t)=r+2 := by omega
  have htarget : targetWord t P'=
      (f.targetLeft++D++[y,z,oppositeBand x])++
        List.replicate (r'+(3-move t)) 9 := by
    calc
      _ = f.targetLeft++(D++[y,z,oppositeBand x]++List.replicate r' 9)++
          List.replicate (3-move t) 9 := by
        rw [target_as_nines]
        exact congrArg (fun W : List Nat =>
          f.targetLeft++W++List.replicate (3-move t) 9) hp'
      _ = _ := by simp only [List.append_assoc,List.replicate_append_replicate]
  have hfull : (B++[y0,z0,oppositeBand x])++List.replicate (r+2) 9=
      (f.targetLeft++D++[y,z,oppositeBand x])++List.replicate (r+2) 9 := by
    calc
      _ = targetWord t P' := by simpa only [List.append_assoc] using hwin
      _ = _ := by rw [htarget,hcount]
  have hprefix := (List.append_left_inj (List.replicate (r+2) 9)).mp hfull
  have hcut : (B++[y0,z0])++[oppositeBand x]=
      (f.targetLeft++D++[y,z])++[oppositeBand x] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hprefix
  have hpair := (List.append_left_inj [oppositeBand x]).mp hcut
  have hz : z=z0 := by simpa using (congrArg List.getLast? hpair).symm
  rw [hz] at hpair
  have hcut2 : (B++[y0])++[z0]=(f.targetLeft++D++[y])++[z0] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hpair
  have hsingle := (List.append_left_inj [z0]).mp hcut2
  have hy : y=y0 := by simpa using (congrArg List.getLast? hsingle).symm
  exact ⟨hcarry.symm,hz,hy⟩

private theorem suffix_two (A : List Nat) (hA : 2≤A.length) :
    ∃ D y z, A=D++[y,z] := by
  cases hrev : A.reverse with
  | nil =>
      have hn : A=[] := by simpa using congrArg List.reverse hrev
      simp only [hn,List.length_nil] at hA
      omega
  | cons z R =>
      cases R with
      | nil =>
          have hn : A=[z] := by simpa using congrArg List.reverse hrev
          simp only [hn,List.length_cons,List.length_nil] at hA
          omega
      | cons y T =>
          refine ⟨T.reverse,y,z,?_⟩
          simpa [List.reverse_cons,List.append_assoc] using congrArg List.reverse hrev

private theorem tail_two_cells (A : List Nat) (u v n : Nat)
    (h : n+2≤tailNines (A++[u,v]++List.replicate n 9)) : u=9 ∧ v=9 := by
  have hv : v=9 := by
    by_cases hv : v=9
    · exact hv
    · have ht : tailNines (A++[u,v]++List.replicate n 9)=n := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using
          tailNines_last_nonnine (A++[u]) v n hv
      omega
  subst v
  have heq : A++[u,9]++List.replicate n 9=A++[u]++List.replicate (n+1) 9 := by
    rw [List.replicate_succ]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [heq] at h
  have hu : u=9 := by
    by_cases hu : u=9
    · exact hu
    · have ht := tailNines_last_nonnine A u (n+1) hu
      omega
  exact ⟨hu,rfl⟩

private theorem special_left_port (b c : Nat) (hb : b≤1) (hc : c≤1)
    (h : (4+10*c+b)%10+(4+10*c+c)%10=9) : b=1-c := by
  have hc01 : c=0 ∨ c=1 := by omega
  rcases hc01 with rfl | rfl <;> omega

private theorem third_ports_scalar (y a c : Nat) (hy : y≤18)
    (ha : a≤1) (hc : c≤1) (hout : (y+a)/10=1-c)
    (hcell : (y+a)%10+(y+c)%10=9) :
    y=9 ∨ y=4+10*(1-c) := by
  have hc01 : c=0 ∨ c=1 := by omega
  rcases hc01 with rfl | rfl <;> omega

/-- The two equal absorbable cells are retained before extracting the
third neutral output. Its true quotient is not replaced by a free port. -/
private theorem third_absorbed (P P' D : List Nat) (y r t : Nat)
    (hp : P=D++[y,4+10*leftCarry P t,4+10*leftCarry P t]++List.replicate r 9)
    (ho : t%2=1)
    (h : Accept (leftFrameAt t (leftCarry P t)) (P++[9,9]) (P'++[9,9]))
    (hgain : r+move t+3≤tailNines P') :
    y=9 ∨ y=4+10*(1-leftCarry P t) := by
  let f := tableFrame (t%76)
  let c := leftCarry P t
  let s := 4+10*c
  let a := exitCarry D f.lowIn
  let b := (y+a)/10
  let B := NeutralRunInverse.aligned D f.lowIn ((y+c)/10)
  let Y := (y+a)%10+(y+c)%10
  let Z := (s+b)%10+(s+c)%10
  have hc : c≤1 := exit_bound (P++[9,9]) _ (low_in_bound t) h.1
  have hD : bounded D := by
    intro u hu
    exact h.1 u (by rw [hp]; simp [hu])
  have hy : y≤18 := h.1 y (by rw [hp]; simp)
  have ha : a≤1 := exit_bound D f.lowIn (low_in_bound t) hD
  have hb : b≤1 := by dsimp [b]; omega
  have hsb : (s+b)/10=c := by dsimp [s]; omega
  have hsc : (s+c)/10=c := by dsimp [s]; omega
  have hsh : (s+(1-c))/10=c := by dsimp [s]; omega
  have hlast : (s+c)%10+(s+(1-c))%10=9 := by dsimp [s]; omega
  have hp0 : P=(D++[y,s])++[s]++List.replicate r 9 := by
    simpa only [s,List.append_assoc,List.cons_append,List.nil_append] using hp
  have hpre : exitCarry (D++[y,s]) f.lowIn=c := by
    rw [exit_append]
    change (s+(y+a)/10)/10=c
    exact hsb
  have hraw := odd_defect_raw P P' (D++[y,s]) s r t hp0 ho h
  change targetWord t P'=
    NeutralRunInverse.aligned (D++[y,s]) f.lowIn ((s+(1-c))/10)++
      [(s+exitCarry (D++[y,s]) f.lowIn)%10+(s+(1-c))%10]++
        List.replicate (r+3) 9 at hraw
  rw [hsh,hpre,hlast] at hraw
  have hsplit : NeutralRunInverse.aligned (D++[y,s]) f.lowIn c=B++[Y,Z] := by
    rw [aligned_append]
    simp [NeutralRunInverse.aligned,digits,exitCarry,B,Y,Z,a,b,hsc]
  rw [hsplit] at hraw
  have hrep : [9]++List.replicate (r+3) 9=List.replicate (r+4) 9 := by
    rw [show r+4=(r+3)+1 by omega,List.replicate_succ]
    rfl
  have hfull : targetWord t P'=(B++[Y,Z])++List.replicate (r+4) 9 := by
    simpa only [List.append_assoc,hrep] using hraw
  have hm := move_bound t
  have hpref := tailNines_prefix_min f.targetLeft P'
  have htail : tailNines (targetWord t P')=
      3-move t+tailNines (f.targetLeft++P') := target_tail t P'
  have hYZ : Y=9 ∧ Z=9 := by
    apply tail_two_cells B Y Z (r+4)
    rw [← hfull]
    omega
  have hbexact : b=1-c := special_left_port b c hb hc hYZ.2
  have hout : (y+a)/10=1-c := hbexact
  exact third_ports_scalar y a c hy ha hc hout hYZ.1

private theorem predecessor_choice (u a c : Nat)
    (hu : u≤18) (ha : a≤1) (hc : c≤1)
    (hout : (u+a)/10=c)
    (h : 9*(1-c)+(u+(1-c))%10=9 ∨
      9*(1-c)+(u+(1-c))%10=4+10*(1-c)) :
    u=9 ∨ u=4+10*c := by
  have hc01 : c=0 ∨ c=1 := by omega
  rcases hc01 with rfl | rfl <;> rcases h with h | h <;> omega

/-- An odd gain of at least three forces an actual two-symbol predecessor
pattern. The symbol before the forced9 may be9 or the indicated4/14 value.
Both possibilities remain explicit. -/
theorem left20_three_gain_previous_symbol (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (t : Nat) (ht : t<228) (ho : t%2=1)
    (hgain : tailNines (P t)+move t+3≤tailNines (P ((t+1)%228))) :
    ∃ E u x, (x=4 ∨ x=14) ∧
      P (t-1)=E++[u,9,x]++List.replicate (tailNines (P (t-1))) 9 ∧
      oppositeBand x=4+10*leftCarry (P t) t ∧
      (u=9 ∨ u=4+10*leftCarry (P t) t) ∧
      exitCarry (E++[u]) (tableFrame ((t-1)%76)).lowIn=leftCarry (P t) t ∧
      (u=9 → exitCarry E (tableFrame ((t-1)%76)).lowIn=leftCarry (P t) t) := by
  let i := t-1
  let j := (t+1)%228
  let c := leftCarry (P t) t
  let e := leftCarry (P i) i
  let r := tailNines (P t)
  let q := tailNines (P i)
  have ht0 : 0<t := by omega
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
  have hc : c≤1 := exit_bound (P t++[9,9]) _ (low_in_bound t) hsecond.1
  have hec : e≤1 := exit_bound (P i++[9,9]) _ (low_in_bound i) hfirst.1
  obtain ⟨A,x,hx,hp,hspecial,hAc⟩ :=
    GainTwo.left20_two_gain_previous_nine P hw hL t ht ho (by omega)
  change P i=A++[9,x]++List.replicate q 9 at hp
  change oppositeBand x=4+10*c at hspecial
  change exitCarry A (tableFrame (i%76)).lowIn=c at hAc
  have hxn : x≠9 := by omega
  have hp0 : P i=(A++[9])++[x]++List.replicate q 9 := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hp
  obtain ⟨A',hmid,hRun,hFlip⟩ :=
    even_defect_transport (P i) (P t) (A++[9]) x q i
      (hw i hi) (hw t ht) hp0 hxn he hfirst hsecond.1
  change r+1=q+move i at hRun
  have hflip : c=1-e := by simpa only [hi1] using hFlip
  have heq : e=1-c := by omega
  have hrj := NonSaturation.tail_at_most_nineteen P hw hL j hj
  have hr : r≤16 := by
    change r+move t+3≤tailNines (P j) at hgain
    omega
  have hmi := move_bound i
  have hlen := congrArg List.length hp
  simp only [hw i hi,List.length_append,List.length_cons,List.length_nil,
    List.length_replicate] at hlen
  have hApos : 0<A.length := by omega
  obtain ⟨E,u,hA⟩ : ∃ E u, A=E++[u] := by
    cases hrev : A.reverse with
    | nil =>
        have hn : A=[] := by simpa using congrArg List.reverse hrev
        simp only [hn,List.length_nil] at hApos
        omega
    | cons u R =>
        exact ⟨R.reverse,u,by
          simpa only [List.reverse_reverse,List.reverse_cons] using
            congrArg List.reverse hrev⟩
  have hsrc : P i=E++[u,9,x]++List.replicate q 9 := by
    simpa only [hA,List.append_assoc,List.cons_append,List.nil_append] using hp
  have hmidlen := congrArg List.length hmid
  simp only [hw t ht,List.length_append,List.length_cons,List.length_nil,
    List.length_replicate] at hmidlen
  obtain ⟨D,y,z,hA'⟩ := suffix_two A' (by omega)
  have hdst : P t=D++[y,z,oppositeBand x]++List.replicate r 9 := by
    simpa only [hA',List.append_assoc,List.cons_append,List.nil_append] using hmid
  have hform := even_triple_formula (P i) (P t) E D u 9 x y z q r i
    hsrc hdst hxn he hRun hfirst
  let a := exitCarry E (tableFrame (i%76)).lowIn
  have hE : bounded E := by
    intro v hv
    exact hfirst.1 v (by rw [hsrc]; simp [hv])
  have hu : u≤18 := hfirst.1 u (by rw [hsrc]; simp)
  have hxb : x≤18 := hfirst.1 x (by rw [hsrc]; simp)
  have ha : a≤1 := exit_bound E _ (low_in_bound i) hE
  have huc : (u+a)/10=c := by
    rw [hA,exit_append] at hAc
    exact hAc
  have h9c : (9+c)/10=c := by omega
  have h9e : (9+e)/10=e := by omega
  have h9em : (9+e)%10=9*c := by omega
  have h9cm : (9+c)%10=9*(1-c) := by omega
  change e=(x+(9+(u+a)/10)/10)/10 ∧
    z=(x+(9+(u+a)/10)/10)%10+(9+e)%10 ∧
    y=(9+(u+a)/10)%10+(u+(9+e)/10)%10 at hform
  rw [huc,h9c,h9e] at hform
  have hxc : (x+c)/10=e := hform.1.symm
  have hs := (oppositeBand_scalar x c hxb hxn hc).2.1
  rw [hxc,← hflip] at hs
  have hz : z=4+10*c := by
    calc
      z = (x+c)%10+(9+e)%10 := hform.2.1
      _ = 9*c+(x+c)%10 := by rw [h9em]; omega
      _ = oppositeBand x := hs
      _ = 4+10*c := hspecial
  have hyformula : y=9*(1-c)+(u+(1-c))%10 := by
    simpa only [h9cm,heq] using hform.2.2
  have hdst' : P t=D++[y,4+10*c,4+10*c]++List.replicate r 9 := by
    simpa only [hz,hspecial] using hdst
  have hycases := third_absorbed (P t) (P j) D y r t hdst' ho hsecond hgain
  have huchoice : u=9 ∨ u=4+10*c := by
    apply predecessor_choice u a c hu ha hc huc
    simpa only [hyformula] using hycases
  refine ⟨E,u,x,hx,hsrc,hspecial,huchoice,?_,?_⟩
  · rw [exit_append]
    exact huc
  · intro hu9
    change a=c
    rw [hu9] at huc
    omega

#print axioms even_triple_formula
#print axioms left20_three_gain_previous_symbol
end NeutralNineBoundaryClock.GainThree
