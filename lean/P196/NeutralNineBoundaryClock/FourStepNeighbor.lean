import P196.NeutralNineBoundaryClock.NonabsorbingNeighbor
import P196.NeutralNineBoundaryClock.GainTwo

/-! Four actual edges pin the coefficient before each selected even defect.
The proof retains the same physical prefix carries and the original crop.
A possible loss of the preceding cell is ruled out by the already checked
LEFT20 charge rows, not by assuming a stationary boundary. -/
namespace NeutralNineBoundaryClock.FourStepNeighbor

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge NeutralNineLeftCharge NeutralNineTailBudget
open NonabsorbingNeighbor Agent2Exterior PaperMod11

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def PredecessorPin (x w : Nat) : Prop :=
  (x=5 ∧ (w=8 ∨ w=17)) ∨
  (x=7 ∧ (w=2 ∨ w=11)) ∨
  (x=11 ∧ (w=7 ∨ w=16)) ∨
  (x=13 ∧ (w=1 ∨ w=10))

private theorem two_moves_charge_table : ∀ i : Fin 76,
    i.val%2=0 → move i.val=1 → move (i.val+1)=1 →
    rho (i.val+2)≠2 ∧ rho (i.val+2)≠9 := by
  decide +kernel

private theorem two_moves_charge (t : Nat) (he : t%2=0)
    (hm : move t=1) (hm' : move (t+1)=1) :
    rho (t+2)≠2 ∧ rho (t+2)≠9 := by
  have h := two_moves_charge_table ⟨t%76,Nat.mod_lt _ (by decide)⟩
  have hp : (t%76)%2=0 := by omega
  simpa only [move,rho,Nat.mod_mod,Nat.mod_add_mod] using
    h hp (by simpa only [move,Nat.mod_mod] using hm)
      (by simpa only [move,Nat.mod_add_mod] using hm')

/-- Both target cells are retained. The two sums use the same actual
source coefficient z and its genuine prefix carry. -/
theorem odd_pair_formula (P P' D B : List Nat)
    (z x v y r r' t : Nat)
    (hp : P=D++[z,x]++List.replicate r 9)
    (hp' : P'=B++[v,y]++List.replicate r' 9)
    (ho : t%2=1) (hRun : r'=r+move t)
    (h : Accept (leftFrameAt t (leftCarry P t)) (P++[9,9]) (P'++[9,9])) :
    let c := leftCarry P t
    let b := exitCarry D (tableFrame (t%76)).lowIn
    y=(x+(z+b)/10)%10+(x+(1-c))%10 ∧
    v=(z+b)%10+(z+(x+(1-c))/10)%10 := by
  let l := (tableFrame (t%76)).lowIn
  let c := leftCarry P t
  let b := exitCarry D l
  let k := (x+(1-c))/10
  let v0 := (z+b)%10+(z+k)%10
  let y0 := (x+(z+b)/10)%10+(x+(1-c))%10
  let A := NeutralRunInverse.aligned D l ((z+k)/10)
  have hsrc : P=(D++[z])++[x]++List.replicate r 9 := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hp
  have hraw := odd_defect_raw P P' (D++[z]) x r t hsrc ho h
  have hsplit : NeutralRunInverse.aligned (D++[z]) l k =
      A++[v0] := by
    rw [aligned_append]
    simp [A,v0,b,NeutralRunInverse.aligned,digits,exitCarry]
  have hexit : exitCarry (D++[z]) l=(z+b)/10 := by
    rw [exit_append]
    rfl
  change targetWord t P'=
    NeutralRunInverse.aligned (D++[z]) l k++
      [(x+exitCarry (D++[z]) l)%10+(x+(1-c))%10]++
        List.replicate (r+3) 9 at hraw
  rw [hsplit,hexit] at hraw
  change targetWord t P'=(A++[v0])++[y0]++List.replicate (r+3) 9 at hraw
  have hm := move_bound t
  have hcount : r'+(3-move t)=r+3 := by omega
  have htarget : targetWord t P'=
      ((tableFrame (t%76)).targetLeft++B++[v,y])++
        List.replicate (r'+(3-move t)) 9 := by
    calc
      _ = (tableFrame (t%76)).targetLeft++
          (B++[v,y]++List.replicate r' 9)++
            List.replicate (3-move t) 9 := by
        rw [target_as_nines]
        exact congrArg (fun W : List Nat =>
          (tableFrame (t%76)).targetLeft++W++
            List.replicate (3-move t) 9) hp'
      _ = _ := by simp only [List.append_assoc,List.replicate_append_replicate]
  have heq : ((A++[v0])++[y0])++List.replicate (r+3) 9=
      ((tableFrame (t%76)).targetLeft++B++[v,y])++
        List.replicate (r+3) 9 := by
    calc
      _ = targetWord t P' := hraw.symm
      _ = _ := by rw [htarget,hcount]
  have hprefix := (List.append_left_inj (List.replicate (r+3) 9)).mp heq
  have hy : y=y0 := by simpa using (congrArg List.getLast? hprefix).symm
  have hlast : (A++[v0])++[y0]=
      ((tableFrame (t%76)).targetLeft++B++[v])++[y0] := by
    simpa only [hy,List.append_assoc,List.cons_append,List.nil_append] using hprefix
  have hpre := (List.append_left_inj [y0]).mp hlast
  have hv : v=v0 := by simpa using (congrArg List.getLast? hpre).symm
  exact ⟨hy,hv⟩

private theorem target_room (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (t r r' : Nat) (he : t%2=0) (hr : r≤18)
    (hR : r'+1=r+move t)
    (hR' : tailNines (P ((t+2)%228))=r'+move (t+1))
    (B : List Nat) (y : Nat) (hy : y=7 ∨ y=11)
    (hp : P ((t+2)%228)=B++[y]++
      List.replicate (tailNines (P ((t+2)%228))) 9) :
    tailNines (P ((t+2)%228))≤18 := by
  let j := (t+2)%228
  have hj : j<228 := Nat.mod_lt _ (by decide)
  have hbound := NonSaturation.tail_at_most_nineteen P hw hL j hj
  have hm := move_bound t
  have hm' := move_bound (t+1)
  by_cases hle : tailNines (P j)≤18
  · exact hle
  · have hn : tailNines (P j)=19 := by omega
    have hm1 : move t=1 := by change tailNines (P j)=_ at hR'; omega
    have hm2 : move (t+1)=1 := by change tailNines (P j)=_ at hR'; omega
    have hphase := two_moves_charge t he hm1 hm2
    change P j=B++[y]++List.replicate (tailNines (P j)) 9 at hp
    have hlen := congrArg List.length hp
    simp only [hw j hj,hn,List.length_append,List.length_cons,List.length_nil,
      List.length_replicate] at hlen
    have hB : B=[] := List.length_eq_zero_iff.mp (by omega)
    have hc := left20_charge_rows P hw hL j hj
    rw [hp,hB,List.nil_append,hn] at hc
    have hmod : rho j=rho (t+2) := rho_mod228 (t+2)
    rcases hy with rfl | rfl
    · have hv : alternatingSum ([7]++List.replicate 19 9)%11=9 := by decide +kernel
      rw [hv,hmod] at hc
      exact False.elim (hphase.2 hc.symm)
    · have hv : alternatingSum ([11]++List.replicate 19 9)%11=2 := by decide +kernel
      rw [hv,hmod] at hc
      exact False.elim (hphase.1 hc.symm)

/-- The accepted positive-gain predecessor theorem applies at the next
actual odd edge. It supplies an actual preceding9, including room for it. -/
private theorem special_predecessor_nine (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (hC : ∀ t, t<228 → t%2=1 →
      leftCarry (P ((t+1)%228)) ((t+1)%228)=leftCarry (P t) t)
    (t : Nat) (ht : t<228) (he : t%2=0)
    (A : List Nat) (x : Nat) (hx : x=4 ∨ x=14)
    (hp : P t=A++[x]++List.replicate (tailNines (P t)) 9) :
    ∃ E, P t=E++[9,x]++List.replicate (tailNines (P t)) 9 := by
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
  have hsame : leftCarry (P j) ((t+1)+1)=leftCarry (P (t+1)) (t+1) := by
    simpa only [j,Nat.add_assoc,leftCarry,hm2] using hC (t+1) h1 ho
  have hxn : x≠9 := by omega
  have hxb : x≤18 := by omega
  obtain ⟨A1,hp1,hRun,hFlip⟩ := even_defect_transport
    (P t) (P (t+1)) A x (tailNines (P t)) t (hw t ht) (hw (t+1) h1)
      hp hxn he hfirst hsecond.1
  obtain ⟨B,y,hy,hpy,hband⟩ := StrictBands.left20_strict_bands P hw hL hC t ht he
  have hpre := (List.append_left_inj (List.replicate (tailNines (P t)) 9)).mp
    (hp.symm.trans hpy)
  have hxy : x=y := by simpa using congrArg List.getLast? hpre
  rw [← hxy] at hband
  have hspecial : oppositeBand x=4+10*leftCarry (P (t+1)) (t+1) := by
    rcases hx with rfl | rfl <;> unfold oppositeBand <;> split <;> omega
  have hopn := (oppositeBand_scalar x 0 hxb hxn (by decide)).2.2.1
  have htr := odd_defect_transition (P (t+1)) (P j) A1
    (oppositeBand x) (tailNines (P (t+1))) (t+1)
    (hw (t+1) h1) (hw j hj) hp1 hopn ho hsecond hsame
    (NonSaturation.no_nine_row P hw hL j hj)
  dsimp only at htr
  have hgain : tailNines (P (t+1))+move (t+1)<tailNines (P j) := by
    rcases htr with h | h
    · exact h.2
    · exact False.elim (h.1 hspecial)
  obtain ⟨E,z,hz,hpz,hsp,hport⟩ :=
    GainTwo.left20_positive_gain_previous_nine P hw hL hC (t+1) h1 ho hgain
  have htback : t+1-1=t := by omega
  rw [htback] at hpz
  have hprefix := (List.append_left_inj (List.replicate (tailNines (P t)) 9)).mp
    (hp.symm.trans hpz)
  have hxz : x=z := by
    simpa using congrArg List.getLast? hprefix
  exact ⟨E,by simpa only [← hxz] using hpz⟩

private def NextDefect (x y : Nat) : Prop :=
  (x=5 ∧ y=11) ∨ (x=7 ∧ y=14) ∨ (x=11 ∧ y=4) ∨ (x=13 ∧ y=7)

private theorem selected_next (w x a z b e c y : Nat)
    (hw : w≤18) (hx : Selected x) (ha : a≤1) (hu : (z+b)/10≤1)
    (he : e=(x+(w+a)/10)/10) (hflip : c=1-e)
    (hy : y=(oppositeBand x+(z+b)/10)%10+(oppositeBand x+(1-c))%10)
    (hband : (c=0 ∧ 4≤y ∧ y≤7) ∨ (c=1 ∧ 11≤y ∧ y≤14)) :
    NextDefect x y := by
  have hd : (w+a)/10≤1 := by omega
  rcases hx with rfl | rfl | rfl | rfl
  · have he0 : e=0 := by omega
    have hc1 : c=1 := by omega
    subst c
    simp only [oppositeBand,if_pos (by decide : 5<9)] at hy
    exact Or.inl ⟨rfl,by omega⟩
  · have he0 : e=0 := by omega
    have hc1 : c=1 := by omega
    subst c
    simp only [oppositeBand,if_pos (by decide : 7<9)] at hy
    exact Or.inr (Or.inl ⟨rfl,by omega⟩)
  · have he1 : e=1 := by omega
    have hc0 : c=0 := by omega
    subst c
    simp only [oppositeBand,if_neg (by decide : ¬11<9)] at hy
    exact Or.inr (Or.inr (Or.inl ⟨rfl,by omega⟩))
  · have he1 : e=1 := by omega
    have hc0 : c=0 := by omega
    subst c
    simp only [oppositeBand,if_neg (by decide : ¬13<9)] at hy
    exact Or.inr (Or.inr (Or.inr ⟨rfl,by omega⟩))

private def NextNeighbor (x v : Nat) : Prop :=
  (x=5 ∧ PredecessorRange 11 v) ∨ (x=7 ∧ v=9) ∨
  (x=11 ∧ v=9) ∨ (x=13 ∧ PredecessorRange 7 v)

private theorem pin_scalar (w x a z b e c y v : Nat)
    (hw : w≤18) (hx : Selected x) (ha : a≤1) (hb : b≤1)
    (hzB : z≤18) (hu : (z+b)/10≤1)
    (he : e=(x+(w+a)/10)/10) (hflip : c=1-e)
    (hz : z=(x+(w+a)/10)%10+(w+e)%10)
    (hy : y=(oppositeBand x+(z+b)/10)%10+(oppositeBand x+(1-c))%10)
    (hv : v=(z+b)%10+(z+(oppositeBand x+(1-c))/10)%10)
    (hnext : NextDefect x y) (hneighbor : NextNeighbor x v) :
    PredecessorPin x w := by
  have hd : (w+a)/10≤1 := by omega
  have hd01 : (w+a)/10=0 ∨ (w+a)/10=1 := by omega
  rcases hx with rfl | rfl | rfl | rfl
  · have he0 : e=0 := by omega
    have hc1 : c=1 := by omega
    subst e
    subst c
    simp only [oppositeBand,if_pos (by decide : 5<9)] at hy hv
    have hy11 : y=11 := by rcases hnext with h | h | h | h <;> omega
    have hvR : (7≤v ∧ v≤8) ∨ 16≤v := by
      rcases hneighbor with h | h | h | h
      · rcases h.2 with h | h | h | h <;> omega
      all_goals omega
    have hz13 : z=13 := by omega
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
    simp only [oppositeBand,if_pos (by decide : 7<9)] at hy hv
    have hy14 : y=14 := by rcases hnext with h | h | h | h <;> omega
    have hv9 : v=9 := by rcases hneighbor with h | h | h | h <;> omega
    have hz9 : z=9 := by omega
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
    simp only [oppositeBand,if_neg (by decide : ¬11<9)] at hy hv
    have hy4 : y=4 := by rcases hnext with h | h | h | h <;> omega
    have hv9 : v=9 := by rcases hneighbor with h | h | h | h <;> omega
    have hz9 : z=9 := by omega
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
    simp only [oppositeBand,if_neg (by decide : ¬13<9)] at hy hv
    have hy7 : y=7 := by rcases hnext with h | h | h | h <;> omega
    have hvR : v≤2 ∨ (10≤v ∧ v≤11) := by
      rcases hneighbor with h | h | h | h
      · omega
      · omega
      · omega
      · rcases h.2 with h | h | h | h <;> omega
    have hz5 : z=5 := by omega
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


/-- Only the preceding coefficient at the next even row is extracted here.
All premises are those already established for that same physical row. -/
private theorem next_neighbor (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (hC : ∀ t, t<228 → t%2=1 →
      leftCarry (P ((t+1)%228)) ((t+1)%228)=leftCarry (P t) t)
    (t r r' x y : Nat) (he : t%2=0) (hr : r≤18)
    (hR : r'+1=r+move t)
    (hRNext : tailNines (P ((t+2)%228))=r'+move (t+1))
    (B : List Nat)
    (hout : P ((t+2)%228)=B++[y]++
      List.replicate (tailNines (P ((t+2)%228))) 9)
    (hnext : NextDefect x y) :
    ∃ B2 v, P ((t+2)%228)=B2++[v,y]++
      List.replicate (tailNines (P ((t+2)%228))) 9 ∧ NextNeighbor x v := by
  let j := (t+2)%228
  have hj : j<228 := Nat.mod_lt _ (by decide)
  have hej : j%2=0 := by
    dsimp [j]
    rw [Nat.mod_mod_of_dvd (t+2) (by decide : 2∣228)]
    omega
  change P j=B++[y]++List.replicate (tailNines (P j)) 9 at hout
  change ∃ B2 v, P j=B2++[v,y]++List.replicate (tailNines (P j)) 9 ∧
    NextNeighbor x v
  rcases hnext with ⟨hx5,hy11⟩ | ⟨hx7,hy14⟩ | ⟨hx11,hy4⟩ | ⟨hx13,hy7⟩
  · have hroom := target_room P hw hL t r (r') he hr
      hR hRNext B y (Or.inr hy11) hout
    change tailNines (P j)≤18 at hroom
    have hlen := congrArg List.length hout
    simp only [hw j hj,List.length_append,List.length_cons,List.length_nil,
      List.length_replicate] at hlen
    obtain ⟨B2,v,hB⟩ : ∃ B2 v, B=B2++[v] := by
      cases hrev : B.reverse with
      | nil =>
          have hn : B=[] := by simpa using congrArg List.reverse hrev
          simp only [hn,List.length_nil] at hlen
          omega
      | cons v R =>
          exact ⟨R.reverse,v,by
            simpa only [List.reverse_reverse,List.reverse_cons] using
              (congrArg List.reverse hrev)⟩
    have hpair2 : P j=B2++[v,y]++List.replicate (tailNines (P j)) 9 := by
      simpa only [hB,List.append_assoc,List.cons_append,List.nil_append] using hout
    have hrange := left20_nonabsorbing_predecessor P hw hL hC j hj hej B2 v y
      (tailNines (P j)) hpair2 (by rw [hy11]; exact Or.inr (Or.inr (Or.inl rfl)))
    exact ⟨B2,v,hpair2,Or.inl ⟨hx5,by simpa only [hy11] using hrange.2⟩⟩
  · obtain ⟨B2,hpB⟩ := special_predecessor_nine P hw hL hC j hj hej B y
      (Or.inr hy14) hout
    exact ⟨B2,9,hpB,Or.inr (Or.inl ⟨hx7,rfl⟩)⟩
  · obtain ⟨B2,hpB⟩ := special_predecessor_nine P hw hL hC j hj hej B y
      (Or.inl hy4) hout
    exact ⟨B2,9,hpB,Or.inr (Or.inr (Or.inl ⟨hx11,rfl⟩))⟩
  · have hroom := target_room P hw hL t r (r') he hr
      hR hRNext B y (Or.inl hy7) hout
    change tailNines (P j)≤18 at hroom
    have hlen := congrArg List.length hout
    simp only [hw j hj,List.length_append,List.length_cons,List.length_nil,
      List.length_replicate] at hlen
    obtain ⟨B2,v,hB⟩ : ∃ B2 v, B=B2++[v] := by
      cases hrev : B.reverse with
      | nil =>
          have hn : B=[] := by simpa using congrArg List.reverse hrev
          simp only [hn,List.length_nil] at hlen
          omega
      | cons v R =>
          exact ⟨R.reverse,v,by
            simpa only [List.reverse_reverse,List.reverse_cons] using
              (congrArg List.reverse hrev)⟩
    have hpair2 : P j=B2++[v,y]++List.replicate (tailNines (P j)) 9 := by
      simpa only [hB,List.append_assoc,List.cons_append,List.nil_append] using hout
    have hrange := left20_nonabsorbing_predecessor P hw hL hC j hj hej B2 v y
      (tailNines (P j)) hpair2 (by rw [hy7]; exact Or.inr (Or.inl rfl))
    exact ⟨B2,v,hpair2,Or.inr (Or.inr (Or.inr
      ⟨hx13,by simpa only [hy7] using hrange.2⟩))⟩


/-- Four actual edges pin the preceding coefficient. All228 rows remain
independent; at226 the middle row is0 and the following odd edge is1. -/
theorem left20_four_edge_predecessor (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (hC : ∀ t, t<228 → t%2=1 →
      leftCarry (P ((t+1)%228)) ((t+1)%228)=leftCarry (P t) t)
    (t : Nat) (ht : t<228) (he : t%2=0)
    (E : List Nat) (w x r : Nat)
    (hp : P t=E++[w,x]++List.replicate r 9) (hx : Selected x) :
    PredecessorPin x w := by
  have hxn : x≠9 := by rcases hx with rfl | rfl | rfl | rfl <;> decide
  have hxb : x≤18 := by rcases hx with rfl | rfl | rfl | rfl <;> decide
  have h1 : t+1<228 := by omega
  have hm1 : (t+1)%228=t+1 := Nat.mod_eq_of_lt h1
  let j := (t+2)%228
  have hj : j<228 := Nat.mod_lt _ (by decide)
  have ho : (t+1)%2=1 := by omega
  have hm2 : ((t+2)%228)%76=(t+2)%76 :=
    Nat.mod_mod_of_dvd (t+2) (by decide : 76∣228)
  have hej : j%2=0 := by
    dsimp [j]
    rw [Nat.mod_mod_of_dvd (t+2) (by decide : 2∣228)]
    omega
  have hfirst : Accept (leftFrameAt t (leftCarry (P t) t))
      (P t++[9,9]) (P (t+1)++[9,9]) := by
    simpa only [hm1] using hL t ht
  have hsecond : Accept (leftFrameAt (t+1) (leftCarry (P (t+1)) (t+1)))
      (P (t+1)++[9,9]) (P j++[9,9]) := by
    simpa only [j,Nat.add_assoc] using hL (t+1) h1
  have hsame : leftCarry (P j) ((t+1)+1)=leftCarry (P (t+1)) (t+1) := by
    simpa only [j,Nat.add_assoc,leftCarry,hm2] using hC (t+1) h1 ho
  have hps : P t=(E++[w])++[x]++List.replicate r 9 := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hp
  obtain ⟨A1,hp1,hRun,hFlip⟩ := even_defect_transport
    (P t) (P (t+1)) (E++[w]) x r t (hw t ht) (hw (t+1) h1)
      hps hxn he hfirst hsecond.1
  have hlen0 := congrArg List.length hp
  simp only [hw t ht,List.length_append,List.length_cons,List.length_nil,
    List.length_replicate] at hlen0
  have hr : r≤18 := by omega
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
  have hzB : z≤18 := hsecond.1 z (by rw [hpair]; simp)
  have ha : a≤1 := exit_bound E _ (low_in_bound t) hE
  have hb : b≤1 := exit_bound D _ (low_in_bound (t+1)) hD
  have hc : c≤1 := exit_bound (P (t+1)++[9,9]) _ (low_in_bound (t+1)) hsecond.1
  have hother : oppositeBand x≠4+10*c := by
    rcases hx with rfl | rfl | rfl | rfl <;> unfold oppositeBand <;> split <;> omega
  have hopn := (oppositeBand_scalar x 0 hxb hxn (by decide)).2.2.1
  have hpodd : P (t+1)=(D++[z])++[oppositeBand x]++
      List.replicate (tailNines (P (t+1))) 9 := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hpair
  have htr := odd_defect_transition (P (t+1)) (P j) (D++[z])
    (oppositeBand x) (tailNines (P (t+1))) (t+1)
    (hw (t+1) h1) (hw j hj) hpodd hopn ho hsecond hsame
    (NonSaturation.no_nine_row P hw hL j hj)
  dsimp only at htr
  rcases htr with hbad | ⟨hnot,hRt,hu,hquot,hy,B,hout⟩
  · exact False.elim (hother hbad.1)
  · have hin : exitCarry (D++[z]) (tableFrame ((t+1)%76)).lowIn=(z+b)/10 := by
      rw [exit_append]
      rfl
    rw [hin] at hu hquot hy hout
    let y := (oppositeBand x+(z+b)/10)%10+(oppositeBand x+(1-c))%10
    change P j=B++[y]++List.replicate (tailNines (P j)) 9 at hout
    obtain ⟨A2,y2,hn2,hp2,hband⟩ := StrictBands.left20_strict_bands P hw hL hC j hj hej
    have hprefix := (List.append_left_inj (List.replicate (tailNines (P j)) 9)).mp
      (hout.symm.trans hp2)
    have hy2 : y=y2 := by simpa using congrArg List.getLast? hprefix
    have hcj : leftCarry (P j) j=c := by
      simpa only [j,Nat.add_assoc] using hC (t+1) h1 ho
    rw [hcj,← hy2] at hband
    change e=(x+(w+a)/10)/10 ∧ z=(x+(w+a)/10)%10+(w+e)%10 at hformula
    have hflip : c=1-e := hFlip
    have hnext := selected_next w x a z b e c y hwB hx ha hu
      hformula.1 hflip rfl hband
    obtain ⟨B2,v,hpair2,hneighbor⟩ := next_neighbor P hw hL hC t r
      (tailNines (P (t+1))) x y he hr hRun hRt B hout hnext
    have hodd := odd_pair_formula (P (t+1)) (P j) D B2 z (oppositeBand x) v y
      (tailNines (P (t+1))) (tailNines (P j)) (t+1) hpair hpair2 ho hRt hsecond
    exact pin_scalar w x a z b e c y v hwB hx ha hb hzB hu
      hformula.1 hflip hformula.2 rfl hodd.2 hnext hneighbor

#print axioms odd_pair_formula
#print axioms left20_four_edge_predecessor
end NeutralNineBoundaryClock.FourStepNeighbor
