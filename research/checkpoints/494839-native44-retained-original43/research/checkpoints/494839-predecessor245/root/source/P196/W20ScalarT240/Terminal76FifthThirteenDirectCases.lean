import P196.W20ScalarT240.Terminal76FifthThirteenDirect
import P196.W20ScalarT240.Terminal77FourFifthFourExclusion
import P196.W20ScalarT240.Terminal77FourFifthFiveExclusionActual

/-! Actual remaining zero and one/ten cases for the direct D13 cover. -/
namespace W20ScalarT240.Terminal76FifthThirteenDirect
open ColumnNormalization ExceptionalPrefix ActualPrefixForward LatePrefixTransport
open Terminal76Boundary Terminal76FifthFourZero
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_succ_getD (q : List Nat) (n : Nat) (hn : n<q.length) :
    q.take (n+1)=q.take n++[q.getD n 0] := by
  induction q generalizing n with
  | nil => simp at hn
  | cons x q ih =>
      cases n with
      | zero => rfl
      | succ n =>
          have hn' : n<q.length := by
            simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn
          change x :: q.take (n+1)=x :: (q.take n++[q.getD n 0])
          exact congrArg (List.cons x) (ih n hn')

private theorem zero_t (a : Nat) (ha : a≤1) :
    (0+1)%10+3+(0+a)/10=4 := by omega

private theorem zero_u (b : Nat) (hb : b≤1) :
    4%10+(4+b)%10=8+b := by omega

private theorem low_sixth_bound (z a : Nat) (hz : z≤18) (ha : a≤1) :
    z%10+(z+a)/10≤10 := by
  have hq : (z+a)/10≤1 := by omega
  have hr := Nat.mod_lt z (by decide : 0<10)
  omega

private theorem low_sixth_cases (y d : Nat) (hy : y≤10) (hd : d≤1)
    (h : 1=(y+d)/10) : y=9 ∨ y=10 := by omega

private theorem one_ten_t (w a : Nat) (hw : w=1 ∨ w=10) (ha : a≤1) :
    (w+1)%10+3+(w+a)/10=5 := by
  rcases hw with rfl | rfl <;> omega

theorem caps_phase76_1204130_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (hentry : (rows.getD (base+76) []).take 6=[1,2,0,4,13,0]) : False := by
  obtain ⟨a,b,c,e,t,u,v,ea,eb,ec,ee,ab,bb,cb,ebd,
    wb,tb,ub,vb,et,qt,eu,ev,qv,q77,q78,q79,qnext⟩ :=
    caps_phase76_120413_late_profile width rows hc base hb (by omega) 0 hentry
  have tt : t=4 := et.trans (zero_t a ab)
  have uu : u=8+b := by
    rw [tt] at eu
    exact eu.trans (zero_u b bb)
  have vv : v=(9+b)%10+6+(8+b+c)/10 := by
    simpa only [uu,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ev
  have b1 : b=1 := by
    rw [vv] at qv
    exact zero_return_gate b c e bb cb ebd qv.symm
  have cut77 : highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 5=1 :=
    eb.symm.trans b1
  let z := (rows.getD (base+76) []).getD 6 0
  let k := highCarryAt (rows.getD (base+76) []) (scalarCarry (base+76)) 7
  let d := highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 6
  let y := z%10+(z+k)/10
  have len76 := (caps_head_data width rows hc (base+76) (by omega)).source_length
  have entry7 : (rows.getD (base+76) []).take 7=[1,2,0,4,13,0,z] := by
    have h := take_succ_getD (rows.getD (base+76) []) 6 (by omega)
    rw [hentry] at h
    exact h
  have edge76 := caps_late_partial_edge width rows hc base hb
    76 (by decide) (by decide) 7 (by decide) hw
  have f76 := partial_edge_forward 76 _ _ k edge76
  have source76 := edge76
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at source76
  rcases source76 with ⟨⟨⟨⟨⟨⟨_,_⟩,hsrc⟩,_⟩,_⟩,_⟩,_⟩
  have zb : z≤18 := by
    have hm : z∈(rows.getD (base+76) []).take 7 := by rw [entry7]; simp
    exact of_decide_eq_true (List.all_eq_true.mp hsrc z hm)
  have q77six : (rows.getD (base+77) []).take 6=[3,2,4,8,4,y] := by
    have h := f76.2
    change (rows.getD (base+77) []).take 6=
      step 76 ((rows.getD (base+76) []).take 7) k at h
    rw [entry7,thirteen_zero_seventh_step76 z k zb f76.1] at h
    exact h
  have edge77 := caps_late_partial_edge width rows hc base hb
    77 (by decide) (by decide) 6 (by decide) (by omega)
  have db : d≤1 := (partial_edge_forward 77 _ _ d edge77).1
  have col : (rows.getD (base+77) []).getD 5 0=y := by
    have h : ((rows.getD (base+77) []).take 6).getD 5 0=y :=
      congrArg (fun q : List Nat => q.getD 5 0) q77six
    rw [take_getD _ 6 5 (by decide)] at h
    exact h
  have len77 := (caps_head_data width rows hc (base+77) (by omega)).source_length
  have rec77 : 1=(y+d)/10 := by
    have h := highCarryAt_eq (rows.getD (base+77) []) (scalarCarry (base+77)) 5 (by omega)
    change highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 5=
      ((rows.getD (base+77) []).getD 5 0+d)/10 at h
    rw [cut77,col] at h
    exact h
  have yb : y≤10 := low_sixth_bound z k zb f76.1
  rcases low_sixth_cases y d yb db rec77 with hy | hy
  · rw [hy] at q77six
    exact Terminal77FourFifthFourExclusion.caps_phase77_32484_high_sixth_false
      width rows hc base hb (by omega) 0 (by decide) q77six cut77
  · rw [hy] at q77six
    exact Terminal77FourFifthFourExclusion.caps_phase77_32484_high_sixth_false
      width rows hc base hb (by omega) 1 (by decide) q77six cut77

theorem caps_phase76_120413_one_ten_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (w : Nat) (hwcase : w=1 ∨ w=10)
    (hentry : (rows.getD (base+76) []).take 6=[1,2,0,4,13,w]) : False := by
  obtain ⟨a,b,c,e,t,u,v,ea,eb,ec,ee,ab,bb,cb,ebd,
    wb,tb,ub,vb,et,qt,eu,ev,qv,q77,q78,q79,qnext⟩ :=
    caps_phase76_120413_late_profile width rows hc base hb hw w hentry
  have tt : t=5 := et.trans (one_ten_t w a hwcase ab)
  rw [tt] at q77
  exact Terminal77FourFifthFiveExclusionActual.caps_phase77_32485_excluded
    width rows hc base hb (by omega) q77

#print axioms caps_phase76_1204130_excluded
#print axioms caps_phase76_120413_one_ten_excluded
end W20ScalarT240.Terminal76FifthThirteenDirect
