import P196.W20ScalarT240.Terminal76FifthThirteenDirectAlgebra
import P196.W20ScalarT240.Terminal77FourEightDirect
import P196.W20ScalarT240.LatePrefixBoundary
import P196.W20ScalarT240.LatePrefixTransport
import P196.W20ScalarT240.ColumnNormalization

/-! Direct same-row arbitrary-sixth cover for phase76 prefix120413. -/
namespace W20ScalarT240.Terminal76FifthThirteenDirect
open ColumnNormalization ExceptionalPrefix ActualPrefixForward LatePrefixTransport
open Terminal76Boundary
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

theorem caps_phase76_120413_late_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (w : Nat)
    (hentry : (rows.getD (base+76) []).take 6=[1,2,0,4,13,w]) :
    ∃ a b c e t u v : Nat,
      a=highCarryAt (rows.getD (base+76) []) (scalarCarry (base+76)) 6 ∧
      b=highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 5 ∧
      c=highCarryAt (rows.getD (base+78) []) (scalarCarry (base+78)) 5 ∧
      e=highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 5 ∧
      a≤1 ∧ b≤1 ∧ c≤1 ∧ e≤1 ∧
      w≤18 ∧ t≤18 ∧ u≤18 ∧ v≤18 ∧
      t=(w+1)%10+3+(w+a)/10 ∧ (t+b)/10=0 ∧
      u=t%10+(t+b)%10 ∧ v=(u+1)%10+6+(u+c)/10 ∧ (v+e)/10=0 ∧
      (rows.getD (base+77) []).take 5=[3,2,4,8,t] ∧
      (rows.getD (base+78) []).take 5=[7,4,8,16,u] ∧
      (rows.getD (base+79) []).take 5=[8,11,12,15,v] ∧
      (rows.getD ((base+80)%240) []).take 5=step 79 [8,11,12,15,v] e := by
  let a := highCarryAt (rows.getD (base+76) []) (scalarCarry (base+76)) 6
  let b := highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 5
  let c := highCarryAt (rows.getD (base+78) []) (scalarCarry (base+78)) 5
  let e := highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 5
  let t := (w+1)%10+3+(w+a)/10
  let u := t%10+(t+b)%10
  let v := (u+1)%10+6+(u+c)/10
  have edge76 := caps_late_partial_edge width rows hc base hb
    76 (by decide) (by decide) 6 (by decide) hw
  have source76 := edge76
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at source76
  rcases source76 with ⟨⟨⟨⟨⟨⟨_,_⟩,hsrc⟩,_⟩,_⟩,_⟩,_⟩
  have wb : w≤18 := by
    have hm : w∈(rows.getD (base+76) []).take 6 := by rw [hentry]; simp
    exact of_decide_eq_true (List.all_eq_true.mp hsrc w hm)
  have f76 := partial_edge_forward 76 _ _ a edge76
  have q77 : (rows.getD (base+77) []).take 5=[3,2,4,8,t] := by
    have h := f76.2
    change (rows.getD (base+77) []).take 5=
      step 76 ((rows.getD (base+76) []).take 6) a at h
    rw [hentry,thirteen_step76_general w a wb f76.1] at h
    exact h
  have entry77 : (rows.getD (base+77) []).take 4=[3,2,4,8] := by
    have h := congrArg (fun q : List Nat => q.take 4) q77
    simpa only [List.take_take] using h
  have cuts := Terminal77FourEightDirect.caps_phase77_3248_direct_cuts
    width rows hc base hb (by omega) entry77
  have fifth77 : (rows.getD (base+77) []).getD 4 0=t := by
    have h : ((rows.getD (base+77) []).take 5).getD 4 0=t :=
      congrArg (fun q : List Nat => q.getD 4 0) q77
    rw [take_getD _ 5 4 (by decide)] at h
    exact h
  have len77 := (caps_head_data width rows hc (base+77) (by omega)).source_length
  have qt : (t+b)/10=0 := by
    have h := highCarryAt_eq (rows.getD (base+77) [])
      (scalarCarry (base+77)) 4 (by omega)
    change highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 4=
      ((rows.getD (base+77) []).getD 4 0+b)/10 at h
    rw [fifth77] at h
    exact h.symm.trans cuts.1
  have edge77 := caps_late_partial_edge width rows hc base hb
    77 (by decide) (by decide) 5 (by decide) (by omega)
  have f77 := partial_edge_forward 77 _ _ b edge77
  have tb : t≤18 := by
    have ab := f76.1
    have q : (w+a)/10≤1 := by omega
    have r := Nat.mod_lt (w+1) (by decide : 0<10)
    dsimp only [t]
    omega
  have ub : u≤18 := by
    have r0 := Nat.mod_lt t (by decide : 0<10)
    have r1 := Nat.mod_lt (t+b) (by decide : 0<10)
    dsimp only [u]
    omega
  have q78 : (rows.getD (base+78) []).take 5=[7,4,8,16,u] := by
    have h := f77.2
    change (rows.getD (base+78) []).take 5=
      step 77 ((rows.getD (base+77) []).take 5) b at h
    rw [q77,thirteen_step77_general t b f77.1 qt] at h
    exact h
  have edge78 := caps_late_partial_edge width rows hc base hb
    78 (by decide) (by decide) 5 (by decide) (by omega)
  have f78 := partial_edge_forward 78 _ _ c edge78
  have q79 : (rows.getD (base+79) []).take 5=[8,11,12,15,v] := by
    have h := f78.2
    change (rows.getD (base+79) []).take 5=
      step 78 ((rows.getD (base+78) []).take 5) c at h
    rw [q78,thirteen_step78_general u c ub f78.1] at h
    exact h
  have fifth79 : (rows.getD (base+79) []).getD 4 0=v := by
    have h : ((rows.getD (base+79) []).take 5).getD 4 0=v :=
      congrArg (fun q : List Nat => q.getD 4 0) q79
    rw [take_getD _ 5 4 (by decide)] at h
    exact h
  have edge79 := LatePrefixBoundary.caps_phase79_partial_edge
    width rows hc base hb 5 (by decide) (by omega)
  have eb := (partial_edge_forward 79 _ _ e edge79).1
  have len79 := (caps_head_data width rows hc (base+79) (by omega)).source_length
  have qv : (v+e)/10=0 := by
    have h := highCarryAt_eq (rows.getD (base+79) [])
      (scalarCarry (base+79)) 4 (by omega)
    change highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 4=
      ((rows.getD (base+79) []).getD 4 0+e)/10 at h
    rw [fifth79] at h
    exact h.symm.trans cuts.2.1
  have vb : v≤18 := by
    have r := Nat.mod_lt (u+1) (by decide : 0<10)
    have q : (u+c)/10≤1 := by
      have cb := f78.1
      omega
    dsimp only [v]
    omega
  have qnext : (rows.getD ((base+80)%240) []).take 5=
      step 79 [8,11,12,15,v] e := by
    have h := (partial_edge_forward 79 _ _ e edge79).2
    change (rows.getD ((base+80)%240) []).take 5=
      step 79 ((rows.getD (base+79) []).take 5) e at h
    rw [q79] at h
    exact h
  exact ⟨a,b,c,e,t,u,v,rfl,rfl,rfl,rfl,
    f76.1,f77.1,f78.1,eb,wb,tb,ub,vb,rfl,qt,rfl,rfl,qv,q77,q78,q79,qnext⟩

theorem caps_phase76_120413_sixth_literal
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (w : Nat)
    (hentry : (rows.getD (base+76) []).take 6=[1,2,0,4,13,w]) :
    w=0 ∨ w=1 ∨ w=9 ∨ w=10 := by
  obtain ⟨a,b,c,e,t,u,v,_eqA,_eqB,_eqC,_eqE,ab,bb,cb,eb,
    wb,_tb,_ub,_vb,et,qt,eu,ev,qv,_q77,_q78,_q79,_qnext⟩ :=
    caps_phase76_120413_late_profile width rows hc base hb hw w hentry
  exact thirteen_direct_cover w a b c e t u v wb ab bb cb eb et qt eu ev qv

theorem caps_phase76_120413_sixth_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (hentry : (rows.getD (base+76) []).take 5=[1,2,0,4,13]) :
    (rows.getD (base+76) []).getD 5 0=0 ∨
    (rows.getD (base+76) []).getD 5 0=1 ∨
    (rows.getD (base+76) []).getD 5 0=9 ∨
    (rows.getD (base+76) []).getD 5 0=10 := by
  have len := (caps_head_data width rows hc (base+76) (by omega)).source_length
  have entry6 : (rows.getD (base+76) []).take 6=
      [1,2,0,4,13,(rows.getD (base+76) []).getD 5 0] := by
    have h := take_succ_getD (rows.getD (base+76) []) 5 (by omega)
    rw [hentry] at h
    exact h
  exact caps_phase76_120413_sixth_literal width rows hc base hb hw
    ((rows.getD (base+76) []).getD 5 0) entry6

#print axioms caps_phase76_120413_late_profile
#print axioms caps_phase76_120413_sixth_literal
#print axioms caps_phase76_120413_sixth_cover
end W20ScalarT240.Terminal76FifthThirteenDirect
