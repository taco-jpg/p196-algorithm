import P196.W20ScalarT240.Terminal33SmallExcludedAlgebra
import P196.W20ScalarT240.Terminal33PairFutureActual
import P196.W20ScalarT240.Terminal37TripleFutureActual
import P196.W20ScalarT240.Terminal25WidthBoundary

namespace W20ScalarT240.Terminal33SmallExcluded
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤37) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_succ_getD (q : List Nat) (n : Nat) (hn : n<q.length) :
    q.take (n+1)=q.take n ++ [q.getD n 0] := by
  induction q generalizing n with
  | nil => simp at hn
  | cons z zs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      exact congrArg (fun p : List Nat => z::p)
        (ih n (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn))

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem nested_gate (q : List Nat) (input i oldCut lastCut center nextValue : Nat)
    (hi : i+1<q.length)
    (hold : highCarryAt q input i=oldCut)
    (hlast : highCarryAt q input (i+2)=lastCut)
    (hcenter : q.getD i 0=center) (hnext : q.getD (i+1) 0=nextValue) :
    (center+(nextValue+lastCut)/10)/10=oldCut := by
  have first := highCarryAt_eq q input i (Nat.lt_trans (Nat.lt_succ_self i) hi)
  have second := highCarryAt_eq q input (i+1) hi
  rw [hold,hcenter] at first
  rw [hlast,hnext] at second
  rw [second] at first
  exact first.symm

theorem caps_phase33_small_cases_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ¬BadSmall
      (highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 2)
      (highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 2)
      ((rows.getD (base+33) []).getD 2 0) := by
  intro bad
  have hw := Terminal25WidthBoundary.caps_width_four width rows hc
  obtain ⟨u,v,ucut,vcut,_old,pair33,pair34,pair35,pair36⟩ :=
    Terminal33PairFuture.caps_phase33_pair_profile width rows hc base hb
  have ports33 := edge_ports width (base+33) _ _
    (actual_edge width rows hc (base+33) (phase_lt base 33 hb (by decide)))
  have ports35 := edge_ports width (base+35) _ _
    (actual_edge width rows hc (base+35) (phase_lt base 35 hb (by decide)))
  let z := (rows.getD (base+33) []).getD 2 0
  let x := (rows.getD (base+33) []).getD 3 0
  have q33three : (rows.getD (base+33) []).take 3=[10,1+4*u.val+2*v.val,z] := by
    rw [take_succ_getD _ 2
      (by rw [ports33.1]; exact Nat.lt_of_lt_of_le (by decide) hw),pair33]
    rfl
  have q33raw : (rows.getD (base+33) []).take 4=[10,1+4*u.val+2*v.val,z,x] := by
    rw [take_succ_getD _ 3
      (by rw [ports33.1]; exact Nat.lt_of_lt_of_le (by decide) hw),q33three]
    rfl
  have zb : z≤18 := ports33.2.2.1 z (List.mem_of_mem_take (by rw [q33raw]; simp))
  have xb : x≤18 := ports33.2.2.1 x (List.mem_of_mem_take (by rw [q33raw]; simp))
  let Z : Fin 19 := ⟨z,Nat.lt_succ_of_le zb⟩
  let X : Fin 19 := ⟨x,Nat.lt_succ_of_le xb⟩
  have q33 : (rows.getD (base+33) []).take 4=[10,1+4*u.val+2*v.val,Z.val,X.val] := q33raw

  obtain ⟨a,araw,e33⟩ := caps_forward_prefix width rows hc base hb
    33 (by decide) 4 (by decide) hw 4 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4 := araw
  have q34 : (rows.getD (base+34) []).take 4=row34 u v Z X a := by
    change (rows.getD (base+34) []).take 4=
      (step 33 ((rows.getD (base+33) []).take 4) a.val).take 4 at e33
    rw [q33] at e33
    exact e33
  obtain ⟨b,braw,e34⟩ := caps_forward_prefix width rows hc base hb
    34 (by decide) 4 (by decide) hw 4 (by decide)
  have q35 : (rows.getD (base+35) []).take 4=row35 u v Z X a b := by
    change (rows.getD (base+35) []).take 4=
      (step 34 ((rows.getD (base+34) []).take 4) b.val).take 4 at e34
    rw [q34] at e34
    exact e34
  obtain ⟨c,craw,e35⟩ := caps_forward_prefix width rows hc base hb
    35 (by decide) 4 (by decide) hw 4 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 4 := craw
  have q36 : (rows.getD (base+36) []).take 4=row36 u v Z X a b c := by
    change (rows.getD (base+36) []).take 4=
      (step 35 ((rows.getD (base+35) []).take 4) c.val).take 4 at e35
    rw [q35] at e35
    exact e35
  obtain ⟨d,draw,e36⟩ := caps_forward_prefix width rows hc base hb
    36 (by decide) 4 (by decide) hw 3 (by decide)
  have q37 : (rows.getD (base+37) []).take 3=row37 u v Z X a b c d := by
    change (rows.getD (base+37) []).take 3=
      (step 36 ((rows.getD (base+36) []).take 4) d.val).take 3 at e36
    rw [q36] at e36
    exact e36
  have gate33 : (Z.val+(X.val+a.val)/10)/10=u.val :=
    nested_gate (rows.getD (base+33) []) (scalarCarry (base+33)) 2 u.val a.val Z.val X.val
      (by rw [ports33.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
      ucut.symm acut.symm rfl rfl
  have gate35 : ((row35 u v Z X a b).getD 2 0+
      ((row35 u v Z X a b).getD 3 0+c.val)/10)/10=v.val :=
    nested_gate (rows.getD (base+35) []) (scalarCarry (base+35)) 2 v.val c.val _ _
      (by rw [ports35.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
      vcut.symm ccut.symm (take_value _ _ 4 2 (by decide) q35)
      (take_value _ _ 4 3 (by decide) q35)
  have small34 : (row34 u v Z X a).take 2=[1,3+9*u.val+4*v.val] := by
    rw [←q34,List.take_take]; exact pair34
  have small35 : (row35 u v Z X a b).take 2=[6,4+4*v.val] := by
    rw [←q35,List.take_take]; exact pair35
  have small36 : (row36 u v Z X a b c).take 2=[13,8+9*v.val] := by
    rw [←q36,List.take_take]; exact pair36
  obtain ⟨h,r,e,f,g,k,s,t,late⟩ :=
    Terminal37TripleFuture.caps_phase37_triple_profile width rows hc base hb
  have pair37 : (rows.getD (base+37) []).take 2=[12,11+4*h.val] := by
    have p := congrArg (List.take 2) late.q37
    simpa only [List.take_take] using p
  have small37 : (row37 u v Z X a b c d).take 2=[12,11+4*h.val] := by
    rw [←q37,List.take_take]; exact pair37
  have cover := Terminal37TripleFuture.caps_phase37_third_cover width rows hc base hb
  rw [←late.ucut,take_value _ _ 3 2 (by decide) q37] at cover
  have bad' : BadSmall u.val v.val Z.val := by
    simpa only [ucut,vcut] using bad
  exact bad_excluded u v Z X a b c d h bad'
    ⟨gate33,gate35,small34,small35,small36,small37,cover⟩

#print axioms caps_phase33_small_cases_excluded
end W20ScalarT240.Terminal33SmallExcluded
