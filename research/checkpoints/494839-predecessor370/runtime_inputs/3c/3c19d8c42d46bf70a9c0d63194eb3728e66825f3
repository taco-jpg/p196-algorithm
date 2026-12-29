import P196.W20ScalarT240.Terminal49PairFutureAlgebra
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.ActualPrefixForward
import P196.W20ScalarT240.ColumnNormalization

namespace W20ScalarT240.Terminal49PairFuture
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤53) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_head (q : List Nat) (n : Nat) (hn : 0<n) :
    headDigit (q.take n)=headDigit q := by
  cases n with
  | zero => omega
  | succ n => cases q <;> rfl

private theorem take_two (q : List Nat) (hq : 2≤q.length) :
    q.take 2=[headDigit q,q.getD 1 0] := by
  cases q with
  | nil => simp at hq
  | cons x xs =>
    cases xs with
    | nil => simp at hq
    | cons y ys => rfl

private theorem actual_heads
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    headDigit (rows.getD (base+49) [])=10 ∧
    headDigit (rows.getD (base+50) [])=0 ∧
    headDigit (rows.getD (base+51) [])=6 ∧
    headDigit (rows.getD (base+52) [])=13 ∧
    headDigit (rows.getD (base+53) [])=12 := by
  have h49 := caps_head_bulk_except45 width rows hc (base+49)
    (phase_lt base 49 hb (by decide)) (by rcases hb with rfl | rfl | rfl <;> decide)
  have h50 := caps_head_bulk_except45 width rows hc (base+50)
    (phase_lt base 50 hb (by decide)) (by rcases hb with rfl | rfl | rfl <;> decide)
  have h51 := caps_head_bulk_except45 width rows hc (base+51)
    (phase_lt base 51 hb (by decide)) (by rcases hb with rfl | rfl | rfl <;> decide)
  have h52 := caps_head_bulk_except45 width rows hc (base+52)
    (phase_lt base 52 hb (by decide)) (by rcases hb with rfl | rfl | rfl <;> decide)
  have h53 := caps_head_bulk_except45 width rows hc (base+53)
    (phase_lt base 53 hb (by decide)) (by rcases hb with rfl | rfl | rfl <;> decide)
  rcases hb with rfl | rfl | rfl <;> exact ⟨h49,h50,h51,h52,h53⟩

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (v : Fin 19) (a b c d : Fin 2) : Prop where
  vval : v.val=(rows.getD (base+49) []).getD 1 0
  acut : a.val=highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 2
  bcut : b.val=highCarryAt (rows.getD (base+50) []) (scalarCarry (base+50)) 2
  ccut : c.val=highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 2
  dcut : d.val=highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 2
  q49 : (rows.getD (base+49) []).take 2=[10,v.val]
  q50 : (rows.getD (base+50) []).take 2=row50 v a
  q51 : (rows.getD (base+51) []).take 2=row51 v a b
  q52 : (rows.getD (base+52) []).take 2=row52 v a b c
  q53 : (rows.getD (base+53) []).take 1=row53 v a b c d
  reduced : Profile v.val a.val c.val
    ((rows.getD (base+50) []).take 2) ((rows.getD (base+51) []).take 2)
    ((rows.getD (base+52) []).take 2) ((rows.getD (base+53) []).take 1)

theorem caps_phase49_pair_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ v : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base v a b c d := by
  have hw := caps_width_two width rows hc
  have heads := actual_heads width rows hc base hb
  have ports := edge_ports width (base+49) _ _
    (actual_edge width rows hc (base+49) (phase_lt base 49 hb (by decide)))
  let v := (rows.getD (base+49) []).getD 1 0
  have q49raw : (rows.getD (base+49) []).take 2=[10,v] := by
    have pair := take_two (rows.getD (base+49) []) (by rw [ports.1]; exact hw)
    simpa only [heads.1] using pair
  have vb : v≤18 := ports.2.2.1 v (List.mem_of_mem_take (by rw [q49raw]; simp))
  let V : Fin 19 := ⟨v,Nat.lt_succ_of_le vb⟩
  have q49 : (rows.getD (base+49) []).take 2=[10,V.val] := q49raw
  obtain ⟨a,araw,e49⟩ := caps_forward_prefix width rows hc base hb
    49 (by decide) 2 (by decide) hw 2 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 2 := araw
  have q50 : (rows.getD (base+50) []).take 2=row50 V a := by
    change (rows.getD (base+50) []).take 2=
      (step 49 ((rows.getD (base+49) []).take 2) a.val).take 2 at e49
    rw [q49] at e49
    exact e49
  obtain ⟨b,braw,e50⟩ := caps_forward_prefix width rows hc base hb
    50 (by decide) 2 (by decide) hw 2 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+50) []) (scalarCarry (base+50)) 2 := braw
  have q51 : (rows.getD (base+51) []).take 2=row51 V a b := by
    change (rows.getD (base+51) []).take 2=
      (step 50 ((rows.getD (base+50) []).take 2) b.val).take 2 at e50
    rw [q50] at e50
    exact e50
  obtain ⟨c,craw,e51⟩ := caps_forward_prefix width rows hc base hb
    51 (by decide) 2 (by decide) hw 2 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 2 := craw
  have q52 : (rows.getD (base+52) []).take 2=row52 V a b c := by
    change (rows.getD (base+52) []).take 2=
      (step 51 ((rows.getD (base+51) []).take 2) c.val).take 2 at e51
    rw [q51] at e51
    exact e51
  obtain ⟨d,draw,e52⟩ := caps_forward_prefix width rows hc base hb
    52 (by decide) 2 (by decide) hw 1 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 2 := draw
  have q53 : (rows.getD (base+53) []).take 1=row53 V a b c d := by
    change (rows.getD (base+53) []).take 1=
      (step 52 ((rows.getD (base+52) []).take 2) d.val).take 1 at e52
    rw [q52] at e52
    exact e52
  have eh50 := congrArg headDigit q50
  have eh51 := congrArg headDigit q51
  have eh52 := congrArg headDigit q52
  have eh53 := congrArg headDigit q53
  rw [take_head _ 2 (by decide)] at eh50 eh51 eh52
  rw [take_head _ 1 (by decide)] at eh53
  have checked := certificate V a b c d (eh50.symm.trans heads.2.1)
    (eh51.symm.trans heads.2.2.1) (eh52.symm.trans heads.2.2.2.1)
    (eh53.symm.trans heads.2.2.2.2)
  have reduced : Profile V.val a.val c.val
      ((rows.getD (base+50) []).take 2) ((rows.getD (base+51) []).take 2)
      ((rows.getD (base+52) []).take 2) ((rows.getD (base+53) []).take 1) := by
    rw [q50,q51,q52,q53]
    exact checked
  exact ⟨V,a,b,c,d,{
    vval := rfl, acut := acut, bcut := bcut, ccut := ccut, dcut := dcut,
    q49 := q49, q50 := q50, q51 := q51, q52 := q52, q53 := q53, reduced := reduced }⟩

theorem caps_phase49_second_equation
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+49) []).getD 1 0+
      5*highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 2=
      6+2*highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 2 := by
  obtain ⟨v,a,b,c,d,p⟩ := caps_phase49_pair_profile width rows hc base hb
  have eq := profile_formula v.val a.val c.val _ _ _ _ p.reduced
  simpa only [p.vval,p.acut,p.ccut] using eq

#print axioms caps_phase49_pair_profile
#print axioms caps_phase49_second_equation
end W20ScalarT240.Terminal49PairFuture
