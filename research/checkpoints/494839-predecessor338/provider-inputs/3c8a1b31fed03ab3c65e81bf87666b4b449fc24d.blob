import P196.W20ScalarT240.Terminal41FourThirdAlgebra
import P196.W20ScalarT240.Terminal41PairFutureActual
import P196.W20ScalarT240.WidthFive

namespace W20ScalarT240.Terminal41FourThird
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤45) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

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

/-- Projections of the already established phase45 list; no transition
classifier or cap predicate is evaluated again. -/
private theorem phase45_seconds (q : List Nat)
    (h : q∈PrefixWindow45.triples45) : q.getD 1 0∈[5,7] := by
  simp only [PrefixWindow45.triples45,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  all_goals decide

private theorem phase45_nine_seven_thirds (q : List Nat)
    (h : q∈PrefixWindow45.triples45) (hp : q.take 2=[9,7]) :
    q.getD 2 0∈[2,3,4,6,7] := by
  simp only [PrefixWindow45.triples45,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  all_goals simp_all

/-- Both the old depth2 profile and the four new depth3 inlets refer to
the identical actual rows. Phase44 crops three source cells to two. -/
structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (a b c d : Fin 2) : Prop where
  prior : ∃ v : Fin 19, ∃ e f g h : Fin 2,
    Terminal41PairFuture.ActualProfile rows base v e f g h
  acut : a.val=highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 3
  bcut : b.val=highCarryAt (rows.getD (base+42) []) (scalarCarry (base+42)) 3
  ccut : c.val=highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 3
  dcut : d.val=highCarryAt (rows.getD (base+44) []) (scalarCarry (base+44)) 3
  cut41_two : highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 2=0
  cut43_two : highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 2=1
  a_one : a.val=1
  c_zero : c.val=0
  q41 : (rows.getD (base+41) []).take 3=[2,4,5]
  q42 : (rows.getD (base+42) []).take 3=[4,8,11]
  q43 : (rows.getD (base+43) []).take 3=[11,12,10]
  q44 : (rows.getD (base+44) []).take 3=[3,6,1]
  q45 : (rows.getD (base+45) []).take 2=[9,7]
  triples45 : (rows.getD (base+45) []).take 3∈PrefixWindow45.triples45
  third45 : (rows.getD (base+45) []).getD 2 0∈[2,3,4,6,7]

theorem caps_phase41_four_third_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+41) []).take 2=[2,4])
    (hsource : (rows.getD (base+41) []).getD 2 0∈[4,5,6]) :
    ∃ a b c d : Fin 2, ActualProfile rows base a b c d := by
  have hw3 : 3≤width :=
    Nat.le_trans (by decide : 3≤5) (caps_width_five width rows hc)
  obtain ⟨v,e,f,g,h,old⟩ :=
    Terminal41PairFuture.caps_phase41_pair_profile width rows hc base hb
  have second41 : (rows.getD (base+41) []).getD 1 0=4 :=
    take_value _ _ 2 1 (by decide) hentry
  have veq : v.val=4 := old.vval.trans second41
  have formula := Terminal41PairFuture.regular_formula v.val e.val g.val _ _ _ _ old.reduced
  have oldcuts : e.val=0 ∧ g.val=1 := by omega
  have cut41two : highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 2=0 :=
    old.acut.symm.trans oldcuts.1
  have cut43two : highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 2=1 :=
    old.ccut.symm.trans oldcuts.2
  have source_cases := hsource
  simp only [List.mem_cons,List.not_mem_nil,or_false] at source_cases
  let i : Fin 3 := ⟨(rows.getD (base+41) []).getD 2 0-4,by omega⟩
  have zi : 4+i.val=(rows.getD (base+41) []).getD 2 0 := by
    dsimp only [i]
    omega
  have ports41 := edge_ports width (base+41) _ _
    (actual_edge width rows hc _ (phase_lt base 41 hb (by decide)))
  have q41 : (rows.getD (base+41) []).take 3=row41 i := by
    have extended := take_succ_getD (rows.getD (base+41) []) 2
      (by rw [ports41.1]; omega)
    rw [hentry] at extended
    change (rows.getD (base+41) []).take 3=[2,4,(rows.getD (base+41) []).getD 2 0] at extended
    simpa only [row41,zi] using extended
  obtain ⟨a,araw,e41⟩ := caps_forward_prefix width rows hc base hb
    41 (by decide) 3 (by decide) hw3 3 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 3 := araw
  have q42 : (rows.getD (base+42) []).take 3=row42 i a := by
    change (rows.getD (base+42) []).take 3=
      (step 41 ((rows.getD (base+41) []).take 3) a.val).take 3 at e41
    rw [q41] at e41
    exact e41
  obtain ⟨b,braw,e42⟩ := caps_forward_prefix width rows hc base hb
    42 (by decide) 3 (by decide) hw3 3 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+42) []) (scalarCarry (base+42)) 3 := braw
  have q43 : (rows.getD (base+43) []).take 3=row43 i a b := by
    change (rows.getD (base+43) []).take 3=
      (step 42 ((rows.getD (base+42) []).take 3) b.val).take 3 at e42
    rw [q42] at e42
    exact e42
  obtain ⟨c,craw,e43⟩ := caps_forward_prefix width rows hc base hb
    43 (by decide) 3 (by decide) hw3 3 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 3 := craw
  have q44 : (rows.getD (base+44) []).take 3=row44 i a b c := by
    change (rows.getD (base+44) []).take 3=
      (step 43 ((rows.getD (base+43) []).take 3) c.val).take 3 at e43
    rw [q43] at e43
    exact e43
  obtain ⟨d,draw,e44⟩ := caps_forward_prefix width rows hc base hb
    44 (by decide) 3 (by decide) hw3 2 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+44) []) (scalarCarry (base+44)) 3 := draw
  have q45 : (rows.getD (base+45) []).take 2=row45 i a b c d := by
    change (rows.getD (base+45) []).take 2=
      (step 44 ((rows.getD (base+44) []).take 3) d.val).take 2 at e44
    rw [q44] at e44
    exact e44
  have ports43 := edge_ports width (base+43) _ _
    (actual_edge width rows hc _ (phase_lt base 43 hb (by decide)))
  have recurrence43 := highCarryAt_eq (rows.getD (base+43) [])
    (scalarCarry (base+43)) 2 (by rw [ports43.1]; omega)
  have value43 := take_value _ _ 3 2 (by decide) q43
  rw [cut43two,value43,←ccut] at recurrence43
  have gate43 : ((row43 i a b).getD 2 0+c.val)/10=1 := recurrence43.symm
  have triples45 := PrefixWindow45.caps_phase45_triples_of_caps width rows hc
    (base+45) (phase_lt base 45 hb (by decide))
    (by rcases hb with rfl | rfl | rfl <;> decide)
  have second45 : (rows.getD (base+45) []).getD 1 0∈[5,7] := by
    have selected := phase45_seconds _ triples45
    simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (show 1<3 from by decide)] using selected
  have value45 := take_value _ _ 2 1 (by decide) q45
  have gate45 : (row45 i a b c d).getD 1 0∈[5,7] := by
    rw [←value45]
    exact second45
  obtain ⟨ione,aone,czero,f42,f43,f44,f45⟩ := certificate i a b c d gate43 gate45
  have fixed41 : (rows.getD (base+41) []).take 3=[2,4,5] := by
    simpa only [row41,ione] using q41
  have fixed45 : (rows.getD (base+45) []).take 2=[9,7] := q45.trans f45
  have crop45 : ((rows.getD (base+45) []).take 3).take 2=[9,7] := by
    simpa only [List.take_take] using fixed45
  have third45 : (rows.getD (base+45) []).getD 2 0∈[2,3,4,6,7] := by
    have selected := phase45_nine_seven_thirds _ triples45 crop45
    simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (show 2<3 from by decide)] using selected
  refine ⟨a,b,c,d,?_⟩
  exact {
    prior := ⟨v,e,f,g,h,old⟩
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    cut41_two := cut41two
    cut43_two := cut43two
    a_one := aone
    c_zero := czero
    q41 := fixed41
    q42 := q42.trans f42
    q43 := q43.trans f43
    q44 := q44.trans f44
    q45 := fixed45
    triples45 := triples45
    third45 := third45
  }

theorem caps_phase41_four_third_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+41) []).take 2=[2,4])
    (hsource : (rows.getD (base+41) []).getD 2 0∈[4,5,6]) :
    (rows.getD (base+41) []).getD 2 0=5 ∧
    highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 3=1 ∧
    highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 3=0 ∧
    (rows.getD (base+45) []).take 2=[9,7] ∧
    (rows.getD (base+45) []).getD 2 0∈[2,3,4,6,7] := by
  obtain ⟨a,b,c,d,p⟩ := caps_phase41_four_third_profile width rows hc base hb hentry hsource
  exact ⟨take_value _ _ 3 2 (by decide) p.q41,
    p.acut.symm.trans p.a_one,p.ccut.symm.trans p.c_zero,p.q45,p.third45⟩

#print axioms caps_phase41_four_third_profile
#print axioms caps_phase41_four_third_values
end W20ScalarT240.Terminal41FourThird
