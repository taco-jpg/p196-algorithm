import P196.W20ScalarT240.Terminal13SevenTenIncomingAlgebra
import P196.W20ScalarT240.Terminal13SevenSixthResidual

namespace W20ScalarT240.Terminal13SevenTenIncoming
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤25) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [take_getD q n i hi] using value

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

structure SevenProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (k j i : Fin 2) (p q : Fin 19) (b c : Fin 2) : Prop where
  width_seven : 7≤width
  pval : p.val=(rows.getD (base+12) []).getD 5 0
  qval : q.val=(rows.getD (base+12) []).getD 6 0
  bcut : b.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 6
  ccut : c.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 7
  pcase : p.val=4 ∨ p.val=13
  qcase : q.val=6+9*b.val
  q12 : (rows.getD (base+12) []).take 7=
    Terminal13SevenSixthResidual.source7 k j i p.val q.val
  q13 : (rows.getD (base+13) []).take 6=
    Terminal13SevenSixthResidual.image6 k j i p.val q.val c.val
  input_sixth : (rows.getD (base+13) []).getD 5 0=10
  cut6 : b.val=(q.val+c.val)/10

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (k j i : Fin 2) (p q r y : Fin 19) (b c d : Fin 2) : Prop where
  prior : SevenProfile width rows base k j i p q b c
  width_eight : 8≤width
  rval : r.val=(rows.getD (base+12) []).getD 7 0
  yval : y.val=(rows.getD (base+13) []).getD 6 0
  dcut : d.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 8
  q12 : (rows.getD (base+12) []).take 8=source8 k j i p.val q.val r.val
  q13 : (rows.getD (base+13) []).take 7=image7 k j i p.val q.val r.val d.val
  cut7 : c.val=(r.val+d.val)/10
  source_bounds : 5≤y.val ∧ y.val≤16

theorem caps_low11_phase13_seven_ten_source_seven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10) :
    ∃ j i : Fin 2, ∃ p q : Fin 19, ∃ b c : Fin 2,
      SevenProfile width rows base k11 j i p q b c := by
  have hw : 7≤width :=
    Terminal13SevenSixthResidual.caps_low11_phase13_seven_width_seven
      width rows hc base hb k11 hentry hfifth
  obtain ⟨j,i,p,b,q12six,pval,bcut,pcase⟩ :=
    Terminal13SevenSixthResidual.caps_low11_phase13_seven_incoming
      width rows hc base hb k11 hentry hfifth
  have ports12 := edge_ports width (base+12) _ _
    (actual_edge width rows hc (base+12) (phase_lt base 12 hb (by decide)))
  let q0 := (rows.getD (base+12) []).getD 6 0
  have q12seven0 : (rows.getD (base+12) []).take 7=
      Terminal13SevenSixthResidual.source7 k11 j i p.val q0 := by
    rw [take_succ_getD _ 6 (by rw [ports12.1]; omega),q12six]
    rfl
  have qb : q0≤18 := ports12.2.2.1 q0
    (List.mem_of_mem_take (by rw [q12seven0]; simp [Terminal13SevenSixthResidual.source7]))
  let q : Fin 19 := ⟨q0,Nat.lt_succ_of_le qb⟩
  have qval : q.val=(rows.getD (base+12) []).getD 6 0 := rfl
  have q12seven : (rows.getD (base+12) []).take 7=
      Terminal13SevenSixthResidual.source7 k11 j i p.val q.val := q12seven0
  obtain ⟨c,ca,edge12⟩ := caps_forward_prefix width rows hc base hb
    12 (by decide) 7 (by decide) hw 6 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+12) [])
      (scalarCarry (base+12)) 7 := ca
  have q13 : (rows.getD (base+13) []).take 6=
      Terminal13SevenSixthResidual.image6 k11 j i p.val q.val c.val := by
    change (rows.getD (base+13) []).take 6=
      (step 12 ((rows.getD (base+12) []).take 7) c.val).take 6 at edge12
    simpa only [q12seven,Terminal13SevenSixthResidual.image6] using edge12
  have rec12 := highCarryAt_eq (rows.getD (base+12) [])
    (scalarCarry (base+12)) 6 (by rw [ports12.1]; omega)
  have inner : highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 6=
      (q.val+c.val)/10 := by
    simpa only [←qval,←ccut] using rec12
  have cut6 : b.val=(q.val+c.val)/10 := bcut.trans inner
  have value : (Terminal13SevenSixthResidual.image6 k11 j i p.val q.val c.val).getD 5 0=10 :=
    (take_value _ _ 6 5 (by decide) q13).symm.trans hsixth
  rw [Terminal13SevenSixthResidual.image6_value,←cut6] at value
  have qcase := sixth10_seventh_source p.val q.val i.val b.val c.val
    (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ q.isLt)
    (Nat.le_of_lt_succ b.isLt) (Nat.le_of_lt_succ c.isLt)
    pcase cut6 value
  exact ⟨j,i,p,q,b,c,hw,pval,qval,bcut,ccut,pcase,qcase,q12seven,q13,hsixth,cut6⟩

private theorem scalar_twelve_ne_six_fifteen (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    scalar (base+12)≠6 ∧ scalar (base+12)≠15 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem profile_width_eight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (k j i : Fin 2) (p q : Fin 19) (b c : Fin 2)
    (prior : SevenProfile width rows base k j i p q b c) : 8≤width := by
  by_cases hw : 8≤width
  · exact hw
  · have old := prior.width_seven
    have eq7 : width=7 := by omega
    subst width
    have tail := caps_scalar_tail 7 rows hc (base+12) (phase_lt base 12 hb (by decide))
    change (rows.getD (base+12) []).getD 6 0=scalar (base+12) at tail
    have physical : scalar (base+12)=q.val := tail.symm.trans prior.qval.symm
    have bb : b.val≤1 := Nat.le_of_lt_succ b.isLt
    have qc : q.val=6 ∨ q.val=15 := by
      have qr := prior.qcase
      omega
    rcases qc with qc | qc
    · exact False.elim ((scalar_twelve_ne_six_fifteen base hb).1 (physical.trans qc))
    · exact False.elim ((scalar_twelve_ne_six_fifteen base hb).2 (physical.trans qc))

theorem caps_low11_phase13_seven_ten_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10) :
    ∃ j i : Fin 2, ∃ p q r y : Fin 19, ∃ b c d : Fin 2,
      ActualProfile width rows base k11 j i p q r y b c d := by
  obtain ⟨j,i,p,q,b,c,prior⟩ := caps_low11_phase13_seven_ten_source_seven
    width rows hc base hb k11 hentry hfifth hsixth
  have hw := profile_width_eight width rows hc base hb k11 j i p q b c prior
  have ports12 := edge_ports width (base+12) _ _
    (actual_edge width rows hc (base+12) (phase_lt base 12 hb (by decide)))
  let r0 := (rows.getD (base+12) []).getD 7 0
  have q12eight0 : (rows.getD (base+12) []).take 8=source8 k11 j i p.val q.val r0 := by
    rw [take_succ_getD _ 7 (by rw [ports12.1]; omega),prior.q12]
    rfl
  have rb : r0≤18 := ports12.2.2.1 r0
    (List.mem_of_mem_take (by rw [q12eight0]; simp [source8]))
  let r : Fin 19 := ⟨r0,Nat.lt_succ_of_le rb⟩
  have rval : r.val=(rows.getD (base+12) []).getD 7 0 := rfl
  have q12eight : (rows.getD (base+12) []).take 8=source8 k11 j i p.val q.val r.val :=
    q12eight0
  obtain ⟨d,da,edge12⟩ := caps_forward_prefix width rows hc base hb
    12 (by decide) 8 (by decide) hw 7 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+12) [])
      (scalarCarry (base+12)) 8 := da
  have q13seven : (rows.getD (base+13) []).take 7=image7 k11 j i p.val q.val r.val d.val := by
    change (rows.getD (base+13) []).take 7=
      (step 12 ((rows.getD (base+12) []).take 8) d.val).take 7 at edge12
    simpa only [q12eight,image7] using edge12
  have rec12 := highCarryAt_eq (rows.getD (base+12) [])
    (scalarCarry (base+12)) 7 (by rw [ports12.1]; omega)
  have inner : highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 7=
      (r.val+d.val)/10 := by
    simpa only [←rval,←dcut] using rec12
  have cut7 : c.val=(r.val+d.val)/10 := prior.ccut.trans inner
  have bounds := image7_bounds k11 j i p.val q.val r.val d.val b.val c.val
    (Nat.le_of_lt_succ b.isLt) (Nat.le_of_lt_succ c.isLt) prior.qcase cut7
  have value13 : (rows.getD (base+13) []).getD 6 0=
      (image7 k11 j i p.val q.val r.val d.val).getD 6 0 :=
    take_value _ _ 7 6 (by decide) q13seven
  have ybounds : 5≤(rows.getD (base+13) []).getD 6 0 ∧
      (rows.getD (base+13) []).getD 6 0≤16 := by
    rw [value13]
    exact bounds
  let y : Fin 19 := ⟨(rows.getD (base+13) []).getD 6 0,by omega⟩
  have yval : y.val=(rows.getD (base+13) []).getD 6 0 := rfl
  exact ⟨j,i,p,q,r,y,b,c,d,prior,hw,rval,yval,dcut,q12eight,q13seven,cut7,ybounds⟩

theorem caps_low11_phase13_seven_ten_width_eight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10) : 8≤width := by
  obtain ⟨j,i,p,q,b,c,prior⟩ := caps_low11_phase13_seven_ten_source_seven
    width rows hc base hb k11 hentry hfifth hsixth
  exact profile_width_eight width rows hc base hb k11 j i p q b c prior

theorem caps_low11_phase13_seven_ten_incoming_seventh
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10) :
    (rows.getD (base+12) []).getD 6 0=
      6+9*highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 6 := by
  obtain ⟨j,i,p,q,b,c,prior⟩ := caps_low11_phase13_seven_ten_source_seven
    width rows hc base hb k11 hentry hfifth hsixth
  simpa only [prior.qval,prior.bcut] using prior.qcase

theorem caps_low11_phase13_seven_ten_seventh_bounds
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10) :
    5≤(rows.getD (base+13) []).getD 6 0 ∧
      (rows.getD (base+13) []).getD 6 0≤16 := by
  obtain ⟨j,i,p,q,r,y,b,c,d,prior⟩ := caps_low11_phase13_seven_ten_incoming_profile
    width rows hc base hb k11 hentry hfifth hsixth
  simpa only [prior.yval] using prior.source_bounds

#print axioms caps_low11_phase13_seven_ten_source_seven
#print axioms caps_low11_phase13_seven_ten_incoming_profile
#print axioms caps_low11_phase13_seven_ten_width_eight
#print axioms caps_low11_phase13_seven_ten_incoming_seventh
#print axioms caps_low11_phase13_seven_ten_seventh_bounds
end W20ScalarT240.Terminal13SevenTenIncoming
