import P196.W20ScalarT240.Terminal49LowSixAlgebra

namespace W20ScalarT240.Terminal49LowSix
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤53) : base+s<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value := congrArg (fun s : List Nat => s.getD i 0) hp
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

private theorem actual_cut4
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (hw : 5≤width)
    (p : List Nat) (hp : (rows.getD t []).take 5=p)
    (a : Fin 2) (ha : a.val=highCarryAt (rows.getD t []) (scalarCarry t) 5) :
    highCarryAt (rows.getD t []) (scalarCarry t) 4=(p.getD 4 0+a.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : 4<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 4<5) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) 4 =
        ((rows.getD t []).getD 4 0+
          highCarryAt (rows.getD t []) (scalarCarry t) 5)/10 :=
      highCarryAt_eq _ _ 4 hi
    _ = (p.getD 4 0+a.val)/10 := by
      rw [take_value _ _ 5 4 (by decide) hp,←ha]

/-- The complete accepted fourth-column witness remains in prior.
All four new fifth-column carries are the physical exits of the SAME rows. -/
structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (z : Fin 19) (a b c d : Fin 2) : Prop where
  prior : ∃ B C D : Fin 2,
    Terminal49HistoryJoin.JoinedProfile rows base 0 0 6 9 0 B C D
  zval : z.val=(rows.getD (base+49) []).getD 4 0
  acut : a.val=highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 5
  bcut : b.val=highCarryAt (rows.getD (base+50) []) (scalarCarry (base+50)) 5
  ccut : c.val=highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 5
  dcut : d.val=highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 5
  q49 : (rows.getD (base+49) []).take 5=[10,6,6,9,z.val]
  q50 : (rows.getD (base+50) []).take 5=row50 z a
  q51 : (rows.getD (base+51) []).take 5=row51 z a b
  q52 : (rows.getD (base+52) []).take 5=row52 z a b c
  q53 : (rows.getD (base+53) []).take 4=row53 z a b c d
  cut49_link : highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 4=
    (z.val+a.val)/10
  cut50_link : highCarryAt (rows.getD (base+50) []) (scalarCarry (base+50)) 4=
    ((row50 z a).getD 4 0+b.val)/10
  cut51_link : highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 4=
    ((row51 z a b).getD 4 0+c.val)/10
  cut52_link : highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 4=
    ((row52 z a b c).getD 4 0+d.val)/10
  cut49_zero : highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 4=0
  fifth49_bound : z.val≤9
  pair53 : (rows.getD (base+53) []).take 2=[12,14]
  selection53 : Selection ((rows.getD (base+53) []).getD 2 0)
    ((rows.getD (base+53) []).getD 3 0)

theorem caps_phase49_low_six_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hpair : (rows.getD (base+49) []).take 2=[10,6]) :
    ∃ z : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base z a b c d := by
  have hw : 5≤width := caps_width_five width rows hc
  obtain ⟨B,C,D,prior⟩ := Terminal49AfterFive.caps_phase49_low_pair_profile
    width rows hc base hb hpair
  have ports := edge_ports width (base+49) _ _
    (actual_edge width rows hc _ (phase_lt base 49 hb (by decide)))
  have q49four : (rows.getD (base+49) []).take 4=[10,6,6,9] := prior.prior.q49
  let z0 := (rows.getD (base+49) []).getD 4 0
  have q49raw : (rows.getD (base+49) []).take 5=[10,6,6,9,z0] := by
    rw [take_succ_getD _ 4
      (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide) hw),q49four]
    rfl
  have zb : z0≤18 := ports.2.2.1 z0
    (List.mem_of_mem_take (by rw [q49raw]; simp))
  let z : Fin 19 := ⟨z0,Nat.lt_succ_of_le zb⟩
  have q49 : (rows.getD (base+49) []).take 5=[10,6,6,9,z.val] := q49raw
  obtain ⟨a,acut,e49⟩ := caps_forward_prefix width rows hc base hb
    49 (by decide) 5 (by decide) hw 5 (by decide)
  have q50 : (rows.getD (base+50) []).take 5=row50 z a := by
    change (rows.getD (base+50) []).take 5=
      (step 49 ((rows.getD (base+49) []).take 5) a.val).take 5 at e49
    simpa only [q49,row50] using e49
  obtain ⟨b,bcut,e50⟩ := caps_forward_prefix width rows hc base hb
    50 (by decide) 5 (by decide) hw 5 (by decide)
  have q51 : (rows.getD (base+51) []).take 5=row51 z a b := by
    change (rows.getD (base+51) []).take 5=
      (step 50 ((rows.getD (base+50) []).take 5) b.val).take 5 at e50
    simpa only [q50,row51] using e50
  obtain ⟨c,ccut,e51⟩ := caps_forward_prefix width rows hc base hb
    51 (by decide) 5 (by decide) hw 5 (by decide)
  have q52 : (rows.getD (base+52) []).take 5=row52 z a b c := by
    change (rows.getD (base+52) []).take 5=
      (step 51 ((rows.getD (base+51) []).take 5) c.val).take 5 at e51
    simpa only [q51,row52] using e51
  obtain ⟨d,dcut,e52⟩ := caps_forward_prefix width rows hc base hb
    52 (by decide) 5 (by decide) hw 4 (by decide)
  have q53 : (rows.getD (base+53) []).take 4=row53 z a b c d := by
    change (rows.getD (base+53) []).take 4=
      (step 52 ((rows.getD (base+52) []).take 5) d.val).take 4 at e52
    simpa only [q52,row53] using e52
  have cut49 := actual_cut4 width rows hc _ (phase_lt base 49 hb (by decide))
    hw [10,6,6,9,z.val] q49 a acut
  have cut50 := actual_cut4 width rows hc _ (phase_lt base 50 hb (by decide))
    hw (row50 z a) q50 b bcut
  have cut51 := actual_cut4 width rows hc _ (phase_lt base 51 hb (by decide))
    hw (row51 z a b) q51 c ccut
  have cut52 := actual_cut4 width rows hc _ (phase_lt base 52 hb (by decide))
    hw (row52 z a b c) q52 d dcut
  have zero : highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 4=0 :=
    prior.prior.acut.symm
  have gate : (z.val+a.val)/10=0 := cut49.symm.trans zero
  have checked := certificate z a b c d gate
  have crop53 : (rows.getD (base+53) []).take 2=(row53 z a b c d).take 2 := by
    simpa only [List.take_take] using congrArg (List.take 2) q53
  have rule : Selection ((rows.getD (base+53) []).getD 2 0)
      ((rows.getD (base+53) []).getD 3 0) := by
    rw [take_value _ _ 4 2 (by decide) q53,take_value _ _ 4 3 (by decide) q53]
    exact checked.2.2
  exact ⟨z,a,b,c,d,{
    prior := ⟨B,C,D,prior⟩
    zval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q49 := q49
    q50 := q50
    q51 := q51
    q52 := q52
    q53 := q53
    cut49_link := cut49
    cut50_link := cut50
    cut51_link := cut51
    cut52_link := cut52
    cut49_zero := zero
    fifth49_bound := checked.1
    pair53 := crop53.trans checked.2.1
    selection53 := rule
  }⟩

theorem caps_phase49_low_six_selected
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hpair : (rows.getD (base+49) []).take 2=[10,6]) :
    (rows.getD (base+49) []).getD 4 0≤9 ∧
    (rows.getD (base+53) []).take 2=[12,14] ∧
    Selection ((rows.getD (base+53) []).getD 2 0)
      ((rows.getD (base+53) []).getD 3 0) := by
  obtain ⟨z,a,b,c,d,p⟩ := caps_phase49_low_six_profile width rows hc base hb hpair
  exact ⟨by simpa only [p.zval] using p.fifth49_bound,p.pair53,p.selection53⟩

#print axioms caps_phase49_low_six_profile
#print axioms caps_phase49_low_six_selected
end W20ScalarT240.Terminal49LowSix
