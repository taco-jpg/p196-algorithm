import P196.W20ScalarT240.Terminal49HighTenElevenSeventhAlgebra
import P196.W20ScalarT240.Terminal49HighTenElevenSixthActual
import P196.W20ScalarT240.MovingColumnDualTrap

namespace W20ScalarT240.Terminal49HighTenElevenSeventh
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phase_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (s : Nat) (hs : s≤52) :
    edgeB width (base+s) (rows.getD (base+s) [])
      (rows.getD (base+(s+1)) [])=true := by
  have ht : base+s<240 := by omega
  have hn : base+s+1<240 := by omega
  have he := actual_edge width rows hc (base+s) ht
  rw [Nat.mod_eq_of_lt hn] at he
  simpa only [Nat.add_assoc] using he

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

private theorem actual_cut
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (n : Nat) (hw : n+1≤width)
    (p : List Nat) (hp : (rows.getD t []).take (n+1)=p)
    (a : Fin 2) (ha : a.val=highCarryAt (rows.getD t []) (scalarCarry t) (n+1)) :
    highCarryAt (rows.getD t []) (scalarCarry t) n=(p.getD n 0+a.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : n<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) n =
        ((rows.getD t []).getD n 0+
          highCarryAt (rows.getD t []) (scalarCarry t) (n+1))/10 :=
      highCarryAt_eq _ _ n hi
    _ = (p.getD n 0+a.val)/10 := by
      rw [take_value _ _ (n+1) n (Nat.lt_succ_self n) hp,←ha]

private theorem mode_of_port (x a b c : Nat)
    (h : Terminal49HighTenElevenSixth.Port x a b c) :
    ∃ m : Fin 2, x=14+4*m.val ∧ a=m.val ∧ (m.val=0 → b=0) ∧ c=1 := by
  rcases h with ⟨hx,ha,hb,hc⟩ | ⟨hx,ha,hc⟩
  · refine ⟨0,?_,?_,?_,hc⟩
    · simpa using hx
    · simpa using ha
    · intro _; exact hb
  · refine ⟨1,?_,?_,?_,hc⟩
    · simpa using hx
    · simpa using ha
    · intro hm
      change (1 : Nat)=0 at hm
      omega

private theorem width_seven_of_sixth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (x : Fin 19) (hx : x.val=14 ∨ x.val=18)
    (q49 : (rows.getD (base+49) []).take 6=[10,3,9,13,9,x.val]) :
    7≤width := by
  have ports := edge_ports width (base+49) _ _
    (actual_edge width rows hc _ (by omega))
  have hw6 : 6≤width := by
    have hl := congrArg List.length q49
    simp only [List.length_take,ports.1,List.length_cons,List.length_nil] at hl
    omega
  by_cases hw7 : 7≤width
  · exact hw7
  · have hw : width=6 := by omega
    have val : (rows.getD (base+49) []).getD 5 0=x.val :=
      take_value _ _ 6 5 (by decide) q49
    have tail := caps_scalar_tail width rows hc (base+49) (by omega)
    rw [hw] at tail
    change (rows.getD (base+49) []).getD 5 0=scalar (base+49) at tail
    have hs : x.val=scalar (base+49) := val.symm.trans tail
    rcases hb with rfl | rfl | rfl
    · change x.val=16 at hs
      omega
    · change x.val=10 at hs
      omega
    · change x.val=4 at hs
      omega

private theorem nine_quotient_zero (d : Nat) (hd : d≤1)
    (h : (9+d)/10=0) : d=0 := by
  omega

/-- The exact moving52 seventh-column dual entry forces the target cut6. -/
theorem caps_phase52_seventh_nine_cut
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (q52 : (rows.getD (base+52) []).take 7=[13,17,15,13,16,9,9])
    (cut52 : highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 6=0) :
    highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6=1 := by
  have e51 := phase_edge width rows hc base hb 51 (by decide)
  have e52 := phase_edge width rows hc base hb 52 (by decide)
  have p52 := edge_ports width (base+52) _ _ e52
  have source_length : (rows.getD (base+52) []).length=width := p52.1
  have hw7 : 7≤width := by
    have hl := congrArg List.length q52
    simp only [List.length_take,source_length,List.length_cons,List.length_nil] at hl
    omega
  have hval : (rows.getD (base+52) []).getD 6 0=9 :=
    take_value _ _ 7 6 (by decide) q52
  have hi : 6<(rows.getD (base+52) []).length := by rw [source_length]; omega
  have hrec := highCarryAt_eq (rows.getD (base+52) []) (scalarCarry (base+52)) 6 hi
  rw [cut52,hval] at hrec
  have hdBound := highCarryAt_le_one (rows.getD (base+52) [])
    (scalarCarry (base+52)) 7 p52.2.2.1 (scalarCarry_le_one _)
  have hd : highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 7=0 :=
    nine_quotient_zero _ hdBound hrec.symm
  have lo : lowCarryAt (rows.getD (base+52) []) (leftLow (base+52) (cut (base+52))) 7=1 := by
    unfold lowCarryAt
    rw [q52]
    rcases hb with rfl | rfl | rfl <;> rfl
  have prev : highDigitAt (rows.getD (base+52) []) (scalarCarry (base+52)) 6=9 := by
    have heq := highDigitAt_eq (rows.getD (base+52) []) (scalarCarry (base+52)) 6 hi
    rw [hval,hd] at heq
    exact heq
  have eA : edgeB width (base+52-1) (rows.getD (base+51) [])
      (rows.getD (base+52) [])=true := by
    simpa only [show base+52-1=base+51 by omega] using e51
  have clockA : clock (base+52-1)=0 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advanceA : advance (base+52-1)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have clockB : clock (base+52)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advanceB : advance (base+52)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have p53 := edge_ports width (base+53) _ _
    (actual_edge width rows hc _ (by omega))
  have htBound := highCarryAt_le_one (rows.getD (base+53) [])
    (scalarCarry (base+53)) 6 p53.2.2.1 (scalarCarry_le_one _)
  by_cases hz : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6=0
  · have targetZero : highCarryAt (rows.getD (base+53) [])
        (scalarCarry ((base+52+1)%240)) (7-1)=0 := by
      simpa only [Nat.mod_eq_of_lt (show base+52+1<240 by omega),Nat.add_assoc] using hz
    exact False.elim (MovingColumnDualTrap.moving_no_dual_trap
      width (base+52) (rows.getD (base+51) []) (rows.getD (base+52) [])
      (rows.getD (base+53) []) eA e52 clockA advanceA clockB advanceB
      7 (by decide) hw7 lo hd targetZero prev)
  · omega

structure ColumnProfile (rows : List (List Nat)) (base : Nat)
    (m : Fin 2) (z : Fin 19) (a b c d : Fin 2) : Prop where
  prior : ∃ x : Fin 19, ∃ A B C : Fin 2,
    Terminal49HighTenElevenSixth.ActualProfile rows base x A B C ∧
    x.val=14+4*m.val ∧ A.val=m.val
  zval : z.val=(rows.getD (base+49) []).getD 6 0
  acut : a.val=highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 7
  bcut : b.val=highCarryAt (rows.getD (base+50) []) (scalarCarry (base+50)) 7
  ccut : c.val=highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 7
  dcut : d.val=highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 7
  cut49_link : (z.val+a.val)/10=m.val
  cut50_link : highCarryAt (rows.getD (base+50) []) (scalarCarry (base+50)) 6=
    ((row50 m z a).getD 6 0+b.val)/10
  cut51_link : ((row51 m z a b).getD 6 0+c.val)/10=1
  cut52_link : ((row52 m z a b c).getD 6 0+d.val)/10=0
  q49 : (rows.getD (base+49) []).take 7=source49 m z
  q50 : (rows.getD (base+50) []).take 7=row50 m z a
  q51 : (rows.getD (base+51) []).take 7=row51 m z a b
  q52 : (rows.getD (base+52) []).take 7=row52 m z a b c
  q53 : (rows.getD (base+53) []).take 6=row53 m z a b c d
  selected : Profile m z a b c d

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (m : Fin 2) (z : Fin 19) (a b c d : Fin 2) : Prop where
  column : ColumnProfile rows base m z a b c d
  nine_cut : w m.val z.val a.val b.val c.val=9 →
    highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6=1

private theorem caps_seventh_transport
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry49 : (rows.getD (base+49) []).take 3=[10,3,9])
    (entry53 : (rows.getD (base+53) []).take 4=[12,14,10,11])
    (entry52 : (rows.getD (base+52) []).take 6=[13,17,15,13,16,9])
    (cut52 : highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 6=0) :
    ∃ m : Fin 2, ∃ z : Fin 19, ∃ a b c d : Fin 2,
      ColumnProfile rows base m z a b c d := by
  obtain ⟨oldx,olda,oldb,oldc,prior⟩ :=
    Terminal49HighTenElevenSixth.caps_phase49_ten_eleven_sixth_profile
      width rows hc base hb entry49 entry53 entry52 cut52
  obtain ⟨m,hx,ha,hb0,hc1⟩ := mode_of_port _ _ _ _ prior.selected.1
  have smallx : oldx.val=14 ∨ oldx.val=18 := by
    rcases prior.selected.1 with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hw7 := width_seven_of_sixth width rows hc base hb oldx smallx prior.q49
  have p49 := edge_ports width (base+49) _ _
    (actual_edge width rows hc _ (by omega))
  let z := (rows.getD (base+49) []).getD 6 0
  have q49raw : (rows.getD (base+49) []).take 7=[10,3,9,13,9,14+4*m.val,z] := by
    rw [take_succ_getD _ 6 (by rw [p49.1]; omega),prior.q49,hx]
    rfl
  have zb : z≤18 := p49.2.2.1 z
    (List.mem_of_mem_take (by rw [q49raw]; simp))
  let Z : Fin 19 := ⟨z,by omega⟩
  have q49 : (rows.getD (base+49) []).take 7=source49 m Z := q49raw
  obtain ⟨a,acut,out49⟩ := caps_forward_prefix width rows hc base hb
    49 (by decide) 7 (by decide) hw7 7 (by decide)
  have q50 : (rows.getD (base+50) []).take 7=row50 m Z a := by
    change (rows.getD (base+50) []).take 7=
      (step 49 ((rows.getD (base+49) []).take 7) a.val).take 7 at out49
    simpa only [q49,row50] using out49
  obtain ⟨b,bcut,out50⟩ := caps_forward_prefix width rows hc base hb
    50 (by decide) 7 (by decide) hw7 7 (by decide)
  have q51 : (rows.getD (base+51) []).take 7=row51 m Z a b := by
    change (rows.getD (base+51) []).take 7=
      (step 50 ((rows.getD (base+50) []).take 7) b.val).take 7 at out50
    simpa only [q50,row51] using out50
  obtain ⟨c,ccut,out51⟩ := caps_forward_prefix width rows hc base hb
    51 (by decide) 7 (by decide) hw7 7 (by decide)
  have q52 : (rows.getD (base+52) []).take 7=row52 m Z a b c := by
    change (rows.getD (base+52) []).take 7=
      (step 51 ((rows.getD (base+51) []).take 7) c.val).take 7 at out51
    simpa only [q51,row52] using out51
  obtain ⟨d,dcut,out52⟩ := caps_forward_prefix width rows hc base hb
    52 (by decide) 7 (by decide) hw7 6 (by decide)
  have q53 : (rows.getD (base+53) []).take 6=row53 m Z a b c d := by
    change (rows.getD (base+53) []).take 6=
      (step 52 ((rows.getD (base+52) []).take 7) d.val).take 6 at out52
    simpa only [q52,row53] using out52
  have r49 := actual_cut width rows hc (base+49) (by omega) 6 hw7 _ q49 a acut
  have r50 := actual_cut width rows hc (base+50) (by omega) 6 hw7 _ q50 b bcut
  have r51 := actual_cut width rows hc (base+51) (by omega) 6 hw7 _ q51 c ccut
  have r52 := actual_cut width rows hc (base+52) (by omega) 6 hw7 _ q52 d dcut
  have g49 : (Z.val+a.val)/10=m.val := r49.symm.trans (prior.acut.symm.trans ha)
  have g50 : m.val=0 → ((row50 m Z a).getD 6 0+b.val)/10=0 := by
    intro hm
    exact r50.symm.trans (prior.bcut.symm.trans (hb0 hm))
  have g51 : ((row51 m Z a b).getD 6 0+c.val)/10=1 :=
    r51.symm.trans (prior.ccut.symm.trans hc1)
  have g52 : ((row52 m Z a b c).getD 6 0+d.val)/10=0 := r52.symm.trans cut52
  exact ⟨m,Z,a,b,c,d,{
    prior := ⟨oldx,olda,oldb,oldc,prior,hx,ha⟩
    zval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    cut49_link := g49
    cut50_link := r50
    cut51_link := g51
    cut52_link := g52
    q49 := q49
    q50 := q50
    q51 := q51
    q52 := q52
    q53 := q53
    selected := certificate m Z a b c d g49 g50 g51 g52
  }⟩

/-- The new column retains the complete accepted sixth profile and all four
new actual cut7 inlets. Width seven follows internally from the scalar tail. -/
theorem caps_phase49_ten_eleven_seventh_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry49 : (rows.getD (base+49) []).take 3=[10,3,9])
    (entry53 : (rows.getD (base+53) []).take 4=[12,14,10,11])
    (entry52 : (rows.getD (base+52) []).take 6=[13,17,15,13,16,9])
    (cut52 : highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 6=0) :
    ∃ m : Fin 2, ∃ z : Fin 19, ∃ a b c d : Fin 2,
      ActualProfile rows base m z a b c d := by
  obtain ⟨m,z,a,b,c,d,p⟩ := caps_seventh_transport
    width rows hc base hb entry49 entry53 entry52 cut52
  have hnine : w m.val z.val a.val b.val c.val=9 →
      highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6=1 := by
    intro hw
    have q52 : (rows.getD (base+52) []).take 7=[13,17,15,13,16,9,9] := by
      have hrow := p.q52.trans p.selected.2.2.2.1
      simpa only [hw] using hrow
    exact caps_phase52_seventh_nine_cut width rows hc base hb q52 cut52
  exact ⟨m,z,a,b,c,d,{column := p,nine_cut := hnine}⟩

theorem caps_phase49_ten_eleven_seventh_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry49 : (rows.getD (base+49) []).take 3=[10,3,9])
    (entry53 : (rows.getD (base+53) []).take 4=[12,14,10,11])
    (entry52 : (rows.getD (base+52) []).take 6=[13,17,15,13,16,9])
    (cut52 : highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 6=0) :
    ((rows.getD (base+49) []).getD 5 0=14 →
      (rows.getD (base+49) []).getD 6 0 ∈ [0,1,2]) ∧
    ((rows.getD (base+49) []).getD 5 0=18 →
      (rows.getD (base+49) []).getD 6 0 ∈ [9,10,11,12,14,15,16]) ∧
    (rows.getD (base+52) []).getD 6 0≤9 ∧
    9≤(rows.getD (base+53) []).getD 5 0 ∧
    (rows.getD (base+53) []).getD 5 0≤18 ∧
    ((rows.getD (base+53) []).getD 5 0=9 →
      highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6=1) := by
  obtain ⟨m,z,a,b,c,d,p⟩ := caps_phase49_ten_eleven_seventh_profile
    width rows hc base hb entry49 entry53 entry52 cut52
  have pc := p.column
  rcases pc.selected with ⟨sel,_h50,_h51,h52,h53,hw,htlo,hthi,_hnine⟩
  have hs := selected_source _ _ _ _ _ _ sel
  have value49 := take_value _ _ 7 5 (by decide) pc.q49
  change (rows.getD (base+49) []).getD 5 0=14+4*m.val at value49
  have value52 := take_value _ _ 7 6 (by decide) (pc.q52.trans h52)
  change (rows.getD (base+52) []).getD 6 0=w m.val z.val a.val b.val c.val at value52
  have value53 := take_value _ _ 6 5 (by decide) (pc.q53.trans h53)
  change (rows.getD (base+53) []).getD 5 0=target m.val z.val a.val b.val c.val at value53
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro h14
    have hm : m.val=0 := by omega
    simpa only [pc.zval] using hs.1 hm
  · intro h18
    have hm : m.val=1 := by omega
    simpa only [pc.zval] using hs.2 hm
  · rw [value52]
    exact hw
  · rw [value53]
    exact htlo
  · rw [value53]
    exact hthi
  · intro hn
    exact p.nine_cut (target_nine _ _ _ _ _ hw (value53.symm.trans hn))

#print axioms caps_phase52_seventh_nine_cut
#print axioms caps_phase49_ten_eleven_seventh_profile
#print axioms caps_phase49_ten_eleven_seventh_values
end W20ScalarT240.Terminal49HighTenElevenSeventh
