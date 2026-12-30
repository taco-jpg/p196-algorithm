import P196.W20ScalarT240.Terminal73PairFrom72Algebra
import P196.W20ScalarT240.Terminal69TwoActual

namespace W20ScalarT240.Terminal73PairFrom72
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤77) : base+s<240 := by
  omega

private theorem phase_facts (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤76) :
    base+s<240 ∧ (base+s+1)%240=base+(s+1) ∧ (base+s)%4=s%4 := by
  omega

private theorem shifted_checker (base s : Nat) (q z : List Nat) (inward : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s<80) :
    partialEdgeB (base+s) q z inward=partialEdgeB s q z inward := by
  rcases hb with rfl | rfl | rfl
  · simp only [Nat.zero_add]
  · simpa only [Nat.add_comm] using partialEdgeB_add80 s q z inward (by omega)
  · simpa only [Nat.add_comm] using partialEdgeB_add160 s q z inward hs

private theorem actual_forward
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s : Nat) (hs : s≤76) (k : Nat) (hk : 0<k) (hkw : k≤width)
    (r : Nat) (hr : r≤k-advance s) :
    ∃ a : Fin 2,
      a.val=highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) k ∧
      (rows.getD (base+(s+1)) []).take r=
        forwardPrefix s ((rows.getD (base+s) []).take k) a.val r := by
  have facts := phase_facts base s hb hs
  have he := actual_edge width rows hc (base+s) facts.1
  have hp := edge_partial_prefix width (base+s) (rows.getD (base+s) [])
    (rows.getD ((base+s+1)%240) []) k he facts.1 hk hkw
  have ha : advance (base+s)=advance s := by
    simp only [advance,facts.2.2]
  rw [facts.2.1,ha] at hp
  rw [shifted_checker base s _ _ _ hb (Nat.lt_of_le_of_lt hs (by decide))] at hp
  let inward := highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) k
  have hf := partial_edge_forward s _ _ inward hp
  refine ⟨⟨inward,Nat.lt_succ_of_le hf.1⟩,rfl,?_⟩
  have cropped := congrArg (List.take r) hf.2
  simpa only [forwardPrefix,List.take_take,Nat.min_eq_left hr] using cropped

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

private theorem head_domains (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    headDomain (base+74)=[4] ∧ headDomain (base+75)=[10] ∧
    headDomain (base+76)=[1] ∧ headDomain (base+77)=[3] := by
  rcases hb with rfl | rfl | rfl <;> decide +kernel

private theorem actual_heads (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+74) []).getD 0 0=4 ∧
    (rows.getD (base+75) []).getD 0 0=10 ∧
    (rows.getD (base+76) []).getD 0 0=1 ∧
    (rows.getD (base+77) []).getD 0 0=3 := by
  have domains := head_domains base hb
  have h74 := caps_head_domain width rows hc (base+74) (phase_lt base 74 hb (by decide))
  have h75 := caps_head_domain width rows hc (base+75) (phase_lt base 75 hb (by decide))
  have h76 := caps_head_domain width rows hc (base+76) (phase_lt base 76 hb (by decide))
  have h77 := caps_head_domain width rows hc (base+77) (phase_lt base 77 hb (by decide))
  rw [domains.1] at h74
  rw [domains.2.1] at h75
  rw [domains.2.2.1] at h76
  rw [domains.2.2.2] at h77
  exact ⟨by simpa only [headDigit,List.mem_singleton] using h74,
    by simpa only [headDigit,List.mem_singleton] using h75,
    by simpa only [headDigit,List.mem_singleton] using h76,
    by simpa only [headDigit,List.mem_singleton] using h77⟩

/-- The already compiled69 pair history supplies the SAME72 pair.
The new72 cut3 and73..76 cut2 witnesses all remain actual. -/
structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (z : Fin 19) (d a b c e : Fin 2) : Prop where
  prior : ∃ y : Fin 19, ∃ A B C D : Fin 2,
    Terminal69Two.ActualProfile rows base y A B C D
  zval : z.val=(rows.getD (base+72) []).getD 2 0
  dcut : d.val=highCarryAt (rows.getD (base+72) []) (scalarCarry (base+72)) 3
  acut : a.val=highCarryAt (rows.getD (base+73) []) (scalarCarry (base+73)) 2
  bcut : b.val=highCarryAt (rows.getD (base+74) []) (scalarCarry (base+74)) 2
  ccut : c.val=highCarryAt (rows.getD (base+75) []) (scalarCarry (base+75)) 2
  ecut : e.val=highCarryAt (rows.getD (base+76) []) (scalarCarry (base+76)) 2
  q72 : (rows.getD (base+72) []).take 3=[7,13,z.val]
  q73 : (rows.getD (base+73) []).take 2=row73 z d
  q74 : (rows.getD (base+74) []).take 2=row74 z d a
  q75 : (rows.getD (base+75) []).take 2=row75 z d a b
  q76 : (rows.getD (base+76) []).take 2=row76 z d a b c
  q77 : (rows.getD (base+77) []).take 1=row77 z d a b c e
  selected : Profile a.val c.val (row73 z d) (row74 z d a)
    (row75 z d a b) (row76 z d a b c) (row77 z d a b c e)

theorem caps_phase73_pair_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ z : Fin 19, ∃ d a b c e : Fin 2, ActualProfile rows base z d a b c e := by
  have hw3 : 3≤width := Nat.le_trans (by decide : 3≤5) (caps_width_five width rows hc)
  have hw2 : 2≤width := Nat.le_trans (by decide : 2≤3) hw3
  obtain ⟨y,A,B,C,D,prior⟩ := Terminal69Two.caps_phase69_two_profile width rows hc base hb
  have heads := actual_heads width rows hc base hb
  have ports := edge_ports width (base+72) _ _
    (actual_edge width rows hc _ (phase_lt base 72 hb (by decide)))
  let z0 := (rows.getD (base+72) []).getD 2 0
  have raw72 : (rows.getD (base+72) []).take 3=[7,13,z0] := by
    calc
      _ = (rows.getD (base+72) []).take 2 ++ [z0] :=
        take_succ_getD _ 2 (by
          rw [ports.1]
          exact Nat.lt_of_lt_of_le (by decide : 2<3) hw3)
      _ = [7,13,z0] := by rw [prior.prefix72_thirteen]; rfl
  have zb : z0≤18 := ports.2.2.1 z0
    (List.mem_of_mem_take (by rw [raw72]; simp))
  let z : Fin 19 := ⟨z0,Nat.lt_succ_of_le zb⟩
  have q72 : (rows.getD (base+72) []).take 3=[7,13,z.val] := raw72
  obtain ⟨d,dcut,out72⟩ := actual_forward width rows hc base hb
    72 (by decide) 3 (by decide) hw3 2 (by decide)
  have q73 : (rows.getD (base+73) []).take 2=row73 z d := by
    change (rows.getD (base+73) []).take 2=
      (step 72 ((rows.getD (base+72) []).take 3) d.val).take 2 at out72
    simpa only [q72,row73] using out72
  obtain ⟨a,acut,out73⟩ := actual_forward width rows hc base hb
    73 (by decide) 2 (by decide) hw2 2 (by decide)
  have q74 : (rows.getD (base+74) []).take 2=row74 z d a := by
    change (rows.getD (base+74) []).take 2=
      (step 73 ((rows.getD (base+73) []).take 2) a.val).take 2 at out73
    simpa only [q73,row74] using out73
  obtain ⟨b,bcut,out74⟩ := actual_forward width rows hc base hb
    74 (by decide) 2 (by decide) hw2 2 (by decide)
  have q75 : (rows.getD (base+75) []).take 2=row75 z d a b := by
    change (rows.getD (base+75) []).take 2=
      (step 74 ((rows.getD (base+74) []).take 2) b.val).take 2 at out74
    simpa only [q74,row75] using out74
  obtain ⟨c,ccut,out75⟩ := actual_forward width rows hc base hb
    75 (by decide) 2 (by decide) hw2 2 (by decide)
  have q76 : (rows.getD (base+76) []).take 2=row76 z d a b c := by
    change (rows.getD (base+76) []).take 2=
      (step 75 ((rows.getD (base+75) []).take 2) c.val).take 2 at out75
    simpa only [q75,row76] using out75
  obtain ⟨e,ecut,out76⟩ := actual_forward width rows hc base hb
    76 (by decide) 2 (by decide) hw2 1 (by decide)
  have q77 : (rows.getD (base+77) []).take 1=row77 z d a b c e := by
    change (rows.getD (base+77) []).take 1=
      (step 76 ((rows.getD (base+76) []).take 2) e.val).take 1 at out76
    simpa only [q76,row77] using out76
  have gate74 : (row74 z d a).getD 0 0=4 :=
    (take_value _ _ 2 0 (by decide) q74).symm.trans heads.1
  have gate75 : (row75 z d a b).getD 0 0=10 :=
    (take_value _ _ 2 0 (by decide) q75).symm.trans heads.2.1
  have gate76 : (row76 z d a b c).getD 0 0=1 :=
    (take_value _ _ 2 0 (by decide) q76).symm.trans heads.2.2.1
  have gate77 : (row77 z d a b c e).getD 0 0=3 :=
    (take_value _ _ 1 0 (by decide) q77).symm.trans heads.2.2.2
  exact ⟨z,d,a,b,c,e,{
    prior := ⟨y,A,B,C,D,prior⟩
    zval := rfl
    dcut := dcut
    acut := acut
    bcut := bcut
    ccut := ccut
    ecut := ecut
    q72 := q72
    q73 := q73
    q74 := q74
    q75 := q75
    q76 := q76
    q77 := q77
    selected := certificate z d a b c e gate74 gate75 gate76 gate77 }⟩

theorem caps_pair73_eq12
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width) :
    (rows.getD (base+73) []).take 2=[11,12] := by
  obtain ⟨z,d,a,b,c,e,p⟩ := caps_phase73_pair_profile width rows hc base hb
  exact p.q73.trans p.selected.1

theorem caps_phase73_75_inlets_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    highCarryAt (rows.getD (base+73) []) (scalarCarry (base+73)) 2=1 ∧
    highCarryAt (rows.getD (base+75) []) (scalarCarry (base+75)) 2=1 := by
  obtain ⟨z,d,a,b,c,e,p⟩ := caps_phase73_pair_profile width rows hc base hb
  exact ⟨p.acut.symm.trans p.selected.2.2.2.2.2.1,
    p.ccut.symm.trans p.selected.2.2.2.2.2.2⟩

#print axioms caps_phase73_pair_profile
#print axioms caps_pair73_eq12
#print axioms caps_phase73_75_inlets_one
end W20ScalarT240.Terminal73PairFrom72
