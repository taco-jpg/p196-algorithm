import P196.W20ScalarT240.Terminal59EightSixthAlgebra
import P196.W20ScalarT240.Terminal57FiveHighMiddleActual
import P196.W20ScalarT240.Terminal55SevenFifthActual

namespace W20ScalarT240.Terminal59EightSixth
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
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤65) : base+s<240 := by
  omega

private theorem phase_facts (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤64) :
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
    (s : Nat) (hs : s≤64) (k : Nat) (hk : 0<k) (hkw : k≤width)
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

private theorem actual_cut4
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (hw : 5≤width)
    (p : List Nat) (hp : (rows.getD t []).take 5=p)
    (e : Fin 2) (he : e.val=highCarryAt (rows.getD t []) (scalarCarry t) 5) :
    highCarryAt (rows.getD t []) (scalarCarry t) 4=(p.getD 4 0+e.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : 4<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 4<5) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) 4 =
        ((rows.getD t []).getD 4 0+
          highCarryAt (rows.getD t []) (scalarCarry t) 5)/10 :=
      highCarryAt_eq _ _ 4 hi
    _ = (p.getD 4 0+e.val)/10 := by
      rw [take_value _ _ 5 4 (by decide) hp,←he]

private theorem actual61_ports (rows : List (List Nat)) (base : Nat)
    (prior : Terminal57FiveReturnGlobal.ActualProfile rows base) :
    (rows.getD (base+61) []).take 4=
      [7,8,(rows.getD (base+61) []).getD 2 0,(rows.getD (base+61) []).getD 3 0] ∧
    Ports ((rows.getD (base+61) []).getD 2 0) ((rows.getD (base+61) []).getD 3 0)
      (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4) := by
  obtain ⟨w,a,b,c,d,p⟩ := prior.later
  have cut : (w.val+a.val)/10=1 := p.cut61_link.symm.trans prior.cut61
  have nine : (rows.getD (base+61) []).getD 2 0=11 →
      (rows.getD (base+65) []).getD 2 0≠9 := by
    intro hz
    rcases prior.returns with ⟨_,_,_,h⟩ | ⟨h,_,_,_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      omega
    · omega
  have allowed := selected_ports _ w.val a.val c.val d.val _
    p.selection cut nine
  exact ⟨by simpa only [p.wval] using p.q61,
    by simpa only [p.wval,p.acut] using allowed⟩

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (i : Fin 11) (u : Fin 19) (a b e : Fin 2) : Prop where
  prior : ∃ w x v : Fin 19, ∃ A B C D : Fin 2,
    Terminal57FiveHighMiddle.ActualProfile rows base w x v A B C D
  vval : value i=(rows.getD (base+59) []).getD 4 0
  ccut : inlet i=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5
  zval : third i=(rows.getD (base+61) []).getD 2 0
  rval : fourth i=(rows.getD (base+61) []).getD 3 0
  uval : u.val=(rows.getD (base+59) []).getD 5 0
  acut : a.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6
  bcut : b.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6
  ecut : e.val=highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5
  q59 : (rows.getD (base+59) []).take 6=[15,16,11,8,value i,u.val]
  q60 : (rows.getD (base+60) []).take 6=row60 i u a
  q61 : (rows.getD (base+61) []).take 5=row61 i u a b
  ports : Ports (third i) (fourth i)
    (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4)
  selected : Restrictions (value i) (inlet i) u.val a.val

theorem caps_phase57_five_high_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hhigh : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17) :
    ∃ i : Fin 11, ∃ u : Fin 19, ∃ a b e : Fin 2,
      ActualProfile rows base i u a b e := by
  have global := Terminal57FiveReturnGlobal.caps_phase57_five_return_profile
    width rows hc base hb hfive
  have source : ((rows.getD (base+57) []).getD 3 0=13 ∧
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=0) ∨
    ((rows.getD (base+57) []).getD 3 0=17 ∧
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=1) := by
    have remaining := global.remaining
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at remaining
    omega
  obtain ⟨w,x,v,A,B,C,D,p⟩ :=
    Terminal57FiveHighMiddle.caps_phase57_five_high_middle_profile
      width rows hc base hb hfive source
  have original : ∃ w x v : Fin 19, ∃ A B C D : Fin 2,
      Terminal57FiveHighMiddle.ActualProfile rows base w x v A B C D :=
    ⟨w,x,v,A,B,C,D,p⟩
  obtain ⟨i,hv,hc5,hz,hr⟩ := mode_cover v.val C.val
    ((rows.getD (base+61) []).getD 2 0) ((rows.getD (base+61) []).getD 3 0) p.selection
  have hw6 : 6≤width := Terminal55SevenFifth.caps_phase57_five_width_six
    width rows hc base hb hfive
  have hw5 : 5≤width := by omega
  have ports59 := edge_ports width (base+59) _ _
    (actual_edge width rows hc _ (phase_lt base 59 hb (by decide)))
  let u0 := (rows.getD (base+59) []).getD 5 0
  have q59raw : (rows.getD (base+59) []).take 6=[15,16,11,8,v.val,u0] := by
    calc
      _ = (rows.getD (base+59) []).take 5 ++ [u0] :=
        take_succ_getD _ 5 (by rw [ports59.1]; omega)
      _ = [15,16,11,8,v.val,u0] := congrArg (fun q : List Nat => q ++ [u0]) p.q59
  have ub : u0≤18 := ports59.2.2.1 u0
    (List.mem_of_mem_take (by rw [q59raw]; simp))
  let u : Fin 19 := ⟨u0,Nat.lt_succ_of_le ub⟩
  have uval : u.val=(rows.getD (base+59) []).getD 5 0 := rfl
  have q59 : (rows.getD (base+59) []).take 6=[15,16,11,8,value i,u.val] := by
    simpa only [hv] using q59raw
  obtain ⟨a,acut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 6 (by decide) hw6 6 (by decide)
  have q60 : (rows.getD (base+60) []).take 6=row60 i u a := by
    change (rows.getD (base+60) []).take 6=
      (step 59 ((rows.getD (base+59) []).take 6) a.val).take 6 at out59
    simpa only [q59,row60] using out59
  have cut59 : (u.val+a.val)/10=inlet i := by
    have hi : 5<(rows.getD (base+59) []).length := by rw [ports59.1]; omega
    have rec := highCarryAt_eq (rows.getD (base+59) []) (scalarCarry (base+59)) 5 hi
    rw [←uval,←acut] at rec
    exact rec.symm.trans (p.ccut.symm.trans hc5)
  obtain ⟨b,bcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 6 (by decide) hw6 5 (by decide)
  have q61 : (rows.getD (base+61) []).take 5=row61 i u a b := by
    change (rows.getD (base+61) []).take 5=
      (step 60 ((rows.getD (base+60) []).take 6) b.val).take 5 at out60
    simpa only [q60,row61] using out60
  obtain ⟨e,ecut,_out61⟩ := actual_forward width rows hc base hb
    61 (by decide) 5 (by decide) hw5 5 (by decide)
  have later := actual61_ports rows base p.prior
  have crop : (rows.getD (base+61) []).take 4=(row61 i u a b).take 4 := by
    simpa only [List.take_take,Nat.min_eq_left (by decide : 4≤5)]
      using congrArg (List.take 4) q61
  have head : (row61 i u a b).take 4=[7,8,third i,fourth i] := by
    rw [←crop]
    simpa only [hz,hr] using later.1
  have cut61 := actual_cut4 width rows hc (base+61)
    (phase_lt base 61 hb (by decide)) hw5 _ q61 e ecut
  have ports : Ports (third i) (fourth i)
      (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4) := by
    simpa only [hz,hr] using later.2
  have allowed : Ports (third i) (fourth i)
      (((row61 i u a b).getD 4 0+e.val)/10) := by
    rw [←cut61]
    exact ports
  have selected := certificate i u a b e cut59 head allowed
  exact ⟨i,u,a,b,e,{
    prior := original
    vval := hv.symm.trans p.vval
    ccut := hc5.symm.trans p.ccut
    zval := hz.symm
    rval := hr.symm
    uval := uval
    acut := acut
    bcut := bcut
    ecut := ecut
    q59 := q59
    q60 := q60
    q61 := q61
    ports := ports
    selected := selected }⟩

#print axioms caps_phase57_five_high_sixth_profile

theorem caps_phase57_five_high_sixth_restrictions
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hhigh : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17) :
    Restrictions ((rows.getD (base+59) []).getD 4 0)
      (highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5)
      ((rows.getD (base+59) []).getD 5 0)
      (highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6) := by
  obtain ⟨i,u,a,b,e,p⟩ := caps_phase57_five_high_sixth_profile
    width rows hc base hb hfive hhigh
  simpa only [p.vval,p.ccut,p.uval,p.acut] using p.selected

#print axioms caps_phase57_five_high_sixth_restrictions
end W20ScalarT240.Terminal59EightSixth
