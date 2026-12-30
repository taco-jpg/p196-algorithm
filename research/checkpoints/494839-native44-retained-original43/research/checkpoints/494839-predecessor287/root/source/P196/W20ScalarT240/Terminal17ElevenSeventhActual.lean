import P196.W20ScalarT240.Terminal17ElevenSeventhAlgebra
import P196.W20ScalarT240.Terminal17ElevenPhase21Sixth

namespace W20ScalarT240.Terminal17ElevenSeventh
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤20) : base+t<240 := by omega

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
  have h : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using h

private theorem carry_gate (q : List Nat) (input i oldCut newCut value : Nat)
    (hi : i<q.length) (hold : highCarryAt q input i=oldCut)
    (hnext : highCarryAt q input (i+1)=newCut) (hvalue : q.getD i 0=value) :
    (value+newCut)/10=oldCut := by
  have h := highCarryAt_eq q input i hi
  rw [hold,hnext,hvalue] at h
  exact h.symm

private theorem index_nine (k : Nat) (h : 8+k=9) : k=1 := by omega

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (k : Fin 2) (z u v : Fin 19) (a b c d : Fin 2) : Prop where
  original : ∃ x t : Fin 19, ∃ A B C D E F G H : Fin 2,
    Terminal17ElevenCommonFuture.ActualProfile rows base x t A B C D E F G H ∧ x.val=8+k.val
  index : (rows.getD (base+17) []).getD 5 0=8+k.val
  zval : z.val=(rows.getD (base+17) []).getD 6 0
  uval : u.val=(rows.getD (base+19) []).getD 6 0
  vval : v.val=(rows.getD (base+20) []).getD 6 0
  acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7
  bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 7
  ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 7
  dcut : d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 7
  cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=1-k.val
  cut19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6=1
  cut20 : highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 6=(v.val+d.val)/10
  q17 : (rows.getD (base+17) []).take 7=[10,7,8,11,11,8+k.val,z.val]
  q18 : (rows.getD (base+18) []).take 7=row18 k z a
  q19 : (rows.getD (base+19) []).take 7=row19 k z a b
  q19fixed : (rows.getD (base+19) []).take 7=[6,7,14,11,6,12,u.val]
  q20 : (rows.getD (base+20) []).take 7=[12,15,9,3,14,5,v.val]
  sources : SourceCases k.val z.val a.val u.val
  tail : TailCases u.val c.val v.val ((rows.getD (base+21) []).getD 5 0)
    (highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 6)

theorem caps_low11_high13_eleven_seventh_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11) :
    ∃ k : Fin 2, ∃ z u v : Fin 19, ∃ a b c d : Fin 2,
      ActualProfile rows base k z u v a b c d := by
  have hw := Terminal11LowWidthExtension.caps_low11_high13_width_seven
    width rows hc base hb k11 hentry h13one
  have lt6 : 6<width := Nat.lt_of_lt_of_le (by decide : 6<7) hw
  obtain ⟨x,t,A,B,C,D,E,F,G,H,p⟩ :=
    Terminal17ElevenCommonFuture.caps_low11_high13_eleven_common_future
      width rows hc base hb k11 hentry h13one hv
  have cut19 := Terminal21NineSmall.caps_low11_high13_eleven_cut19_six_one
    width rows hc base hb k11 hentry h13one hv
  have q19six : (rows.getD (base+19) []).take 6=[6,7,14,11,6,12] := by
    rcases p.source with ps | ps
    · have xx : x=(8 : Fin 19) := Fin.ext ps.1
      have aa : A=(1 : Fin 2) := Fin.ext ps.2
      have q := p.original.q19
      rw [xx,aa] at q
      exact q.trans (Terminal17ElevenCommonFuture.eight_rows B C D).2.1
    · exact (Terminal17ElevenNinePorts.caps_low11_high13_eleven_sixth_nine_profile
        width rows hc base hb k11 hentry h13one hv (p.original.xval.symm.trans ps.1)).q19
  have q20six := Terminal17ElevenPhase21Sixth.caps_low11_high13_eleven_phase20_six_prefix
    width rows hc base hb k11 hentry h13one hv
  obtain ⟨v,d,vval,dcut,cut20,_image,_lower⟩ :=
    Terminal17ElevenPhase21Sixth.caps_phase20_sixth_five_link width rows hc base hb hw q20six
  have cover21 := Terminal17ElevenPhase21Sixth.caps_low11_high13_eleven_phase21_sixth_cover
    width rows hc base hb k11 hentry h13one hv
  have oldCorrelation :=
    (Terminal17ElevenPhase21Sixth.caps_low11_high13_eleven_phase20_seventh_correlation
      width rows hc base hb k11 hentry h13one hv).1
  have correlation : v.val+5=(rows.getD (base+21) []).getD 5 0+
      9*highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 6 := by
    rw [vval]
    exact oldCorrelation
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  have ports19 := edge_ports width (base+19) _ _
    (actual_edge width rows hc (base+19) (phase_lt base 19 hb (by decide)))
  have ports20 := edge_ports width (base+20) _ _
    (actual_edge width rows hc (base+20) (phase_lt base 20 hb (by decide)))
  let u0 := (rows.getD (base+19) []).getD 6 0
  have q19raw : (rows.getD (base+19) []).take 7=[6,7,14,11,6,12,u0] := by
    calc
      _ = (rows.getD (base+19) []).take 6 ++ [u0] :=
        take_succ_getD _ 6 (by rw [ports19.1]; exact lt6)
      _ = [6,7,14,11,6,12,u0] := congrArg (fun q : List Nat => q ++ [u0]) q19six
  have ub : u0≤18 := ports19.2.2.1 u0 (List.mem_of_mem_take (by rw [q19raw]; simp))
  let u : Fin 19 := ⟨u0,Nat.lt_succ_of_le ub⟩
  have uval : u.val=(rows.getD (base+19) []).getD 6 0 := rfl
  have q19fixed : (rows.getD (base+19) []).take 7=[6,7,14,11,6,12,u.val] := q19raw
  have q20fixed : (rows.getD (base+20) []).take 7=[12,15,9,3,14,5,v.val] := by
    have q := take_succ_getD (rows.getD (base+20) []) 6
      (by rw [ports20.1]; exact lt6)
    rw [q20six,←vval] at q
    exact q
  obtain ⟨c,craw,e19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 7 (by decide) hw 7 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 7 := craw
  have gate19 : (u.val+c.val)/10=1 := carry_gate _ _ 6 1 c.val u.val
    (by rw [ports19.1]; exact lt6) cut19 ccut.symm uval.symm
  change (rows.getD (base+20) []).take 7=
    (step 19 ((rows.getD (base+19) []).take 7) c.val).take 7 at e19
  rw [q19fixed] at e19
  have value20 : (rows.getD (base+20) []).getD 6 0=
      (step 19 [6,7,14,11,6,12,u.val] c.val).getD 6 0 := by
    have q := congrArg (fun q : List Nat => q.getD 6 0) e19
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,
      show 6<7 from by decide,↓reduceIte] using q
  have vformula := vval.trans (value20.trans (phase19_last u.val c.val))
  have tail := tail_selection u.val c.val v.val _ _
    (Nat.le_of_lt_succ u.isLt) (Nat.le_of_lt_succ c.isLt)
    (ports20.2.2.2.2.1 6) gate19 vformula cover21 correlation
  have ucover := tail_source_cover _ _ _ _ _ tail
  obtain ⟨k,hx,cut17⟩ : ∃ k : Fin 2, x.val=8+k.val ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=1-k.val := by
    rcases p.source with ps | ps
    · exact ⟨0,ps.1,p.original.acut.symm.trans ps.2⟩
    · exact ⟨1,ps.1,p.original.acut.symm.trans ps.2⟩
  have q17six : (rows.getD (base+17) []).take 6=[10,7,8,11,11,8+k.val] := by
    have q := p.original.q17six
    rw [hx] at q
    exact q
  let z0 := (rows.getD (base+17) []).getD 6 0
  have q17raw : (rows.getD (base+17) []).take 7=[10,7,8,11,11,8+k.val,z0] := by
    calc
      _ = (rows.getD (base+17) []).take 6 ++ [z0] :=
        take_succ_getD _ 6 (by rw [ports17.1]; exact lt6)
      _ = [10,7,8,11,11,8+k.val,z0] := congrArg (fun q : List Nat => q ++ [z0]) q17six
  have zb : z0≤18 := ports17.2.2.1 z0 (List.mem_of_mem_take (by rw [q17raw]; simp))
  let z : Fin 19 := ⟨z0,Nat.lt_succ_of_le zb⟩
  have zval : z.val=(rows.getD (base+17) []).getD 6 0 := rfl
  have q17 : (rows.getD (base+17) []).take 7=[10,7,8,11,11,8+k.val,z.val] := q17raw
  obtain ⟨a,araw,e17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 7 (by decide) hw 7 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7 := araw
  have q18 : (rows.getD (base+18) []).take 7=row18 k z a := by
    change (rows.getD (base+18) []).take 7=
      (step 17 ((rows.getD (base+17) []).take 7) a.val).take 7 at e17
    rw [q17] at e17
    exact e17
  obtain ⟨b,braw,e18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 7 (by decide) hw 7 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 7 := braw
  have q19 : (rows.getD (base+19) []).take 7=row19 k z a b := by
    change (rows.getD (base+19) []).take 7=
      (step 18 ((rows.getD (base+18) []).take 7) b.val).take 7 at e18
    rw [q18] at e18
    exact e18
  have gate17 : (z.val+a.val)/10=1-k.val := carry_gate _ _ 6 (1-k.val) a.val z.val
    (by rw [ports17.1]; exact lt6) cut17 acut.symm zval.symm
  have small19 : (row19 k z a b).take 6=[6,7,14,11,6,12] := by
    rw [←q19,List.take_take]
    exact q19six
  have urow : (row19 k z a b).getD 6 0=u.val :=
    (take_value _ _ 7 6 (by decide) q19).symm.trans uval.symm
  have sources := source_selection k z a b gate17 small19
    (by rw [urow]; exact ucover)
  rw [urow] at sources
  exact ⟨k,z,u,v,a,b,c,d,{
    original := ⟨x,t,A,B,C,D,E,F,G,H,p,hx⟩,
    index := take_value _ _ 6 5 (by decide) q17six,
    zval := zval, uval := uval, vval := vval,
    acut := acut, bcut := bcut, ccut := ccut, dcut := dcut,
    cut17 := cut17, cut19 := cut19, cut20 := cut20,
    q17 := q17, q18 := q18, q19 := q19, q19fixed := q19fixed, q20 := q20fixed,
    sources := sources, tail := tail }⟩

theorem caps_low11_high13_eleven_phase19_seventh_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11) :
    (rows.getD (base+19) []).getD 6 0=10 ∨
    (rows.getD (base+19) []).getD 6 0=11 ∨
    (rows.getD (base+19) []).getD 6 0=14 ∨
    (rows.getD (base+19) []).getD 6 0=15 := by
  obtain ⟨k,z,u,v,a,b,c,d,p⟩ := caps_low11_high13_eleven_seventh_profile
    width rows hc base hb k11 hentry h13one hv
  simpa only [p.uval] using tail_source_cover _ _ _ _ _ p.tail

theorem caps_low11_high13_eleven_nine_seventh
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11)
    (hsix : (rows.getD (base+17) []).getD 5 0=9) :
    ((rows.getD (base+17) []).getD 6 0=0 ∨ (rows.getD (base+17) []).getD 6 0=2) ∧
    (rows.getD (base+19) []).getD 6 0=10+2*(rows.getD (base+17) []).getD 6 0+
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7 := by
  obtain ⟨k,z,u,v,a,b,c,d,p⟩ := caps_low11_high13_eleven_seventh_profile
    width rows hc base hb k11 hentry h13one hv
  have k1 := index_nine k.val (p.index.symm.trans hsix)
  have selected := source_nine_projection k.val z.val a.val u.val p.sources k1
  simpa only [p.zval,p.uval,p.acut] using selected

#print axioms caps_low11_high13_eleven_seventh_profile
#print axioms caps_low11_high13_eleven_phase19_seventh_cover
#print axioms caps_low11_high13_eleven_nine_seventh
end W20ScalarT240.Terminal17ElevenSeventh
