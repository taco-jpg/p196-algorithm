import P196.W20ScalarT240.Terminal49ThreeNineAlgebra
import P196.W20ScalarT240.Terminal49HistoryJoinActual

namespace W20ScalarT240.Terminal49ThreeNine
open ExceptionalPrefix ColumnNormalization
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

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem actual_cut3
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (hw : 4≤width)
    (p : List Nat) (hp : (rows.getD t []).take 4=p)
    (a : Fin 2) (ha : a.val=highCarryAt (rows.getD t []) (scalarCarry t) 4) :
    highCarryAt (rows.getD t []) (scalarCarry t) 3=(p.getD 3 0+a.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : 3<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 3<4) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) 3 =
        ((rows.getD t []).getD 3 0+
          highCarryAt (rows.getD t []) (scalarCarry t) 4)/10 :=
      highCarryAt_eq _ _ 3 hi
    _ = (p.getD 3 0+a.val)/10 := by
      rw [take_value _ _ 4 3 (by decide) hp,←ha]

private theorem crop (q p : List Nat) (n r : Nat) (hr : r≤n)
    (hp : q.take n=p) : q.take r=p.take r := by
  have value := congrArg (List.take r) hp
  simpa only [List.take_take,Nat.min_eq_left hr] using value

/-- The complete accepted history and all four original cut4 witnesses remain
present. The new quotient links refer to those SAME49..52 rows. -/
structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (y : Fin 19) (a b c d : Fin 2) : Prop where
  prior : Terminal49HistoryJoin.JoinedProfile rows base 1 1 9 y a b c d
  scalar : Profile y a b c d
  prefix50 : (rows.getD (base+50) []).take 3=[0,8,9]
  prefix51 : (rows.getD (base+51) []).take 3=[6,8,17]
  prefix52 : (rows.getD (base+52) []).take 3=[13,17,15]
  prefix53 : (rows.getD (base+53) []).take 2=[12,14]
  cut49 : highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 3=1
  cut50 : highCarryAt (rows.getD (base+50) []) (scalarCarry (base+50)) 3=0
  cut51 : highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 3=1
  link52 : highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 3=
    ((q52 y a b c).getD 3 0+d.val)/10
  selected : Selection y.val a.val b.val c.val
    ((rows.getD (base+53) []).getD 2 0)
    (highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 3)

private theorem normalize_joined
    (rows : List (List Nat)) (base : Nat) (u v : Fin 2) (x y : Fin 19)
    (a b c d : Fin 2)
    (p : Terminal49HistoryJoin.JoinedProfile rows base u v x y a b c d)
    (hu : u.val=1) (hv : v.val=1) (hx : x.val=9) :
    Terminal49HistoryJoin.JoinedProfile rows base 1 1 9 y a b c d := by
  have eu : u=(1 : Fin 2) := Fin.ext hu
  have ev : v=(1 : Fin 2) := Fin.ext hv
  have ex : x=(9 : Fin 19) := Fin.ext hx
  simpa only [eu,ev,ex] using p

theorem caps_phase49_three_nine_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+49) []).take 3=[10,3,9]) :
    ∃ y : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base y a b c d := by
  obtain ⟨u,v,x,y,a,b,c,d,p⟩ :=
    Terminal49HistoryJoin.caps_phase49_joined_profile width rows hc base hb
  have before : (rows.getD (base+49) []).getD 1 0=6+2*v.val-5*u.val :=
    take_value _ _ 4 1 (by decide) p.prior.q49
  have given : (rows.getD (base+49) []).getD 1 0=3 :=
    take_value _ _ 3 1 (by decide) hentry
  have flags := source_flags u.val v.val x.val p.joined (before.symm.trans given)
  have p : Terminal49HistoryJoin.JoinedProfile rows base 1 1 9 y a b c d :=
    normalize_joined rows base u v x y a b c d p flags.1 flags.2.1 flags.2.2
  have h49 : (rows.getD (base+49) []).take 4=[10,3,9,y.val] := p.prior.q49
  have h50 : (rows.getD (base+50) []).take 4=q50 y a := p.prior.q50
  have h51 : (rows.getD (base+51) []).take 4=q51 y a b := p.prior.q51
  have h52 : (rows.getD (base+52) []).take 4=q52 y a b c := p.prior.q52
  have h53 : (rows.getD (base+53) []).take 3=q53 y a b c d := p.prior.q53
  have value53one := take_value _ _ 3 1 (by decide) h53
  have value53two := take_value _ _ 3 2 (by decide) h53
  have target : ((q53 y a b c d).getD 1 0,(q53 y a b c d).getD 2 0)∈
      Terminal53CarryDomain.pairDomain := by
    have member := p.pair53
    rw [value53one,value53two] at member
    exact member
  have oldSource : SourcePairs y.val a.val :=
    source_pairs y.val a.val _ p.prior.selected
  have checked := certificate y a b c d oldSource target
  have fields := checked
  rcases fields with ⟨small50,small51,small52,small53,g49,g50,g51,sel⟩
  have hw : 4≤width := Terminal25WidthBoundary.caps_width_four width rows hc
  have l49 : highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 3=
      (y.val+a.val)/10 :=
    actual_cut3 width rows hc (base+49) (phase_lt base 49 hb (by decide))
      hw _ h49 a p.prior.acut
  have l50 := actual_cut3 width rows hc (base+50)
    (phase_lt base 50 hb (by decide)) hw _ h50 b p.prior.bcut
  have l51 := actual_cut3 width rows hc (base+51)
    (phase_lt base 51 hb (by decide)) hw _ h51 c p.prior.ccut
  have l52 := actual_cut3 width rows hc (base+52)
    (phase_lt base 52 hb (by decide)) hw _ h52 d p.prior.dcut
  have selected : Selection y.val a.val b.val c.val
      ((rows.getD (base+53) []).getD 2 0)
      (highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 3) := by
    rw [value53two,l52]
    exact sel
  exact ⟨y,a,b,c,d,{
    prior := p
    scalar := checked
    prefix50 := (crop _ _ 4 3 (by decide) h50).trans small50
    prefix51 := (crop _ _ 4 3 (by decide) h51).trans small51
    prefix52 := (crop _ _ 4 3 (by decide) h52).trans small52
    prefix53 := (crop _ _ 3 2 (by decide) h53).trans small53
    cut49 := l49.trans g49
    cut50 := l50.trans g50
    cut51 := l51.trans g51
    link52 := l52
    selected := selected
  }⟩

theorem caps_phase49_three_nine_selection
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+49) []).take 3=[10,3,9]) :
    Selection ((rows.getD (base+49) []).getD 3 0)
      (highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 4)
      (highCarryAt (rows.getD (base+50) []) (scalarCarry (base+50)) 4)
      (highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 4)
      ((rows.getD (base+53) []).getD 2 0)
      (highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 3) := by
  obtain ⟨y,a,b,c,d,p⟩ := caps_phase49_three_nine_profile width rows hc base hb hentry
  simpa only [p.prior.prior.yval,p.prior.prior.acut,p.prior.prior.bcut,
    p.prior.prior.ccut] using p.selected

theorem caps_phase49_three_nine_fixed_rows
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+49) []).take 3=[10,3,9]) :
    (rows.getD (base+50) []).take 3=[0,8,9] ∧
    (rows.getD (base+51) []).take 3=[6,8,17] ∧
    (rows.getD (base+52) []).take 3=[13,17,15] ∧
    (rows.getD (base+53) []).take 2=[12,14] ∧
    highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 3=1 ∧
    highCarryAt (rows.getD (base+50) []) (scalarCarry (base+50)) 3=0 ∧
    highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 3=1 := by
  obtain ⟨y,a,b,c,d,p⟩ := caps_phase49_three_nine_profile width rows hc base hb hentry
  exact ⟨p.prefix50,p.prefix51,p.prefix52,p.prefix53,p.cut49,p.cut50,p.cut51⟩

theorem caps_phase49_high_cut_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hcut : highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 2=1) :
    ∃ y : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base y a b c d := by
  exact caps_phase49_three_nine_profile width rows hc base hb
    (Terminal49HistoryJoin.caps_phase49_high_cut_nine width rows hc base hb hcut)

#print axioms caps_phase49_three_nine_profile
#print axioms caps_phase49_three_nine_selection
#print axioms caps_phase49_three_nine_fixed_rows
#print axioms caps_phase49_high_cut_profile
end W20ScalarT240.Terminal49ThreeNine
