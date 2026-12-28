import P196.W20ScalarT240.Terminal49FiveTwoAlgebra
import P196.W20ScalarT240.Terminal49HistoryJoinActual
import P196.W20ScalarT240.Terminal53TwoFourthActual
import P196.W20ScalarT240.WidthFive

namespace W20ScalarT240.Terminal49FiveTwo
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤53) : base+s<240 := by
  omega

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
  have value := congrArg (fun s : List Nat => s.getD i 0) hp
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

private theorem joined_five (u v : Nat)
    (h : Terminal49HistoryJoin.JoinedThird u v 5) : u=0 ∧ v=0 := by
  simpa [Terminal49HistoryJoin.JoinedThird] using h

private theorem fourth_five (y a r : Nat)
    (h : Terminal49FourthFuture.FourthCover 0 0 5 y a r) :
    (y,a)∈[(4,0),(8,1),(9,0)] ∧ r∈[1,2] := by
  simpa [Terminal49FourthFuture.FourthCover] using h

private theorem pair53_two (s r : Nat)
    (hp : (s,r)∈Terminal53CarryDomain.pairDomain) (hr : r∈[1,2]) :
    s=10 ∧ r=2 := by
  simp only [Terminal53CarryDomain.pairDomain,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at hp hr
  omega

private theorem history_pair_two (q : List Nat)
    (h : q.take 2∈([[12,10],[12,14]] : List (List Nat)))
    (hs : q.getD 1 0=10) : q.take 2=[12,10] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h
  · exact h
  · have value : q.getD 1 0=14 := take_value _ _ 2 1 (by decide) h
    omega

/-- The original joined history, its depth4 inlets, and all four new depth5
inlets belong to the SAME actual rows. Only the phase52 output is cropped. -/
structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (y z : Fin 19) (a b c d e f g h : Fin 2) : Prop where
  prior : Terminal49HistoryJoin.JoinedProfile rows base 0 0 5 y a b c d
  zval : z.val=(rows.getD (base+49) []).getD 4 0
  ecut : e.val=highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 5
  fcut : f.val=highCarryAt (rows.getD (base+50) []) (scalarCarry (base+50)) 5
  gcut : g.val=highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 5
  hcut : h.val=highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 5
  q49 : (rows.getD (base+49) []).take 5=[10,6,5,y.val,z.val]
  q50 : (rows.getD (base+50) []).take 5=row50 y.val z e
  q51 : (rows.getD (base+51) []).take 5=row51 y.val z e f
  q52 : (rows.getD (base+52) []).take 5=row52 y.val z e f g
  q53 : (rows.getD (base+53) []).take 4=row53 y.val z e f g h
  choice : (y.val,a.val)∈[(4,0),(8,1),(9,0)]
  gate49 : (z.val+e.val)/10=a.val
  pair50 : (rows.getD (base+50) []).take 2=[0,13]
  pair51 : (rows.getD (base+51) []).take 2=[6,4]
  pair52 : (rows.getD (base+52) []).take 2=[13,8]
  entry53 : (rows.getD (base+53) []).take 3=[12,10,2]
  fourth53_bound : (rows.getD (base+53) []).getD 3 0≤10
  fourth53_not_mem : (rows.getD (base+53) []).getD 3 0∉[0,1,5,10]
  selected : Selection y.val z.val ((rows.getD (base+53) []).getD 3 0)

theorem caps_phase49_five_two_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hthird : (rows.getD (base+49) []).getD 2 0=5) :
    ∃ y z : Fin 19, ∃ a b c d e f g h : Fin 2,
      ActualProfile rows base y z a b c d e f g h := by
  have hw : 5≤width := caps_width_five width rows hc
  have hw4 : 4≤width := Nat.le_trans (by decide) hw
  obtain ⟨u,v,x,y,a,b,c,d,old⟩ :=
    Terminal49HistoryJoin.caps_phase49_joined_profile width rows hc base hb
  have xfive : x.val=5 := old.prior.xval.trans hthird
  have joined : Terminal49HistoryJoin.JoinedThird u.val v.val 5 := by
    simpa only [xfive] using old.joined
  obtain ⟨uzero,vzero⟩ := joined_five u.val v.val joined
  have eu : u=(0 : Fin 2) := Fin.ext uzero
  have ev : v=(0 : Fin 2) := Fin.ext vzero
  have ex : x=(5 : Fin 19) := Fin.ext xfive
  have prior : Terminal49HistoryJoin.JoinedProfile rows base 0 0 5 y a b c d := by
    simpa only [eu,ev,ex] using old
  have selection := fourth_five y.val a.val
    ((rows.getD (base+53) []).getD 2 0) prior.prior.selected
  obtain ⟨second53,third53⟩ := pair53_two _ _ prior.pair53 selection.2
  have history53 := prior.history 53 (by decide) (by decide)
  change (rows.getD (base+53) []).take 2∈
    ([[12,10],[12,14]] : List (List Nat)) at history53
  have pair53 : (rows.getD (base+53) []).take 2=[12,10] :=
    history_pair_two _ history53 second53

  have ports49 := edge_ports width (base+49) _ _
    (actual_edge width rows hc (base+49) (phase_lt base 49 hb (by decide)))
  have ports53 := edge_ports width (base+53) _ _
    (actual_edge width rows hc (base+53) (phase_lt base 53 hb (by decide)))
  have entry53 : (rows.getD (base+53) []).take 3=[12,10,2] := by
    calc
      _ = (rows.getD (base+53) []).take 2 ++
          [(rows.getD (base+53) []).getD 2 0] :=
        take_succ_getD _ 2 (by rw [ports53.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
      _ = [12,10] ++ [(rows.getD (base+53) []).getD 2 0] :=
        congrArg (fun q : List Nat => q ++ [(rows.getD (base+53) []).getD 2 0]) pair53
      _ = [12,10,2] := congrArg (fun n : Nat => [12,10] ++ [n]) third53
  have notmem := Terminal53TwoFourth.caps_phase53_two_fourth_not_mem
    width rows hc base hb hw4 entry53
  have pair50 : (rows.getD (base+50) []).take 2=[0,13] := prior.prior.pair50
  have pair51 : (rows.getD (base+51) []).take 2=[6,4] := prior.prior.pair51
  have pair52 : (rows.getD (base+52) []).take 2=[13,8] := prior.prior.pair52
  have q49four : (rows.getD (base+49) []).take 4=[10,6,5,y.val] := prior.prior.q49
  let value := (rows.getD (base+49) []).getD 4 0
  have q49raw : (rows.getD (base+49) []).take 5=[10,6,5,y.val,value] := by
    calc
      _ = (rows.getD (base+49) []).take 4 ++ [value] :=
        take_succ_getD _ 4 (by rw [ports49.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
      _ = [10,6,5,y.val,value] :=
        congrArg (fun q : List Nat => q ++ [value]) q49four
  have bound : value≤18 := ports49.2.2.1 value
    (List.mem_of_mem_take (by rw [q49raw]; simp))
  let z : Fin 19 := ⟨value,Nat.lt_succ_of_le bound⟩
  have q49 : (rows.getD (base+49) []).take 5=[10,6,5,y.val,z.val] := q49raw

  obtain ⟨e,eraw,e49⟩ := caps_forward_prefix width rows hc base hb
    49 (by decide) 5 (by decide) hw 5 (by decide)
  have ecut : e.val=highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 5 := eraw
  have q50 : (rows.getD (base+50) []).take 5=row50 y.val z e := by
    change (rows.getD (base+50) []).take 5=
      (step 49 ((rows.getD (base+49) []).take 5) e.val).take 5 at e49
    rw [q49] at e49
    exact e49
  obtain ⟨f,fraw,e50⟩ := caps_forward_prefix width rows hc base hb
    50 (by decide) 5 (by decide) hw 5 (by decide)
  have fcut : f.val=highCarryAt (rows.getD (base+50) []) (scalarCarry (base+50)) 5 := fraw
  have q51 : (rows.getD (base+51) []).take 5=row51 y.val z e f := by
    change (rows.getD (base+51) []).take 5=
      (step 50 ((rows.getD (base+50) []).take 5) f.val).take 5 at e50
    rw [q50] at e50
    exact e50
  obtain ⟨g,graw,e51⟩ := caps_forward_prefix width rows hc base hb
    51 (by decide) 5 (by decide) hw 5 (by decide)
  have gcut : g.val=highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 5 := graw
  have q52 : (rows.getD (base+52) []).take 5=row52 y.val z e f g := by
    change (rows.getD (base+52) []).take 5=
      (step 51 ((rows.getD (base+51) []).take 5) g.val).take 5 at e51
    rw [q51] at e51
    exact e51
  obtain ⟨h,hraw,e52⟩ := caps_forward_prefix width rows hc base hb
    52 (by decide) 5 (by decide) hw 4 (by decide)
  have hcut : h.val=highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 5 := hraw
  have q53 : (rows.getD (base+53) []).take 4=row53 y.val z e f g h := by
    change (rows.getD (base+53) []).take 4=
      (step 52 ((rows.getD (base+52) []).take 5) h.val).take 4 at e52
    rw [q52] at e52
    exact e52

  have gate49 : (z.val+e.val)/10=a.val := by
    have link := highCarryAt_eq (rows.getD (base+49) []) (scalarCarry (base+49)) 4
      (by rw [ports49.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
    have value49 := take_value _ _ 5 4 (by decide) q49
    rw [←prior.prior.acut,←ecut,value49] at link
    exact link.symm
  have small50 : (row50 y.val z e).take 2=[0,13] := by
    rw [←q50,List.take_take]
    exact pair50
  have small51 : (row51 y.val z e f).take 2=[6,4] := by
    rw [←q51,List.take_take]
    exact pair51
  have small52 : (row52 y.val z e f g).take 2=[13,8] := by
    rw [←q52,List.take_take]
    exact pair52
  have small53 : (row53 y.val z e f g h).take 3=[12,10,2] := by
    rw [←q53,List.take_take]
    exact entry53
  have checked := certificate y.val a.val z e f g h selection.1
    gate49 small50 small51 small52 small53
  have computedNot : (row53 y.val z e f g h).getD 3 0∉[0,1,5,10] := by
    rw [←q53,take_getD _ 4 3 (by decide)]
    exact notmem
  have value53 := take_value _ _ 4 3 (by decide) q53
  have upper53 : (rows.getD (base+53) []).getD 3 0≤10 := by
    rw [value53]
    exact checked.1
  have selected : Selection y.val z.val ((rows.getD (base+53) []).getD 3 0) := by
    rw [value53]
    exact checked.2 computedNot
  exact ⟨y,z,a,b,c,d,e,f,g,h,{
    prior := prior, zval := rfl,
    ecut := ecut, fcut := fcut, gcut := gcut, hcut := hcut,
    q49 := q49, q50 := q50, q51 := q51, q52 := q52, q53 := q53,
    choice := selection.1, gate49 := gate49,
    pair50 := pair50, pair51 := pair51, pair52 := pair52, entry53 := entry53,
    fourth53_bound := upper53, fourth53_not_mem := notmem, selected := selected }⟩

theorem caps_phase49_five_fifth_selection
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hthird : (rows.getD (base+49) []).getD 2 0=5) :
    Selection ((rows.getD (base+49) []).getD 3 0)
      ((rows.getD (base+49) []).getD 4 0)
      ((rows.getD (base+53) []).getD 3 0) := by
  obtain ⟨y,z,a,b,c,d,e,f,g,h,p⟩ :=
    caps_phase49_five_two_profile width rows hc base hb hthird
  simpa only [p.prior.prior.yval,p.zval] using p.selected

theorem caps_phase49_five_fifth_range
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hthird : (rows.getD (base+49) []).getD 2 0=5) :
    (rows.getD (base+49) []).getD 4 0∈[0,3,4,8,9,13,14,18] := by
  exact selected_fifth_range _ _ _
    (caps_phase49_five_fifth_selection width rows hc base hb hthird)

theorem caps_phase49_five_fourth53_range
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hthird : (rows.getD (base+49) []).getD 2 0=5) :
    (rows.getD (base+53) []).getD 3 0∈[2,3,4,6,7,8,9] := by
  exact selected_fourth_range _ _ _
    (caps_phase49_five_fifth_selection width rows hc base hb hthird)

#print axioms caps_phase49_five_two_profile
#print axioms caps_phase49_five_fifth_selection
#print axioms caps_phase49_five_fifth_range
#print axioms caps_phase49_five_fourth53_range
end W20ScalarT240.Terminal49FiveTwo
