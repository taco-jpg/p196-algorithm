import P196.W20ScalarT240.Terminal57FiveHighSixthForwardAlgebra
import P196.W20ScalarT240.Terminal59EightSixthActual

namespace W20ScalarT240.Terminal57FiveHighSixthForward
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

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (w x y : Fin 19) (a b c : Fin 2) : Prop where
  prior : ∃ i : Fin 11, ∃ u : Fin 19, ∃ d e f : Fin 2,
    Terminal59EightSixth.ActualProfile rows base i u d e f
  wval : w.val=(rows.getD (base+57) []).getD 3 0
  xval : x.val=(rows.getD (base+57) []).getD 4 0
  yval : y.val=(rows.getD (base+57) []).getD 5 0
  acut : a.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6
  bcut : b.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6
  ccut : c.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6
  q57 : (rows.getD (base+57) []).take 6=[8,9,5,w.val,x.val,y.val]
  q58 : (rows.getD (base+58) []).take 6=row58 w.val x y a
  q59 : (rows.getD (base+59) []).take 6=row59 w.val x y a b
  entry : (w.val=13 ∧ (x.val+(y.val+a.val)/10)/10=0) ∨
    (w.val=17 ∧ (x.val+(y.val+a.val)/10)/10=1)
  pair : Pairs ((row59 w.val x y a b).getD 4 0)
    (((row59 w.val x y a b).getD 5 0+c.val)/10)
  future : Terminal59EightSixth.Restrictions ((row59 w.val x y a b).getD 4 0)
    (((row59 w.val x y a b).getD 5 0+c.val)/10) ((row59 w.val x y a b).getD 5 0) c.val
  selected : Allowed w.val x.val y.val

theorem caps_phase57_five_high_sixth_forward_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hhigh : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17) :
    ∃ w x y : Fin 19, ∃ a b c : Fin 2, ActualProfile rows base w x y a b c := by
  obtain ⟨i,u,c,d,e,F⟩ := Terminal59EightSixth.caps_phase57_five_high_sixth_profile
    width rows hc base hb hfive hhigh
  have original : ∃ i : Fin 11, ∃ u : Fin 19, ∃ d e f : Fin 2,
      Terminal59EightSixth.ActualProfile rows base i u d e f := ⟨i,u,c,d,e,F⟩
  obtain ⟨w,x,v,A,B,C,D,p⟩ := F.prior
  have hw6 : 6≤width := Terminal55SevenFifth.caps_phase57_five_width_six
    width rows hc base hb hfive
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc _ (phase_lt base 57 hb (by decide)))
  let y0 := (rows.getD (base+57) []).getD 5 0
  have q57raw : (rows.getD (base+57) []).take 6=[8,9,5,w.val,x.val,y0] := by
    calc
      _ = (rows.getD (base+57) []).take 5 ++ [y0] :=
        take_succ_getD _ 5 (by rw [ports57.1]; omega)
      _ = [8,9,5,w.val,x.val,y0] := congrArg (fun q : List Nat => q ++ [y0]) p.q57
  have yb : y0≤18 := ports57.2.2.1 y0
    (List.mem_of_mem_take (by rw [q57raw]; simp))
  let y : Fin 19 := ⟨y0,Nat.lt_succ_of_le yb⟩
  have yval : y.val=(rows.getD (base+57) []).getD 5 0 := rfl
  have q57 : (rows.getD (base+57) []).take 6=[8,9,5,w.val,x.val,y.val] := q57raw
  obtain ⟨a,acut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 6 (by decide) hw6 6 (by decide)
  have q58 : (rows.getD (base+58) []).take 6=row58 w.val x y a := by
    change (rows.getD (base+58) []).take 6=
      (step 57 ((rows.getD (base+57) []).take 6) a.val).take 6 at out57
    simpa only [q57,row58] using out57
  obtain ⟨b,bcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 6 (by decide) hw6 6 (by decide)
  have q59 : (rows.getD (base+59) []).take 6=row59 w.val x y a b := by
    change (rows.getD (base+59) []).take 6=
      (step 58 ((rows.getD (base+58) []).take 6) b.val).take 6 at out58
    simpa only [q58,row59] using out58
  have cut57five : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=
      (y.val+a.val)/10 := by
    have rec := highCarryAt_eq (rows.getD (base+57) []) (scalarCarry (base+57)) 5
      (by rw [ports57.1]; omega)
    rw [←yval,←acut] at rec
    exact rec
  have cut57four : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=
      (x.val+(y.val+a.val)/10)/10 := by
    have rec := highCarryAt_eq (rows.getD (base+57) []) (scalarCarry (base+57)) 4
      (by rw [ports57.1]; omega)
    rw [←p.xval,cut57five] at rec
    exact rec
  have source : w.val=13 ∨ w.val=17 := by simpa only [p.wval] using hhigh
  have entry : (w.val=13 ∧ (x.val+(y.val+a.val)/10)/10=0) ∨
      (w.val=17 ∧ (x.val+(y.val+a.val)/10)/10=1) := by
    have remaining := p.prior.remaining
    rw [←p.wval,cut57four] at remaining
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at remaining
    omega
  have val59five : (row59 w.val x y a b).getD 4 0=
      (rows.getD (base+59) []).getD 4 0 :=
    (take_value _ _ 6 4 (by decide) q59).symm
  have val59six : (row59 w.val x y a b).getD 5 0=
      (rows.getD (base+59) []).getD 5 0 :=
    (take_value _ _ 6 5 (by decide) q59).symm
  have ports59 := edge_ports width (base+59) _ _
    (actual_edge width rows hc _ (phase_lt base 59 hb (by decide)))
  have cut59 : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=
      ((row59 w.val x y a b).getD 5 0+c.val)/10 := by
    have rec := highCarryAt_eq (rows.getD (base+59) []) (scalarCarry (base+59)) 5
      (by rw [ports59.1]; omega)
    rw [←val59six,←F.acut] at rec
    exact rec
  have pair : Pairs ((row59 w.val x y a b).getD 4 0)
      (((row59 w.val x y a b).getD 5 0+c.val)/10) := by
    rw [val59five,←cut59]
    simpa only [p.vval,p.ccut] using selected_pairs _ _ _ _ p.selection
  have actualFuture : Terminal59EightSixth.Restrictions
      ((rows.getD (base+59) []).getD 4 0)
      (highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5)
      ((rows.getD (base+59) []).getD 5 0)
      (highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6) := by
    simpa only [F.vval,F.ccut,F.uval,F.acut] using F.selected
  have future : Terminal59EightSixth.Restrictions ((row59 w.val x y a b).getD 4 0)
      (((row59 w.val x y a b).getD 5 0+c.val)/10) ((row59 w.val x y a b).getD 5 0) c.val := by
    rw [val59five,←cut59,val59six,F.acut]
    exact actualFuture
  exact ⟨w,x,y,a,b,c,{
    prior := original
    wval := p.wval
    xval := p.xval
    yval := yval
    acut := acut
    bcut := bcut
    ccut := F.acut
    q57 := q57
    q58 := q58
    q59 := q59
    entry := entry
    pair := pair
    future := future
    selected := certificate w.val x y a b c entry pair future }⟩

#print axioms caps_phase57_five_high_sixth_forward_profile

theorem caps_phase57_five_high_sixth_forward_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hhigh : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17) :
    Allowed ((rows.getD (base+57) []).getD 3 0)
      ((rows.getD (base+57) []).getD 4 0) ((rows.getD (base+57) []).getD 5 0) := by
  obtain ⟨w,x,y,a,b,c,p⟩ := caps_phase57_five_high_sixth_forward_profile
    width rows hc base hb hfive hhigh
  simpa only [p.wval,p.xval,p.yval] using p.selected

#print axioms caps_phase57_five_high_sixth_forward_values
end W20ScalarT240.Terminal57FiveHighSixthForward
