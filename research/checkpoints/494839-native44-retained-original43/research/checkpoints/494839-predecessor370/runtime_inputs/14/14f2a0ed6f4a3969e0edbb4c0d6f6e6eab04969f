import P196.W20ScalarT240.Terminal60SeventeenLowerAlgebra
import P196.W20ScalarT240.Terminal57FiveHighFifthActual

namespace W20ScalarT240.Terminal60SeventeenLower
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
    (i : Fin 2) (x : Fin 19) (d : Fin 2) : Prop where
  xval : x.val=(rows.getD (base+60) []).getD 4 0
  dcut : d.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 5
  q60 : (rows.getD (base+60) []).take 5=[11,14,3,17+i.val,x.val]
  q61 : (rows.getD (base+61) []).take 4=
    (step 60 [11,14,3,17+i.val,x.val] d.val).take 4
  lower : 7≤(rows.getD (base+61) []).getD 3 0

theorem caps_phase60_seventeen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (i : Fin 2)
    (entry : (rows.getD (base+60) []).take 4=[11,14,3,17+i.val]) :
    ∃ x : Fin 19, ∃ d : Fin 2, ActualProfile rows base i x d := by
  have hw5 : 5≤width := caps_width_five width rows hc
  have ports := edge_ports width (base+60) _ _
    (actual_edge width rows hc _ (phase_lt base 60 hb (by decide)))
  let x0 := (rows.getD (base+60) []).getD 4 0
  have raw : (rows.getD (base+60) []).take 5=[11,14,3,17+i.val,x0] := by
    calc
      _ = (rows.getD (base+60) []).take 4 ++ [x0] :=
        take_succ_getD _ 4 (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide) hw5)
      _ = [11,14,3,17+i.val,x0] := congrArg (fun q : List Nat => q ++ [x0]) entry
  have xb : x0≤18 := ports.2.2.1 x0
    (List.mem_of_mem_take (by rw [raw]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have q60 : (rows.getD (base+60) []).take 5=[11,14,3,17+i.val,x.val] := raw
  obtain ⟨d,dcut,out⟩ := actual_forward width rows hc base hb
    60 (by decide) 5 (by decide) hw5 4 (by decide)
  have q61 : (rows.getD (base+61) []).take 4=
      (step 60 [11,14,3,17+i.val,x.val] d.val).take 4 := by
    change (rows.getD (base+61) []).take 4=
      (step 60 ((rows.getD (base+60) []).take 5) d.val).take 4 at out
    simpa only [q60] using out
  have lower : 7≤(rows.getD (base+61) []).getD 3 0 := by
    rw [take_value _ _ 4 3 (by decide) q61]
    exact fourth_lower i x d
  exact ⟨x,d,rfl,dcut,q60,q61,lower⟩

theorem caps_phase57_five_high_return_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (source : ((rows.getD (base+57) []).getD 3 0=13 ∧
        highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=0) ∨
      ((rows.getD (base+57) []).getD 3 0=17 ∧
        highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=1)) :
    Terminal57FiveGlobal.ActualProfile rows base ∧
    ∃ i : Fin 2, ∃ x : Fin 19, ∃ d : Fin 2,
      i.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 4 ∧
      ActualProfile rows base i x d := by
  have global := Terminal57FiveGlobal.caps_phase57_five_profile width rows hc base hb hfive
  obtain ⟨w,A,B,C,D,p⟩ := global.forward
  have chosen : (w.val=13 ∧ A.val=0) ∨ (w.val=17 ∧ A.val=1) := by
    simpa only [p.wval,p.acut] using source
  have bridge : Terminal57FiveHigh.row60 w.val A B C=[11,14,3,17+C.val] := by
    rcases chosen with ⟨hw,ha⟩ | ⟨hw,ha⟩
    · have ae : A=(0 : Fin 2) := Fin.ext ha
      rw [hw,ae]
      exact source_row60 0 B C
    · have ae : A=(1 : Fin 2) := Fin.ext ha
      rw [hw,ae]
      exact source_row60 1 B C
  have q60 := p.q60.trans bridge
  obtain ⟨x,d,next⟩ := caps_phase60_seventeen_profile width rows hc base hb C q60
  exact ⟨global,C,x,d,p.ccut,next⟩

theorem caps_phase57_five_high_return_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (source : ((rows.getD (base+57) []).getD 3 0=13 ∧
        highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=0) ∨
      ((rows.getD (base+57) []).getD 3 0=17 ∧
        highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=1)) :
    7≤(rows.getD (base+61) []).getD 3 0 := by
  obtain ⟨_prior,_i,_x,_d,_cut,p⟩ :=
    caps_phase57_five_high_return_profile width rows hc base hb hfive source
  exact p.lower

#print axioms caps_phase60_seventeen_profile
#print axioms caps_phase57_five_high_return_profile
#print axioms caps_phase57_five_high_return_lower
end W20ScalarT240.Terminal60SeventeenLower

