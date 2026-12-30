import P196.W20ScalarT240.Terminal53NineFifthAlgebra
import P196.W20ScalarT240.Terminal49NineSurvivor

namespace W20ScalarT240.Terminal49FiveClosed
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
open Terminal53NineFifth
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

/-- The original phase49 third coefficient cannot be5. The width bound,
the phase53 prefix, and all three old cut4 values are derived from caps.
The four fresh cut5 inlets belong to the same actual53..56 rows. -/
theorem caps_phase49_five_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h49 : (rows.getD (base+49) []).getD 2 0=5) : False := by
  have hw5 : 5≤width := caps_width_five width rows hc
  have prior := Terminal49NineSurvivor.caps_phase49_five_nine_profile
    width rows hc base hb h49
  have ports53 := edge_ports width (base+53) _ _
    (actual_edge width rows hc _ (phase_lt base 53 hb (by decide)))
  let x0 := (rows.getD (base+53) []).getD 4 0
  have p53raw : (rows.getD (base+53) []).take 5=[12,10,2,9,x0] := by
    calc
      _ = (rows.getD (base+53) []).take 4 ++ [x0] :=
        take_succ_getD _ 4 (by
          rw [ports53.1]
          exact Nat.lt_of_lt_of_le (by decide : 4<5) hw5)
      _ = [12,10,2,9,x0] :=
        congrArg (fun q : List Nat => q ++ [x0]) prior.prefix53
  have xb : x0≤18 := ports53.2.2.1 x0
    (List.mem_of_mem_take (by rw [p53raw]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have p53 : (rows.getD (base+53) []).take 5=[12,10,2,9,x.val] := p53raw
  obtain ⟨a,acut,e53⟩ := actual_forward width rows hc base hb
    53 (by decide) 5 (by decide) hw5 5 (by decide)
  have p54 : (rows.getD (base+54) []).take 5=row54 x a := by
    change (rows.getD (base+54) []).take 5=
      (step 53 ((rows.getD (base+53) []).take 5) a.val).take 5 at e53
    simpa only [p53,row54] using e53
  obtain ⟨b,bcut,e54⟩ := actual_forward width rows hc base hb
    54 (by decide) 5 (by decide) hw5 5 (by decide)
  have p55 : (rows.getD (base+55) []).take 5=row55 x a b := by
    change (rows.getD (base+55) []).take 5=
      (step 54 ((rows.getD (base+54) []).take 5) b.val).take 5 at e54
    simpa only [p54,row55] using e54
  obtain ⟨c,ccut,e55⟩ := actual_forward width rows hc base hb
    55 (by decide) 5 (by decide) hw5 5 (by decide)
  have p56 : (rows.getD (base+56) []).take 5=row56 x a b c := by
    change (rows.getD (base+56) []).take 5=
      (step 55 ((rows.getD (base+55) []).take 5) c.val).take 5 at e55
    simpa only [p55,row56] using e55
  obtain ⟨d,dcut,e56⟩ := actual_forward width rows hc base hb
    56 (by decide) 5 (by decide) hw5 4 (by decide)
  have p57 : (rows.getD (base+57) []).take 4=row57 x a b c d := by
    change (rows.getD (base+57) []).take 4=
      (step 56 ((rows.getD (base+56) []).take 5) d.val).take 4 at e56
    simpa only [p56,row57] using e56
  have cut53 : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4=
      (x.val+a.val)/10 :=
    actual_cut4 width rows hc _ (phase_lt base 53 hb (by decide))
      hw5 [12,10,2,9,x.val] p53 a acut
  have cut54 := actual_cut4 width rows hc _ (phase_lt base 54 hb (by decide))
    hw5 (row54 x a) p54 b bcut
  have cut55 := actual_cut4 width rows hc _ (phase_lt base 55 hb (by decide))
    hw5 (row55 x a b) p55 c ccut
  have gate53 : (x.val+a.val)/10=1 := cut53.symm.trans prior.cut53_one
  have gate54 : ((row54 x a).getD 4 0+b.val)/10=0 :=
    cut54.symm.trans prior.cut54_zero
  have gate55 : ((row55 x a b).getD 4 0+c.val)/10=0 :=
    cut55.symm.trans prior.cut55_zero
  have fourth57 : (rows.getD (base+57) []).getD 3 0=
      (row57 x a b c d).getD 3 0 := take_value _ _ 4 3 (by decide) p57
  have gate57 := (Terminal57Fourth.caps_phase57_nine_fourth_selected
    width rows hc base hb prior.prefix57).1
  rw [fourth57] at gate57
  exact Terminal53NineFifth.certificate x a b c d gate53 gate54 gate55 gate57

#print axioms caps_phase49_five_excluded
end W20ScalarT240.Terminal49FiveClosed
