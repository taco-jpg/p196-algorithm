import P196.W20ScalarT240.Terminal61EightTwelveEighteenAlgebra
import P196.W20ScalarT240.Terminal65ThirdActual

namespace W20ScalarT240.Terminal61EightTwelveEighteen
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false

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

/-- The forbidden generic61 prefix conflicts with the actual65 source domain. -/
theorem caps_phase61_eight_twelve_eighteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+61) []).take 4=[7,8,12,18]) : False := by
  have hw : 4≤width := Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  obtain ⟨a,acut,out61⟩ := actual_forward width rows hc base hb
    61 (by decide) 4 (by decide) hw 4 (by decide)
  have q62 : (rows.getD (base+62) []).take 4=row62 a := by
    change (rows.getD (base+62) []).take 4=
      (step 61 ((rows.getD (base+61) []).take 4) a.val).take 4 at out61
    simpa only [hentry,row62] using out61
  obtain ⟨b,bcut,out62⟩ := actual_forward width rows hc base hb
    62 (by decide) 4 (by decide) hw 4 (by decide)
  have q63 : (rows.getD (base+63) []).take 4=row63 a b := by
    change (rows.getD (base+63) []).take 4=
      (step 62 ((rows.getD (base+62) []).take 4) b.val).take 4 at out62
    simpa only [q62,row63] using out62
  obtain ⟨c,ccut,out63⟩ := actual_forward width rows hc base hb
    63 (by decide) 4 (by decide) hw 4 (by decide)
  have q64 : (rows.getD (base+64) []).take 4=row64 a b c := by
    change (rows.getD (base+64) []).take 4=
      (step 63 ((rows.getD (base+63) []).take 4) c.val).take 4 at out63
    simpa only [q63,row64] using out63
  obtain ⟨d,dcut,out64⟩ := actual_forward width rows hc base hb
    64 (by decide) 4 (by decide) hw 2 (by decide)
  have q65 : (rows.getD (base+65) []).take 2=row65 a b c d := by
    change (rows.getD (base+65) []).take 2=
      (step 64 ((rows.getD (base+64) []).take 4) d.val).take 2 at out64
    simpa only [q64,row65] using out64
  have concrete65 : (rows.getD (base+65) []).take 2=[5,18] :=
    q65.trans (certificate a b c d).2.2.2
  have second65 : (rows.getD (base+65) []).getD 1 0=18 :=
    take_value _ _ 2 1 (by decide) concrete65
  have allowed := Terminal65Third.caps_phase65_source_cut_selection width rows hc base hb
  rw [second65] at allowed
  simp only [Terminal65Third.SourceSelection] at allowed
  omega

#print axioms caps_phase61_eight_twelve_eighteen_excluded
end W20ScalarT240.Terminal61EightTwelveEighteen

