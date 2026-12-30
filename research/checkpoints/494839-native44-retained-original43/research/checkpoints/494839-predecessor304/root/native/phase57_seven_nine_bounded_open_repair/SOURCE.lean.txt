import P196.W20ScalarT240.Terminal57SevenNineBoundedAlgebra
import P196.W20ScalarT240.Terminal57SevenFourthRefined

namespace W20ScalarT240.Terminal57SevenNineBounded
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

private theorem bit_cases (a : Fin 2) : a.val=0 ∨ a.val=1 := by
  have bound := a.isLt
  omega

private theorem seven_zero_not_member :
    ¬ ((7,0)∈([(1,0),(1,1),(2,0),(3,0),(3,1),(4,0),(5,1),
      (6,0),(6,1),(7,1),(8,0),(8,1)] : List (Nat×Nat))) := by
  decide

private theorem opposite_zero (b c : Nat) (hb : b=0)
    (p : (b=0 ∧ c=1) ∨ (b=1 ∧ c=0)) : c=1 := by
  omega

/-- The bound is on the actual sixth coefficient. The source57 cut6,
source58 cut6, and later59/60/61 cuts are all independently obtained. -/
theorem caps_phase57_seven_nine_bounded_cut58_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+57) []).take 5=[8,9,7,7,9])
    (upper : (rows.getD (base+57) []).getD 5 0≤13) :
    highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5=0 := by
  have four : (rows.getD (base+57) []).take 4=[8,9,7,7] := by
    simpa only [List.take_take,List.take] using congrArg (List.take 4) hentry
  have hw6 := Terminal57SevenFourthFifth.caps_phase57_seven_fourth_width_six
    width rows hc base hb four
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤6) hw6
  obtain ⟨x,A,B,C,D,p⟩ :=
    Terminal57SevenFourthFifth.caps_phase57_seven_fourth_fifth_profile
      width rows hc base hb four
  have x9 : x.val=9 := p.zval.trans (take_value _ _ 5 4 (by decide) hentry)
  have scalar := Terminal57SevenFourthFifth.profile_nine_rows
    _ _ _ _ _ _ _ _ p.scalar x9
  have cut57one : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=1 :=
    p.acut.symm.trans scalar.1
  rcases bit_cases B with Bzero | Bone
  · exact p.bcut.symm.trans Bzero
  · have cut58one : highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5=1 :=
      p.bcut.symm.trans Bone
    let z : Fin 14 := ⟨(rows.getD (base+57) []).getD 5 0,Nat.lt_succ_of_le upper⟩
    have ports57 := edge_ports width (base+57) _ _
      (actual_edge width rows hc _ (phase_lt base 57 hb (by decide)))
    have q57 : (rows.getD (base+57) []).take 6=[8,9,7,7,9,z.val] := by
      calc
        _ = (rows.getD (base+57) []).take 5 ++ [z.val] :=
          take_succ_getD _ 5 (by
            rw [ports57.1]
            exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6)
        _ = [8,9,7,7,9,z.val] := congrArg (fun q : List Nat => q ++ [z.val]) hentry
    obtain ⟨a,acut,out57⟩ := actual_forward width rows hc base hb
      57 (by decide) 6 (by decide) hw6 6 (by decide)
    have q58 : (rows.getD (base+58) []).take 6=row58 z a := by
      change (rows.getD (base+58) []).take 6=
        (step 57 ((rows.getD (base+57) []).take 6) a.val).take 6 at out57
      simpa only [q57,row58] using out57
    have gate57 : (z.val+a.val)/10=1 := by
      have rec := actual_cut width rows hc (base+57) (phase_lt base 57 hb (by decide))
        5 hw6 _ q57 a acut
      exact rec.symm.trans cut57one
    obtain ⟨b,bcut,out58⟩ := actual_forward width rows hc base hb
      58 (by decide) 6 (by decide) hw6 6 (by decide)
    have gate58 : ((row58 z a).getD 5 0+b.val)/10=1 := by
      have rec := actual_cut width rows hc (base+58) (phase_lt base 58 hb (by decide))
        5 hw6 _ q58 b bcut
      exact rec.symm.trans cut58one
    obtain ⟨z9,aone,bone⟩ := seed z a b gate57 gate58
    have fixed58 : (rows.getD (base+58) []).take 6=[16,18,14,15,9,9] := by
      have eq := q58
      rw [row58,z9,aone,row58_fixed] at eq
      exact eq
    have q59 : (rows.getD (base+59) []).take 6=[15,16,14,11,6,0] := by
      change (rows.getD (base+59) []).take 6=
        (step 58 ((rows.getD (base+58) []).take 6) b.val).take 6 at out58
      rw [fixed58,bone,row59_fixed] at out58
      exact out58
    obtain ⟨c,ccut,out59⟩ := actual_forward width rows hc base hb
      59 (by decide) 6 (by decide) hw6 6 (by decide)
    have q60 : (rows.getD (base+60) []).take 6=[11,14,10,3,13,c.val] := by
      change (rows.getD (base+60) []).take 6=
        (step 59 ((rows.getD (base+59) []).take 6) c.val).take 6 at out59
      rw [q59,row60_fixed c] at out59
      exact out59
    obtain ⟨d,dcut,out60⟩ := actual_forward width rows hc base hb
      60 (by decide) 6 (by decide) hw6 5 (by decide)
    have q61 : (rows.getD (base+61) []).take 5=[7,6,4,7,4+c.val] := by
      change (rows.getD (base+61) []).take 5=
        (step 60 ((rows.getD (base+60) []).take 6) d.val).take 5 at out60
      rw [q60,row61_fixed c d] at out60
      exact out60
    obtain ⟨e,ecut,_out61⟩ := actual_forward width rows hc base hb
      61 (by decide) 5 (by decide) hw5 5 (by decide)
    have cut61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4=0 := by
      have rec := actual_cut width rows hc (base+61) (phase_lt base 61 hb (by decide))
        4 hw5 _ q61 e ecut
      exact rec.trans (cut61_zero c e)
    have value61 : (rows.getD (base+61) []).getD 3 0=7 :=
      take_value _ _ 5 3 (by decide) q61
    have paired := Terminal61SixFourFourth.caps_phase61_six_four_fourth_pairs
      width rows hc base hb p.entry61
    rw [value61,cut61] at paired
    exact False.elim (seven_zero_not_member paired)

theorem caps_phase57_seven_nine_bounded_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+57) []).take 5=[8,9,7,7,9])
    (upper : (rows.getD (base+57) []).getD 5 0≤13) :
    highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5=0 ∧
    highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=1 ∧
    (rows.getD (base+58) []).take 5=[16,18,14,15,9] ∧
    (rows.getD (base+59) []).take 5=[15,16,14,11,5] ∧
    (rows.getD (base+60) []).take 5=[11,14,10,3,12] ∧
    (rows.getD (base+61) []).take 4=[7,6,4,6] ∧
    highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 3=0 := by
  have four : (rows.getD (base+57) []).take 4=[8,9,7,7] := by
    simpa only [List.take_take,List.take] using congrArg (List.take 4) hentry
  have nine : (rows.getD (base+57) []).getD 4 0=9 :=
    take_value _ _ 5 4 (by decide) hentry
  have zero := caps_phase57_seven_nine_bounded_cut58_zero width rows hc base hb hentry upper
  have ports := Terminal57SevenFourthFifth.caps_phase57_seven_fourth_nine_ports
    width rows hc base hb four nine
  have one := opposite_zero _ _ zero ports
  obtain ⟨z,A,B,C,D,p⟩ :=
    Terminal57SevenFourthFifth.caps_phase57_seven_fourth_fifth_profile
      width rows hc base hb four
  have z9 : z.val=9 := p.zval.trans nine
  have bzero : B.val=0 := p.bcut.trans zero
  have cone : C.val=1 := p.ccut.trans one
  have scalar := Terminal57SevenFourthFifth.profile_nine_rows
    _ _ _ _ _ _ _ _ p.scalar z9
  have q58 := p.q58.trans scalar.2.1
  have q59 : (rows.getD (base+59) []).take 5=[15,16,14,11,5] := by
    simpa only [bzero] using p.q59.trans scalar.2.2.1
  have q60 : (rows.getD (base+60) []).take 5=[11,14,10,3,12] := by
    simpa only [bzero,cone] using p.q60.trans scalar.2.2.2.1
  have q61 : (rows.getD (base+61) []).take 4=[7,6,4,6] := by
    simpa only [bzero,cone] using p.q61.trans scalar.2.2.2.2
  have cut64 := Terminal57SevenFourthFifth.caps_phase57_seven_fourth_nine_cut64_eq
    width rows hc base hb four nine
  exact ⟨zero,one,q58,q59,q60,q61,cut64.trans zero⟩

#print axioms caps_phase57_seven_nine_bounded_cut58_zero
#print axioms caps_phase57_seven_nine_bounded_future
end W20ScalarT240.Terminal57SevenNineBounded
