import P196.W20ScalarT240.Terminal57SevenFourLargeFifthAlgebra
import P196.W20ScalarT240.Terminal56SixTwelveSixthActual
import P196.W20ScalarT240.ShiftedColumnDualTrap
import P196.W20ScalarT240.WidthFive

namespace W20ScalarT240.Terminal57SevenFourLargeFifth
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
open Terminal56SixTwelveSixth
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

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem getD_bound (q : List Nat) (i : Nat)
    (hq : ∀ x∈q, x≤18) : q.getD i 0≤18 := by
  induction q generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => exact hq x (by simp)
    | succ i =>
      exact ih i (by
        intro y hy
        exact hq y (by simp only [List.mem_cons]; exact Or.inr hy))

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem ten_lower (i a c : Nat) : 10≤10+4*i+2*a+c := by
  omega

private theorem high_zero_conflict (x h : Nat) (lower : 10≤x)
    (zero : (x+h)/10=0) : False := by
  omega

/-- A generic actual57 endpoint. The accepted selection supplies the
source57 cut4 and the destination61 cut3 on the identical actual rows. -/
theorem caps_phase57_seven_four_large_fifth_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (i : Fin 2)
    (entry : (rows.getD (base+57) []).take 5=[8,9,7,4,8+i.val]) : False := by
  have hw5 := caps_width_five width rows hc
  have h3 : (rows.getD (base+57) []).take 3=[8,9,7] := by
    simpa only [List.take_take] using congrArg (List.take 3) entry
  have full := Terminal57SixtyFive.caps_phase57_refined_profile
    width rows hc base hb 9 (Or.inr rfl) h3
  have fourth : (rows.getD (base+57) []).getD 3 0=4 :=
    take_value _ [8,9,7,4,8+i.val] 5 3 (by decide) entry
  have ports := four_ports
    (highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4)
    ((rows.getD (base+61) []).getD 1 0)
    ((rows.getD (base+61) []).getD 2 0)
    (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3)
    ((rows.getD (base+65) []).getD 1 0)
    (highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 2)
    (by simpa only [fourth] using full.selection)
  have edge57 := actual_edge width rows hc (base+57) (phase_lt base 57 hb (by decide))
  have ports57 := edge_ports width (base+57) _ _ edge57
  have index57 : 4<(rows.getD (base+57) []).length := by
    rw [ports57.1]
    exact Nat.lt_of_lt_of_le (by decide : 4<5) hw5
  have fifth57 : (rows.getD (base+57) []).getD 4 0=8+i.val :=
    take_value _ [8,9,7,4,8+i.val] 5 4 (by decide) entry
  obtain ⟨a,acut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 5 (by decide) hw5 5 (by decide)
  have link57 := highCarryAt_eq (rows.getD (base+57) [])
    (scalarCarry (base+57)) 4 index57
  rw [fifth57,←acut] at link57
  have gate57 : (8+i.val+a.val)/10=0 := link57.symm.trans ports.1
  change (rows.getD (base+58) []).take 5=
    (step 57 ((rows.getD (base+57) []).take 5) a.val).take 5 at out57
  rw [entry] at out57
  have q58 : (rows.getD (base+58) []).take 5=row58 i a := out57
  obtain ⟨b,bcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 5 (by decide) hw5 5 (by decide)
  change (rows.getD (base+59) []).take 5=
    (step 58 ((rows.getD (base+58) []).take 5) b.val).take 5 at out58
  rw [q58] at out58
  have q59 : (rows.getD (base+59) []).take 5=row59 i a b := out58
  obtain ⟨c,ccut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 5 (by decide) hw5 5 (by decide)
  change (rows.getD (base+60) []).take 5=
    (step 59 ((rows.getD (base+59) []).take 5) c.val).take 5 at out59
  rw [q59] at out59
  have q60 : (rows.getD (base+60) []).take 5=row60 i a b c := out59
  obtain ⟨d,dcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 5 (by decide) hw5 4 (by decide)
  change (rows.getD (base+61) []).take 4=
    (step 60 ((rows.getD (base+60) []).take 5) d.val).take 4 at out60
  rw [q60] at out60
  have q61 : (rows.getD (base+61) []).take 4=row61 i a b c d := out60
  have image := certificate i a b c d gate57
  have literal61 : (rows.getD (base+61) []).take 4=
      [7,6,9,10+4*i.val+2*a.val+c.val] := q61.trans image.2.2.2
  have nine : (rows.getD (base+61) []).getD 2 0=9 :=
    take_value _ [7,6,9,10+4*i.val+2*a.val+c.val] 4 2 (by decide) literal61
  have value61 : (rows.getD (base+61) []).getD 3 0=10+4*i.val+2*a.val+c.val :=
    take_value _ [7,6,9,10+4*i.val+2*a.val+c.val] 4 3 (by decide) literal61
  have cut61 := ports.2 nine
  have ports61 := edge_ports width (base+61) _ _
    (actual_edge width rows hc (base+61) (phase_lt base 61 hb (by decide)))
  have index61 : 3<(rows.getD (base+61) []).length := by
    rw [ports61.1]
    exact Nat.lt_of_lt_of_le (by decide : 3<5) hw5
  have link61 := highCarryAt_eq (rows.getD (base+61) [])
    (scalarCarry (base+61)) 3 index61
  have lower : 10≤(rows.getD (base+61) []).getD 3 0 := by
    rw [value61]
    exact ten_lower i.val a.val c.val
  exact high_zero_conflict _ _ lower (link61.symm.trans cut61)

private theorem phase54_previous (base : Nat) : base+54-1=base+53 := by
  omega

private theorem twelve_carry (l : Nat) (hl : l≤1) : (12+l)/10=1 := by
  omega

private theorem shifted54_zero_corner
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (h12 : (rows.getD (base+54) []).getD 4 0=12)
    (h9 : (rows.getD (base+54) []).getD 5 0=9)
    (h54 : highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 6=0)
    (h55 : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6=0) :
    False := by
  have facts53 := phase_facts base 53 hb (by decide)
  have facts54 := phase_facts base 54 hb (by decide)
  have edge53 := actual_edge width rows hc (base+53) facts53.1
  have edge54 := actual_edge width rows hc (base+54) facts54.1
  rw [facts53.2.1] at edge53
  rw [facts54.2.1] at edge54
  have previousPhase := phase54_previous base
  have edgeA : edgeB width (base+54-1) (rows.getD (base+53) [])
      (rows.getD (base+54) [])=true := by
    simpa only [previousPhase] using edge53
  have ports54 := edge_ports width (base+54) _ _ edge54
  have i4 : 4<(rows.getD (base+54) []).length := by
    rw [ports54.1]
    exact Nat.lt_of_lt_of_le (by decide : 4<6) hw6
  have i5 : 5<(rows.getD (base+54) []).length := by
    rw [ports54.1]
    exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6
  have link5 := lowCarryAt_succ (rows.getD (base+54) [])
    (leftLow (base+54) (cut (base+54))) 4 i4
  rw [h12] at link5
  have low5 : lowCarryAt (rows.getD (base+54) [])
      (leftLow (base+54) (cut (base+54))) 5=1 :=
    link5.trans (twelve_carry _ (ports54.2.2.2.1 4))
  have low6 := lowCarryAt_succ (rows.getD (base+54) [])
    (leftLow (base+54) (cut (base+54))) 5 i5
  rw [h9,low5] at low6
  have previous : highDigitAt (rows.getD (base+54) [])
      (scalarCarry (base+54)) 5=9 := by
    simpa only [h9,h54] using
      highDigitAt_eq (rows.getD (base+54) []) (scalarCarry (base+54)) 5 i5
  have target : highCarryAt (rows.getD (base+55) [])
      (scalarCarry ((base+54+1)%240)) 6=0 := by
    simpa only [facts54.2.1] using h55
  exact ShiftedColumnDualTrap.shifted_no_dual_trap width (base+54)
    (rows.getD (base+53) []) (rows.getD (base+54) []) (rows.getD (base+55) [])
    edgeA edge54
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    6 (by decide) hw6 low6 h54 target previous

private theorem profile_four_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (x U V W Z : Fin 19) (a b c d e : Fin 2)
    (p : Terminal56SixTwelveSixth.ActualProfile width rows base x U V W Z a b c d e)
    (hx : x.val=4) : False := by
  have ha := p.selected.2 hx
  have hu : U.val=9 := by
    simpa only [hx,ha] using p.image54
  have hz : Z.val=delayed (2*delayed 9 b.val+c.val) d.val := by
    simpa only [p.image56,p.image55,hu] using p.image57
  have choices := four_corner b.val c.val d.val e.val
    (Nat.le_of_lt_succ b.isLt) (Nat.le_of_lt_succ c.isLt)
    (Nat.le_of_lt_succ d.isLt) (Nat.le_of_lt_succ e.isLt)
    (by simpa only [hz] using p.gate57)
  rcases choices with ⟨hb0,hc0⟩ | h8 | h9
  · have value54 : (rows.getD (base+54) []).getD 4 0=12 :=
      take_value _ [5,1,11,12,12,U.val] 6 4 (by decide) p.q54
    exact shifted54_zero_corner width rows hc base hb
      (Nat.le_trans (by decide : 6≤7) p.width_seven)
      value54 (p.uval.symm.trans hu) (p.bcut.symm.trans hb0) (p.ccut.symm.trans hc0)
  · have hz8 : Z.val=8 := hz.trans h8
    exact caps_phase57_seven_four_large_fifth_excluded width rows hc base hb 0
      (by simpa only [hz8] using p.q57)
  · have hz9 : Z.val=9 := hz.trans h9
    exact caps_phase57_seven_four_large_fifth_excluded width rows hc base hb 1
      (by simpa only [hz9] using p.q57)

private theorem profile_six_high_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (x U V W Z : Fin 19) (a b c d e : Fin 2)
    (p : Terminal56SixTwelveSixth.ActualProfile width rows base x U V W Z a b c d e)
    (hx : x.val=6) (ha : a.val=1) : False := by
  have hu : U.val=13 := by
    simpa only [hx,ha] using p.image54
  have hz : Z.val=delayed (2*delayed 13 b.val+c.val) d.val := by
    simpa only [p.image56,p.image55,hu] using p.image57
  have value : Z.val=8+c.val := hz.trans
    (six_high_output b.val c.val d.val
      (Nat.le_of_lt_succ b.isLt) (Nat.le_of_lt_succ c.isLt) (Nat.le_of_lt_succ d.isLt))
  exact caps_phase57_seven_four_large_fifth_excluded width rows hc base hb c
    (by simpa only [value] using p.q57)

theorem caps_phase56_six_twelve_four_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h12 : (rows.getD (base+56) []).getD 4 0=12)
    (h4 : (rows.getD (base+53) []).getD 5 0=4) : False := by
  obtain ⟨x,U,V,W,Z,a,b,c,d,e,p⟩ :=
    caps_phase56_six_twelve_sixth_profile width rows hc base hb h56 h12
  exact profile_four_excluded width rows hc base hb x U V W Z a b c d e p
    (p.xval.trans h4)

theorem caps_phase56_six_twelve_six_high_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h12 : (rows.getD (base+56) []).getD 4 0=12)
    (h6 : (rows.getD (base+53) []).getD 5 0=6)
    (hhigh : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6=1) : False := by
  obtain ⟨x,U,V,W,Z,a,b,c,d,e,p⟩ :=
    caps_phase56_six_twelve_sixth_profile width rows hc base hb h56 h12
  exact profile_six_high_excluded width rows hc base hb x U V W Z a b c d e p
    (p.xval.trans h6) (p.acut.trans hhigh)

private theorem remove_four (x : Nat) (h : x∈[4,5,6]) (hne : x≠4) : x∈[5,6] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
  omega

private theorem binary_zero (a : Nat) (ha : a≤1) (hne : a≠1) : a=0 := by
  omega

/-- The full accepted/pending source history is retained by the profile
producer; these two projections add no original-caller premise. -/
theorem caps_phase56_six_twelve_five_six
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h12 : (rows.getD (base+56) []).getD 4 0=12) :
    (rows.getD (base+53) []).getD 5 0∈[5,6] ∧
    ((rows.getD (base+53) []).getD 5 0=6 →
      highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6=0) := by
  obtain ⟨x,U,V,W,Z,a,b,c,d,e,p⟩ :=
    caps_phase56_six_twelve_sixth_profile width rows hc base hb h56 h12
  have not_four : x.val≠4 :=
    fun hx => profile_four_excluded width rows hc base hb x U V W Z a b c d e p hx
  refine ⟨?_,?_⟩
  · have selected := remove_four x.val p.selected.1 not_four
    simpa only [p.xval] using selected
  · intro h6
    have hx : x.val=6 := p.xval.trans h6
    have not_one : a.val≠1 :=
      fun ha => profile_six_high_excluded width rows hc base hb x U V W Z a b c d e p hx ha
    exact p.acut.symm.trans (binary_zero a.val (Nat.le_of_lt_succ a.isLt) not_one)

#print axioms caps_phase57_seven_four_large_fifth_excluded
#print axioms caps_phase56_six_twelve_four_excluded
#print axioms caps_phase56_six_twelve_six_high_excluded
#print axioms caps_phase56_six_twelve_five_six

end W20ScalarT240.Terminal57SevenFourLargeFifth
