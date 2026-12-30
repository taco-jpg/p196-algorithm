import P196.W20ScalarT240.Terminal21ElevenFourthActual
import P196.W20ScalarT240.Terminal21ThirteenLowFourthReduced
import P196.W20ScalarT240.Terminal21ThirteenHighActual

namespace W20ScalarT240.Terminal17SixEightSelected
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row18 (j a : Fin 2) : List Nat :=
  (step 17 [10,7,6,8,9+j.val] a.val).take 5
def row19 (j a b : Fin 2) : List Nat :=
  (step 18 (row18 j a) b.val).take 5
def row20 (j a b c : Fin 2) : List Nat :=
  (step 19 (row19 j a b) c.val).take 5
def row21 (j a b c d : Fin 2) : List Nat :=
  (step 20 (row20 j a b c) d.val).take 4

theorem selected_trace : ∀ j a b c d : Fin 2,
    (row21 j a b c d).getD 2 0=12 ∨
    row21 j a b c d=[9,5,11,5+c.val] ∨
    row21 j a b c d=[9,5,13,3] := by
  decide +kernel

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤25) : base+t<240 := by omega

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
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [take_getD q n i hi] using value

private theorem two_covers_incompatible (v : Nat)
    (ha : v=15 ∨ v=16) (hb : v=10 ∨ v=14) : False := by omega

private theorem entry_twelve_excluded (a : Nat)
    (h : Terminal21TripleFuture.Entry 12 a) : False := by
  rcases h with h | h | h | h | h | h <;> omega

private theorem bit_zero (a : Nat) (ha : a≤1) (hne : a≠1) : a=0 := by omega

private theorem reduced_three_excluded (a : Nat)
    (h : Terminal21ThirteenLowFourth.ReducedFourthCover 3 a) : False := by
  rcases h with h | h | h | h | h | h | h <;> omega

theorem caps_phase21_eleven_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (q21 : (rows.getD (base+21) []).take 3=[9,5,11]) : False := by
  have target := Terminal21ElevenFourth.caps_phase21_eleven_target_cover
    width rows hc base hb (Terminal25WidthBoundary.caps_width_four width rows hc) q21
  exact two_covers_incompatible _
    target (Terminal25TwoValues.caps_phase25_two_values width rows hc base hb)

theorem caps_phase21_thirteen_three_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (q21 : (rows.getD (base+21) []).take 4=[9,5,13,3]) : False := by
  have hw := Terminal25WidthBoundary.caps_width_four width rows hc
  have triple : (rows.getD (base+21) []).take 3=[9,5,13] := by
    have cropped : ((rows.getD (base+21) []).take 4).take 3=[9,5,13] :=
      congrArg (List.take 3) q21
    simpa only [List.take_take] using cropped
  have ports := edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
  have cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3=0 :=
    bit_zero _ (ports.2.2.2.2.1 3)
      (fun h => Terminal21ThirteenHigh.caps_phase21_thirteen_high_excluded
        width rows hc base hb hw triple h)
  have prior := Terminal21ThirteenLowFourth.caps_phase21_thirteen_low_fourth_profile
    width rows hc base hb hw triple cut21
  have values := Terminal25TwoValues.caps_phase25_two_values width rows hc base hb
  have reduced := Terminal21ThirteenLowFourth.profile_reduce _ _ _ _ _ _ _ _ _ prior.1
    (by simpa only [take_getD _ 3 2 (by decide)] using values)
  have cover := Terminal21ThirteenLowFourth.reduced_fourth_cover
    _ _ _ _ _ _ _ _ _ reduced
  have value21 : (rows.getD (base+21) []).getD 3 0=3 :=
    take_value _ _ 4 3 (by decide) q21
  rw [value21] at cover
  exact reduced_three_excluded _ cover

theorem caps_phase17_six_eight_nine_ten_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (n : Nat) (hn : n=9 ∨ n=10)
    (q17 : (rows.getD (base+17) []).take 5=[10,7,6,8,n]) : False := by
  obtain ⟨j,hj⟩ : ∃ j : Fin 2, n=9+j.val := by
    rcases hn with rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  rw [hj] at q17
  obtain ⟨a,acut,e17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 5 (by decide) hw 5 (by decide)
  have q18 : (rows.getD (base+18) []).take 5=row18 j a := by
    change (rows.getD (base+18) []).take 5=
      (step 17 ((rows.getD (base+17) []).take 5) a.val).take 5 at e17
    rw [q17] at e17
    exact e17
  obtain ⟨b,bcut,e18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 5 (by decide) hw 5 (by decide)
  have q19 : (rows.getD (base+19) []).take 5=row19 j a b := by
    change (rows.getD (base+19) []).take 5=
      (step 18 ((rows.getD (base+18) []).take 5) b.val).take 5 at e18
    rw [q18] at e18
    exact e18
  obtain ⟨c,ccut,e19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 5 (by decide) hw 5 (by decide)
  have q20 : (rows.getD (base+20) []).take 5=row20 j a b c := by
    change (rows.getD (base+20) []).take 5=
      (step 19 ((rows.getD (base+19) []).take 5) c.val).take 5 at e19
    rw [q19] at e19
    exact e19
  obtain ⟨d,dcut,e20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 5 (by decide) hw 4 (by decide)
  have q21 : (rows.getD (base+21) []).take 4=row21 j a b c d := by
    change (rows.getD (base+21) []).take 4=
      (step 20 ((rows.getD (base+20) []).take 5) d.val).take 4 at e20
    rw [q20] at e20
    exact e20
  have trace := selected_trace j a b c d
  rw [←q21] at trace
  rcases trace with twelve | eleven | thirteen
  · have value21 : (rows.getD (base+21) []).getD 2 0=12 := by
      simpa only [take_getD _ 4 2 (by decide)] using twelve
    have entry := (Terminal21TripleFuture.caps_phase21_triple_profile
      width rows hc base hb).2.1
    rw [value21] at entry
    exact entry_twelve_excluded _ entry
  · have triple : (rows.getD (base+21) []).take 3=[9,5,11] := by
      have cropped : ((rows.getD (base+21) []).take 4).take 3=[9,5,11] :=
        congrArg (List.take 3) eleven
      simpa only [List.take_take] using cropped
    exact caps_phase21_eleven_excluded width rows hc base hb triple
  · exact caps_phase21_thirteen_three_excluded width rows hc base hb thirteen

#print axioms selected_trace
#print axioms caps_phase21_eleven_excluded
#print axioms caps_phase21_thirteen_three_excluded
#print axioms caps_phase17_six_eight_nine_ten_excluded
end W20ScalarT240.Terminal17SixEightSelected
