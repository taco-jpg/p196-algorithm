import P196.N76LiteralBridge.ScanReset

/-! Literal crop and high shift at an arbitrary physical column. -/
namespace N76LiteralBridge.FlatComplete
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.IntegerRows N76LiteralBridge.FrozenVector
open N76LiteralBridge.FlatValuation N228Construction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

private theorem sum_at (A B L H R T Z U : List Nat) (i j k : Nat)
    (hj : j = T.length+i) (hk : j = H.length+k)
    (hz : i < Z.length) (ha : j < A.length) (hb : k < B.length)
    (w : List.zipWith (·+·) (A++L) (H++(B++R)) = T++Z++U) :
    Z.getD i 0 = A.getD j 0 + B.getD k 0 := by
  have g : ∀ (P X S : List Nat) (n : Nat), n < X.length →
      ((P++X)++S).getD (P.length+n) 0 = X.getD n 0 := by
    intro P X S n hn
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left
      (by rw [List.length_append]; omega), List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  have hz' : (T++Z++U).getD j 0 = Z.getD i 0 := by rw [hj]; exact g _ _ _ _ hz
  have hb' : (H++(B++R)).getD j 0 = B.getD k 0 := by
    rw [hk,← List.append_assoc]; exact g _ _ _ _ hb
  have ha' : (A++L).getD j 0 = A.getD j 0 := by
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_left ha]
  have hzipped : j < (List.zipWith (·+·) (A++L) (H++(B++R))).length := by
    rw [w]; simp only [List.length_append]; omega
  have hl : j < (A++L).length := by rw [List.length_append]; omega
  have hr : j < (H++(B++R)).length := by simp only [List.length_append]; omega
  rw [← hz',← ha',← hb',← w]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hzipped,
    List.getElem?_eq_getElem hl,List.getElem?_eq_getElem hr,List.getElem_zipWith,
    Option.getD_some]

def cropCount (t : Nat) := 10*t/76

theorem literal_motion (t : Nat) :
    (literal t).targetLeft.length + cropCount t = cropCount (t+1) ∧
    (literal t).highLeft0.length = 1-t%2 ∧ (literal t).highLeft1.length = 1-t%2 := by
  have h : ∀ i : Fin 76,
      (tableFrame i.val).targetLeft.length + 10*i.val/76 = 10*(i.val+1)/76 ∧
      (tableFrame i.val).highLeft0.length = 1-i.val%2 ∧
      (tableFrame i.val).highLeft1.length = 1-i.val%2 := by decide +kernel
  have r := h ⟨t%76, Nat.mod_lt _ (by decide)⟩
  change (tableFrame (t%76)).targetLeft.length + 10*(t%76)/76 = 10*(t%76+1)/76 ∧
    (tableFrame (t%76)).highLeft0.length = 1-(t%76)%2 ∧
    (tableFrame (t%76)).highLeft1.length = 1-(t%76)%2 at r
  have decomp (n : Nat) : cropCount (t+n) =
      10*(t%76+n)/76 + 10*(t/76) := by
    unfold cropCount
    rw [show 10*(t+n) = 10*(t%76+n)+76*(10*(t/76)) by omega,
      Nat.add_mul_div_left _ _ (by decide)]
  have a := decomp 0
  rw [Nat.add_zero,Nat.add_zero] at a
  unfold literal
  rw [a,decomp 1,← Nat.add_assoc,r.1,show t%2=(t%76)%2 by omega]
  exact ⟨rfl,r.2⟩

theorem literal_interior (Q : Nat → List Nat) (h : First228 Q) (s i j k : Nat)
    (hj : j + cropCount s = i + cropCount (s+1)) (hk : k + (1-s%2) = j)
    (hl : 1 ≤ j) (hr : k+1 < (row Q s).length) :
    ∃ a b, a ≤ 1 ∧ b ≤ 1 ∧
      (2 ≤ j → ResetAt (row Q s) (j-2) a) ∧
      (k+2 < (row Q s).length → ResetAt (row Q s) (k+2) b) ∧
      (row Q (s+1)).getD i 0 =
        normTwo ((row Q s).getD (j-1) 0) ((row Q s).getD j 0) a +
        normTwo ((row Q s).getD (k+1) 0) ((row Q s).getD k 0) b := by
  obtain ⟨hb,_,hw,_⟩ := actual_row Q h s
  obtain ⟨_,lo,hi⟩ := frame_parameters (s%76) (Nat.mod_lt _ (by decide))
  obtain ⟨u,v,w⟩ := literal_motion s
  obtain ⟨a,ha,rA,eA⟩ := scan_low _ (literal s).lowIn hb lo j hl (by omega)
  obtain ⟨b,hb',rB,eB⟩ := scan_high _ (literal s).highIn hb hi k hr
  refine ⟨a,b,ha,hb',rA,rB,?_⟩
  rw [← eA,← eB]
  unfold frameWindow window at hw
  refine sum_at _ _ _ _ _ _ _ _ i j k ?_ ?_ ?_ ?_ ?_ hw
  · omega
  · split <;> omega
  · rw [row_width Q h s]; omega
  · rw [digits_length]; omega
  · rw [List.length_reverse,digits_length,List.length_reverse]; omega

#print axioms literal_motion
#print axioms literal_interior
end N76LiteralBridge.FlatComplete
