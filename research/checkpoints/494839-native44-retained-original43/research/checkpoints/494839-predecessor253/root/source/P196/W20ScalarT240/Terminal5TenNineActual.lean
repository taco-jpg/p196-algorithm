import P196.W20ScalarT240.Terminal5TenNineAlgebra
import P196.W20ScalarT240.Terminal9FiveThirteenActual
import P196.W20ScalarT240.Terminal0SixTenFourActual

namespace W20ScalarT240.Terminal5TenNine
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
open PrefixNextBaseTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem take_head (q : List Nat) (n : Nat) (hn : 0<n) :
    headDigit (q.take n)=headDigit q := by
  cases n with
  | zero => omega
  | succ n => cases q <;> rfl

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤13) : base+t<240 := by omega

theorem caps_phase5_7109_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (hentry : (rows.getD (base+5) []).take 3=[7,10,9]) : False := by
  obtain ⟨a,_aa,e5⟩ := caps_forward_prefix width rows hc base hb
    5 (by decide) 3 (by decide) hw 3 (by decide)
  have q6 : (rows.getD (base+6) []).take 3=row6 a := by
    change (rows.getD (base+6) []).take 3=
      (step 5 ((rows.getD (base+5) []).take 3) a.val).take 3 at e5
    simpa only [hentry,row6] using e5
  obtain ⟨b,_ba,e6⟩ := caps_forward_prefix width rows hc base hb
    6 (by decide) 3 (by decide) hw 3 (by decide)
  have q7 : (rows.getD (base+7) []).take 3=row7 a b := by
    change (rows.getD (base+7) []).take 3=
      (step 6 ((rows.getD (base+6) []).take 3) b.val).take 3 at e6
    simpa only [q6,row7] using e6
  obtain ⟨c,_ca,e7⟩ := caps_forward_prefix width rows hc base hb
    7 (by decide) 3 (by decide) hw 3 (by decide)
  have q8 : (rows.getD (base+8) []).take 3=row8 a b c := by
    change (rows.getD (base+8) []).take 3=
      (step 7 ((rows.getD (base+7) []).take 3) c.val).take 3 at e7
    simpa only [q7,row8] using e7
  obtain ⟨d,_da,e8⟩ := caps_forward_prefix width rows hc base hb
    8 (by decide) 3 (by decide) hw 2 (by decide)
  have q9 : (rows.getD (base+9) []).take 2=row9 a b c d := by
    change (rows.getD (base+9) []).take 2=
      (step 8 ((rows.getD (base+8) []).take 3) d.val).take 2 at e8
    simpa only [q8,row9] using e8
  have head6 : headDigit (row6 a)=15 := by
    have actual := caps_head_domain width rows hc (base+6)
      (phase_lt base 6 hb (by decide))
    have dom : headDomain (base+6)=[15] := by
      rcases hb with rfl | rfl | rfl <;> rfl
    have h := congrArg headDigit q6
    rw [take_head _ 3 (by decide)] at h
    exact h.symm.trans (by simpa only [dom,List.mem_singleton] using actual)
  have head9 : headDigit (row9 a b c d)=5 := by
    have actual := caps_head_domain width rows hc (base+9)
      (phase_lt base 9 hb (by decide))
    have dom : headDomain (base+9)=[5] := by
      rcases hb with rfl | rfl | rfl <;> rfl
    have h := congrArg headDigit q9
    rw [take_head _ 2 (by decide)] at h
    exact h.symm.trans (by simpa only [dom,List.mem_singleton] using actual)
  have final := q9.trans (ten_nine_certificate a b c d head6 head9)
  exact Terminal9FiveThirteen.caps_phase9_513_excluded width rows hc base hb
    (Nat.le_trans (by decide : 2≤3) hw) final

#print axioms caps_phase5_7109_excluded
end W20ScalarT240.Terminal5TenNine
