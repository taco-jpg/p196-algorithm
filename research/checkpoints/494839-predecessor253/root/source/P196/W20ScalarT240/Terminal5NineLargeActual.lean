import P196.W20ScalarT240.Terminal5NineLargeAlgebra
import P196.W20ScalarT240.Terminal0SixTenFourActual
import P196.W20ScalarT240.Terminal10ElevenNineExcluded
import P196.W20ScalarT240.Terminal11OneSecondActual

namespace W20ScalarT240.Terminal5NineLarge
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
open Terminal0SixTenFour
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem take_head (q : List Nat) (n : Nat) (hn : 0<n) :
    headDigit (q.take n)=headDigit q := by
  cases n with
  | zero => omega
  | succ n => cases q <;> rfl

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem extend_pair (q : List Nat) (a b : Nat)
    (hp : q.take 2=[a,b]) (hl : 3≤q.length) :
    q.take 3=[a,b,q.getD 2 0] := by
  cases q with
  | nil => simp at hl
  | cons x xs =>
    cases xs with
    | nil => simp at hl
    | cons y ys =>
      cases ys with
      | nil => simp at hl
      | cons z zs => simp_all

theorem caps_phase10_119_pair_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (hentry : (rows.getD (base+10) []).take 2=[11,9]) : False := by
  have ports := edge_ports width (base+10) _ _
    (actual_edge width rows hc (base+10) (by omega))
  have triple := extend_pair _ 11 9 hentry (by rw [ports.1]; exact hw)
  have bound : (rows.getD (base+10) []).getD 2 0≤18 :=
    ports.2.2.1 _ (List.mem_of_mem_take (by rw [triple]; simp))
  exact Terminal10ElevenNineExcluded.caps_phase10_119_excluded
    width rows hc base hb hw _ bound triple

#print axioms caps_phase10_119_pair_excluded

theorem caps_phase5_nine_third_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (n : Nat) (hentry : (rows.getD (base+5) []).take 3=[7,9,n]) :
    n=16 ∨ n=18 := by
  have lower := Terminal0SixTenFifth.caps_phase5_nine_third_lower
    width rows hc base hb hw n hentry
  have notlow : ¬(n=9 ∨ n=10) := by
    intro h
    exact caps_phase5_nine_nine_ten_excluded width rows hc base hb hw n h hentry
  have hn : 11≤n := by omega
  have ports := edge_ports width (base+5) _ _
    (actual_edge width rows hc (base+5) (by omega))
  have bound : n≤18 := ports.2.2.1 n (List.mem_of_mem_take (by rw [hentry]; simp))
  obtain ⟨a,_aa,e5⟩ := caps_forward_prefix width rows hc base hb
    5 (by decide) 3 (by decide) hw 3 (by decide)
  have q6 : (rows.getD (base+6) []).take 3=row6 n a := by
    change (rows.getD (base+6) []).take 3=
      (step 5 ((rows.getD (base+5) []).take 3) a.val).take 3 at e5
    simpa only [hentry,row6] using e5
  obtain ⟨b,_ba,e6⟩ := caps_forward_prefix width rows hc base hb
    6 (by decide) 3 (by decide) hw 3 (by decide)
  have q7 : (rows.getD (base+7) []).take 3=row7 n a b := by
    change (rows.getD (base+7) []).take 3=
      (step 6 ((rows.getD (base+6) []).take 3) b.val).take 3 at e6
    simpa only [q6,row7] using e6
  obtain ⟨c,_ca,e7⟩ := caps_forward_prefix width rows hc base hb
    7 (by decide) 3 (by decide) hw 3 (by decide)
  have q8 : (rows.getD (base+8) []).take 3=row8 n a b c := by
    change (rows.getD (base+8) []).take 3=
      (step 7 ((rows.getD (base+7) []).take 3) c.val).take 3 at e7
    simpa only [q7,row8] using e7
  obtain ⟨d,_da,e8⟩ := caps_forward_prefix width rows hc base hb
    8 (by decide) 3 (by decide) hw 2 (by decide)
  have q9 : (rows.getD (base+9) []).take 2=row9 n a b c d := by
    change (rows.getD (base+9) []).take 2=
      (step 8 ((rows.getD (base+8) []).take 3) d.val).take 2 at e8
    simpa only [q8,row9] using e8
  obtain ⟨e,_ea,e9⟩ := caps_forward_prefix width rows hc base hb
    9 (by decide) 2 (by decide) (Nat.le_trans (by decide : 2≤3) hw) 2 (by decide)
  have q10 : (rows.getD (base+10) []).take 2=row10 n a b c d e := by
    change (rows.getD (base+10) []).take 2=
      (step 9 ((rows.getD (base+9) []).take 2) e.val).take 2 at e9
    simpa only [q9,row10] using e9
  obtain ⟨f,_fa,e10⟩ := caps_forward_prefix width rows hc base hb
    10 (by decide) 2 (by decide) (Nat.le_trans (by decide : 2≤3) hw) 2 (by decide)
  have q11 : (rows.getD (base+11) []).take 2=row11 n a b c d e f := by
    change (rows.getD (base+11) []).take 2=
      (step 10 ((rows.getD (base+10) []).take 2) f.val).take 2 at e10
    simpa only [q10,row11] using e10
  have head6 : headDigit (row6 n a)=15 := by
    have actual := caps_head_domain width rows hc (base+6) (by omega)
    have dom : headDomain (base+6)=[15] := by
      rcases hb with rfl | rfl | rfl <;> rfl
    have eq := congrArg headDigit q6
    rw [take_head _ 3 (by decide)] at eq
    exact eq.symm.trans (by simpa only [dom,List.mem_singleton] using actual)
  have head9 : headDigit (row9 n a b c d)=5 := by
    have actual := caps_head_domain width rows hc (base+9) (by omega)
    have dom : headDomain (base+9)=[5] := by
      rcases hb with rfl | rfl | rfl <;> rfl
    have eq := congrArg headDigit q9
    rw [take_head _ 2 (by decide)] at eq
    exact eq.symm.trans (by simpa only [dom,List.mem_singleton] using actual)
  have head10 : headDigit (row10 n a b c d e)=11 := by
    have actual := caps_head_domain width rows hc (base+10) (by omega)
    have dom : headDomain (base+10)=[11] := by
      rcases hb with rfl | rfl | rfl <;> rfl
    have eq := congrArg headDigit q10
    rw [take_head _ 2 (by decide)] at eq
    exact eq.symm.trans (by simpa only [dom,List.mem_singleton] using actual)
  have head11 : headDigit (row11 n a b c d e f)=1 := by
    have actual := caps_head_domain width rows hc (base+11) (by omega)
    have dom : headDomain (base+11)=[1] := by
      rcases hb with rfl | rfl | rfl <;> rfl
    have eq := congrArg headDigit q11
    rw [take_head _ 2 (by decide)] at eq
    exact eq.symm.trans (by simpa only [dom,List.mem_singleton] using actual)
  have nn : n<19 := by omega
  obtain ⟨bound11,shape11,reduce⟩ := large_certificate ⟨n,nn⟩ hn a b c d e f
  have pair11 := q11.trans (shape11 head11)
  have prof := Terminal11OneSecond.caps_phase11_one_second_profile
    width rows hc base hb (Nat.le_trans (by decide : 2≤3) hw)
    ((row11 n a b c d e f).getD 1 0) bound11 pair11
  have notnine : (row10 n a b c d e).getD 1 0≠9 := by
    intro nine
    have pair10 := q10.trans (row10_pair ⟨n,nn⟩ a b c d e head10)
    rw [nine] at pair10
    exact caps_phase10_119_pair_excluded width rows hc base hb hw pair10
  exact reduce head6 head9 head10 head11 notnine (prof.imp And.left And.left)

#print axioms caps_phase5_nine_third_profile
end W20ScalarT240.Terminal5NineLarge
