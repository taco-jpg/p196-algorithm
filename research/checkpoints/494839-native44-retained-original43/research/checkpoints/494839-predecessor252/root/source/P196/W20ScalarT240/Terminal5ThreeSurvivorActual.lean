import P196.W20ScalarT240.Terminal5ThreeSurvivorGate
import P196.W20ScalarT240.Terminal11OneTwoNineExcluded
import P196.W20ScalarT240.Terminal11OneSecondActual
import P196.W20ScalarT240.Terminal11TenFutureActual

/-! Attach the checked scalar certificate to the SAME actual row/carry family. -/
namespace W20ScalarT240.Terminal5ThreeSurvivor
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
open Terminal5ThreeFourSixFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option profiler true
set_option profiler.threshold 100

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

private theorem take_three_of_pair (q : List Nat) (v : Nat)
    (h : q.take 2=[1,v]) (hlen : 3≤q.length) : q.take 3=[1,v,q.getD 2 0] := by
  cases q with
  | nil => simp at hlen
  | cons x xs =>
    cases xs with
    | nil => simp at hlen
    | cons y ys =>
      cases ys with
      | nil => simp at hlen
      | cons z zs => simp_all

theorem caps_phase5_7103_survivor_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (k n : Nat) (hn : survivor k n)
    (hentry : (rows.getD (base+5) []).take 5=[7,10,3,k,n]) :
    highCarryAt (rows.getD (base+5) []) (scalarCarry (base+5)) 5=(if k=2 then 1 else 0) ∧
    highCarryAt (rows.getD (base+7) []) (scalarCarry (base+7)) 5=(if n=7 then 0 else 1) ∧
    highCarryAt (rows.getD (base+9) []) (scalarCarry (base+9)) 4=0 ∧
    highCarryAt (rows.getD (base+10) []) (scalarCarry (base+10)) 4=1 ∧
    highCarryAt (rows.getD (base+11) []) (scalarCarry (base+11)) 4=1 ∧
    (rows.getD (base+10) []).take 4=[11,0,9,9] ∧
    (rows.getD (base+11) []).take 4=[1,2,10,9] := by
  obtain ⟨a,_aa,e5⟩ := caps_forward_prefix width rows hc base hb
    5 (by decide) 5 (by decide) hw 5 (by decide)
  have q6 : (rows.getD (base+6) []).take 5=row6 k n a := by
    change (rows.getD (base+6) []).take 5=
      (step 5 ((rows.getD (base+5) []).take 5) a.val).take 5 at e5
    simpa only [hentry,row6] using e5
  obtain ⟨b,_ba,e6⟩ := caps_forward_prefix width rows hc base hb
    6 (by decide) 5 (by decide) hw 5 (by decide)
  have q7 : (rows.getD (base+7) []).take 5=row7 k n a b := by
    change (rows.getD (base+7) []).take 5=
      (step 6 ((rows.getD (base+6) []).take 5) b.val).take 5 at e6
    simpa only [q6,row7] using e6
  obtain ⟨c,_ca,e7⟩ := caps_forward_prefix width rows hc base hb
    7 (by decide) 5 (by decide) hw 5 (by decide)
  have q8 : (rows.getD (base+8) []).take 5=row8 k n a b c := by
    change (rows.getD (base+8) []).take 5=
      (step 7 ((rows.getD (base+7) []).take 5) c.val).take 5 at e7
    simpa only [q7,row8] using e7
  obtain ⟨d,_da,e8⟩ := caps_forward_prefix width rows hc base hb
    8 (by decide) 5 (by decide) hw 4 (by decide)
  have q9 : (rows.getD (base+9) []).take 4=row9 k n a b c d := by
    change (rows.getD (base+9) []).take 4=
      (step 8 ((rows.getD (base+8) []).take 5) d.val).take 4 at e8
    simpa only [q8,row9] using e8
  obtain ⟨e,_ea,e9⟩ := caps_forward_prefix width rows hc base hb
    9 (by decide) 4 (by decide) (Nat.le_trans (by decide : 4≤5) hw) 4 (by decide)
  have q10 : (rows.getD (base+10) []).take 4=row10 k n a b c d e := by
    change (rows.getD (base+10) []).take 4=
      (step 9 ((rows.getD (base+9) []).take 4) e.val).take 4 at e9
    simpa only [q9,row10] using e9
  obtain ⟨f,_fa,e10⟩ := caps_forward_prefix width rows hc base hb
    10 (by decide) 4 (by decide) (Nat.le_trans (by decide : 4≤5) hw) 4 (by decide)
  have q11 : (rows.getD (base+11) []).take 4=row11 k n a b c d e f := by
    change (rows.getD (base+11) []).take 4=
      (step 10 ((rows.getD (base+10) []).take 4) f.val).take 4 at e10
    simpa only [q10,row11] using e10
  obtain ⟨g,g_actual,_e11⟩ := caps_forward_prefix width rows hc base hb
    11 (by decide) 4 (by decide) (Nat.le_trans (by decide : 4≤5) hw) 4 (by decide)
  have head6 : headDigit (row6 k n a)=15 := by
    have actual := caps_head_domain width rows hc (base+6)
      (phase_lt base 6 hb (by decide))
    have dom : headDomain (base+6)=[15] := by
      rcases hb with rfl | rfl | rfl <;> rfl
    have h := congrArg headDigit q6
    rw [take_head _ 5 (by decide)] at h
    exact h.symm.trans (by simpa only [dom,List.mem_singleton] using actual)
  have head7 : headDigit (row7 k n a b)=10 := by
    have actual := caps_head_domain width rows hc (base+7)
      (phase_lt base 7 hb (by decide))
    have dom : headDomain (base+7)=[10] := by
      rcases hb with rfl | rfl | rfl <;> rfl
    have h := congrArg headDigit q7
    rw [take_head _ 5 (by decide)] at h
    exact h.symm.trans (by simpa only [dom,List.mem_singleton] using actual)
  have head8 : headDigit (row8 k n a b c)=1 := by
    have actual := caps_head_domain width rows hc (base+8)
      (phase_lt base 8 hb (by decide))
    have dom : headDomain (base+8)=[1] := by
      rcases hb with rfl | rfl | rfl <;> rfl
    have h := congrArg headDigit q8
    rw [take_head _ 5 (by decide)] at h
    exact h.symm.trans (by simpa only [dom,List.mem_singleton] using actual)
  have head9 : headDigit (row9 k n a b c d)=5 := by
    have actual := caps_head_domain width rows hc (base+9)
      (phase_lt base 9 hb (by decide))
    have dom : headDomain (base+9)=[5] := by
      rcases hb with rfl | rfl | rfl <;> rfl
    have h := congrArg headDigit q9
    rw [take_head _ 4 (by decide)] at h
    exact h.symm.trans (by simpa only [dom,List.mem_singleton] using actual)
  have head10 : headDigit (row10 k n a b c d e)=11 := by
    have actual := caps_head_domain width rows hc (base+10)
      (phase_lt base 10 hb (by decide))
    have dom : headDomain (base+10)=[11] := by
      rcases hb with rfl | rfl | rfl <;> rfl
    have h := congrArg headDigit q10
    rw [take_head _ 4 (by decide)] at h
    exact h.symm.trans (by simpa only [dom,List.mem_singleton] using actual)
  have head11 : headDigit (row11 k n a b c d e f)=1 := by
    have actual := caps_head_domain width rows hc (base+11)
      (phase_lt base 11 hb (by decide))
    have dom : headDomain (base+11)=[1] := by
      rcases hb with rfl | rfl | rfl <;> rfl
    have h := congrArg headDigit q11
    rw [take_head _ 4 (by decide)] at h
    exact h.symm.trans (by simpa only [dom,List.mem_singleton] using actual)
  have bounds : k<7 ∧ n<19 := by
    rcases hn with h | h <;> rcases h with ⟨hd,hz⟩ <;> omega
  obtain ⟨bound,shape,exclude⟩ := survivor_fifth_certificate
    ⟨k,bounds.1⟩ ⟨n,bounds.2⟩ hn a b c d e f g
  have pair : (rows.getD (base+11) []).take 2=[1,(row11 k n a b c d e f).getD 1 0] := by
    have h := congrArg (fun q : List Nat => q.take 2) q11
    have h2 : (rows.getD (base+11) []).take 2=(row11 k n a b c d e f).take 2 := by
      simpa only [List.take_take] using h
    exact h2.trans (shape head11)
  have prof := Terminal11OneSecond.caps_phase11_one_second_profile width rows hc base hb
    (Nat.le_trans (by decide : 2≤5) hw) ((row11 k n a b c d e f).getD 1 0) bound pair
  have value : (rows.getD (base+11) []).getD 2 0=(row11 k n a b c d e f).getD 2 0 := by
    have h := congrArg (fun q : List Nat => q.getD 2 0) q11
    dsimp only at h
    rw [take_getD _ 4 2 (by decide)] at h
    exact h
  have len11 := (caps_head_data width rows hc (base+11)
    (phase_lt base 11 hb (by decide))).source_length
  have value3 : (rows.getD (base+11) []).getD 3 0=(row11 k n a b c d e f).getD 3 0 := by
    have h := congrArg (fun q : List Nat => q.getD 3 0) q11
    dsimp only at h
    rw [take_getD _ 4 3 (by decide)] at h
    exact h
  have cutAt3 := highCarryAt_eq (rows.getD (base+11) []) (scalarCarry (base+11)) 3
    (by rw [len11]; exact Nat.lt_of_lt_of_le (by decide : 3<5) hw)
  have gEq : highCarryAt (rows.getD (base+11) []) (scalarCarry (base+11)) 4=g.val :=
    g_actual.symm
  rw [value3,gEq] at cutAt3
  have cut := highCarryAt_eq (rows.getD (base+11) []) (scalarCarry (base+11)) 2
    (by rw [len11]; exact Nat.lt_of_lt_of_le (by decide : 2<5) hw)
  rw [value,cutAt3] at cut
  have gate : compatible (row11 k n a b c d e f) g := by
    rcases prof with two | seven
    · exact Or.inl ⟨two.1,cut.symm.trans two.2⟩
    · exact Or.inr ⟨seven.1,cut.symm.trans seven.2⟩
  have lower : (row11 k n a b c d e f).getD 1 0=2 →
      10≤(row11 k n a b c d e f).getD 2 0 := by
    intro two
    have triple := take_three_of_pair (rows.getD (base+11) [])
      ((row11 k n a b c d e f).getD 1 0) pair (by rw [len11]; omega)
    rw [two,value] at triple
    exact Terminal11OneTwoNineExcluded.caps_phase11_12_third_at_least_ten
      width rows hc base hb (Nat.le_trans (by decide : 3≤5) hw)
      ((row11 k n a b c d e f).getD 2 0) triple
  have future : (row11 k n a b c d e f).getD 1 0=2 →
      (row11 k n a b c d e f).getD 2 0=10 →
      cut3 (row11 k n a b c d e f) g=1 := by
    intro two ten
    have triple := take_three_of_pair (rows.getD (base+11) [])
      ((row11 k n a b c d e f).getD 1 0) pair (by rw [len11]; omega)
    rw [two,value,ten] at triple
    have actual := Terminal11TenFuture.caps_phase11_1210_inlet_three_one
      width rows hc base hb (Nat.le_trans (by decide : 3≤5) hw) triple
    exact cutAt3.symm.trans actual
  obtain ⟨av,cv,ev,fv,gv,p10,p11⟩ :=
    exclude head6 head7 head8 head9 head10 head11 gate lower future
  exact ⟨_aa.symm.trans av,_ca.symm.trans cv,_ea.symm.trans ev,
    _fa.symm.trans fv,g_actual.symm.trans gv,q10.trans p10,q11.trans p11⟩

#print axioms caps_phase5_7103_survivor_profile
end W20ScalarT240.Terminal5ThreeSurvivor
