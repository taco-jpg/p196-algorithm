import P196.W20ScalarT240.Terminal11OneSecondActual

/-! Required head14 excludes the boundary case [1,2,9] at phase11. -/
namespace W20ScalarT240.Terminal11OneTwoNineExcluded
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem step11_nine_one : step 11 [1,2,9] 1=[3,5,9] := by rfl
theorem step12_359 (a : Nat) (ha : a≤1) :
    step 12 [3,5,9] a=[8,14+a] := by
  have ac : a=0 ∨ a=1 := by omega
  rcases ac with rfl | rfl <;> rfl
theorem step13_high (a b : Nat) (ha : a≤1) (hb : b≤1) :
    (step 13 [8,14+a] b).take 1=[18] := by
  have ac : a=0 ∨ a=1 := by omega
  have bc : b=0 ∨ b=1 := by omega
  rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> rfl

private theorem take_head (q : List Nat) (n : Nat) (hn : 0<n) :
    headDigit (q.take n)=headDigit q := by
  cases n with
  | zero => omega
  | succ n => cases q <;> rfl
private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]
private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤14) : base+t<240 := by omega
private theorem nine_inlet (a : Nat) (ha : a≤1) (h : (9+a)/10=1) : a=1 := by omega

theorem caps_phase11_129_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (hentry : (rows.getD (base+11) []).take 3=[1,2,9]) : False := by
  have pair : (rows.getD (base+11) []).take 2=[1,2] := by
    have h := congrArg (fun q : List Nat => q.take 2) hentry
    simpa only [List.take_take] using h
  have prof := Terminal11OneSecond.caps_phase11_one_second_profile width rows hc base hb
    (Nat.le_trans (by decide : 2≤3) hw) 2 (by decide) pair
  have cut2 : highCarryAt (rows.getD (base+11) []) (scalarCarry (base+11)) 2=1 := by
    rcases prof with two | seven
    · exact two.2
    · exact False.elim ((by decide : (2:Nat)≠7) seven.1)
  obtain ⟨g,g_actual,e11⟩ := caps_forward_prefix width rows hc base hb
    11 (by decide) 3 (by decide) hw 3 (by decide)
  have gb : g.val≤1 := Nat.le_of_lt_succ g.isLt
  have value : (rows.getD (base+11) []).getD 2 0=9 := by
    have h : ((rows.getD (base+11) []).take 3).getD 2 0=9 :=
      congrArg (fun q : List Nat => q.getD 2 0) hentry
    rw [take_getD _ 3 2 (by decide)] at h
    exact h
  have len11 := (caps_head_data width rows hc (base+11)
    (phase_lt base 11 hb (by decide))).source_length
  have rec := highCarryAt_eq (rows.getD (base+11) []) (scalarCarry (base+11)) 2
    (by rw [len11]; exact Nat.lt_of_lt_of_le (by decide : 2<3) hw)
  have cut3 : highCarryAt (rows.getD (base+11) []) (scalarCarry (base+11)) 3=g.val :=
    g_actual.symm
  rw [value,cut3] at rec
  have gone : g.val=1 := nine_inlet g.val gb (rec.symm.trans cut2)
  have q12 : (rows.getD (base+12) []).take 3=[3,5,9] := by
    change (rows.getD (base+12) []).take 3=
      (step 11 ((rows.getD (base+11) []).take 3) g.val).take 3 at e11
    rw [hentry,gone,step11_nine_one] at e11
    exact e11
  obtain ⟨a,_aa,e12⟩ := caps_forward_prefix width rows hc base hb
    12 (by decide) 3 (by decide) hw 2 (by decide)
  have ab : a.val≤1 := Nat.le_of_lt_succ a.isLt
  have q13 : (rows.getD (base+13) []).take 2=[8,14+a.val] := by
    change (rows.getD (base+13) []).take 2=
      (step 12 ((rows.getD (base+12) []).take 3) a.val).take 2 at e12
    rw [q12,step12_359 a.val ab] at e12
    exact e12
  obtain ⟨b,_ba,e13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 2 (by decide) (Nat.le_trans (by decide : 2≤3) hw) 1 (by decide)
  have bb : b.val≤1 := Nat.le_of_lt_succ b.isLt
  have q14 : (rows.getD (base+14) []).take 1=[18] := by
    change (rows.getD (base+14) []).take 1=
      (step 13 ((rows.getD (base+13) []).take 2) b.val).take 1 at e13
    rw [q13,step13_high a.val b.val ab bb] at e13
    exact e13
  have hd14 := caps_head_domain width rows hc (base+14) (phase_lt base 14 hb (by decide))
  have dom14 : headDomain (base+14)=[17] := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have actual14 : headDigit (rows.getD (base+14) [])=17 := by
    simpa only [dom14,List.mem_singleton] using hd14
  have out14 : headDigit ((rows.getD (base+14) []).take 1)=18 := congrArg headDigit q14
  rw [take_head _ 1 (by decide)] at out14
  exact (by decide : (18:Nat)≠17) (out14.symm.trans actual14)

theorem caps_phase11_12_third_at_least_ten
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (n : Nat) (hentry : (rows.getD (base+11) []).take 3=[1,2,n]) : 10≤n := by
  have low := Terminal11OneSecond.caps_phase11_12_third_lower
    width rows hc base hb hw n hentry
  have hn : n≠9 := by
    intro eq
    exact caps_phase11_129_excluded width rows hc base hb hw (by simpa only [eq] using hentry)
  omega

#print axioms step11_nine_one
#print axioms step12_359
#print axioms step13_high
#print axioms caps_phase11_129_excluded
#print axioms caps_phase11_12_third_at_least_ten
end W20ScalarT240.Terminal11OneTwoNineExcluded
