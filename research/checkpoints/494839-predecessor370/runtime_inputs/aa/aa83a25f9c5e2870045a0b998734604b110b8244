import P196.W20ScalarT240.Terminal0SixTenFourAlgebra
import P196.W20ScalarT240.Terminal5TenFourExcludedActual
import P196.W20ScalarT240.Terminal0SixTenFifth
import P196.W20ScalarT240.Terminal76FifthThreeEarlyJoinActual

namespace W20ScalarT240.Terminal0SixTenFour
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

theorem caps_phase5_nine_nine_ten_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (n : Nat) (hn : n=9 ∨ n=10)
    (hentry : (rows.getD (base+5) []).take 3=[7,9,n]) : False := by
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
  have head6 : headDigit (row6 n a)=15 := by
    have actual := caps_head_domain width rows hc (base+6)
      (phase_lt base 6 hb (by decide))
    have dom : headDomain (base+6)=[15] := by
      rcases hb with rfl | rfl | rfl <;> rfl
    have h := congrArg headDigit q6
    rw [take_head _ 3 (by decide)] at h
    exact h.symm.trans (by simpa only [dom,List.mem_singleton] using actual)
  have head9 : headDigit (row9 n a b c d)=5 := by
    have actual := caps_head_domain width rows hc (base+9)
      (phase_lt base 9 hb (by decide))
    have dom : headDomain (base+9)=[5] := by
      rcases hb with rfl | rfl | rfl <;> rfl
    have h := congrArg headDigit q9
    rw [take_head _ 2 (by decide)] at h
    exact h.symm.trans (by simpa only [dom,List.mem_singleton] using actual)
  have nn : n<11 := by omega
  obtain ⟨shape,bound⟩ := nine_ten_certificate ⟨n,nn⟩ hn a b c d head6 head9
  exact Terminal5TenFourExcluded.caps_phase9_five_low_excluded
    width rows hc base hb (Nat.le_trans (by decide : 2≤3) hw)
    ((row9 n a b c d).getD 1 0) bound (q9.trans shape)

#print axioms caps_phase5_nine_nine_ten_excluded

theorem caps_base_1736104_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (hentry : (rows.getD base []).take 5=[17,3,6,10,4]) : False := by
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) hw
  have cut := (Terminal0SixTenFifth.caps_base_173610_low_fifth_profile
    width rows hc base hb hw 4 (by decide) hentry).2.1 rfl
  obtain ⟨a,_aa,e0⟩ := caps_forward_prefix width rows hc base hb
    0 (by decide) 5 (by decide) hw 4 (by decide)
  have q1 : (rows.getD (base+1) []).take 4=[11,9,7,5] := by
    change (rows.getD (base+1) []).take 4=
      (step 0 ((rows.getD base []).take 5) a.val).take 4 at e0
    rw [hentry,step0_four a] at e0
    exact e0
  obtain ⟨b,ba,e1⟩ := caps_forward_prefix width rows hc base hb
    1 (by decide) 4 (by decide) hw4 4 (by decide)
  have b1 : b.val=1 := ba.trans cut
  have q2 : (rows.getD (base+2) []).take 4=[3,9,15,11] := by
    change (rows.getD (base+2) []).take 4=
      (step 1 ((rows.getD (base+1) []).take 4) b.val).take 4 at e1
    rw [q1,b1,step1_four] at e1
    exact e1
  obtain ⟨c,_ca,e2⟩ := caps_forward_prefix width rows hc base hb
    2 (by decide) 4 (by decide) hw4 4 (by decide)
  have q3 : (rows.getD (base+3) []).take 4=[9,13,5,8] := by
    change (rows.getD (base+3) []).take 4=
      (step 2 ((rows.getD (base+2) []).take 4) c.val).take 4 at e2
    rw [q2,step2_four c] at e2
    exact e2
  obtain ⟨d,_da,e3⟩ := caps_forward_prefix width rows hc base hb
    3 (by decide) 4 (by decide) hw4 4 (by decide)
  have q4 : (rows.getD (base+4) []).take 4=[0,7,11,16+d.val] := by
    change (rows.getD (base+4) []).take 4=
      (step 3 ((rows.getD (base+3) []).take 4) d.val).take 4 at e3
    rw [q3,step3_four d] at e3
    exact e3
  obtain ⟨e,_ea,e4⟩ := caps_forward_prefix width rows hc base hb
    4 (by decide) 4 (by decide) hw4 3 (by decide)
  have q5 : (rows.getD (base+5) []).take 3=[7,9,9+d.val] := by
    change (rows.getD (base+5) []).take 3=
      (step 4 ((rows.getD (base+4) []).take 4) e.val).take 3 at e4
    rw [q4,step4_four d e] at e4
    exact e4
  have dd : 9+d.val=9 ∨ 9+d.val=10 := by omega
  exact caps_phase5_nine_nine_ten_excluded width rows hc base hb
    (Nat.le_trans (by decide : 3≤5) hw) (9+d.val) dd q5

theorem caps_next_base_1736104_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (hentry : (rows.getD ((base+80)%240) []).take 5=[17,3,6,10,4]) : False := by
  exact caps_base_1736104_excluded width rows hc (nextBase base)
    (nextBase_allowed base hb) hw hentry

#print axioms caps_base_1736104_excluded
#print axioms caps_next_base_1736104_excluded

theorem caps_phase76_12043_return_four_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (w z : Nat)
    (hentry : (rows.getD (base+76) []).take 7=[1,2,0,4,3,w,z])
    (hfour : (rows.getD ((base+80)%240) []).getD 4 0=4) : False := by
  obtain ⟨x,y,d,h,j,qnext,_rest⟩ :=
    Terminal76FifthThreeEarlyJoin.caps_phase76_12043_late_early_join
      width rows hc base hb hw w z hentry
  have value : (rows.getD ((base+80)%240) []).getD 4 0=x := by
    have h : ((rows.getD ((base+80)%240) []).take 6).getD 4 0=x :=
      congrArg (fun q : List Nat => q.getD 4 0) qnext
    rw [take_getD _ 6 4 (by decide)] at h
    exact h
  have x4 : x=4 := value.symm.trans hfour
  have next5 : (rows.getD ((base+80)%240) []).take 5=[17,3,6,10,4] := by
    have h := congrArg (fun q : List Nat => q.take 5) qnext
    simpa only [List.take_take,x4] using h
  exact caps_next_base_1736104_excluded width rows hc base hb
    (Nat.le_trans (by decide : 5≤7) hw) next5

#print axioms caps_phase76_12043_return_four_excluded
end W20ScalarT240.Terminal0SixTenFour
