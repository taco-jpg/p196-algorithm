import P196.W20ScalarT240.Terminal11ZeroFiveFifthClosed

/-! Short-width boundary for the actual low phase11 caller.
Every prefix and scalar tail belongs to the SAME original capsB rows.
The accepted scalar-tail theorem retains the exact edgeB boundary;
no shortened trajectory, free boundary carry, or new census is used. -/
namespace W20ScalarT240.Terminal11LowWidthBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s<80) :
    base+s<240 := by
  omega

private theorem last_lt (n : Nat) (hn : 0<n) : n-1<n := by
  omega

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem scalar_of_full_prefix
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (hw : 0<width) (t : Nat) (ht : t<240) (p : List Nat)
    (hp : (rows.getD t []).take width=p) :
    scalar t=p.getD (width-1) 0 := by
  have tail := caps_scalar_tail width rows hc t ht
  change (rows.getD t []).getD (width-1) 0=scalar t at tail
  have cell : ((rows.getD t []).take width).getD (width-1) 0=p.getD (width-1) 0 :=
    congrArg (fun q : List Nat => q.getD (width-1) 0) hp
  rw [take_getD _ width (width-1) (last_lt width hw)] at cell
  exact tail.symm.trans cell

private theorem scalar_fifteen_ne_six
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    scalar (base+15)≠6 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem scalar_sixteen_ne_one_three
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    scalar (base+16)≠1 ∧ scalar (base+16)≠3 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem scalar_twelve_ne_three_twelve
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    scalar (base+12)≠3 ∧ scalar (base+12)≠12 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem small_width_cases (width : Nat)
    (hw : 3≤width) (hn : ¬6≤width) :
    width=3 ∨ width=4 ∨ width=5 := by
  omega

theorem caps_low11_width_three_excluded
    (rows : List (List Nat)) (hc : capsB 3 rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k.val]) : False := by
  obtain ⟨_r,_c,_d,_rr,_ca,_da,_q13,_p13,q15,_h15⟩ :=
    Terminal11ZeroFiveFourth.caps_phase13_low_profile 3 rows hc base hb k hentry
  have bad : scalar (base+15)=6 :=
    scalar_of_full_prefix 3 rows hc (by decide) (base+15)
      (phase_lt base 15 hb (by decide)) [8,11,6] q15
  exact scalar_fifteen_ne_six base hb bad

theorem caps_low11_width_four_excluded
    (rows : List (List Nat)) (hc : capsB 4 rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k.val]) : False := by
  have future := Terminal13LowFourth.caps_phase15_low11_future
    4 rows hc base hb (by decide) k hentry
  rcases future.2 with low | high
  · have bad : scalar (base+16)=1 :=
      scalar_of_full_prefix 4 rows hc (by decide) (base+16)
        (phase_lt base 16 hb (by decide)) [17,2,14,1] low.2.1
    exact (scalar_sixteen_ne_one_three base hb).1 bad
  · have bad : scalar (base+16)=3 :=
      scalar_of_full_prefix 4 rows hc (by decide) (base+16)
        (phase_lt base 16 hb (by decide)) [17,2,14,3] high.2.1
    exact (scalar_sixteen_ne_one_three base hb).2 bad

theorem caps_low11_width_five_excluded
    (rows : List (List Nat)) (hc : capsB 5 rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k.val]) : False := by
  obtain ⟨_j,_y,_a,_b,_c,_d,_yy,_aa,_ba,_ca,_da,_q11,_h11,_h13,
    source,_q13,_q14,_q15,_h14⟩ :=
    Terminal11ZeroFiveFifthClosed.caps_phase11_zero_five_good_profile
      5 rows hc base hb (by decide) k hentry
  rcases source with p | p | p | p
  · have bad : scalar (base+12)=3 :=
      scalar_of_full_prefix 5 rows hc (by decide) (base+12)
        (phase_lt base 12 hb (by decide)) [3,14,1+9*k.val,5,3] p.2.2.2
    exact (scalar_twelve_ne_three_twelve base hb).1 bad
  · have bad : scalar (base+12)=12 :=
      scalar_of_full_prefix 5 rows hc (by decide) (base+12)
        (phase_lt base 12 hb (by decide)) [3,14,1+9*k.val,5,12] p.2.2.2
    exact (scalar_twelve_ne_three_twelve base hb).2 bad
  · have bad : scalar (base+12)=3 :=
      scalar_of_full_prefix 5 rows hc (by decide) (base+12)
        (phase_lt base 12 hb (by decide)) [3,14,1+9*k.val,14,3] p.2.2.2
    exact (scalar_twelve_ne_three_twelve base hb).1 bad
  · have bad : scalar (base+12)=12 :=
      scalar_of_full_prefix 5 rows hc (by decide) (base+12)
        (phase_lt base 12 hb (by decide)) [3,14,1+9*k.val,14,12] p.2.2.2
    exact (scalar_twelve_ne_three_twelve base hb).2 bad

theorem caps_low11_width_six
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k.val]) :
    6≤width := by
  have hw := caps_width_three width rows hc
  by_cases hsix : 6≤width
  · exact hsix
  · rcases small_width_cases width hw hsix with rfl | rfl | rfl
    · exact False.elim (caps_low11_width_three_excluded rows hc base hb k hentry)
    · exact False.elim (caps_low11_width_four_excluded rows hc base hb k hentry)
    · exact False.elim (caps_low11_width_five_excluded rows hc base hb k hentry)

#print axioms caps_low11_width_three_excluded
#print axioms caps_low11_width_four_excluded
#print axioms caps_low11_width_five_excluded
#print axioms caps_low11_width_six
end W20ScalarT240.Terminal11LowWidthBoundary
