import P196.Actual196NongrowthFourSixteenHistory

/-!
A sharper necessary third coefficient for the same six-row retained
[9,12] history. The physical chain allows only7 or16. The late actual
orbit's certified three-column language removes16. No global exclusion
or accepted-input change is asserted.
Strict compilation, replay, and dependency audit remain pending.
-/
namespace Actual196NongrowthNineTwelveSeven
open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open CarryHistory NormalizationBridge SevenColumnProjection Direct196Overflow
open SevenColumn
open Actual196NongrowthFourSixteenHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem prefix_two (q : Nat → Nat) :
    wordPrefix q 2=[q 0,q 1] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem two_values (q : Nat → Nat) (a b : Nat)
    (hp : wordPrefix q 2=[a,b]) : q 0=a ∧ q 1=b := by
  have h := (prefix_two q).symm.trans hp
  simpa using h

private theorem prefix_three (q : Nat → Nat) :
    wordPrefix q 3=[q 0,q 1,q 2] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem scalar_small_third
    (x y z b c p q : Nat)
    (hx : x≤18) (hy : y≤18) (hz : z≤3) (hp : p≤1) (hq : q≤1)
    (hb : b=(x+p)/10) (hc : c=(y+q)/10)
    (hxy : y+10*((x+1)/10+1)=x+13+b)
    (hyz : z+10*(y/10)=y+2+c) : x=7 ∨ x=16 := by
  have hbcase : b=0 ∨ b=1 := by omega
  have hxcase : (x+1)/10=0 ∨ (x+1)/10=1 := by omega
  have hycase : y/10=0 ∨ y/10=1 := by omega
  have hy2 : 2≤y := by omega
  rcases hycase with hyzero | hyone
  · omega
  · have hc1 : c=1 := by omega
    have hy10 : y=10 := by omega
    subst y
    rcases hxcase with hxl | hxl <;>
      rcases hbcase with hbl | hbl <;> omega

/-- The same six physical rows force the oldest third to be7 or16. -/
theorem nine_twelve_tail_third
    (U V W : Nat) (u v w s z k : Nat → Nat)
    (htail : NineTwelveTail U V W u v w s z k) :
    u 2=7 ∨ u 2=16 := by
  obtain ⟨hu0,hu1⟩ := two_values u 9 12 htail.prefix_u
  obtain ⟨hv0,hv1⟩ := two_values v 10 2 htail.prefix_v
  obtain ⟨hw0,hw1⟩ := two_values w 1 3 htail.prefix_w
  obtain ⟨hs0,hs1⟩ := two_values s 2 6 htail.prefix_s
  obtain ⟨hz0,hz1⟩ := two_values z 4 12 htail.prefix_z
  obtain ⟨hk0,hk1⟩ := two_values k 9 5 htail.prefix_k
  have hW := htail.width_w
  have hU := htail.width_u
  have hV := htail.width_v
  have hws1 : nextColumns w W 1=2*w 1 := by
    rw [htail.columns_ws 1 (by omega),hs1,hw1]
  have hsmallw := small_second_double w W htail.admissible_w
    hW htail.exit_w (by omega) (by omega) hws1
  rw [htail.columns_ws 2 (by omega)] at hsmallw
  have hsz1 : nextColumns s W 1=2*s 1 := by
    rw [htail.columns_sz 1 (by omega),hz1,hs1]
  have hsmalls := small_second_double s W htail.admissible_s
    hW htail.exit_s (by omega) (by omega) hsz1
  rw [htail.columns_sz 2 (by omega)] at hsmalls
  have hkn : nextColumns k W 1=2*k 1 := by
    simpa only [hk1,Nat.reduceMul] using htail.next_second
  have hsmallk := small_second_double k W htail.admissible_k
    hW htail.exit_k (by omega) (by omega) hkn
  have hzl1 : carry z 1=0 := by
    change (z 0+0)/10=0
    rw [hz0]
  have hzl2 : carry z 2=1 := by
    change (z 1+carry z 1)/10=1
    rw [hz1,hzl1]
  have hzb1 := carry_bounded z W htail.admissible_z.2.2.1 (W-1) (by omega)
  have hzb2 := carry_bounded z W htail.admissible_z.2.2.1 (W-2) (by omega)
  have hze1 := next_column_no_overflow z W 1 (by omega)
    htail.admissible_z.2.2.2.1 htail.exit_z
  simp only [Nat.reduceAdd] at hze1
  rw [htail.columns_zk 1 (by omega),hk1,hz1,hzl1,hzl2,
    show W-1-1=W-2 by omega] at hze1
  have hzr2 : carry z (W-2)=1 := by omega
  have hzl3 := carry_bounded z W htail.admissible_z.2.2.1 3 (by omega)
  have hze2 := next_column_no_overflow z W 2 (by omega)
    htail.admissible_z.2.2.2.1 htail.exit_z
  simp only [Nat.reduceAdd] at hze2
  rw [htail.columns_zk 2 (by omega),hzl2,hzr2,
    show W-1-2=W-3 by omega] at hze2
  have hzthird : z 2≤14 := by omega
  have hwthird : w 2≤3 := by omega
  have hul1 : carry u 1=0 := by
    change (u 0+0)/10=0
    rw [hu0]
  have hul2 : carry u 2=1 := by
    change (u 1+carry u 1)/10=1
    rw [hu1,hul1]
  have hvl1 : carry v 1=1 := by
    change (v 0+0)/10=1
    rw [hv0]
  have hvl2 : carry v 2=0 := by
    change (v 1+carry v 1)/10=0
    rw [hv1,hvl1]
  have hue1 := next_column_overflow_interior u U 1 (by decide)
    (by omega) htail.admissible_u.2.2.2.1 htail.exit_u
  simp only [Nat.reduceAdd,Nat.sub_self,Nat.sub_zero] at hue1
  rw [show U-1+1=U by omega,htail.columns_uv 1 (by omega),hv1,
    hu0,hu1,hul1,hul2,htail.exit_u] at hue1
  have hur1 : carry u (U-1)=1 := by omega
  have hve1 := next_column_overflow_interior v V 1 (by decide)
    (by omega) htail.admissible_v.2.2.2.1 htail.exit_v
  simp only [Nat.reduceAdd,Nat.sub_self,Nat.sub_zero] at hve1
  rw [show V-1+1=V by omega,htail.columns_vw 1 (by omega),hw1,
    hv0,hv1,hvl1,hvl2,htail.exit_v] at hve1
  have hvr1 : carry v (V-1)=0 := by omega
  have hul3 : carry u 3=(u 2+1)/10 := by
    change (u 2+carry u 2)/10=(u 2+1)/10
    rw [hul2]
  have hvl3 : carry v 3=v 2/10 := by
    change (v 2+carry v 2)/10=v 2/10
    rw [hvl2,Nat.add_zero]
  have hue2 := next_column_overflow_interior u U 2 (by decide)
    (by omega) htail.admissible_u.2.2.2.1 htail.exit_u
  simp only [Nat.reduceAdd] at hue2
  rw [show U-2+1=U-1 by omega,htail.columns_uv 2 (by omega),hu1,
    hul2,hul3,hur1] at hue2
  have hve2 := next_column_overflow_interior v V 2 (by decide)
    (by omega) htail.admissible_v.2.2.2.1 htail.exit_v
  simp only [Nat.reduceAdd] at hve2
  rw [show V-2+1=V-1 by omega,htail.columns_vw 2 (by omega),hv1,
    hvl2,hvl3,hvr1] at hve2
  have hud := (folded_carry_transition u U 2 (by omega)
    htail.admissible_u.2.2.2.1).2
  rw [show U-1-2=U-3 by omega] at hud
  have hvd := (folded_carry_transition v V 2 (by omega)
    htail.admissible_v.2.2.2.1).2
  rw [show V-1-2=V-3 by omega] at hvd
  exact scalar_small_third (u 2) (v 2) (w 2)
    (carry u (U-2)) (carry v (V-2))
    (carry u (U-3)) (carry v (V-3))
    (htail.admissible_u.2.2.1 2 (by omega))
    (htail.admissible_v.2.2.1 2 (by omega)) hwthird
    (carry_bounded u U htail.admissible_u.2.2.1 (U-3) (by omega))
    (carry_bounded v V htail.admissible_v.2.2.1 (V-3) (by omega))
    hud hvd (by omega) (by simpa only [Nat.add_zero] using hve2)

private theorem missing_nine_twelve_sixteen :
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [9,12,16])=none := by
  decide +kernel

/-- W3 is used only on the actual canonical [9,12] row at time at least100. -/
theorem actual_nine_twelve_tail_third_seven
    (t U V W : Nat) (d v w s z k : Nat → Nat)
    (ht : 100≤t) (hcan : Canonical (orbit 196 t) d U)
    (htail : NineTwelveTail U V W (columnSum d U) v w s z k) :
    columnSum d U 2=7 := by
  have hcases := nine_twelve_tail_third U V W (columnSum d U) v w s z k htail
  rcases hcases with hseven | hsixteen
  · exact hseven
  · obtain ⟨h0,h1⟩ := two_values (columnSum d U) 9 12 htail.prefix_u
    obtain ⟨_hwidth,hmem⟩ := ForwardPrefix.late_prefix_mem t U d hcan ht
    unfold Agent124.Forward.Mem at hmem
    rw [prefix_three,h0,h1,hsixteen,missing_nine_twelve_sixteen] at hmem
    exact False.elim (Bool.false_ne_true hmem)

private theorem scalar_older_third
    (x b q low : Nat) (hx : x≤18) (hq : q≤1)
    (hb : b=(x+q)/10)
    (hlow : low=x/10 ∨ low=(x+1)/10)
    (heq : x+b=4+10*low) : x=4 ∨ x=13 := by
  have hbcase : b=0 ∨ b=1 := by omega
  have hlcase : low=0 ∨ low=1 := by
    rcases hlow with h | h <;> omega
  rcases hbcase with hbc | hbc <;>
    rcases hlcase with hlc | hlc <;> omega

theorem eighteen_image_third_seven
    (r : Nat → Nat) (R : Nat)
    (hr : Admissible R r) (hR : 3≤R) (hc : carry r R=1)
    (h0 : r 0=18) (h1 : r 1=3 ∨ r 1=12)
    (hn1 : nextColumns r R 1=12) (hn2 : nextColumns r R 2=7) :
    r 2=4 ∨ r 2=13 := by
  have hl1 : carry r 1=1 := by
    change (r 0+0)/10=1
    rw [h0]
  have hd := (folded_carry_transition r R 2 (by omega) hr.2.2.2.1).2
  rw [show R-1-2=R-3 by omega] at hd
  have hb := carry_bounded r R hr.2.2.1 (R-3) (by omega)
  have hx := hr.2.2.1 2 (by omega)
  rcases h1 with hthree | htwelve
  · have hl2 : carry r 2=0 := by
      change (r 1+carry r 1)/10=0
      rw [hthree,hl1]
    have he1 := next_column_overflow_interior r R 1 (by decide)
      (by omega) hr.2.2.2.1 hc
    simp only [Nat.reduceAdd,Nat.sub_self,Nat.sub_zero] at he1
    rw [show R-1+1=R by omega,hn1,h0,hthree,hl1,hl2,hc] at he1
    have hr1 : carry r (R-1)=0 := by omega
    have hl3 : carry r 3=r 2/10 := by
      change (r 2+carry r 2)/10=r 2/10
      rw [hl2,Nat.add_zero]
    have he2 := next_column_overflow_interior r R 2 (by decide)
      (by omega) hr.2.2.2.1 hc
    simp only [Nat.reduceAdd] at he2
    rw [show R-2+1=R-1 by omega,hn2,hthree,hl2,hl3,hr1] at he2
    exact scalar_older_third (r 2) (carry r (R-2)) (carry r (R-3))
      (r 2/10) hx hb hd (Or.inl rfl) (by omega)
  · have hl2 : carry r 2=1 := by
      change (r 1+carry r 1)/10=1
      rw [htwelve,hl1]
    have he1 := next_column_overflow_interior r R 1 (by decide)
      (by omega) hr.2.2.2.1 hc
    simp only [Nat.reduceAdd,Nat.sub_self,Nat.sub_zero] at he1
    rw [show R-1+1=R by omega,hn1,h0,htwelve,hl1,hl2,hc] at he1
    have hr1 : carry r (R-1)=1 := by omega
    have hl3 : carry r 3=(r 2+1)/10 := by
      change (r 2+carry r 2)/10=(r 2+1)/10
      rw [hl2]
    have he2 := next_column_overflow_interior r R 2 (by decide)
      (by omega) hr.2.2.2.1 hc
    simp only [Nat.reduceAdd] at he2
    rw [show R-2+1=R-1 by omega,hn2,htwelve,hl2,hl3,hr1] at he2
    exact scalar_older_third (r 2) (carry r (R-2)) (carry r (R-3))
      ((r 2+1)/10) hx hb hd (Or.inr rfl) (by omega)

/-- The same canonical predecessor now retains its exact third coefficient. -/
theorem actual_nine_twelve_previous_ports
    (t U V W : Nat) (d v w s z k : Nat → Nat)
    (ht : 101≤t) (hcan : Canonical (orbit 196 t) d U)
    (htail : NineTwelveTail U V W (columnSum d U) v w s z k) :
    ∃ (r : Nat → Nat) (R : Nat),
      Canonical (orbit 196 (t-1)) r R ∧ 28≤R ∧ R+1=U ∧
      carry (columnSum r R) R=1 ∧
      (wordPrefix (columnSum r R) 3=[18,3,4] ∨
       wordPrefix (columnSum r R) 3=[18,3,13] ∨
       wordPrefix (columnSum r R) 3=[18,12,4] ∨
       wordPrefix (columnSum r R) 3=[18,12,13]) ∧
      ∀ i, i<U → nextColumns (columnSum r R) R i=columnSum d U i := by
  have hU := htail.width_u
  have hseven := actual_nine_twelve_tail_third_seven
    t U V W d v w s z k (by omega) hcan htail
  obtain ⟨_hu0,hu1⟩ := two_values (columnSum d U) 9 12 htail.prefix_u
  obtain ⟨r,R,hr,hR,hRU,hrc,hp,hcols⟩ :=
    actual_nine_twelve_previous t U V W d v w s z k ht hcan htail
  have hra := canonical_admissible _ _ _ hr
  have hn1 := (hcols 1 (by omega)).trans hu1
  have hn2 := (hcols 2 (by omega)).trans hseven
  have hchoice :
      wordPrefix (columnSum r R) 3=[18,3,4] ∨
      wordPrefix (columnSum r R) 3=[18,3,13] ∨
      wordPrefix (columnSum r R) 3=[18,12,4] ∨
      wordPrefix (columnSum r R) 3=[18,12,13] := by
    rcases hp with hthree | htwelve
    · obtain ⟨hr0,hr1⟩ := two_values (columnSum r R) 18 3 hthree
      have hx := eighteen_image_third_seven (columnSum r R) R
        hra (by omega) hrc hr0 (Or.inl hr1) hn1 hn2
      rcases hx with hfour | hthirteen
      · exact Or.inl (by rw [prefix_three,hr0,hr1,hfour])
      · exact Or.inr (Or.inl (by rw [prefix_three,hr0,hr1,hthirteen]))
    · obtain ⟨hr0,hr1⟩ := two_values (columnSum r R) 18 12 htwelve
      have hx := eighteen_image_third_seven (columnSum r R) R
        hra (by omega) hrc hr0 (Or.inr hr1) hn1 hn2
      rcases hx with hfour | hthirteen
      · exact Or.inr (Or.inr (Or.inl (by rw [prefix_three,hr0,hr1,hfour])))
      · exact Or.inr (Or.inr (Or.inr (by rw [prefix_three,hr0,hr1,hthirteen])))
  exact ⟨r,R,hr,hR,hRU,hrc,hchoice,hcols⟩

#print axioms nine_twelve_tail_third
#print axioms actual_nine_twelve_tail_third_seven
#print axioms actual_nine_twelve_previous_ports
end Actual196NongrowthNineTwelveSeven
