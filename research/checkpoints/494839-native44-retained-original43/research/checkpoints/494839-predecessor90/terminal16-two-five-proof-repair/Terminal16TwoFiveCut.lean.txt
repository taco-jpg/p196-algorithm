import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.StationaryNineTail

/-! Original14/15 obstruction to the original16 prefix17,2,5.
Source complete only after the actual-cap proof below; native verification pending. -/
namespace W20ScalarT240.Terminal16TwoFiveCut
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem caps_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (t : Nat) (ht : t < 240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) []) = true := by
  have hh := hc
  simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at hh
  exact List.all_eq_true.mp hh.2 t (List.mem_range.mpr ht)

private theorem stationary_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t≠1) (he : partialEdgeB t Q Z c=true) :
    partialRaw t Q c=Z := by
  simp only [partialEdgeB,if_neg ha,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2

private theorem partial_bounds (t : Nat) (Q Z : List Nat) (c : Nat)
    (he : partialEdgeB t Q Z c = true) :
    (∀ x∈Q,x≤18) ∧ c≤1 := by
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  refine ⟨?_,he.1.1.2⟩
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp he.1.1.1.1.2 x hx)

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n<Q.length) :
    Q.take (n+1) = Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0 = Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

private theorem phase15_seventeen_two_five_inverse (p q c : Nat)
    (hp : p≤18) (hq : q≤18) (hc : c≤1)
    (hhead : 8+(8+(p+(q+c)/10)/10)%10=17)
    (hsecond : p%10+(p+(q+c)/10)%10=2)
    (hthird : (q+p/10)%10+(q+c)%10=5) :
    p=11 ∧ q=2 ∧ c=0 := by
  have hqbit : (q+c)/10≤1 := by omega
  have hpbit : (p+(q+c)/10)/10≤1 := by omega
  have hone : (p+(q+c)/10)/10=1 := by omega
  have pvalue : p=11 := by omega
  subst p
  have hzero : (q+c)/10=0 := by omega
  have hsmall : q+c<10 := by omega
  change (q+1)%10+(q+c)%10=5 at hthird
  have hlow : q+1<10 := by omega
  rw [Nat.mod_eq_of_lt hlow,Nat.mod_eq_of_lt hsmall] at hthird
  exact ⟨rfl,by omega,by omega⟩

private theorem phase14_seventeen_to_eleven (p k : Nat)
    (hp : p≤18) (hk : k≤1)
    (he : (p+1)%10+(17+(p+k)/10)%10=11) : p=3 ∨ p=12 := by
  have bits : (p+k)/10=0 ∨ (p+k)/10=1 := by omega
  rcases bits with bit | bit
  · rw [bit] at he
    change (p+1)%10+7=11 at he
    exact Or.inl (by omega)
  · rw [bit] at he
    change (p+1)%10+8=11 at he
    exact Or.inr (by omega)

private theorem phase14_eleven_two_inverse (p q c : Nat)
    (hp : p≤18) (hq : q≤18) (hc : c≤1)
    (hsecond : (p+1)%10+(17+(p+(q+c)/10)/10)%10=11)
    (hthird : (q+(p+1)/10)%10+(p+(q+c)/10)%10=2) :
    p=12 ∧ q=9 ∧ c=0 := by
  have hbit : (q+c)/10≤1 := by omega
  have dom := phase14_seventeen_to_eleven p ((q+c)/10) hp hbit hsecond
  rcases dom with rfl | rfl
  · change q%10+(3+(q+c)/10)%10=2 at hthird
    have hmod : (3+(q+c)/10)%10=3+(q+c)/10 := by omega
    rw [hmod] at hthird
    omega
  · change (q+1)%10+(12+(q+c)/10)%10=2 at hthird
    have hmod : (12+(q+c)/10)%10=2+(q+c)/10 := by omega
    rw [hmod] at hthird
    have checked : ∀ x : Fin 19, ∀ e : Fin 2,
        (x.val+1)%10+(2+(x.val+e.val)/10)=2 →
        x.val=9 ∧ e.val=0 := by
      decide +kernel
    have values := checked ⟨q,by omega⟩ ⟨c,by omega⟩ hthird
    exact ⟨rfl,values⟩

/-- The original16 prefix17,2,5 forces a complementary nine on the SAME
actual14 edge. The full physical edge, rather than a cropped witness alone,
excludes its forced target15 carry. -/
theorem caps_phase16_two_five_impossible
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h16 : (rows.getD (b+16) []).take 3=[17,2,5]) : False := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 16).take 3=[17,2,5] at h16
  have hw6 := caps_width_six width rows hc
  have hw3 : 3≤width := by omega
  have hlen (s : Nat) (hs : s≤16) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have append (s : Nat) (hs : s≤16) (k : Nat) (hk : k<3) :
      (Q s).take (k+1)=(Q s).take k++[a s k] := by
    exact take_succ_getD (Q s) k (by have := hlen s hs; omega)
  have bulk : (leftRow (b+14)).getD (cut (b+14)%20) 0=17 ∧
      (leftRow (b+15)).getD (cut (b+15)%20) 0=8 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head14 : a 14 0=17 :=
    (caps_head_bulk_except45 width rows hc (b+14) (by omega) (by omega)).trans bulk.1
  have head15 : a 15 0=8 :=
    (caps_head_bulk_except45 width rows hc (b+15) (by omega) (by omega)).trans bulk.2
  have p14 : (Q 14).take 3=[17,a 14 1,a 14 2] := by
    rw [append 14 (by decide) 2 (by decide),
      append 14 (by decide) 1 (by decide),append 14 (by decide) 0 (by decide)]
    change [a 14 0,a 14 1,a 14 2]=[17,a 14 1,a 14 2]
    rw [head14]
  have p15 : (Q 15).take 3=[8,a 15 1,a 15 2] := by
    rw [append 15 (by decide) 2 (by decide),
      append 15 (by decide) 1 (by decide),append 15 (by decide) 0 (by decide)]
    change [a 15 0,a 15 1,a 15 2]=[8,a 15 1,a 15 2]
    rw [head15]
  have e15 := caps_window_partial_edge width rows hc b hb
    15 (by decide) 3 (by decide) hw3
  change partialEdgeB 15 ((Q 15).take 3) ((Q 16).take 3) (c 15 3)=true at e15
  rw [p15,h16] at e15
  have g15 := partial_bounds _ _ _ _ e15
  have out15 := stationary_output 15 _ _ _ (by decide) e15
  have first15 := congrArg (fun P : List Nat => P.getD 0 0) out15
  have second15 := congrArg (fun P : List Nat => P.getD 1 0) out15
  have third15 := congrArg (fun P : List Nat => P.getD 2 0) out15
  change 8+(8+(a 15 1+(a 15 2+c 15 3)/10)/10)%10=17 at first15
  change (a 15 1)%10+(a 15 1+(a 15 2+c 15 3)/10)%10=2 at second15
  change (a 15 2+(a 15 1)/10)%10+(a 15 2+c 15 3)%10=5 at third15
  have pair15 := phase15_seventeen_two_five_inverse _ _ _
    (g15.1 _ (by simp)) (g15.1 _ (by simp)) g15.2 first15 second15 third15
  have exact15 : (Q 15).take 3=[8,11,2] := by
    rw [p15,pair15.1,pair15.2.1]
  have e14 := caps_window_partial_edge width rows hc b hb
    14 (by decide) 3 (by decide) hw3
  change partialEdgeB 14 ((Q 14).take 3) ((Q 15).take 3) (c 14 3)=true at e14
  rw [p14,exact15] at e14
  have g14 := partial_bounds _ _ _ _ e14
  have out14 := stationary_output 14 _ _ _ (by decide) e14
  have second14 := congrArg (fun P : List Nat => P.getD 1 0) out14
  have third14 := congrArg (fun P : List Nat => P.getD 2 0) out14
  change (a 14 1+1)%10+(17+(a 14 1+(a 14 2+c 14 3)/10)/10)%10=11 at second14
  change (a 14 2+(a 14 1+1)/10)%10+(a 14 1+(a 14 2+c 14 3)/10)%10=2 at third14
  have pair14 := phase14_eleven_two_inverse _ _ _
    (g14.1 _ (by simp)) (g14.1 _ (by simp)) g14.2 second14 third14
  have exact14 : (Q 14).take 3=[17,12,9] := by
    rw [p14,pair14.1,pair14.2.1]
  have actual14 : edgeB width (b+14) (Q 14) (Q 15)=true := by
    have he := caps_edge width rows hc (b+14) (by omega)
    have next : (b+14+1)%240=b+15 := by omega
    rw [next] at he
    exact he
  have ports : leftLow (b+14) (cut (b+14))=0 ∧
      clock (b+14)=1 ∧ advance (b+14)=0 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have source_low : lowCarry (b+14) (Q 14) 3=1 := by
    unfold lowCarry
    rw [exact14,ports.1]
    rfl
  exact StationaryNineTail.stationary_nine_tail_impossible
    width (b+14) (b+15) (Q 14) (Q 15) 3 actual14
    ports.2.1 ports.2.2 (by decide) hw3 pair14.2.1 source_low pair14.2.2 pair15.2.2

#print axioms caps_phase16_two_five_impossible

end W20ScalarT240.Terminal16TwoFiveCut
