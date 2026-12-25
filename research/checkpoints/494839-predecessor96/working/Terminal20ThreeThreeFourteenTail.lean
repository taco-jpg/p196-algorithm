import P196.W20ScalarT240.Terminal20ThreeFiveFourteenLowCore

/-! Original20 fifth3: actual18/19 physical carries force sixth14,seventh2,eighth16.
Complete source draft; independent source review and full native verification pending. -/
namespace W20ScalarT240.Terminal20ThreeThreeFourteenTail
open ExceptionalPrefix PrefixWindow45 JointChargeSupport Terminal20ThreeFiveFourteenLowCoreSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem carry_digit_bound (x y : Nat) (hx : x≤18) (hy : y≤1) :
    (x+y)/10≤1 := by omega

private theorem low19_carry_three : ∀ c : Fin 2,
    9+(9+c.val)%10=9 → c.val=1 := by
  decide +kernel
private theorem low19_fourth : ∀ p : Fin 19, ∀ c : Fin 2,
    (p.val+c.val)/10=1 →
    p.val%10+(p.val+c.val)%10=3 →
    p.val=11 ∧ c.val=1 := by
  decide +kernel
private theorem low19_sixth : ∀ p : Fin 19, ∀ c : Fin 2,
    (p.val+c.val)/10=0 →
    ((p.val+1)%10+(p.val+c.val)%10=5 ∨
      (p.val+1)%10+(p.val+c.val)%10=14) →
    (p.val=2 ∧ c.val=0) ∨ (p.val=6 ∧ c.val=1) := by
  decide +kernel
private theorem low19_seventh : ∀ p : Fin 19, ∀ c : Fin 2,
    (p.val+c.val)/10=1 →
    (p.val%10+(p.val+c.val)%10=2 ∨
      p.val%10+(p.val+c.val)%10=11) →
    (p.val=11 ∧ c.val=0) ∨ (p.val=15 ∧ c.val=1) := by
  decide +kernel
private theorem low19_eighth : ∀ p : Fin 19, ∀ c : Fin 2,
    (p.val+c.val)/10=0 →
    ((p.val+1)%10+(p.val+c.val)%10=7 ∨
      (p.val+1)%10+(p.val+c.val)%10=16) →
    (p.val=3 ∧ c.val=0) ∨ (p.val=7 ∧ c.val=1) := by
  decide +kernel
private theorem low18_fourth : ∀ p : Fin 19, ∀ c : Fin 2,
    (p.val+1)%10+(12+(p.val+c.val)/10)%10=11 →
    p.val=8 ∨ p.val=17 := by
  decide +kernel
private theorem low18_fifth : ∀ p q : Fin 19, ∀ c : Fin 2,
    (p.val=8 ∨ p.val=17) →
    (q.val+(p.val+1)/10)%10+(p.val+(q.val+c.val)/10)%10=11 →
    q.val=3 ∨ q.val=12 := by
  decide +kernel
private theorem low18_sixth_two : ∀ p q : Fin 19, ∀ c l : Fin 2,
    (p.val=3 ∨ p.val=12) →
    (q.val+(p.val+l.val)/10)%10+(p.val+(q.val+c.val)/10)%10=2 →
    p.val=12 ∧ q.val=9 ∧ c.val=0 ∧
      (q.val+(p.val+l.val)/10)/10=1 := by
  decide +kernel
private theorem low18_sixth_six : ∀ p q : Fin 19, ∀ c l : Fin 2,
    (p.val=3 ∨ p.val=12) →
    (q.val+(p.val+l.val)/10)%10+(p.val+(q.val+c.val)/10)%10=6 →
    q.val=3 ∨ q.val=12 := by
  decide +kernel
private theorem low18_seventh_upper : ∀ p q : Fin 19, ∀ c l : Fin 2,
    (p.val=3 ∨ p.val=12) →
    (q.val+(p.val+l.val)/10)%10+(p.val+(q.val+c.val)/10)%10≤13 := by
  decide +kernel
private theorem low18_seventh_eleven : ∀ p q : Fin 19, ∀ c l : Fin 2,
    (p.val=3 ∨ p.val=12) →
    (q.val+(p.val+l.val)/10)%10+(p.val+(q.val+c.val)/10)%10=11 →
    q.val=8 ∨ q.val=17 := by
  decide +kernel
private theorem low18_eighth_not_three : ∀ p q : Fin 19, ∀ c l : Fin 2,
    (p.val=8 ∨ p.val=17) →
    (q.val+(p.val+l.val)/10)%10+(p.val+(q.val+c.val)/10)%10≠3 := by
  decide +kernel
private theorem low18_eighth_seven : ∀ p q : Fin 19, ∀ c l : Fin 2,
    (p.val=8 ∨ p.val=17) →
    (q.val+(p.val+l.val)/10)%10+(p.val+(q.val+c.val)/10)%10=7 →
    p.val=17 ∧ q.val=9 ∧ c.val=0 ∧
      (q.val+(p.val+l.val)/10)/10=1 := by
  decide +kernel

theorem caps_phase20_three_three_five_fourteen_tail
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h20 : (rows.getD (b+20) []).take 4=[12,15,9,3])
    (hA : (rows.getD (b+20) []).getD 4 0=3)
    (hB : (rows.getD (b+20) []).getD 5 0=5 ∨
      (rows.getD (b+20) []).getD 5 0=14)
    (hC : (rows.getD (b+20) []).getD 6 0=2 ∨
      (rows.getD (b+20) []).getD 6 0=11)
    (hD : (rows.getD (b+20) []).getD 7 0=7 ∨
      (rows.getD (b+20) []).getD 7 0=16) :
    let Q (s : Nat) := rows.getD (b+s) []
    8≤width ∧
    (Q 20).take 8=[12,15,9,3,3,14,2,16] ∧
    (Q 19).take 8=[6,7,9,11,11,6,11,7] ∧
    highCarry (b+19) (Q 19) 4=1 ∧ highCarry (b+19) (Q 19) 5=0 ∧
    highCarry (b+19) (Q 19) 6=1 ∧ highCarry (b+19) (Q 19) 7=0 ∧
    highCarry (b+19) (Q 19) 8=1 ∧
    (Q 18).take 8=[1,15,12,(Q 18).getD 3 0,(Q 18).getD 4 0,
      (Q 18).getD 5 0,17,9] ∧
    ((Q 18).getD 3 0=8 ∨ (Q 18).getD 3 0=17) ∧
    ((Q 18).getD 4 0=3 ∨ (Q 18).getD 4 0=12) ∧
    ((Q 18).getD 5 0=3 ∨ (Q 18).getD 5 0=12) ∧
    highCarry (b+18) (Q 18) 8=0 ∧ lowCarry (b+18) (Q 18) 8=1 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 20).take 4=[12,15,9,3] at h20
  change a 20 4=3 at hA
  change a 20 5=5 ∨ a 20 5=14 at hB
  change a 20 6=2 ∨ a 20 6=11 at hC
  change a 20 7=7 ∨ a 20 7=16 at hD
  change 8≤width ∧
    (Q 20).take 8=[12,15,9,3,3,14,2,16] ∧
    (Q 19).take 8=[6,7,9,11,11,6,11,7] ∧
    c 19 4=1 ∧ c 19 5=0 ∧ c 19 6=1 ∧ c 19 7=0 ∧ c 19 8=1 ∧
    (Q 18).take 8=[1,15,12,a 18 3,a 18 4,a 18 5,17,9] ∧
    (a 18 3=8 ∨ a 18 3=17) ∧ (a 18 4=3 ∨ a 18 4=12) ∧
    (a 18 5=3 ∨ a 18 5=12) ∧ c 18 8=0 ∧ lowCarry (b+18) (Q 18) 8=1
  have hlen (s : Nat) (hs : s≤20) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have hw8 : 8≤width := by
    by_cases hw : 8≤width
    · exact hw
    · have hn : ¬7<(Q 20).length := by have := hlen 20 (by decide); omega
      have hz : a 20 7=0 := by
        change (Q 20).getD 7 0=0
        simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_neg hn]
      omega
  have append (s : Nat) (hs : s≤20) (k : Nat) (hk : k<8) :
      (Q s).take (k+1)=(Q s).take k++[a s k] :=
    take_succ_getD (Q s) k (by rw [hlen s hs]; exact Nat.lt_of_lt_of_le hk hw8)
  have low := Terminal20ThreeFiveFourteenLowCore.caps_phase20_three_five_fourteen_low_core
    width rows hc b hb h20 (Or.inl hA) hB
  change (Q 19).take 3=[6,7,9] ∧ (Q 18).take 3=[1,15,12] ∧
    (Q 17).take 3=[10,7,6] ∧ c 17 3=0 at low
  rcases low with ⟨p19three,p18three,_,_⟩
  have p20three : (Q 20).take 3=[12,15,9] := by
    simpa only [List.take_take] using congrArg (List.take 3) h20
  have p20five : (Q 20).take 5=[12,15,9,3,3] := by
    rw [append 20 (by decide) 4 (by decide),h20,hA] <;> rfl
  have p20six : (Q 20).take 6=[12,15,9,3,3,a 20 5] := by
    rw [append 20 (by decide) 5 (by decide),p20five] <;> rfl
  have p20seven : (Q 20).take 7=[12,15,9,3,3,a 20 5,a 20 6] := by
    rw [append 20 (by decide) 6 (by decide),p20six] <;> rfl
  have p20eight : (Q 20).take 8=[12,15,9,3,3,a 20 5,a 20 6,a 20 7] := by
    rw [append 20 (by decide) 7 (by decide),p20seven] <;> rfl

  have e19three := caps_window_partial_edge width rows hc b hb
    19 (by decide) 3 (by decide) (Nat.le_trans (by decide : 3≤8) hw8)
  change partialEdgeB 19 ((Q 19).take 3) ((Q 20).take 3) (c 19 3)=true at e19three
  rw [p19three,p20three] at e19three
  have g19three := partial_bounds _ _ _ _ e19three
  have out19three := stationary_output 19 _ _ _ (by decide) e19three
  have eq19three := congrArg (fun P : List Nat => P.getD 2 0) out19three
  change 9+(9+c 19 3)%10=9 at eq19three
  have high19three := low19_carry_three
    ⟨c 19 3,Nat.lt_succ_of_le g19three.2⟩ eq19three
  change c 19 3=1 at high19three

  have p19four : (Q 19).take 4=[6,7,9,a 19 3] := by
    rw [append 19 (by decide) 3 (by decide),p19three] <;> rfl
  have e19four := caps_window_partial_edge width rows hc b hb
    19 (by decide) 4 (by decide) (Nat.le_trans (by decide : 4≤8) hw8)
  change partialEdgeB 19 ((Q 19).take 4) ((Q 20).take 4) (c 19 4)=true at e19four
  rw [p19four,h20] at e19four
  have g19four := partial_bounds _ _ _ _ e19four
  have out19four := stationary_output 19 _ _ _ (by decide) e19four
  have eq19four := congrArg (fun P : List Nat => P.getD 3 0) out19four
  change (a 19 3)%10+(a 19 3+c 19 4)%10=3 at eq19four
  have carry19three := high_carry_step (b+19) (Q 19) 3
    (by rw [hlen 19 (by decide)]; exact Nat.lt_of_lt_of_le (by decide : 3<8) hw8)
  change c 19 3=(a 19 3+c 19 4)/10 at carry19three
  have v19four := low19_fourth
    ⟨a 19 3,Nat.lt_succ_of_le (g19four.1 (a 19 3) (by simp))⟩
    ⟨c 19 4,Nat.lt_succ_of_le g19four.2⟩
    (carry19three.symm.trans high19three) eq19four
  change a 19 3=11 ∧ c 19 4=1 at v19four
  have p19five : (Q 19).take 5=[6,7,9,11,a 19 4] := by
    rw [append 19 (by decide) 4 (by decide),p19four,v19four.1] <;> rfl

  have e19five := caps_window_partial_edge width rows hc b hb
    19 (by decide) 5 (by decide) (Nat.le_trans (by decide : 5≤8) hw8)
  change partialEdgeB 19 ((Q 19).take 5) ((Q 20).take 5) (c 19 5)=true at e19five
  rw [p19five,p20five] at e19five
  have g19five := partial_bounds _ _ _ _ e19five
  have out19five := stationary_output 19 _ _ _ (by decide) e19five
  have eq19five := congrArg (fun P : List Nat => P.getD 4 0) out19five
  change (a 19 4+1)%10+(a 19 4+c 19 5)%10=3 at eq19five
  have carry19four := high_carry_step (b+19) (Q 19) 4
    (by rw [hlen 19 (by decide)]; exact Nat.lt_of_lt_of_le (by decide : 4<8) hw8)
  change c 19 4=(a 19 4+c 19 5)/10 at carry19four
  have v19five := phase19_high_fourth
    ⟨a 19 4,Nat.lt_succ_of_le (g19five.1 (a 19 4) (by simp))⟩
    ⟨c 19 5,Nat.lt_succ_of_le g19five.2⟩
    (carry19four.symm.trans v19four.2) eq19five
  change a 19 4=11 ∧ c 19 5=0 at v19five

  have p18four : (Q 18).take 4=[1,15,12,a 18 3] := by
    rw [append 18 (by decide) 3 (by decide),p18three] <;> rfl
  have p18five : (Q 18).take 5=[1,15,12,a 18 3,a 18 4] := by
    rw [append 18 (by decide) 4 (by decide),p18four] <;> rfl
  have p18six : (Q 18).take 6=[1,15,12,a 18 3,a 18 4,a 18 5] := by
    rw [append 18 (by decide) 5 (by decide),p18five] <;> rfl
  have p18seven : (Q 18).take 7=[1,15,12,a 18 3,a 18 4,a 18 5,a 18 6] := by
    rw [append 18 (by decide) 6 (by decide),p18six] <;> rfl
  have p18eight : (Q 18).take 8=[1,15,12,a 18 3,a 18 4,a 18 5,a 18 6,a 18 7] := by
    rw [append 18 (by decide) 7 (by decide),p18seven] <;> rfl
  have e18four := caps_window_partial_edge width rows hc b hb
    18 (by decide) 4 (by decide) (Nat.le_trans (by decide : 4≤8) hw8)
  change partialEdgeB 18 ((Q 18).take 4) ((Q 19).take 4) (c 18 4)=true at e18four
  rw [p18four,p19four,v19four.1] at e18four
  have g18four := partial_bounds _ _ _ _ e18four
  have out18four := stationary_output 18 _ _ _ (by decide) e18four
  have eq18four := congrArg (fun P : List Nat => P.getD 3 0) out18four
  change (a 18 3+1)%10+(12+(a 18 3+c 18 4)/10)%10=11 at eq18four
  have v18four := low18_fourth
    ⟨a 18 3,Nat.lt_succ_of_le (g18four.1 (a 18 3) (by simp))⟩
    ⟨c 18 4,Nat.lt_succ_of_le g18four.2⟩ eq18four
  change a 18 3=8 ∨ a 18 3=17 at v18four

  have e18five := caps_window_partial_edge width rows hc b hb
    18 (by decide) 5 (by decide) (Nat.le_trans (by decide : 5≤8) hw8)
  change partialEdgeB 18 ((Q 18).take 5) ((Q 19).take 5) (c 18 5)=true at e18five
  rw [p18five,p19five,v19five.1] at e18five
  have g18five := partial_bounds _ _ _ _ e18five
  have out18five := stationary_output 18 _ _ _ (by decide) e18five
  have eq18five := congrArg (fun P : List Nat => P.getD 4 0) out18five
  change (a 18 4+(a 18 3+1)/10)%10+
    (a 18 3+(a 18 4+c 18 5)/10)%10=11 at eq18five
  have v18five := low18_fifth
    ⟨a 18 3,Nat.lt_succ_of_le (g18five.1 (a 18 3) (by simp))⟩
    ⟨a 18 4,Nat.lt_succ_of_le (g18five.1 (a 18 4) (by simp))⟩
    ⟨c 18 5,Nat.lt_succ_of_le g18five.2⟩ v18four eq18five
  change a 18 4=3 ∨ a 18 4=12 at v18five
  let l4 : Nat := (a 18 3+1)/10
  have hl4 : l4≤1 := by
    exact carry_digit_bound (a 18 3) 1
      (g18four.1 (a 18 3) (by simp)) (Nat.le_refl 1)

  have p19six : (Q 19).take 6=[6,7,9,11,11,a 19 5] := by
    rw [append 19 (by decide) 5 (by decide),p19five,v19five.1] <;> rfl
  have e19six := caps_window_partial_edge width rows hc b hb
    19 (by decide) 6 (by decide) (Nat.le_trans (by decide : 6≤8) hw8)
  change partialEdgeB 19 ((Q 19).take 6) ((Q 20).take 6) (c 19 6)=true at e19six
  rw [p19six,p20six] at e19six
  have g19six := partial_bounds _ _ _ _ e19six
  have out19six := stationary_output 19 _ _ _ (by decide) e19six
  have eq19six := congrArg (fun P : List Nat => P.getD 5 0) out19six
  change (a 19 5+1)%10+(a 19 5+c 19 6)%10=a 20 5 at eq19six
  have carry19five := high_carry_step (b+19) (Q 19) 5
    (by rw [hlen 19 (by decide)]; exact Nat.lt_of_lt_of_le (by decide : 5<8) hw8)
  change c 19 5=(a 19 5+c 19 6)/10 at carry19five
  have out19six_domain :
      (a 19 5+1)%10+(a 19 5+c 19 6)%10=5 ∨
      (a 19 5+1)%10+(a 19 5+c 19 6)%10=14 := by
    rcases hB with hB | hB
    · exact Or.inl (eq19six.trans hB)
    · exact Or.inr (eq19six.trans hB)
  have pairs19six := low19_sixth
    ⟨a 19 5,Nat.lt_succ_of_le (g19six.1 (a 19 5) (by simp))⟩
    ⟨c 19 6,Nat.lt_succ_of_le g19six.2⟩
    (carry19five.symm.trans v19five.2) out19six_domain
  change (a 19 5=2 ∧ c 19 6=0) ∨ (a 19 5=6 ∧ c 19 6=1) at pairs19six

  have e18six := caps_window_partial_edge width rows hc b hb
    18 (by decide) 6 (by decide) (Nat.le_trans (by decide : 6≤8) hw8)
  change partialEdgeB 18 ((Q 18).take 6) ((Q 19).take 6) (c 18 6)=true at e18six
  rw [p18six,p19six] at e18six
  have g18six := partial_bounds _ _ _ _ e18six
  have out18six := stationary_output 18 _ _ _ (by decide) e18six
  have eq18six := congrArg (fun P : List Nat => P.getD 5 0) out18six
  change (a 18 5+(a 18 4+l4)/10)%10+
    (a 18 4+(a 18 5+c 18 6)/10)%10=a 19 5 at eq18six
  have ports18 : leftLow (b+18) (cut (b+18))=0 ∧
      clock (b+18)=1 ∧ advance (b+18)=0 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have v19six : a 19 5=6 ∧ c 19 6=1 := by
    rcases pairs19six with bad | good
    · have v := low18_sixth_two
        ⟨a 18 4,Nat.lt_succ_of_le (g18six.1 (a 18 4) (by simp))⟩
        ⟨a 18 5,Nat.lt_succ_of_le (g18six.1 (a 18 5) (by simp))⟩
        ⟨c 18 6,Nat.lt_succ_of_le g18six.2⟩
        ⟨l4,Nat.lt_succ_of_le hl4⟩ v18five (eq18six.trans bad.1)
      change a 18 4=12 ∧ a 18 5=9 ∧ c 18 6=0 ∧
        (a 18 5+(a 18 4+l4)/10)/10=1 at v
      have source_low : lowCarry (b+18) (Q 18) 6=1 := by
        unfold lowCarry
        rw [p18six,ports18.1]
        change (a 18 5+(a 18 4+(a 18 3+1)/10)/10)/10=1
        exact v.2.2.2
      have actual18 : edgeB width (b+18) (Q 18) (Q 19)=true := by
        have he := caps_edge width rows hc (b+18) (by rcases hb with rfl | rfl | rfl <;> decide)
        have next : (b+18+1)%240=b+19 := by rcases hb with rfl | rfl | rfl <;> decide
        rw [next] at he
        exact he
      exact False.elim (StationaryNineTail.stationary_nine_tail_impossible
        width (b+18) (b+19) (Q 18) (Q 19) 6 actual18
        ports18.2.1 ports18.2.2 (by decide) (Nat.le_trans (by decide : 6≤8) hw8)
        v.2.1 source_low v.2.2.1 bad.2)
    · exact good
  have exact20six : a 20 5=14 := by
    simpa [v19six.1,v19six.2] using eq19six.symm
  have v18six := low18_sixth_six
    ⟨a 18 4,Nat.lt_succ_of_le (g18six.1 (a 18 4) (by simp))⟩
    ⟨a 18 5,Nat.lt_succ_of_le (g18six.1 (a 18 5) (by simp))⟩
    ⟨c 18 6,Nat.lt_succ_of_le g18six.2⟩
    ⟨l4,Nat.lt_succ_of_le hl4⟩ v18five (eq18six.trans v19six.1)
  change a 18 5=3 ∨ a 18 5=12 at v18six
  let l5 : Nat := (a 18 4+l4)/10
  have hl5 : l5≤1 := by
    exact carry_digit_bound (a 18 4) l4
      (g18five.1 (a 18 4) (by simp)) hl4

  have p19seven : (Q 19).take 7=[6,7,9,11,11,6,a 19 6] := by
    rw [append 19 (by decide) 6 (by decide),p19six,v19six.1] <;> rfl
  have e19seven := caps_window_partial_edge width rows hc b hb
    19 (by decide) 7 (by decide) (Nat.le_trans (by decide : 7≤8) hw8)
  change partialEdgeB 19 ((Q 19).take 7) ((Q 20).take 7) (c 19 7)=true at e19seven
  rw [p19seven,p20seven] at e19seven
  have g19seven := partial_bounds _ _ _ _ e19seven
  have out19seven := stationary_output 19 _ _ _ (by decide) e19seven
  have eq19seven := congrArg (fun P : List Nat => P.getD 6 0) out19seven
  change (a 19 6)%10+(a 19 6+c 19 7)%10=a 20 6 at eq19seven
  have carry19six := high_carry_step (b+19) (Q 19) 6
    (by rw [hlen 19 (by decide)]; exact Nat.lt_of_lt_of_le (by decide : 6<8) hw8)
  change c 19 6=(a 19 6+c 19 7)/10 at carry19six
  have out19seven_domain :
      (a 19 6)%10+(a 19 6+c 19 7)%10=2 ∨
      (a 19 6)%10+(a 19 6+c 19 7)%10=11 := by
    rcases hC with hC | hC
    · exact Or.inl (eq19seven.trans hC)
    · exact Or.inr (eq19seven.trans hC)
  have pairs19seven := low19_seventh
    ⟨a 19 6,Nat.lt_succ_of_le (g19seven.1 (a 19 6) (by simp))⟩
    ⟨c 19 7,Nat.lt_succ_of_le g19seven.2⟩
    (carry19six.symm.trans v19six.2) out19seven_domain
  change (a 19 6=11 ∧ c 19 7=0) ∨ (a 19 6=15 ∧ c 19 7=1) at pairs19seven

  have e18seven := caps_window_partial_edge width rows hc b hb
    18 (by decide) 7 (by decide) (Nat.le_trans (by decide : 7≤8) hw8)
  change partialEdgeB 18 ((Q 18).take 7) ((Q 19).take 7) (c 18 7)=true at e18seven
  rw [p18seven,p19seven] at e18seven
  have g18seven := partial_bounds _ _ _ _ e18seven
  have out18seven := stationary_output 18 _ _ _ (by decide) e18seven
  have eq18seven := congrArg (fun P : List Nat => P.getD 6 0) out18seven
  change (a 18 6+(a 18 5+l5)/10)%10+
    (a 18 5+(a 18 6+c 18 7)/10)%10=a 19 6 at eq18seven
  have upper := low18_seventh_upper
    ⟨a 18 5,Nat.lt_succ_of_le (g18seven.1 (a 18 5) (by simp))⟩
    ⟨a 18 6,Nat.lt_succ_of_le (g18seven.1 (a 18 6) (by simp))⟩
    ⟨c 18 7,Nat.lt_succ_of_le g18seven.2⟩
    ⟨l5,Nat.lt_succ_of_le hl5⟩ v18six
  have target_upper : a 19 6≤13 := by
    rw [←eq18seven]
    exact upper
  have v19seven : a 19 6=11 ∧ c 19 7=0 := by
    rcases pairs19seven with good | bad
    · exact good
    · have impossible : ¬(15:Nat)≤13 := by decide
      exact False.elim (impossible (bad.1 ▸ target_upper))
  have exact20seven : a 20 6=2 := by
    simpa [v19seven.1,v19seven.2] using eq19seven.symm
  have v18seven := low18_seventh_eleven
    ⟨a 18 5,Nat.lt_succ_of_le (g18seven.1 (a 18 5) (by simp))⟩
    ⟨a 18 6,Nat.lt_succ_of_le (g18seven.1 (a 18 6) (by simp))⟩
    ⟨c 18 7,Nat.lt_succ_of_le g18seven.2⟩
    ⟨l5,Nat.lt_succ_of_le hl5⟩ v18six (eq18seven.trans v19seven.1)
  change a 18 6=8 ∨ a 18 6=17 at v18seven
  let l6 : Nat := (a 18 5+l5)/10
  have hl6 : l6≤1 := by
    exact carry_digit_bound (a 18 5) l5
      (g18six.1 (a 18 5) (by simp)) hl5

  have p19eight : (Q 19).take 8=[6,7,9,11,11,6,11,a 19 7] := by
    rw [append 19 (by decide) 7 (by decide),p19seven,v19seven.1] <;> rfl
  have e19eight := caps_window_partial_edge width rows hc b hb
    19 (by decide) 8 (by decide) hw8
  change partialEdgeB 19 ((Q 19).take 8) ((Q 20).take 8) (c 19 8)=true at e19eight
  rw [p19eight,p20eight] at e19eight
  have g19eight := partial_bounds _ _ _ _ e19eight
  have out19eight := stationary_output 19 _ _ _ (by decide) e19eight
  have eq19eight := congrArg (fun P : List Nat => P.getD 7 0) out19eight
  change (a 19 7+1)%10+(a 19 7+c 19 8)%10=a 20 7 at eq19eight
  have carry19seven := high_carry_step (b+19) (Q 19) 7
    (by rw [hlen 19 (by decide)]; exact Nat.lt_of_lt_of_le (by decide : 7<8) hw8)
  change c 19 7=(a 19 7+c 19 8)/10 at carry19seven
  have out19eight_domain :
      (a 19 7+1)%10+(a 19 7+c 19 8)%10=7 ∨
      (a 19 7+1)%10+(a 19 7+c 19 8)%10=16 := by
    rcases hD with hD | hD
    · exact Or.inl (eq19eight.trans hD)
    · exact Or.inr (eq19eight.trans hD)
  have pairs19eight := low19_eighth
    ⟨a 19 7,Nat.lt_succ_of_le (g19eight.1 (a 19 7) (by simp))⟩
    ⟨c 19 8,Nat.lt_succ_of_le g19eight.2⟩
    (carry19seven.symm.trans v19seven.2) out19eight_domain
  change (a 19 7=3 ∧ c 19 8=0) ∨ (a 19 7=7 ∧ c 19 8=1) at pairs19eight

  have e18eight := caps_window_partial_edge width rows hc b hb
    18 (by decide) 8 (by decide) hw8
  change partialEdgeB 18 ((Q 18).take 8) ((Q 19).take 8) (c 18 8)=true at e18eight
  rw [p18eight,p19eight] at e18eight
  have g18eight := partial_bounds _ _ _ _ e18eight
  have out18eight := stationary_output 18 _ _ _ (by decide) e18eight
  have eq18eight := congrArg (fun P : List Nat => P.getD 7 0) out18eight
  change (a 18 7+(a 18 6+l6)/10)%10+
    (a 18 6+(a 18 7+c 18 8)/10)%10=a 19 7 at eq18eight
  have not_three := low18_eighth_not_three
    ⟨a 18 6,Nat.lt_succ_of_le (g18eight.1 (a 18 6) (by simp))⟩
    ⟨a 18 7,Nat.lt_succ_of_le (g18eight.1 (a 18 7) (by simp))⟩
    ⟨c 18 8,Nat.lt_succ_of_le g18eight.2⟩
    ⟨l6,Nat.lt_succ_of_le hl6⟩ v18seven
  have v19eight : a 19 7=7 ∧ c 19 8=1 := by
    rcases pairs19eight with bad | good
    · exact False.elim (not_three (eq18eight.trans bad.1))
    · exact good
  have exact20eight : a 20 7=16 := by
    simpa [v19eight.1,v19eight.2] using eq19eight.symm
  have v18eight := low18_eighth_seven
    ⟨a 18 6,Nat.lt_succ_of_le (g18eight.1 (a 18 6) (by simp))⟩
    ⟨a 18 7,Nat.lt_succ_of_le (g18eight.1 (a 18 7) (by simp))⟩
    ⟨c 18 8,Nat.lt_succ_of_le g18eight.2⟩
    ⟨l6,Nat.lt_succ_of_le hl6⟩ v18seven (eq18eight.trans v19eight.1)
  change a 18 6=17 ∧ a 18 7=9 ∧ c 18 8=0 ∧
    (a 18 7+(a 18 6+l6)/10)/10=1 at v18eight
  have source_low_eight : lowCarry (b+18) (Q 18) 8=1 := by
    unfold lowCarry
    rw [p18eight,ports18.1]
    change (a 18 7+(a 18 6+l6)/10)/10=1
    exact v18eight.2.2.2
  refine ⟨hw8,?_,?_,v19four.2,v19five.2,v19six.2,v19seven.2,v19eight.2,
    ?_,v18four,v18five,v18six,v18eight.2.2.1,source_low_eight⟩
  · rw [p20eight,exact20six,exact20seven,exact20eight]
  · rw [p19eight,v19eight.1]
  · rw [p18eight,v18eight.1,v18eight.2.1]

#print axioms caps_phase20_three_three_five_fourteen_tail

end W20ScalarT240.Terminal20ThreeThreeFourteenTail
