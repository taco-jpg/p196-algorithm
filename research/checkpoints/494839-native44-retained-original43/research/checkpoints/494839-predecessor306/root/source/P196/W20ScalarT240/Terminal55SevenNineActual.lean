import P196.W20ScalarT240.Terminal55SevenNineAlgebra
import P196.W20ScalarT240.Terminal55SevenSeventhActual
import P196.W20ScalarT240.MovingColumnDeadEnds

namespace W20ScalarT240.Terminal55SevenNine
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem bit_zero (g : Fin 2) (h : g.val≠1) : g.val=0 := by
  have bound := g.isLt
  omega

private theorem bit_one (g : Fin 2) (h : g.val≠0) : g.val=1 := by
  have bound := g.isLt
  omega

private theorem ordinary_actual (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (lo : lowCarryAt (rows.getD (base+56) []) (leftLow (base+56) (cut (base+56))) 7=0)
    (high : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7=1)
    (next : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6=1)
    (prev : highDigitAt (rows.getD (base+56) []) (scalarCarry (base+56)) 6=0) : False := by
  rcases hb with rfl | rfl | rfl
  · exact MovingColumnTrap.moving_no_trap width 56
      (rows.getD 55 []) (rows.getD 56 []) (rows.getD 57 [])
      (actual_edge width rows hc 55 (by decide))
      (actual_edge width rows hc 56 (by decide))
      (by decide) (by decide) (by decide) (by decide)
      7 (by decide) hw lo high next prev
  · exact MovingColumnTrap.moving_no_trap width 136
      (rows.getD 135 []) (rows.getD 136 []) (rows.getD 137 [])
      (actual_edge width rows hc 135 (by decide))
      (actual_edge width rows hc 136 (by decide))
      (by decide) (by decide) (by decide) (by decide)
      7 (by decide) hw lo high next prev
  · exact MovingColumnTrap.moving_no_trap width 216
      (rows.getD 215 []) (rows.getD 216 []) (rows.getD 217 [])
      (actual_edge width rows hc 215 (by decide))
      (actual_edge width rows hc 216 (by decide))
      (by decide) (by decide) (by decide) (by decide)
      7 (by decide) hw lo high next prev

private theorem dual_actual (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (lo : lowCarryAt (rows.getD (base+56) []) (leftLow (base+56) (cut (base+56))) 7=1)
    (high : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7=0)
    (next : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6=0)
    (prev : highDigitAt (rows.getD (base+56) []) (scalarCarry (base+56)) 6=9) : False := by
  rcases hb with rfl | rfl | rfl
  · exact MovingColumnDualTrap.moving_no_dual_trap width 56
      (rows.getD 55 []) (rows.getD 56 []) (rows.getD 57 [])
      (actual_edge width rows hc 55 (by decide))
      (actual_edge width rows hc 56 (by decide))
      (by decide) (by decide) (by decide) (by decide)
      7 (by decide) hw lo high next prev
  · exact MovingColumnDualTrap.moving_no_dual_trap width 136
      (rows.getD 135 []) (rows.getD 136 []) (rows.getD 137 [])
      (actual_edge width rows hc 135 (by decide))
      (actual_edge width rows hc 136 (by decide))
      (by decide) (by decide) (by decide) (by decide)
      7 (by decide) hw lo high next prev
  · exact MovingColumnDualTrap.moving_no_dual_trap width 216
      (rows.getD 215 []) (rows.getD 216 []) (rows.getD 217 [])
      (actual_edge width rows hc 215 (by decide))
      (actual_edge width rows hc 216 (by decide))
      (by decide) (by decide) (by decide) (by decide)
      7 (by decide) hw lo high next prev

private theorem high_dead_actual (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (la : lowCarryAt (rows.getD (base+55) []) (leftLow (base+55) (cut (base+55))) 7=0)
    (ha : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7=1)
    (lo : lowCarryAt (rows.getD (base+56) []) (leftLow (base+56) (cut (base+56))) 7=1)
    (high : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7=1)
    (next : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6=1)
    (prev : highDigitAt (rows.getD (base+56) []) (scalarCarry (base+56)) 6=0) : False := by
  rcases hb with rfl | rfl | rfl
  · exact MovingColumnDeadEnds.moving_no_high_dead_end width 56
      (rows.getD 55 []) (rows.getD 56 []) (rows.getD 57 [])
      (actual_edge width rows hc 55 (by decide))
      (actual_edge width rows hc 56 (by decide))
      (by decide) (by decide) (by decide) (by decide)
      7 (by decide) hw la ha lo high next prev
  · exact MovingColumnDeadEnds.moving_no_high_dead_end width 136
      (rows.getD 135 []) (rows.getD 136 []) (rows.getD 137 [])
      (actual_edge width rows hc 135 (by decide))
      (actual_edge width rows hc 136 (by decide))
      (by decide) (by decide) (by decide) (by decide)
      7 (by decide) hw la ha lo high next prev
  · exact MovingColumnDeadEnds.moving_no_high_dead_end width 216
      (rows.getD 215 []) (rows.getD 216 []) (rows.getD 217 [])
      (actual_edge width rows hc 215 (by decide))
      (actual_edge width rows hc 216 (by decide))
      (by decide) (by decide) (by decide) (by decide)
      7 (by decide) hw la ha lo high next prev

private theorem low_dead_actual (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (la : lowCarryAt (rows.getD (base+55) []) (leftLow (base+55) (cut (base+55))) 7=1)
    (ha : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7=0)
    (lo : lowCarryAt (rows.getD (base+56) []) (leftLow (base+56) (cut (base+56))) 7=0)
    (high : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7=0)
    (next : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6=0)
    (prev : highDigitAt (rows.getD (base+56) []) (scalarCarry (base+56)) 6=9) : False := by
  rcases hb with rfl | rfl | rfl
  · exact MovingColumnDeadEnds.moving_no_low_dead_end width 56
      (rows.getD 55 []) (rows.getD 56 []) (rows.getD 57 [])
      (actual_edge width rows hc 55 (by decide))
      (actual_edge width rows hc 56 (by decide))
      (by decide) (by decide) (by decide) (by decide)
      7 (by decide) hw la ha lo high next prev
  · exact MovingColumnDeadEnds.moving_no_low_dead_end width 136
      (rows.getD 135 []) (rows.getD 136 []) (rows.getD 137 [])
      (actual_edge width rows hc 135 (by decide))
      (actual_edge width rows hc 136 (by decide))
      (by decide) (by decide) (by decide) (by decide)
      7 (by decide) hw la ha lo high next prev
  · exact MovingColumnDeadEnds.moving_no_low_dead_end width 216
      (rows.getD 215 []) (rows.getD 216 []) (rows.getD 217 [])
      (actual_edge width rows hc 215 (by decide))
      (actual_edge width rows hc 216 (by decide))
      (by decide) (by decide) (by decide) (by decide)
      7 (by decide) hw la ha lo high next prev

private theorem seed_values (m y v h : Nat)
    (p : Terminal55SevenSixth.SourceSeed m y v h) :
    (m=9 ∨ m=14) ∧ (y=11 ∨ y=13) ∧ (v=3 ∨ v=7) := by
  have hm : m=9 ∨ m=14 := by
    rcases p.1 with ⟨hm,_⟩ | ⟨hm,_⟩
    · exact Or.inl hm
    · exact Or.inr hm
  rcases p.2 with ⟨hy,hv⟩ | ⟨hy,hv⟩
  · exact ⟨hm,Or.inl hy,Or.inl hv⟩
  · exact ⟨hm,Or.inr hy,Or.inr hv⟩

private theorem actual_low55
    (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k : Fin 19) (A B a b e α β γ : Fin 2)
    (p : Terminal55SevenSeventh.ActualProfile
      width rows base m y v z u r s k A B a b e α β γ) :
    lowCarryAt (rows.getD (base+55) []) (leftLow (base+55) (cut (base+55))) 7
      =low55 z.val r.val := by
  have choices := seed_values m.val y.val v.val A.val p.prior.prior.seed
  change (norm ((rows.getD (base+55) []).take 7)
    (leftLow (base+55) (cut (base+55)))).2=_
  rw [p.q55]
  exact low55_prefix _ _ _ _ _ choices.1 choices.2.1 (leftLow_le_one _ _)

private theorem actual_low56
    (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k : Fin 19) (A B a b e α β γ : Fin 2)
    (p : Terminal55SevenSeventh.ActualProfile
      width rows base m y v z u r s k A B a b e α β γ) (hs : s.val=9) :
    lowCarryAt (rows.getD (base+56) []) (leftLow (base+56) (cut (base+56))) 7
      =u.val/10 := by
  have choices := seed_values m.val y.val v.val A.val p.prior.prior.seed
  change (norm ((rows.getD (base+56) []).take 7)
    (leftLow (base+56) (cut (base+56)))).2=_
  rw [p.q56,hs]
  exact low56_prefix _ _ _ choices.2.2 (Nat.le_of_lt_succ u.isLt)
    (leftLow_le_one _ _)

private theorem actual_nine_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (m y v z u r s k : Fin 19) (A B a b e α β γ : Fin 2)
    (p : Terminal55SevenSeventh.ActualProfile
      width rows base m y v z u r s k A B a b e α β γ) (hs : s.val=9) :
    NinePorts z.val u.val r.val α.val β.val γ.val := by
  have hw : 7≤width := p.prior.width_seven
  have ulo : u.val≤18 := Nat.le_of_lt_succ u.isLt
  have la := actual_low55 width rows base m y v z u r s k A B a b e α β γ p
  have lb := actual_low56 width rows base m y v z u r s k A B a b e α β γ p hs
  have ports56 := edge_ports width (base+56) _ _
    (actual_edge width rows hc (base+56) (by omega))
  have len : 6<(rows.getD (base+56) []).length := by
    rw [ports56.1]
    exact Nat.lt_of_lt_of_le (by decide : 6<7) hw
  have cell : (rows.getD (base+56) []).getD 6 0=9 := by
    have h := take_value _ _ 7 6 (by decide) p.q56
    simpa only [hs] using h
  have prev : highDigitAt (rows.getD (base+56) []) (scalarCarry (base+56)) 6
      =(9+β.val)%10 := by
    rw [highDigitAt_eq _ _ 6 len,cell,←p.beta_cut]
  have ordinary : u.val≤9 → β.val=1 → γ.val=0 := by
    intro hu hβ
    apply bit_zero
    intro hγ
    have lo : lowCarryAt (rows.getD (base+56) [])
        (leftLow (base+56) (cut (base+56))) 7=0 := lb.trans (by omega)
    have hprev : highDigitAt (rows.getD (base+56) []) (scalarCarry (base+56)) 6=0 :=
      prev.trans (by omega)
    exact ordinary_actual width rows hc base hb hw lo
      (p.beta_cut.symm.trans hβ) (p.gamma_cut.symm.trans hγ) hprev
  have dual : 10≤u.val → β.val=0 → γ.val=1 := by
    intro hu hβ
    apply bit_one
    intro hγ
    have lo : lowCarryAt (rows.getD (base+56) [])
        (leftLow (base+56) (cut (base+56))) 7=1 := lb.trans (by omega)
    have hprev : highDigitAt (rows.getD (base+56) []) (scalarCarry (base+56)) 6=9 :=
      prev.trans (by omega)
    exact dual_actual width rows hc base hb hw lo
      (p.beta_cut.symm.trans hβ) (p.gamma_cut.symm.trans hγ) hprev
  have high_dead : low55 z.val r.val=0 → α.val=1 → β.val=1 → γ.val=0 := by
    intro hl hα hβ
    by_cases hu : u.val≤9
    · exact ordinary hu hβ
    · apply bit_zero
      intro hγ
      have lo : lowCarryAt (rows.getD (base+56) [])
          (leftLow (base+56) (cut (base+56))) 7=1 := lb.trans (by omega)
      have hprev : highDigitAt (rows.getD (base+56) []) (scalarCarry (base+56)) 6=0 :=
        prev.trans (by omega)
      exact high_dead_actual width rows hc base hb hw (la.trans hl)
        (p.alpha_cut.symm.trans hα) lo (p.beta_cut.symm.trans hβ)
        (p.gamma_cut.symm.trans hγ) hprev
  have low_dead : low55 z.val r.val=1 → α.val=0 → β.val=0 → γ.val=1 := by
    intro hl hα hβ
    by_cases hu : 10≤u.val
    · exact dual hu hβ
    · apply bit_one
      intro hγ
      have lo : lowCarryAt (rows.getD (base+56) [])
          (leftLow (base+56) (cut (base+56))) 7=0 := lb.trans (by omega)
      have hprev : highDigitAt (rows.getD (base+56) []) (scalarCarry (base+56)) 6=9 :=
        prev.trans (by omega)
      exact low_dead_actual width rows hc base hb hw (la.trans hl)
        (p.alpha_cut.symm.trans hα) lo (p.beta_cut.symm.trans hβ)
        (p.gamma_cut.symm.trans hγ) hprev
  exact { ordinary := ordinary, dual := dual, high_dead := high_dead, low_dead := low_dead }

/-- The complete incoming profile is preserved; new restrictions apply to its
actual seventh-nine fiber and use the identical55/56/57 suffixes. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k : Fin 19) (A B a b e α β γ : Fin 2) : Prop where
  prior : Terminal55SevenSeventh.ActualProfile
    width rows base m y v z u r s k A B a b e α β γ
  low55_port : lowCarryAt (rows.getD (base+55) [])
    (leftLow (base+55) (cut (base+55))) 7=low55 z.val r.val
  low56_port : s.val=9 → lowCarryAt (rows.getD (base+56) [])
    (leftLow (base+56) (cut (base+56))) 7=u.val/10
  source_nine : s.val=9 → (r.val=4 ∨ r.val=9 ∨ r.val=14) ∧ (z.val+1)/10+α.val=1
  ports : s.val=9 → NinePorts z.val u.val r.val α.val β.val γ.val
  fifth_carry : s.val=9 →
    (e.val=1 ↔ (u.val≤8 ∨ (u.val=9 ∧ β.val=0) ∨
      (u.val=18 ∧ β.val=1 ∧ γ.val=1)))
  bounds : s.val=9 → IncomingNineBounds v.val u.val β.val γ.val e.val

theorem caps_phase57_five_incoming_nine_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfourth : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17) :
    ∃ m y v z u r s k : Fin 19, ∃ A B a b e α β γ : Fin 2,
      ActualProfile width rows base m y v z u r s k A B a b e α β γ := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,α,β,γ,p⟩ :=
    Terminal55SevenSeventh.caps_phase57_five_incoming_seventh_profile
      width rows hc base hb hfive hfourth
  have ports : s.val=9 → NinePorts z.val u.val r.val α.val β.val γ.val := by
    intro hs
    exact actual_nine_ports width rows hc base hb m y v z u r s k A B a b e α β γ p hs
  have selected : s.val=9 →
      (r.val=4 ∨ r.val=9 ∨ r.val=14) ∧ (z.val+1)/10+α.val=1 := by
    intro hs
    exact source_nine z.val r.val α.val
      (Nat.le_of_lt_succ z.isLt) (Nat.le_of_lt_succ r.isLt)
      (Nat.le_of_lt_succ α.isLt) (p.s_eq.symm.trans hs)
  have carry : s.val=9 →
      (e.val=1 ↔ (u.val≤8 ∨ (u.val=9 ∧ β.val=0) ∨
        (u.val=18 ∧ β.val=1 ∧ γ.val=1))) := by
    intro hs
    have hu : u.val=Terminal55SevenSixth.sixth56 z.val ((r.val+α.val)/10) := by
      calc
        u.val = Terminal55SevenSixth.sixth56 z.val a.val := p.prior.prior.u_eq
        _ = Terminal55SevenSixth.sixth56 z.val ((r.val+α.val)/10) :=
          congrArg (Terminal55SevenSixth.sixth56 z.val) p.cut55_link.symm
    have hk : k.val=Terminal55SevenSeventh.sixth57 u.val 9 β.val := by
      simpa only [hs] using p.k_eq
    exact ninth_fifth_carry z.val u.val r.val k.val α.val β.val γ.val e.val
      (Nat.le_of_lt_succ z.isLt) (Nat.le_of_lt_succ u.isLt)
      (Nat.le_of_lt_succ r.isLt) (Nat.le_of_lt_succ α.isLt)
      (Nat.le_of_lt_succ β.isLt) (Nat.le_of_lt_succ γ.isLt)
      (p.s_eq.symm.trans hs) hu hk p.cut57_link (ports hs)
  have bounds : s.val=9 → IncomingNineBounds v.val u.val β.val γ.val e.val := by
    intro hs
    exact incoming_nine_bounds v.val u.val β.val γ.val e.val
      (Nat.le_of_lt_succ β.isLt) (Nat.le_of_lt_succ e.isLt)
      p.prior.prior.bounds (carry hs)
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,α,β,γ,{
    prior := p
    low55_port := actual_low55 width rows base m y v z u r s k A B a b e α β γ p
    low56_port := actual_low56 width rows base m y v z u r s k A B a b e α β γ p
    source_nine := selected
    ports := ports
    fifth_carry := carry
    bounds := bounds }⟩

theorem caps_phase57_five_incoming_nine_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfourth : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17)
    (hnine : (rows.getD (base+56) []).getD 6 0=9) :
    NinePorts ((rows.getD (base+55) []).getD 5 0)
      ((rows.getD (base+56) []).getD 5 0) ((rows.getD (base+55) []).getD 6 0)
      (highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7)
      (highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7)
      (highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6) := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,α,β,γ,p⟩ :=
    caps_phase57_five_incoming_nine_profile width rows hc base hb hfive hfourth
  have answer := p.ports (p.prior.sval.trans hnine)
  rw [p.prior.prior.prior.zval,p.prior.prior.prior.uval,p.prior.rval,
    p.prior.alpha_cut,p.prior.beta_cut,p.prior.gamma_cut] at answer
  exact answer

theorem caps_phase57_five_incoming_nine_carry
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfourth : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17)
    (hnine : (rows.getD (base+56) []).getD 6 0=9) :
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=1 ↔
      ((rows.getD (base+56) []).getD 5 0≤8 ∨
       ((rows.getD (base+56) []).getD 5 0=9 ∧
        highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7=0) ∨
       ((rows.getD (base+56) []).getD 5 0=18 ∧
        highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7=1 ∧
        highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6=1)) := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,α,β,γ,p⟩ :=
    caps_phase57_five_incoming_nine_profile width rows hc base hb hfive hfourth
  have answer := p.fifth_carry (p.prior.sval.trans hnine)
  rw [p.prior.prior.prior.uval,p.prior.prior.prior.ecut,
    p.prior.beta_cut,p.prior.gamma_cut] at answer
  exact answer

theorem caps_phase57_five_incoming_nine_bounds
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfourth : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17)
    (hnine : (rows.getD (base+56) []).getD 6 0=9) :
    IncomingNineBounds (((rows.getD (base+57) []).getD 3 0)-10)
      ((rows.getD (base+56) []).getD 5 0)
      (highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7)
      (highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6)
      (highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5) := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,α,β,γ,p⟩ :=
    caps_phase57_five_incoming_nine_profile width rows hc base hb hfive hfourth
  have answer := p.bounds (p.prior.sval.trans hnine)
  have hv : v.val=((rows.getD (base+57) []).getD 3 0)-10 := by
    rw [p.prior.prior.prior.fourth_val]
    omega
  rw [hv,p.prior.prior.prior.uval,p.prior.beta_cut,
    p.prior.gamma_cut,p.prior.prior.prior.ecut] at answer
  exact answer

#print axioms caps_phase57_five_incoming_nine_profile
#print axioms caps_phase57_five_incoming_nine_ports
#print axioms caps_phase57_five_incoming_nine_carry
#print axioms caps_phase57_five_incoming_nine_bounds
end W20ScalarT240.Terminal55SevenNine
