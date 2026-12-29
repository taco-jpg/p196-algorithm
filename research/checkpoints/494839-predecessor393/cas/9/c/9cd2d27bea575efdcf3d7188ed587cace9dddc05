import P196.W20ScalarT240.Terminal55SevenSeventhActual

namespace W20ScalarT240.Terminal55SevenSeventhBoundary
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

private theorem physical_seventh (rows : List (List Nat))
    (hc : capsB 7 rows=true) (t : Nat) (ht : t<240) :
    (rows.getD t []).getD 6 0=scalar t := by
  simpa only [tailDigit] using caps_scalar_tail 7 rows hc t ht

private theorem physical_cut7 (rows : List (List Nat))
    (hc : capsB 7 rows=true) (t : Nat) (ht : t<240) :
    highCarryAt (rows.getD t []) (scalarCarry t) 7=scalarCarry t := by
  have ports := edge_ports 7 t _ _ (actual_edge 7 rows hc t ht)
  simpa only [ports.1] using highCarryAt_length (rows.getD t []) (scalarCarry t)

private theorem physical_cut6 (rows : List (List Nat))
    (hc : capsB 7 rows=true) (t : Nat) (ht : t<240) :
    highCarryAt (rows.getD t []) (scalarCarry t) 6=scalarCarry t := by
  have ports := edge_ports 7 t _ _ (actual_edge 7 rows hc t ht)
  have hi : 6<(rows.getD t []).length := by
    rw [ports.1]
    decide
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) 6 =
        ((rows.getD t []).getD 6 0+
          highCarryAt (rows.getD t []) (scalarCarry t) 7)/10 :=
      highCarryAt_eq _ _ 6 hi
    _ = (scalar t+scalarCarry t)/10 := by
      rw [physical_seventh rows hc t ht,physical_cut7 rows hc t ht]
    _ = scalarCarry t := (scalar_facts_all t).2.2.1

def PhysicalSeven (base r s α β γ a b : Nat) : Prop :=
  (base=0 ∧ r=16 ∧ s=14 ∧ α=1 ∧ β=1 ∧ γ=1 ∧ a=1 ∧ b=1) ∨
  (base=80 ∧ r=10 ∧ s=2 ∧ α=1 ∧ β=0 ∧ γ=0 ∧ a=1 ∧ b=0) ∨
  (base=160 ∧ r=4 ∧ s=8 ∧ α=0 ∧ β=0 ∧ γ=1 ∧ a=0 ∧ b=0)

def SourceAtSeven (base m z u : Nat) : Prop :=
  ((base=0 ∨ base=80) ∧ m=9 ∧ 9≤z ∧ u=2*((z+1)%10)) ∨
  (base=160 ∧ m=14 ∧ z≤8 ∧ u=2*z+1)

private theorem physical_source (base m y v z u r s A a α β γ b : Nat)
    (hz : z≤18) (seed : Terminal55SevenSixth.SourceSeed m y v A)
    (hu : u=Terminal55SevenSixth.sixth56 z a)
    (link : (z+a)/10=A)
    (hs : s=Terminal55SevenSeventh.seventh56 z r α)
    (physical : PhysicalSeven base r s α β γ a b) :
    SourceAtSeven base m z u := by
  rcases physical with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have hz9 : 9≤z := by
      unfold Terminal55SevenSeventh.seventh56 at hs
      omega
    have hA : A=1 := by omega
    have hm : m=9 := by
      rcases seed.1 with ⟨hm,_⟩ | ⟨_,hA0⟩
      · exact hm
      · omega
    have hu2 : u=2*((z+1)%10) := by
      unfold Terminal55SevenSixth.sixth56 at hu
      omega
    exact Or.inl ⟨Or.inl rfl,hm,hz9,hu2⟩
  · have hz9 : 9≤z := by
      unfold Terminal55SevenSeventh.seventh56 at hs
      omega
    have hA : A=1 := by omega
    have hm : m=9 := by
      rcases seed.1 with ⟨hm,_⟩ | ⟨_,hA0⟩
      · exact hm
      · omega
    have hu2 : u=2*((z+1)%10) := by
      unfold Terminal55SevenSixth.sixth56 at hu
      omega
    exact Or.inl ⟨Or.inr rfl,hm,hz9,hu2⟩
  · have hz8 : z≤8 := by
      unfold Terminal55SevenSeventh.seventh56 at hs
      omega
    have hA : A=0 := by omega
    have hm : m=14 := by
      rcases seed.1 with ⟨_,hA1⟩ | ⟨hm,_⟩
      · omega
      · exact hm
    have hu2 : u=2*z+1 := by
      unfold Terminal55SevenSixth.sixth56 at hu
      omega
    exact Or.inr ⟨rfl,hm,hz8,hu2⟩

private theorem physical_not_nine (base r s α β γ a b : Nat)
    (p : PhysicalSeven base r s α β γ a b) : s≠9 := by
  rcases p with ⟨_,_,hs,_,_,_,_,_⟩ | ⟨_,_,hs,_,_,_,_,_⟩ | ⟨_,_,hs,_,_,_,_,_⟩
  all_goals omega

private theorem actual_physical
    (rows : List (List Nat)) (hc : capsB 7 rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (m y v z u r s k : Fin 19) (A B a b e α β γ : Fin 2)
    (p : Terminal55SevenSeventh.ActualProfile
      7 rows base m y v z u r s k A B a b e α β γ) :
    PhysicalSeven base r.val s.val α.val β.val γ.val a.val b.val := by
  have hr := p.rval.trans (physical_seventh rows hc (base+55) (by omega))
  have hs := p.sval.trans (physical_seventh rows hc (base+56) (by omega))
  have hα := p.alpha_cut.trans (physical_cut7 rows hc (base+55) (by omega))
  have hβ := p.beta_cut.trans (physical_cut7 rows hc (base+56) (by omega))
  have hγ := p.gamma_cut.trans (physical_cut6 rows hc (base+57) (by omega))
  have ha := p.prior.prior.acut.trans (physical_cut6 rows hc (base+55) (by omega))
  have hb6 := p.prior.prior.bcut.trans (physical_cut6 rows hc (base+56) (by omega))
  rcases hb with rfl | rfl | rfl
  · exact Or.inl ⟨rfl,hr,hs,hα,hβ,hγ,ha,hb6⟩
  · exact Or.inr (Or.inl ⟨rfl,hr,hs,hα,hβ,hγ,ha,hb6⟩)
  · exact Or.inr (Or.inr ⟨rfl,hr,hs,hα,hβ,hγ,ha,hb6⟩)

/-- The original profile remains intact. Width7 exposes the physical scalar
ports; the actual56 seventh-nine fiber therefore has width at least8. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k : Fin 19) (A B a b e α β γ : Fin 2) : Prop where
  prior : Terminal55SevenSeventh.ActualProfile
    width rows base m y v z u r s k A B a b e α β γ
  physical : width=7 → PhysicalSeven base r.val s.val α.val β.val γ.val a.val b.val
  source_at_seven : width=7 → SourceAtSeven base m.val z.val u.val
  nine_width : s.val=9 → 8≤width

theorem caps_phase57_five_incoming_seventh_width_profile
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
  have physical : width=7 →
      PhysicalSeven base r.val s.val α.val β.val γ.val a.val b.val := by
    intro hw
    have hc7 : capsB 7 rows=true := by simpa only [hw] using hc
    have p7 : Terminal55SevenSeventh.ActualProfile
        7 rows base m y v z u r s k A B a b e α β γ := by
      simpa only [hw] using p
    exact actual_physical rows hc7 base hb m y v z u r s k A B a b e α β γ p7
  have source_at_seven : width=7 → SourceAtSeven base m.val z.val u.val := by
    intro hw
    exact physical_source base m.val y.val v.val z.val u.val r.val s.val
      A.val a.val α.val β.val γ.val b.val
      (Nat.le_of_lt_succ z.isLt) p.prior.prior.seed p.prior.prior.u_eq
      p.prior.prior.cut55_link p.s_eq (physical hw)
  have nine_width : s.val=9 → 8≤width := by
    intro hs
    have hw7 := p.prior.width_seven
    have not_last : width≠7 := by
      intro hw
      exact physical_not_nine base r.val s.val α.val β.val γ.val a.val b.val
        (physical hw) hs
    omega
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,α,β,γ,{
    prior := p
    physical := physical
    source_at_seven := source_at_seven
    nine_width := nine_width }⟩

theorem caps_phase57_five_incoming_width_seven_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfourth : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17) (hw : width=7) :
    PhysicalSeven base ((rows.getD (base+55) []).getD 6 0)
      ((rows.getD (base+56) []).getD 6 0)
      (highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7)
      (highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7)
      (highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6)
      (highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6)
      (highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 6) := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,α,β,γ,p⟩ :=
    caps_phase57_five_incoming_seventh_width_profile width rows hc base hb hfive hfourth
  have answer := p.physical hw
  rw [p.prior.rval,p.prior.sval,p.prior.alpha_cut,p.prior.beta_cut,
    p.prior.gamma_cut,p.prior.prior.prior.acut,p.prior.prior.prior.bcut] at answer
  exact answer

theorem caps_phase57_five_incoming_width_seven_source
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfourth : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17) (hw : width=7) :
    SourceAtSeven base ((rows.getD (base+55) []).getD 3 0)
      ((rows.getD (base+55) []).getD 5 0) ((rows.getD (base+56) []).getD 5 0) := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,α,β,γ,p⟩ :=
    caps_phase57_five_incoming_seventh_width_profile width rows hc base hb hfive hfourth
  have answer := p.source_at_seven hw
  have hm : m.val=(rows.getD (base+55) []).getD 3 0 :=
    (take_value _ _ 7 3 (by decide) p.prior.q55).symm
  rw [hm,p.prior.prior.prior.zval,p.prior.prior.prior.uval] at answer
  exact answer

theorem caps_phase57_five_incoming_nine_width_eight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfourth : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17)
    (hnine : (rows.getD (base+56) []).getD 6 0=9) : 8≤width := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,α,β,γ,p⟩ :=
    caps_phase57_five_incoming_seventh_width_profile width rows hc base hb hfive hfourth
  exact p.nine_width (p.prior.sval.trans hnine)

#print axioms caps_phase57_five_incoming_seventh_width_profile
#print axioms caps_phase57_five_incoming_width_seven_values
#print axioms caps_phase57_five_incoming_width_seven_source
#print axioms caps_phase57_five_incoming_nine_width_eight
end W20ScalarT240.Terminal55SevenSeventhBoundary
