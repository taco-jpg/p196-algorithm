import P196.UniformCapGluing.RightPhaseEightFourteenStructure

/-!
Uncompiled source proposal for the remaining phase6 third14 branch.
The imported FourteenStructure, ResidualCuts 和 SixClosingCut proposals
remain explicit dependencies. The two phase8 coefficients remain premises.
No rank8, Check019, graph membership or common-width hypothesis is used.

The new fifth-cell restriction uses the actual phase0 high window 和 the
actual phase1 suffix exit already forced by FourteenFourthTrace. Terminal
penultimate constraints then rule out root width6 in this same branch.
-/
namespace N76RightPhaseEightFourteenFifth
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapPrefixGraph N76LiteralBridge
open N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightWidthFour N76RightTerminalSuffix
open N76RightPhaseEightFourteenStructure
open N76RightPhaseEightResidualCuts N76RightHighPairProjection
open N76RightLowJointProjection N76UniformCapAccounting Agent2Exterior
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- Exact reused bounded-carry split from SixClosingCut repair03. -/
private theorem carry_cases (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by
  cases c with
  | zero => exact Or.inl rfl
  | succ c =>
      have hz : c=0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hc)
      subst c
      exact Or.inr rfl

/-- Exact reused five-cell decomposition; no width equality is assumed. -/
private theorem split_five (W : List Nat) (hw : 5≤W.length) :
    W=coeff W 0::coeff W 1::coeff W 2::coeff W 3::coeff W 4::W.drop 5 := by
  match W with
  | a::b::q::r::s::T => rfl
  | [] => simp at hw
  | [_] => simp at hw
  | [_,_] => simp at hw
  | [_,_,_] => simp at hw
  | [_,_,_,_] => simp at hw

/-- Exact reused decomposition of a reverse suffix carry. -/
private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

/-- The next suffix carry forces the shifted output to be at least9.
The scalar reduction preserves the two actual outer carries separately. -/
private theorem high16_fifth_interval (e y l k : Nat)
    (he : e≤18) (hl : l≤1) (hk : k≤1)
    (step : (e+1)%10+(16+(e+l)/10)%10=y)
    (next : (y+k)/10=1) :
    (2≤e ∧ e≤8) ∨ (11≤e ∧ e≤18) := by
  have hy : 9≤y := by omega
  have hc : (e+l)/10≤1 := by omega
  rcases carry_cases ((e+l)/10) hc with hzero|hone
  · rw [hzero] at step
    simp only [Nat.add_zero,Nat.reduceMod] at step
    left
    omega
  · rw [hone] at step
    simp only [Nat.reduceAdd,Nat.reduceMod] at step
    right
    omega

/-- In the actual q6=14 branch, the fifth root coefficient lies in
2..8 or11..18. In particular it cannot be either terminal penultimate
value1 or10. Both carries below are exits of their displayed row suffixes. -/
theorem right228_root22_head17_fourteen_fifth_interval
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (W : List Nat) (hroot : R 0=2::2::W)
    (head8 : coeff (R 8) 0=17)
    (fourteen : coeff (R 6) 2=14)
    (second8 : coeff (R 8) 1=3) (third8 : coeff (R 8) 2=9) :
    (2≤coeff (R 0) 4 ∧ coeff (R 0) 4≤8) ∨
      (11≤coeff (R 0) 4 ∧ coeff (R 0) 4≤18) := by
  obtain ⟨T,hT,hTlen⟩ :=
    (right228_root22_head17_fourteen_root_prefix
      R h hw W hroot head8 fourteen second8 third8).1
  have ht := right228_root22_head17_fourteen_fourth_trace
    R h hw W hroot head8 fourteen second8 third8
  have hk1 : exitCarry ((R 1).drop 4).reverse (tableFrame 1).highIn=1 :=
    ht.2.2.2.2.2.2.2.2.1
  have hw51 : 5≤(R 1).length := by
    have h4 : 4≤(R 1).length := hw (1 : Fin 228)
    have hn : (R 1).length≠4 := right228_phase_width_ne_four R h (1 : Fin 228)
    omega
  have row1 := split_five (R 1) hw51
  have hd1 : (R 1).drop 4=coeff (R 1) 4::(R 1).drop 5 := by
    calc
      (R 1).drop 4 =
          (coeff (R 1) 0::coeff (R 1) 1::coeff (R 1) 2::
            coeff (R 1) 3::coeff (R 1) 4::(R 1).drop 5).drop 4 :=
        congrArg (fun V : List Nat => V.drop 4) row1
      _ = _ := rfl
  rw [hd1,reverse_exit] at hk1
  have hb1 : bounded ((R 1).drop 5).reverse := by
    intro x hx
    have hm : x∈R 1 := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h 1 (by decide)).1 x (by simp [hm])
  have hL1 := exit_bound ((R 1).drop 5).reverse (tableFrame 1).highIn
    (table_shape 1 (by decide)).highIn hb1
  cases T with
  | nil => simp at hTlen
  | cons e S =>
      have heq : coeff (R 0) 4=e := by
        rw [hT]
        rfl
      have edge0 := h 0 (by decide)
      change Accept (rightFrame (tableFrame 0) 0 2 4)
        ([2,2]++R 0) ([4,4]++R 1) at edge0
      rw [hT] at edge0
      have he : e≤18 := edge0.1 e (by simp)
      have hb0 : bounded S.reverse := by
        intro x hx
        have hm : x∈S := List.mem_reverse.mp hx
        exact edge0.1 x (by simp [hm])
      have hL0 := exit_bound S.reverse (tableFrame 0).highIn
        (table_shape 0 (by decide)).highIn hb0
      have hz : 6<([4,4]++R 1).length := by
        simp only [List.length_append,List.length_cons,List.length_nil]
        omega
      have step := accepted_shifted_coefficient (tableFrame 0)
        [2,2,2,2,7] S ([4,4]++R 1) 16 e 0 2 4 0 6
        (by rfl) (by rfl) (by rfl) hz edge0
      rw [reverse_exit] at step
      change (e+1)%10+(16+(e+exitCarry S.reverse (tableFrame 0).highIn)/10)%10=
        coeff (R 1) 4 at step
      have interval := high16_fifth_interval e (coeff (R 1) 4)
        (exitCarry S.reverse (tableFrame 0).highIn)
        (exitCarry ((R 1).drop 5).reverse (tableFrame 1).highIn)
        he hL0 hL1 step hk1
      rw [heq]
      exact interval

/-- The same actual-row branch has root width at least7. Width6 would
put its fifth coefficient in the accepted penultimate set{1,10}, which
the shared phase0/phase1 suffix calculation excludes. No width equality
between different phases is introduced. -/
theorem right228_root22_head17_fourteen_root_width_ge_seven
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (W : List Nat) (hroot : R 0=2::2::W)
    (head8 : coeff (R 8) 0=17)
    (fourteen : coeff (R 6) 2=14)
    (second8 : coeff (R 8) 1=3) (third8 : coeff (R 8) 2=9) :
    7≤(R 0).length := by
  obtain ⟨T,hT,hTlen⟩ :=
    (right228_root22_head17_fourteen_root_prefix
      R h hw W hroot head8 fourteen second8 third8).1
  have interval := right228_root22_head17_fourteen_fifth_interval
    R h hw W hroot head8 fourteen second8 third8
  cases T with
  | nil => simp at hTlen
  | cons a U =>
      cases U with
      | nil => simp at hTlen
      | cons b V =>
          cases V with
          | nil =>
              have heq : coeff (R 0) 4=a := by
                rw [hT]
                rfl
              rw [heq] at interval
              have penult := right228_root_penultimate_options R 0 h
                [2,2,7,16] a b hT
              rcases penult with hp|hp <;>
                rcases interval with hr|hr <;> omega
          | cons c V =>
              rw [hT]
              simp only [List.length_append,List.length_cons,List.length_nil]
              omega

private theorem actual_high_value
    (f : CapFrame) (P T Z : List Nat) (a q l d v n : Nat)
    (hH : f.highLeft0.length=1)
    (hn : P.length+1=f.targetLeft.length+n) (hz : n<Z.length)
    (hcap : Accept (rightFrame f l d v) (P++a::q::T) Z) :
    highPairValue a q (exitCarry P l) (exitCarry T.reverse f.highIn)=coeff Z n := by
  have he := accepted_shifted_coefficient f P T Z a q l d v
    f.targetLeft.length n hH rfl hn hz hcap
  rw [reverse_exit] at he
  exact he

private theorem actual_low_value
    (f : CapFrame) (P T Z : List Nat) (a q l d v n : Nat)
    (hH : f.highLeft0.length=0)
    (hn : P.length=f.targetLeft.length+n) (hz : n+1<Z.length)
    (hcap : Accept (rightFrame f l d v) (P++a::q::T) Z) :
    lowJointValue a q (exitCarry P l) (exitCarry T.reverse f.highIn)=
      (coeff Z n,coeff Z (n+1)) := by
  obtain ⟨hu,hv⟩ := accepted_aligned_pair f P T Z a q l d v
    f.targetLeft.length n hH rfl hn hz hcap
  rw [reverse_exit] at hu
  apply Prod.ext
  · exact hu
  · exact hv

private theorem coeff_lt (R : Nat → List Nat) (h : Right228 R 0)
    (t : Fin 228) (j : Nat) : coeff (R t) j<19 := by
  have hb : bounded (R t) := by
    intro x hx
    exact (h t t.isLt).1 x (by simp [hx])
  unfold coeff
  cases he : (R t).drop j with
  | nil => simp
  | cons a T =>
    have hm : a∈(R t).drop j := by simp [he]
    have ha := hb a (List.mem_of_mem_drop hm)
    simp only [List.headD_cons]
    omega

private theorem select_fourteen_history (Q : Nat → Nat)
    (h : ResidualThirdHistory Q) (fourteen : Q 6=14) :
    Q 0=7 ∧ Q 1=9 ∧ Q 2=9 ∧ Q 3=18 ∧ Q 4=18 ∧ Q 5=16 := by
  rcases h with h|h|h
  · omega
  · omega
  · exact h.2

private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep, value_eq, carry_eq, digit_eq,
    Nat.mod_eq_of_lt ht, sixValue_mod228] using h t ht

private theorem high18_small_output (x y k : Nat)
    (hx : x≤18) (hk : k≤1) (hy : y≤9)
    (he : highPairValue 18 x 1 k=y) : x=0 ∨ x=9 := by
  have hb : (x+k)/10≤1 := by omega
  rcases carry_cases ((x+k)/10) hb with hc|hc
  all_goals
    simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,hc,Nat.reduceMod] at he
    omega

private theorem low_two_outputs (x y k : Nat)
    (hx : x≤18) (hk : k≤1) (carry : (x+k)/10=1)
    (hy : y=0 ∨ y=9)
    (he : (x+1)%10+(x+k)%10=y) : x=9 ∨ x=14 := by
  rcases hy with hy|hy <;> omega

private theorem high18_four_preimages (x y k : Nat)
    (hx : x≤18) (hk : k≤1) (hy : y=9 ∨ y=14)
    (he : highPairValue 18 x 1 k=y) :
    x=0 ∨ x=5 ∨ x=9 ∨ x=14 := by
  have hb : (x+k)/10≤1 := by omega
  rcases carry_cases ((x+k)/10) hb with hc|hc
  all_goals
    simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,hc,Nat.reduceMod] at he
    rcases hy with hy|hy <;> omega

private theorem low_four_outputs (x y k : Nat)
    (hx : x≤18) (hk : k≤1) (carry : (x+k)/10=1)
    (hy : y=0 ∨ y=5 ∨ y=9 ∨ y=14)
    (he : (x+1)%10+(x+k)%10=y) :
    x=9 ∨ x=12 ∨ x=14 ∨ x=16 := by
  rcases hy with hy|hy|hy|hy <;> omega

private theorem high9_four_preimages (x y k : Nat)
    (hx : x≤18) (hk : k≤1) (carry : (x+k)/10=0)
    (hy : y=9 ∨ y=12 ∨ y=14 ∨ y=16)
    (he : highPairValue 9 x 0 k=y) :
    x=0 ∨ x=3 ∨ x=5 ∨ x=7 := by
  simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,
    carry,Nat.reduceMod] at he
  rcases hy with hy|hy|hy|hy <;> omega

private theorem low_four_small_outputs (x y k : Nat)
    (_hx : x≤18) (hk : k≤1) (carry : (x+k)/10=1)
    (hy : y=0 ∨ y=3 ∨ y=5 ∨ y=7)
    (he : (x+1)%10+(x+k)%10=y) :
    x=9 ∨ x=11 ∨ x=12 ∨ x=13 := by
  rcases hy with hy|hy|hy|hy <;> omega

private theorem high16_four_preimages (x y k : Nat)
    (hx : x≤18) (hk : k≤1)
    (hy : y=9 ∨ y=11 ∨ y=12 ∨ y=13)
    (he : highPairValue 16 x 0 k=y) :
    x=2 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=11 ∨ x=13 ∨ x=14 ∨ x=15 := by
  have hb : (x+k)/10≤1 := by omega
  rcases carry_cases ((x+k)/10) hb with hc|hc
  all_goals
    simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,hc,Nat.reduceMod] at he
    rcases hy with hy|hy|hy|hy <;> omega

private theorem fifth_trace_options (E L : Nat → Nat)
    (be : ∀ i,i<8 → E i≤18) (bl : ∀ i,i<8 → L i≤1)
    (c1 : (E 1+L 1)/10=1) (c2 : (E 2+L 2)/10=0)
    (c3 : (E 3+L 3)/10=1) (c5 : (E 5+L 5)/10=1)
    (c7 : (E 7+L 7)/10=0)
    (e0 : highPairValue 16 (E 0) 0 (L 0)=E 1)
    (e1 : lowJointValue 14 (E 1) 0 (L 1)=(9,E 2))
    (e2 : highPairValue 9 (E 2) 0 (L 2)=E 3)
    (e3 : lowJointValue 18 (E 3) 1 (L 3)=(18,E 4))
    (e4 : highPairValue 18 (E 4) 1 (L 4)=E 5)
    (e5 : lowJointValue 18 (E 5) 1 (L 5)=(18,E 6))
    (e6 : highPairValue 18 (E 6) 1 (L 6)=E 7) :
    E 0=2 ∨ E 0=4 ∨ E 0=5 ∨ E 0=6 ∨
      E 0=11 ∨ E 0=13 ∨ E 0=14 ∨ E 0=15 := by
  have e7small : E 7≤9 := by omega
  have options6 := high18_small_output (E 6) (E 7) (L 6)
    (be 6 (by decide)) (bl 6 (by decide)) e7small e6
  have low5 := congrArg Prod.snd e5
  change (E 5+1)%10+(E 5+L 5)%10=E 6 at low5
  have options5 := low_two_outputs (E 5) (E 6) (L 5)
    (be 5 (by decide)) (bl 5 (by decide)) c5 options6 low5
  have options4 := high18_four_preimages (E 4) (E 5) (L 4)
    (be 4 (by decide)) (bl 4 (by decide)) options5 e4
  have low3 := congrArg Prod.snd e3
  change (E 3+1)%10+(E 3+L 3)%10=E 4 at low3
  have options3 := low_four_outputs (E 3) (E 4) (L 3)
    (be 3 (by decide)) (bl 3 (by decide)) c3 options4 low3
  have options2 := high9_four_preimages (E 2) (E 3) (L 2)
    (be 2 (by decide)) (bl 2 (by decide)) c2 options3 e2
  have low1 := congrArg Prod.snd e1
  change (E 1+1)%10+(E 1+L 1)%10=E 2 at low1
  have options1 := low_four_small_outputs (E 1) (E 2) (L 1)
    (be 1 (by decide)) (bl 1 (by decide)) c1 options2 low1
  exact high16_four_preimages (E 0) (E 1) (L 0)
    (be 0 (by decide)) (bl 0 (by decide)) options1 e0

/-- The same actual q14 branch has only eight possible fifth root cells.
This is a symbolic consequence of the shared phase0..7 suffixes, with no
finite graph or independent exterior-port assignment. -/
theorem right228_root22_head17_fourteen_fifth_options
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (W : List Nat) (hroot : R 0=2::2::W)
    (head8 : coeff (R 8) 0=17)
    (fourteen : coeff (R 6) 2=14)
    (second8 : coeff (R 8) 1=3) (third8 : coeff (R 8) 2=9) :
    coeff (R 0) 4=2 ∨ coeff (R 0) 4=4 ∨ coeff (R 0) 4=5 ∨
      coeff (R 0) 4=6 ∨ coeff (R 0) 4=11 ∨ coeff (R 0) 4=13 ∨
      coeff (R 0) 4=14 ∨ coeff (R 0) 4=15 := by
  have hw5 : ∀ p : Fin 228,5≤(R p).length := by
    intro p
    have lower := hw p
    have excluded := right228_phase_width_ne_four R h p
    omega
  have history := right228_root22_head17_residual_third_histories
    R h hw W hroot head8 (Or.inr (Or.inr fourteen))
  have qt := select_fourteen_history (fun t => coeff (R t) 2) history fourteen
  have q0 := qt.1
  have q1 := qt.2.1
  have q2 := qt.2.2.1
  have q3 := qt.2.2.2.1
  have q4 := qt.2.2.2.2.1
  have q5 := qt.2.2.2.2.2
  have q6 := fourteen
  have opening := right228_root22_head17_opening_pairs R h hw W hroot head8
  have ht := right228_root22_head17_fourteen_fourth_trace
    R h hw W hroot head8 fourteen second8 third8
  rcases ht with ⟨a0,a1,a2,a3,a4,a5,a6,_a7,k1,k2,k3,k5,k7⟩
  change coeff (R 0) 2=7 at q0
  change coeff (R 1) 2=9 at q1
  change coeff (R 2) 2=9 at q2
  change coeff (R 3) 2=18 at q3
  change coeff (R 4) 2=18 at q4
  change coeff (R 5) 2=16 at q5
  change coeff (R 0) 3=16 at a0
  change coeff (R 1) 3=14 at a1
  change coeff (R 2) 3=9 at a2
  change coeff (R 3) 3=18 at a3
  change coeff (R 4) 3=18 at a4
  change coeff (R 5) 3=18 at a5
  change coeff (R 6) 3=18 at a6
  let E := fun t => coeff (R t) 4
  let T := fun t => (R t).drop 5
  let L := fun t => exitCarry (T t).reverse (tableFrame (t%76)).highIn
  have bounds (i : Nat) (hi : i<8) : E i≤18 ∧ L i≤1 := by
    have he := coeff_lt R h ⟨i,by omega⟩ 4
    change E i<19 at he
    have hb : bounded ((R i).drop 5).reverse := by
      intro x hx
      have hm : x∈R i := List.mem_of_mem_drop (List.mem_reverse.mp hx)
      exact (h i (by omega)).1 x (by simp [hm])
    exact ⟨Nat.le_of_lt_succ he,
      exit_bound _ _ (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb⟩
  have carry_formula (i : Nat) (hi : i<8) :
      exitCarry ((R i).drop 4).reverse (tableFrame (i%76)).highIn=
        (E i+L i)/10 := by
    have ri := split_five (R i) (hw5 ⟨i,by omega⟩)
    have hd := congrArg (fun V : List Nat => V.drop 4) ri
    change (R i).drop 4=E i::T i at hd
    rw [hd,reverse_exit]
  have c1 : (E 1+L 1)/10=1 := (carry_formula 1 (by decide)).symm.trans k1
  have c2 : (E 2+L 2)/10=0 := (carry_formula 2 (by decide)).symm.trans k2
  have c3 : (E 3+L 3)/10=1 := (carry_formula 3 (by decide)).symm.trans k3
  have c5 : (E 5+L 5)/10=1 := (carry_formula 5 (by decide)).symm.trans k5
  have c7 : (E 7+L 7)/10=0 := (carry_formula 7 (by decide)).symm.trans k7
  have zlen (i : Nat) (hi : i<8) (v : Nat) : 6<([v,v]++R i).length := by
    have hh := hw5 ⟨i,by omega⟩
    change 5≤(R i).length at hh
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have p0 := opening 0 (by decide)
  change coeff (R 0) 0=2 ∧ coeff (R 0) 1=2 at p0
  have row0 := split_five (R 0) (hw5 (0 : Fin 228))
  rw [p0.1,p0.2,q0,a0] at row0
  change R 0=2::2::7::16::E 0::T 0 at row0
  have p1 := opening 1 (by decide)
  change coeff (R 1) 0=4 ∧ coeff (R 1) 1=4 at p1
  have row1 := split_five (R 1) (hw5 (1 : Fin 228))
  rw [p1.1,p1.2,q1,a1] at row1
  change R 1=4::4::9::14::E 1::T 1 at row1
  have p2 := opening 2 (by decide)
  change coeff (R 2) 0=8 ∧ coeff (R 2) 1=9 at p2
  have row2 := split_five (R 2) (hw5 (2 : Fin 228))
  rw [p2.1,p2.2,q2,a2] at row2
  change R 2=8::9::9::9::E 2::T 2 at row2
  have p3 := opening 3 (by decide)
  change coeff (R 3) 0=16 ∧ coeff (R 3) 1=17 at p3
  have row3 := split_five (R 3) (hw5 (3 : Fin 228))
  rw [p3.1,p3.2,q3,a3] at row3
  change R 3=16::17::18::18::E 3::T 3 at row3
  have p4 := opening 4 (by decide)
  change coeff (R 4) 0=14 ∧ coeff (R 4) 1=16 at p4
  have row4 := split_five (R 4) (hw5 (4 : Fin 228))
  rw [p4.1,p4.2,q4,a4] at row4
  change R 4=14::16::18::18::E 4::T 4 at row4
  have p5 := opening 5 (by decide)
  change coeff (R 5) 0=10 ∧ coeff (R 5) 1=12 at p5
  have row5 := split_five (R 5) (hw5 (5 : Fin 228))
  rw [p5.1,p5.2,q5,a5] at row5
  change R 5=10::12::16::18::E 5::T 5 at row5
  have p6 := opening 6 (by decide)
  change coeff (R 6) 0=2 ∧ coeff (R 6) 1=6 at p6
  have row6 := split_five (R 6) (hw5 (6 : Fin 228))
  rw [p6.1,p6.2,q6,a6] at row6
  change R 6=2::6::14::18::E 6::T 6 at row6

  have edge0 := h 0 (by decide)
  change Accept (rightFrame (tableFrame 0) 0 2 4)
    ([2,2]++R 0) ([4,4]++R 1) at edge0
  rw [row0] at edge0
  have e0 := actual_high_value (tableFrame 0) [2,2,2,2,7] (T 0)
    ([4,4]++R 1) 16 (E 0) 0 2 4 6
    (by rfl) (by rfl) (zlen 1 (by decide) 4) edge0
  change highPairValue 16 (E 0) 0 (L 0)=E 1 at e0

  have edge1 := h 1 (by decide)
  change Accept (rightFrame (tableFrame 1) 0 4 8)
    ([4,4]++R 1) ([8,8]++R 2) at edge1
  rw [row1] at edge1
  have e1 := actual_low_value (tableFrame 1) [4,4,4,4,9] (T 1)
    ([8,8]++R 2) 14 (E 1) 0 4 8 5
    (by rfl) (by rfl) (zlen 2 (by decide) 8) edge1
  change lowJointValue 14 (E 1) 0 (L 1)=(coeff (R 2) 3,E 2) at e1
  rw [a2] at e1

  have edge2 := h 2 (by decide)
  change Accept (rightFrame (tableFrame 2) 0 8 16)
    ([8,8]++R 2) ([16,16]++R 3) at edge2
  rw [row2] at edge2
  have e2 := actual_high_value (tableFrame 2) [8,8,8,9,9] (T 2)
    ([16,16]++R 3) 9 (E 2) 0 8 16 6
    (by rfl) (by rfl) (zlen 3 (by decide) 16) edge2
  change highPairValue 9 (E 2) 0 (L 2)=E 3 at e2

  have edge3 := h 3 (by decide)
  change Accept (rightFrame (tableFrame 3) 1 7 14)
    ([16,16]++R 3) ([14,14]++R 4) at edge3
  rw [row3] at edge3
  have e3 := actual_low_value (tableFrame 3) [16,16,16,17,18] (T 3)
    ([14,14]++R 4) 18 (E 3) 1 7 14 5
    (by rfl) (by rfl) (zlen 4 (by decide) 14) edge3
  change lowJointValue 18 (E 3) 1 (L 3)=(coeff (R 4) 3,E 4) at e3
  rw [a4] at e3

  have edge4 := h 4 (by decide)
  change Accept (rightFrame (tableFrame 4) 1 5 10)
    ([14,14]++R 4) ([10,10]++R 5) at edge4
  rw [row4] at edge4
  have e4 := actual_high_value (tableFrame 4) [14,14,14,16,18] (T 4)
    ([10,10]++R 5) 18 (E 4) 1 5 10 6
    (by rfl) (by rfl) (zlen 5 (by decide) 10) edge4
  change highPairValue 18 (E 4) 1 (L 4)=E 5 at e4

  have edge5 := h 5 (by decide)
  change Accept (rightFrame (tableFrame 5) 1 1 2)
    ([10,10]++R 5) ([2,2]++R 6) at edge5
  rw [row5] at edge5
  have e5 := actual_low_value (tableFrame 5) [10,10,10,12,16] (T 5)
    ([2,2]++R 6) 18 (E 5) 1 1 2 5
    (by rfl) (by rfl) (zlen 6 (by decide) 2) edge5
  change lowJointValue 18 (E 5) 1 (L 5)=(coeff (R 6) 3,E 6) at e5
  rw [a6] at e5

  have edge6 := h 6 (by decide)
  change Accept (rightFrame (tableFrame 6) 0 2 4)
    ([2,2]++R 6) ([4,4]++R 7) at edge6
  rw [row6] at edge6
  have e6 := actual_high_value (tableFrame 6) [2,2,2,6,14] (T 6)
    ([4,4]++R 7) 18 (E 6) 0 2 4 6
    (by rfl) (by rfl) (zlen 7 (by decide) 4) edge6
  change highPairValue 18 (E 6) 1 (L 6)=E 7 at e6
  exact fifth_trace_options E L
    (fun i hi => (bounds i hi).1) (fun i hi => (bounds i hi).2)
    c1 c2 c3 c5 c7 e0 e1 e2 e3 e4 e5 e6

/-- Root width7 is incompatible with the new shared-column options 和
the accepted odd root charge/terminal constraints. Constant width is
derived through the existing actual-return adapter, never assumed. -/
theorem right228_root22_head17_fourteen_root_width_ge_eight
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (W : List Nat) (hroot : R 0=2::2::W)
    (head8 : coeff (R 8) 0=17)
    (fourteen : coeff (R 6) 2=14)
    (second8 : coeff (R 8) 1=3) (third8 : coeff (R 8) 2=9) :
    8≤(R 0).length := by
  obtain ⟨T,hT,hTlen⟩ :=
    (right228_root22_head17_fourteen_root_prefix
      R h hw W hroot head8 fourteen second8 third8).1
  have lower := right228_root22_head17_fourteen_root_width_ge_seven
    R h hw W hroot head8 fourteen second8 third8
  have alternatives := right228_root22_head17_fourteen_fifth_options
    R h hw W hroot head8 fourteen second8 third8
  cases T with
  | nil => simp at hTlen
  | cons a U =>
      cases U with
      | nil => simp at hTlen
      | cons b V =>
          cases V with
          | nil =>
              rw [hT] at lower
              simp at lower
          | cons c Z =>
              cases Z with
              | nil =>
                  have heq : coeff (R 0) 4=a := by
                    rw [hT]
                    rfl
                  rw [heq] at alternatives
                  have last := (right228_root_terminal_four R 0 h
                    [2,2,7,16,a,b] c hT).1
                  have penult := right228_root_penultimate_options R 0 h
                    [2,2,7,16,a] b c hT
                  have ret := returning_right R h
                  have width := returning_right_constant_width 0 R ret
                  have charge := returning_right_root_charge (0 : Fin 6) R width ret
                  rw [hT] at charge
                  simp [alternatingSum,rightRootResidue,last] at charge
                  rcases alternatives with ha|ha|ha|ha|ha|ha|ha|ha <;>
                    rcases penult with hb|hb <;> simp [ha,hb] at charge
              | cons d Z =>
                  rw [hT]
                  simp only [List.length_append,List.length_cons,List.length_nil]
                  omega

#print axioms right228_root22_head17_fourteen_fifth_interval
#print axioms right228_root22_head17_fourteen_root_width_ge_seven
#print axioms right228_root22_head17_fourteen_fifth_options
#print axioms right228_root22_head17_fourteen_root_width_ge_eight
end N76RightPhaseEightFourteenFifth
