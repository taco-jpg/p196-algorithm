import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFourteenEnds
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightClosingOneArithmetic

/-! Pull the actual phase15 terminal coefficient back to the penultimate
coefficient of the SAME phase13 word. The complete phase14 terminal16
identity and every preceding forward carry remain explicit. -/
namespace UniformCapLeftTailDynamics.PhaseFourteenPenultimate
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
open OpeningThirdInternal PhaseFourteenPrefix RootEightClosingOneArithmetic
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private def previousPrefix (W : List Nat) (u : Nat) : List Nat :=
  List.zipWith (·+·) (digits W 0++[(u+exitCarry W 0)%10])
    ((7+exitCarry W.reverse (u/10))::
      (digits W.reverse (u/10)).reverse)

private theorem phase14_peel_last (W : List Nat) (u : Nat)
    (hW : bounded W) (hu : u=8 ∨ u=17) :
    phase14Prefix (W++[u])=previousPrefix W u++[16] := by
  have hc : exitCarry W 0≤1 := exit_bound W 0 (by decide) hW
  have hq : (u+exitCarry W 0)/10=u/10 := by
    rcases hu with rfl|rfl <;> omega
  have hs : 8+u/10+u%10=16 := by
    rcases hu with rfl|rfl <;> decide
  have hlo : digits (W++[u]) 0=digits W 0++[(u+exitCarry W 0)%10] := by
    simp [digits_append,digits]
  have hhi : (digits (W++[u]).reverse 0).reverse=
      (digits W.reverse (u/10)).reverse++[u%10] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (W++[u]) 0=u/10 := by
    simpa only [exit_append,exitCarry] using hq
  have hrev : exitCarry (W++[u]).reverse 0=exitCarry W.reverse (u/10) := by
    simp [List.reverse_append,exitCarry]
  have hlen : (digits W 0++[(u+exitCarry W 0)%10]).length=
      ((7+exitCarry W.reverse (u/10))::
        (digits W.reverse (u/10)).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [8+u/10]) (l₂' := [u%10]) hlen
  unfold phase14Prefix
  rw [hlo,hhi,hex,hrev]
  simpa only [previousPrefix,List.cons_append,List.append_assoc,
    List.zipWith_cons_cons,List.zipWith_nil_left,List.append_nil,hs] using hj

private theorem aligned_previous_inverse
    (x b r d : Nat) (hx : x≤18) (hb : b≤1)
    (hr : r=0 ∨ r=1) (hd : d=4 ∨ d=8)
    (hq : (x+b)/10=r)
    (he : (x+b)%10+x%10=d ∨ (x+b)%10+x%10=d+9) :
    (x=d/2+10*r ∧ b=0) ∨ (x=d/2+4+10*r ∧ b=1) := by
  have hy0 : d/2+10*r≤18 := by
    rcases hr with rfl|rfl <;> rcases hd with rfl|rfl <;> decide
  have hy1 : d/2+4+10*r≤18 := by
    rcases hr with rfl|rfl <;> rcases hd with rfl|rfl <;> decide
  have hq0 : (d/2+10*r+0)/10=r := by
    rcases hr with rfl|rfl <;> rcases hd with rfl|rfl <;> decide
  have hq1 : (d/2+4+10*r+1)/10=r := by
    rcases hr with rfl|rfl <;> rcases hd with rfl|rfl <;> decide
  have hm0 : (d/2+10*r+0)%10+(d/2+10*r+0)%10=d := by
    rcases hr with rfl|rfl <;> rcases hd with rfl|rfl <;> decide
  have hm1 : (d/2+4+10*r+0)%10+(d/2+4+10*r+1)%10=d+9 := by
    rcases hr with rfl|rfl <;> rcases hd with rfl|rfl <;> decide
  have hn0 : d≠9 := by rcases hd with rfl|rfl <;> decide
  have hn1 : d+9≠9 := by rcases hd with rfl|rfl <;> decide
  rcases he with he0|he1
  · have hcell : (x+0)%10+(x+b)%10=d := by
      simpa only [Nat.add_zero,Nat.add_comm] using he0
    have hi := nonnine_cell_unique x (d/2+10*r) 0 b 0
      hx hy0 (by decide) hb (by decide)
      (hq.trans hq0.symm) (hcell.trans hm0.symm)
      (by rw [hcell]; exact hn0)
    exact Or.inl hi
  · have hcell : (x+0)%10+(x+b)%10=d+9 := by
      simpa only [Nat.add_zero,Nat.add_comm] using he1
    have hi := nonnine_cell_unique x (d/2+4+10*r) 0 b 1
      hx hy1 (by decide) hb (by decide)
      (hq.trans hq1.symm) (hcell.trans hm1.symm)
      (by rw [hcell]; exact hn1)
    exact Or.inr hi

private theorem previous_pairs_at
    (V B : List Nat) (r : Nat)
    (hV : bounded V)
    (hU : bounded (N152CarrySeparation.NeutralRunInverse.aligned V 0 0))
    (hVne : V≠[]) (hr : r=0 ∨ r=1)
    (hv : V.getLastD 0=4+4*r) (hc : exitCarry V.dropLast 0=r)
    (hb : B.getLastD 0=12 ∨ B.getLastD 0=16)
    (hmap : phase14Prefix (N152CarrySeparation.NeutralRunInverse.aligned V 0 0)=
      (11::B)++[16]) :
    2≤V.length ∧
      ((B.getLastD 0=12 ∧
        ((V.dropLast.getLastD 0=2+10*r ∧ exitCarry V.dropLast.dropLast 0=0) ∨
         (V.dropLast.getLastD 0=6+10*r ∧ exitCarry V.dropLast.dropLast 0=1))) ∨
       (B.getLastD 0=16 ∧
        ((V.dropLast.getLastD 0=4+10*r ∧ exitCarry V.dropLast.dropLast 0=0) ∨
         (V.dropLast.getLastD 0=8+10*r ∧ exitCarry V.dropLast.dropLast 0=1)))) := by
  have hBne : B≠[] := by
    intro hz
    simp [hz] at hb
  have hBlen : 0<B.length := by
    by_cases hz : B.length=0
    · exact False.elim (hBne (List.length_eq_zero_iff.mp hz))
    · omega
  have hplen :
      (phase14Prefix (N152CarrySeparation.NeutralRunInverse.aligned V 0 0)).length=
        V.length+1 := by
    simp [phase14Prefix,N152CarrySeparation.NeutralRunInverse.aligned,
      digits_length,Nat.add_comm]
  have hlength := congrArg (fun L : List Nat => L.length) hmap
  change
    (phase14Prefix (N152CarrySeparation.NeutralRunInverse.aligned V 0 0)).length=
      ((11::B)++[16]).length at hlength
  rw [hplen] at hlength
  simp only [List.length_append,List.length_cons,List.length_nil] at hlength
  have hVlen : 2≤V.length := by omega
  let A := V.dropLast
  let W := N152CarrySeparation.NeutralRunInverse.aligned A 0 0
  let u := 8+9*r
  have hs : V=A++[V.getLastD 0] := opening_split_last V hVne
  have hA : bounded A := phase14_drop_bound V hV hVne
  have hAne : A≠[] := by
    intro hz
    have hl := congrArg (fun L : List Nat => L.length) hs
    simp only [hz,List.nil_append,List.length_cons,List.length_nil] at hl
    omega
  have hu : u=8 ∨ u=17 := by
    rcases hr with rfl|rfl <;> simp [u]
  have hUform : N152CarrySeparation.NeutralRunInverse.aligned V 0 0=W++[u] := by
    have he := congrArg
      (fun L : List Nat => N152CarrySeparation.NeutralRunInverse.aligned L 0 0) hs
    dsimp only at he
    rw [aligned_append,hv] at he
    have hcA : exitCarry A 0=r := hc
    rcases hr with rfl|rfl <;>
      simpa [hv,hcA,W,u,N152CarrySeparation.NeutralRunInverse.aligned,
        digits,exitCarry] using he
  have hW : bounded W := by
    intro x hx
    apply hU x
    rw [hUform]
    exact List.mem_append_left _ hx
  have hWlen : W.length=A.length := by
    simp [W,N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
  have hWne : W≠[] := by
    intro hz
    have he := congrArg (fun L : List Nat => L.length) hz
    have ha : A.length=0 := by
      simpa only [hWlen,List.length_nil] using he
    exact hAne (List.length_eq_zero_iff.mp ha)
  have hfull : previousPrefix W u++[16]=(11::B)++[16] := by
    rw [hUform,phase14_peel_last W u hW hu] at hmap
    exact hmap
  have hprevious : previousPrefix W u=11::B := List.append_cancel_right hfull
  have hBform : 11::B=(11::B.dropLast)++[B.getLastD 0] := by
    simpa only [List.cons_append] using
      congrArg (fun L : List Nat => 11::L) (opening_split_last B hBne)
  have heB := congrArg (fun L : List Nat => L.getLastD 0) hprevious
  change (previousPrefix W u).getLastD 0=(11::B).getLastD 0 at heB
  rw [hBform,List.getLastD_concat] at heB
  have hlW := phase14_shifted_last W 0 (u/10) ((u+exitCarry W 0)%10)
    (7+exitCarry W.reverse (u/10)) hWne
  change (previousPrefix W u).getLastD 0=
    (u+exitCarry W 0)%10+(W.getLastD 0+u/10)%10 at hlW
  have hsum : B.getLastD 0=
      (u+exitCarry W 0)%10+(W.getLastD 0+u/10)%10 := heB.symm.trans hlW
  have hxW := phase14_last_bound W hW hWne
  have hkW := exit_bound W.dropLast 0 (by decide)
    (phase14_drop_bound W hW hWne)
  have hcW : exitCarry W 0≤1 := exit_bound W 0 (by decide) hW
  have hqW : exitCarry W 0=(W.getLastD 0+exitCarry W.dropLast 0)/10 := by
    have he := congrArg (fun L : List Nat => exitCarry L 0)
      (opening_split_last W hWne)
    simpa only [exit_append,exitCarry] using he
  have hxA := phase14_last_bound A hA hAne
  have hkA := exit_bound A.dropLast 0 (by decide)
    (phase14_drop_bound A hA hAne)
  have hqA : (A.getLastD 0+exitCarry A.dropLast 0)/10=r := by
    have he := congrArg (fun L : List Nat => exitCarry L 0)
      (opening_split_last A hAne)
    have hq : exitCarry A 0=(A.getLastD 0+exitCarry A.dropLast 0)/10 := by
      simpa only [exit_append,exitCarry] using he
    exact hq.symm.trans hc
  have heA := phase14_aligned_last A 0 0 hAne
  change W.getLastD 0=(A.getLastD 0+exitCarry A.dropLast 0)%10+
    A.getLastD 0%10 at heA
  have hpull (d : Nat) (hd : d=4 ∨ d=8) (hBd : B.getLastD 0=8+d) :
      (A.getLastD 0=d/2+10*r ∧ exitCarry A.dropLast 0=0) ∨
      (A.getLastD 0=d/2+4+10*r ∧ exitCarry A.dropLast 0=1) := by
    have hd8 : d≤8 := by rcases hd with rfl|rfl <;> decide
    have hpre : W.getLastD 0=d ∨ W.getLastD 0=d+9 := by
      apply existingRootEightClosingDigitPreimage (W.getLastD 0)
        (exitCarry W.dropLast 0) d hxW hkW hd8
      rcases hr with hr0|hr1
      · have hu8 : u=8 := by
          simp only [u,hr0,Nat.reduceMul,Nat.reduceAdd]
        rw [hu8] at hsum
        have hm : (8+exitCarry W 0)%10=8+exitCarry W 0 :=
          Nat.mod_eq_of_lt (by omega)
        change B.getLastD 0=(8+exitCarry W 0)%10+(W.getLastD 0+0)%10 at hsum
        rw [hm,Nat.add_zero,hqW] at hsum
        left
        omega
      · have hu17 : u=17 := by
          simp only [u,hr1,Nat.reduceMul,Nat.reduceAdd]
        rw [hu17] at hsum
        have hm : (17+exitCarry W 0)%10=7+exitCarry W 0 := by omega
        change B.getLastD 0=(17+exitCarry W 0)%10+(W.getLastD 0+1)%10 at hsum
        rw [hm,hqW] at hsum
        right
        omega
    have hpreA :
        (A.getLastD 0+exitCarry A.dropLast 0)%10+A.getLastD 0%10=d ∨
        (A.getLastD 0+exitCarry A.dropLast 0)%10+A.getLastD 0%10=d+9 := by
      rcases hpre with h0|h1
      · exact Or.inl (heA.symm.trans h0)
      · exact Or.inr (heA.symm.trans h1)
    exact aligned_previous_inverse (A.getLastD 0) (exitCarry A.dropLast 0)
      r d hxA hkA hr hd hqA hpreA
  refine ⟨hVlen,?_⟩
  rcases hb with hb12|hb16
  · refine Or.inl ⟨hb12,?_⟩
    simpa only [Nat.reduceDiv,Nat.reduceAdd] using
      hpull 4 (Or.inl rfl) (by simpa only [Nat.reduceAdd] using hb12)
  · refine Or.inr ⟨hb16,?_⟩
    simpa only [Nat.reduceDiv,Nat.reduceAdd] using
      hpull 8 (Or.inr rfl) (by simpa only [Nat.reduceAdd] using hb16)

/-- The two coordinates in each final pair are the actual penultimate
coefficient and the actual carry after its preceding prefix at inlet0. -/
abbrev PenultimatePairs (V B : List Nat) : Prop :=
  2≤V.length ∧
    ((V.getLastD 0=4 ∧ exitCarry V.dropLast 0=0 ∧
      ((B.getLastD 0=12 ∧
        ((V.dropLast.getLastD 0=2 ∧ exitCarry V.dropLast.dropLast 0=0) ∨
         (V.dropLast.getLastD 0=6 ∧ exitCarry V.dropLast.dropLast 0=1))) ∨
       (B.getLastD 0=16 ∧
        ((V.dropLast.getLastD 0=4 ∧ exitCarry V.dropLast.dropLast 0=0) ∨
         (V.dropLast.getLastD 0=8 ∧ exitCarry V.dropLast.dropLast 0=1))))) ∨
     (V.getLastD 0=8 ∧ exitCarry V.dropLast 0=1 ∧
      ((B.getLastD 0=12 ∧
        ((V.dropLast.getLastD 0=12 ∧ exitCarry V.dropLast.dropLast 0=0) ∨
         (V.dropLast.getLastD 0=16 ∧ exitCarry V.dropLast.dropLast 0=1))) ∨
       (B.getLastD 0=16 ∧
        ((V.dropLast.getLastD 0=14 ∧ exitCarry V.dropLast.dropLast 0=0) ∨
         (V.dropLast.getLastD 0=18 ∧ exitCarry V.dropLast.dropLast 0=1))))))

theorem phase14_penultimate_pairs
    (V B : List Nat) (hV : bounded V)
    (hU : bounded (N152CarrySeparation.NeutralRunInverse.aligned V 0 0))
    (hVne : V≠[])
    (hv : (V.getLastD 0=4 ∧ exitCarry V.dropLast 0=0) ∨
      (V.getLastD 0=8 ∧ exitCarry V.dropLast 0=1))
    (hb : B.getLastD 0=12 ∨ B.getLastD 0=16)
    (hmap : phase14Prefix (N152CarrySeparation.NeutralRunInverse.aligned V 0 0)=
      (11::B)++[16]) :
    PenultimatePairs V B := by
  rcases hv with ⟨hv4,hc0⟩|⟨hv8,hc1⟩
  · obtain ⟨hlen,hpairs⟩ := previous_pairs_at V B 0 hV hU hVne
      (Or.inl rfl) (by simpa only [Nat.reduceMul,Nat.reduceAdd] using hv4)
      hc0 hb hmap
    refine ⟨hlen,Or.inl ⟨hv4,hc0,?_⟩⟩
    simpa only [Nat.reduceMul,Nat.reduceAdd] using hpairs
  · obtain ⟨hlen,hpairs⟩ := previous_pairs_at V B 1 hV hU hVne
      (Or.inr rfl) (by simpa only [Nat.reduceMul,Nat.reduceAdd] using hv8)
      hc1 hb hmap
    refine ⟨hlen,Or.inr ⟨hv8,hc1,?_⟩⟩
    simpa only [Nat.reduceMul,Nat.reduceAdd] using hpairs

#print axioms phase14_penultimate_pairs
end UniformCapLeftTailDynamics.PhaseFourteenPenultimate
