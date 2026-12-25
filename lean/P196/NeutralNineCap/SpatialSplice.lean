import P196.PeriodicCapGluing.Core
import P196.NeutralNineCap.AutomaticWidth

/-! Spatial deletion in a complete neutral RIGHT return.  Every edge keeps
its prescribed actual inlet, exterior guards, and actual successor row. -/
namespace NeutralNineCap.SpatialSplice

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

structure CutPort where
  lowCarry : Nat
  highCarry : Nat
  lowFirst : Nat
  highFirst : Nat
  highLast : Nat
  nextFirst : Nat
  nextPrevious : Nat
  deriving DecidableEq

def CutPort.word (s : CutPort) : List Nat :=
  [s.lowCarry,s.highCarry,s.lowFirst,s.highFirst,s.highLast,
    s.nextFirst,s.nextPrevious]

def makePort (f : CapFrame) (A B ZA ZB : List Nat) : CutPort :=
  { lowCarry := exitCarry A f.lowIn
    highCarry := exitCarry B.reverse f.highIn
    lowFirst := (digits B (exitCarry A f.lowIn)).headD 0
    highFirst := (digits B.reverse f.highIn).reverse.headD 0
    highLast := (digits A.reverse (exitCarry B.reverse f.highIn)).headD 0
    nextFirst := ZB.headD 0
    nextPrevious := ZA.reverse.headD 0 }

def portAt (f : CapFrame) (X Z : List Nat) (j : Nat) : CutPort :=
  makePort f (X.take j) (X.drop j) (Z.take j) (Z.drop j)

structure BoundaryFacts (f : CapFrame) (A B ZA ZB : List Nat)
    (s : CutPort) : Prop where
  lowExit : exitCarry A f.lowIn = s.lowCarry
  highExit : exitCarry B.reverse f.highIn = s.highCarry
  lowHead : ∃ D, digits B s.lowCarry = s.lowFirst::D
  highHead : ∃ E, (digits B.reverse f.highIn).reverse = s.highFirst::E
  highEnd : ∃ F, (digits A.reverse s.highCarry).reverse = F++[s.highLast]
  nextHead : ∃ U, ZB = s.nextFirst::U
  nextEnd : ∃ V, ZA = V++[s.nextPrevious]

private theorem exists_head (X : List Nat) (h : X ≠ []) :
    ∃ T, X = X.headD 0::T := by
  cases X with
  | nil => exact False.elim (h rfl)
  | cons a T => exact ⟨T,rfl⟩

private theorem reverse_nonempty (X : List Nat) (h : X ≠ []) :
    X.reverse ≠ [] := by
  intro he
  apply h
  have hr := congrArg List.reverse he
  simpa only [List.reverse_reverse,List.reverse_nil] using hr

private theorem exists_last (X : List Nat) (h : X ≠ []) :
    ∃ P, X = P++[X.reverse.headD 0] := by
  obtain ⟨T,hT⟩ := exists_head X.reverse (reverse_nonempty X h)
  refine ⟨T.reverse,?_⟩
  have hr := congrArg List.reverse hT
  simpa only [List.reverse_reverse,List.reverse_cons] using hr

private theorem digits_nonempty (X : List Nat) (c : Nat) (h : X ≠ []) :
    digits X c ≠ [] := by
  intro he
  have hl := congrArg List.length he
  simp only [digits_length,List.length_nil] at hl
  exact h (List.length_eq_zero.mp hl)

theorem makePort_facts (f : CapFrame) (A B ZA ZB : List Nat)
    (hA : A ≠ []) (hB : B ≠ []) (hZA : ZA ≠ []) (hZB : ZB ≠ []) :
    BoundaryFacts f A B ZA ZB (makePort f A B ZA ZB) := by
  refine ⟨rfl,rfl,?_,?_,?_,?_,?_⟩
  · exact exists_head _ (digits_nonempty B _ hB)
  · exact exists_head _ (reverse_nonempty _ (digits_nonempty B.reverse _
      (reverse_nonempty B hB)))
  · simpa only [makePort,List.reverse_reverse] using
      exists_last (digits A.reverse (exitCarry B.reverse f.highIn)).reverse
        (reverse_nonempty _ (digits_nonempty A.reverse _
          (reverse_nonempty A hA)))
  · exact exists_head ZB hZB
  · exact exists_last ZA hZA

private theorem drop_at_append (A B : List Nat) :
    (A++B).drop A.length = B := by
  simpa only [Nat.add_zero,List.drop_zero] using
    (List.drop_append (l₁:=A) (l₂:=B) 0)

/-- The coefficient at the cut depends on the crop alignment. -/
private theorem padded_cut_drop (H P R : List Nat) (a b : Nat)
    (hH : H.length ≤ 1) (hP : ∃ U, P = U++[a])
    (hR : ∃ V, R = b::V) :
    ∃ T, (H++P++R).drop P.length =
      (if H.length=0 then b else a)::T := by
  obtain ⟨U,rfl⟩ := hP
  obtain ⟨V,rfl⟩ := hR
  cases H with
  | nil =>
      refine ⟨V,?_⟩
      simp only [List.nil_append,List.length_nil,ite_true,drop_at_append]
  | cons h H =>
      have hz : H.length=0 := by
        simp only [List.length_cons] at hH
        omega
      have he : H=[] := List.length_eq_zero.mp hz
      subst H
      refine ⟨b::V,?_⟩
      simpa only [List.length_cons,List.length_nil,List.length_append,
        List.nil_append,List.append_nil,List.cons_append,List.append_assoc,
        Nat.reduceAdd,ite_false,Nat.one_ne_zero] using
        (drop_at_append (h::U) (a::b::V))

private theorem raw_cut_coefficient (DL HL DR HR L H R : List Nat)
    (lowB highB highA : Nat) (hlen : DL.length=HL.length)
    (hH : H.length ≤ 1)
    (hDR : ∃ D, DR=lowB::D) (hHR : ∃ E, HR=highB::E)
    (hHL : ∃ F, HL=F++[highA]) :
    ((List.zipWith (·+·) (DL++DR++L) (H++HL++HR++R)).drop DL.length).headD 0 =
      lowB+(if H.length=0 then highB else highA) := by
  obtain ⟨D,rfl⟩ := hDR
  have hlo : (DL++(lowB::D)++L).drop DL.length = lowB::(D++L) := by
    simpa only [List.append_assoc,List.cons_append] using
      (drop_at_append DL (lowB::(D++L)))
  have hright : ∃ E, HR++R=highB::E := by
    obtain ⟨E,rfl⟩ := hHR
    exact ⟨E++R,rfl⟩
  obtain ⟨K,hK⟩ := padded_cut_drop H HL (HR++R) highA highB hH hHL hright
  have hhi : (H++HL++HR++R).drop DL.length =
      (if H.length=0 then highB else highA)::K := by
    simpa only [List.append_assoc,hlen] using hK
  rw [List.drop_zipWith,hlo,hhi]
  rfl

private theorem target_cut_coefficient (TL TR ZA ZB : List Nat)
    (vFirst vPrev : Nat) (hTL : TL.length ≤ 1)
    (hZA : ∃ V, ZA=V++[vPrev]) (hZB : ∃ U, ZB=vFirst::U) :
    ((TL++(ZA++ZB)++TR).drop ZA.length).headD 0 =
      (if TL.length=0 then vFirst else vPrev) := by
  have hright : ∃ U, ZB++TR=vFirst::U := by
    obtain ⟨U,rfl⟩ := hZB
    exact ⟨U++TR,rfl⟩
  obtain ⟨K,hK⟩ := padded_cut_drop TL ZA (ZB++TR) vPrev vFirst hTL hZA hright
  have he : (TL++(ZA++ZB)++TR).drop ZA.length =
      (if TL.length=0 then vFirst else vPrev)::K := by
    simpa only [List.append_assoc] using hK
  rw [he]
  rfl

/-- Actual acceptance supplies the boundary equation required by the
existing exact split API, including either target crop alignment. -/
theorem actual_cut_boundary (f : CapFrame) (A B ZA ZB : List Nat)
    (s : CutPort) (hf : Shape f) (hs : BoundaryFacts f A B ZA ZB s)
    (hlen : A.length=ZA.length) (ha : Accept f (A++B) (ZA++ZB)) :
    s.lowFirst+(if f.highLeft0.length=0 then s.highFirst else s.highLast) =
      (if f.targetLeft.length=0 then s.nextFirst else s.nextPrevious) := by
  obtain ⟨hlo,hhi,_,_⟩ := PeriodicCapGluing.normalizations_join A B f.lowIn f.highIn
    s.lowCarry s.highCarry hs.lowExit hs.highExit
  let L := loPad f (A++B)
  let H := hiPad f (A++B)
  let R := endPad f (A++B)
  have hHlen : H.length=f.highLeft0.length := selected_hi_length f (A++B) hf
  have hH : H.length ≤ 1 := by
    rw [hHlen]
    have he := hf.highSum
    omega
  have hTL : f.targetLeft.length ≤ 1 := by
    have he := hf.targetSum
    omega
  have hraw : frameWindow f (A++B) =
      List.zipWith (·+·) (digits A f.lowIn++digits B s.lowCarry++L)
        (H++(digits A.reverse s.highCarry).reverse++
          (digits B.reverse f.highIn).reverse++R) := by
    simp only [frameWindow_operands,lowOperand,highOperand,hlo,hhi,
      L,H,R,List.append_assoc]
  have hr := raw_cut_coefficient (digits A f.lowIn)
    (digits A.reverse s.highCarry).reverse (digits B s.lowCarry)
    (digits B.reverse f.highIn).reverse L H R
    s.lowFirst s.highFirst s.highLast
    (by simp only [digits_length,List.length_reverse]) hH
    hs.lowHead hs.highHead hs.highEnd
  simp only [digits_length] at hr
  have ht := target_cut_coefficient f.targetLeft f.targetRight ZA ZB
    s.nextFirst s.nextPrevious hTL hs.nextEnd hs.nextHead
  have he := congrArg (fun W : List Nat => (W.drop A.length).headD 0) ha.2.2.1
  rw [hraw,hr,hlen,ht] at he
  rw [hHlen] at he
  exact he

private theorem take_nonempty (X : List Nat) (j : Nat)
    (hj : 0<j) (hx : j<X.length) : X.take j ≠ [] := by
  intro he
  have hl := congrArg List.length he
  simp only [List.length_take,List.length_nil] at hl
  omega

private theorem drop_nonempty (X : List Nat) (j : Nat)
    (hx : j<X.length) : X.drop j ≠ [] := by
  intro he
  have hl := congrArg List.length he
  simp only [List.length_drop,List.length_nil] at hl
  omega

theorem portAt_facts (f : CapFrame) (X Z : List Nat) (j : Nat)
    (hlen : X.length=Z.length) (hj : 0<j) (hx : j<X.length) :
    BoundaryFacts f (X.take j) (X.drop j) (Z.take j) (Z.drop j)
      (portAt f X Z j) := by
  exact makePort_facts f _ _ _ _
    (take_nonempty X j hj hx) (drop_nonempty X j hx)
    (take_nonempty Z j hj (by omega)) (drop_nonempty Z j (by omega))

theorem actual_split (f : CapFrame) (A B ZA ZB : List Nat)
    (s : CutPort) (hf : Shape f) (hs : BoundaryFacts f A B ZA ZB s)
    (hlen : A.length=ZA.length) (ha : Accept f (A++B) (ZA++ZB)) :
    Accept (PeriodicCapGluing.leftFrame f s.highCarry s.lowFirst
      s.highFirst s.nextFirst) A ZA ∧
    Accept (PeriodicCapGluing.rightFrame f s.lowCarry s.highLast
      s.nextPrevious) B ZB := by
  exact PeriodicCapGluing.accept_split f A B ZA ZB
    s.lowCarry s.highCarry s.lowFirst s.highFirst s.highLast
    s.nextFirst s.nextPrevious hf.highLeft hf.highRight hf.highSum hf.targetSum
    hs.lowExit hs.highExit hs.lowHead hs.highHead hs.highEnd hs.nextHead hlen
    (actual_cut_boundary f A B ZA ZB s hf hs hlen ha) ha

/-- Equal seven-component cut states splice the actual left and right
factors.  The original prefix and suffix guard truth values are retained. -/
theorem actual_accept_splice (f : CapFrame) (X Z : List Nat) (j k : Nat)
    (hf : Shape f) (hlen : X.length=Z.length) (ha : Accept f X Z)
    (hj : 0<j) (hjk : j<k) (hk : k<X.length)
    (hm : portAt f X Z j = portAt f X Z k) :
    Accept f (X.take j++X.drop k) (Z.take j++Z.drop k) := by
  have hjx : j<X.length := by omega
  have hkj : 0<k := by omega
  have hs := portAt_facts f X Z j hlen hj hjx
  have ht := portAt_facts f X Z k hlen hkj hk
  have hleft := (actual_split f (X.take j) (X.drop j)
    (Z.take j) (Z.drop j) (portAt f X Z j) hf hs
    (by simp only [List.length_take,hlen])
    (by simpa only [List.take_append_drop] using ha)).1
  have hright := (actual_split f (X.take k) (X.drop k)
    (Z.take k) (Z.drop k) (portAt f X Z k) hf ht
    (by simp only [List.length_take,hlen])
    (by simpa only [List.take_append_drop] using ha)).2
  rw [← hm] at ht hright
  exact PeriodicCapGluing.accept_join f (X.take j) (X.drop k)
    (Z.take j) (Z.drop k)
    (portAt f X Z j).lowCarry (portAt f X Z j).highCarry
    (portAt f X Z j).lowFirst (portAt f X Z j).highFirst
    (portAt f X Z j).highLast (portAt f X Z j).nextFirst
    (portAt f X Z j).nextPrevious
    hf.highLeft hf.highRight hf.highSum hf.targetSum
    hs.lowExit ht.highExit ht.lowHead ht.highHead hs.highEnd ht.nextHead
    hleft hright

def edgeFrame (C : Nat → Nat) (t : Nat) : CapFrame :=
  N76UniformCapGluing.rightFrame (tableFrame (t%76)) (C t) (9*C t) 9

def capPort (C : Nat → Nat) (Q : Nat → List Nat) (i t : Nat) : CutPort :=
  portAt (edgeFrame C t) ([9,9]++Q t) ([9,9]++Q ((t+1)%228)) (i+2)

def cutCap (Q : Nat → List Nat) (i j : Nat) : Nat → List Nat :=
  fun t => (Q t).take i++(Q t).drop j

private theorem edgeFrame_shape (C : Nat → Nat) (t : Nat) (hc : C t≤1) :
    Shape (edgeFrame C t) := by
  have hf := table_shape (t%76) (Nat.mod_lt _ (by decide))
  refine ⟨hc,hf.highIn,hf.lowHead0,hf.lowHead1,?_,hf.highRight,?_,?_⟩
  · rfl
  · simpa only [edgeFrame,N76UniformCapGluing.rightFrame,List.length_replicate]
      using hf.highSum
  · simpa only [edgeFrame,N76UniformCapGluing.rightFrame,List.length_replicate]
      using hf.targetSum

private theorem padded_take (X : List Nat) (i : Nat) :
    ([9,9]++X).take (i+2) = [9,9]++X.take i := by
  simp only [List.cons_append,List.nil_append,List.take_succ_cons]

private theorem padded_drop (X : List Nat) (i : Nat) :
    ([9,9]++X).drop (i+2) = X.drop i := by
  simp only [List.cons_append,List.nil_append,List.drop_succ_cons]

/-- All228 state equalities delete the same spatial block from every row.
No temporal row alias or repeated terminal-carry premise is used. -/
theorem returning_neutral_splice (C : Nat → Nat) (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap C Q) (i j : Nat)
    (hij : i<j) (hj : j<(Q 0).length)
    (hm : ∀ t, t<228 → capPort C Q i t = capPort C Q j t) :
    ReturningNeutralRightCap C (cutCap Q i j) := by
  intro t ht
  obtain ⟨hc,ha⟩ := h t ht
  have hw := returning_neutral_constant_width C Q h
  have hn : (t+1)%228<228 := Nat.mod_lt _ (by decide)
  have hlen : ([9,9]++Q t).length=([9,9]++Q ((t+1)%228)).length := by
    simp only [List.length_append,List.length_cons,List.length_nil,
      hw t ht,hw ((t+1)%228) hn]
  have hcut : j+2<([9,9]++Q t).length := by
    simp only [List.length_append,List.length_cons,List.length_nil,hw t ht]
    omega
  have hs := actual_accept_splice (edgeFrame C t)
    ([9,9]++Q t) ([9,9]++Q ((t+1)%228)) (i+2) (j+2)
    (edgeFrame_shape C t hc) hlen ha (by omega) (by omega) hcut (hm t ht)
  refine ⟨hc,?_⟩
  simpa only [cutCap,padded_take,padded_drop,List.append_assoc] using hs

theorem cutCap_width (Q : Nat → List Nat) (i j : Nat)
    (hij : i<j) (hj : j<(Q 0).length) :
    (cutCap Q i j 0).length = i+((Q 0).length-j) := by
  have hi : i≤(Q 0).length := by omega
  simp only [cutCap,List.length_append,List.length_take,List.length_drop,
    Nat.min_eq_left hi]

theorem cutCap_shorter (Q : Nat → List Nat) (i j : Nat)
    (hij : i<j) (hj : j<(Q 0).length) :
    (cutCap Q i j 0).length < (Q 0).length := by
  rw [cutCap_width Q i j hij hj]
  omega


#print axioms actual_cut_boundary
#print axioms actual_accept_splice
#print axioms returning_neutral_splice
#print axioms cutCap_shorter

end NeutralNineCap.SpatialSplice
