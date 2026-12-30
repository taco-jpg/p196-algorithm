import P196.Boundaries.UniformCaps.UniformCapGluing.Collar

/-! The converse on an aligned uniform middle. Only the left cap cut needs
an explicit equal-width hypothesis; all physical guards are retained. -/
namespace N76UniformCapConverse
open N76UniformCapGluing
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem left_window_length_source (f : CapFrame) (u c d v : Nat)
    (P : List Nat) (hf : Shape f) :
    (frameWindow (leftFrame f c d v) (P++[u,u])).length = P.length+3 := by
  rw [frameWindow_operands]
  simp only [List.length_zipWith, lowOperand, highOperand, loPad, hiPad, endPad,
    leftFrame, ite_self, List.length_append, digits_length, List.length_reverse,
    List.length_replicate, List.length_cons, List.length_nil]
  split
  · have := hf.highSum
    omega
  · rw [hf.highLeft]
    have := hf.highSum
    omega

private theorem left_target_length (f : CapFrame) (c d v : Nat)
    (P : List Nat) (hf : Shape f) :
    ((leftFrame f c d v).targetLeft ++ (P++[v,v]) ++
      (leftFrame f c d v).targetRight).length = P.length+3 := by
  simp only [leftFrame, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]
  have := hf.targetSum
  omega

private theorem right_window_head (f : CapFrame) (c d v : Nat) (B : List Nat)
    (hDR : ∃ D, digits B c = d::D)
    (hHR : ∃ E, (digits B.reverse f.highIn).reverse = d::E) :
    frameWindow (rightFrame f c d v) B =
      (d+d) :: (frameWindow (rightFrame f c d v) B).tail := by
  obtain ⟨D,hD⟩ := hDR
  obtain ⟨E,hE⟩ := hHR
  have hlow : ∃ A, lowOperand (rightFrame f c d v) B = d::A := by
    simp only [lowOperand, rightFrame, hD, List.cons_append]
    exact ⟨_,rfl⟩
  have hhigh : ∃ A, highOperand (rightFrame f c d v) B = d::A := by
    simp only [highOperand, hiPad, rightFrame, ite_self, hE]
    cases f.highLeft0.length <;>
      simp only [List.replicate_zero, List.replicate_succ, List.nil_append,
        List.cons_append] <;> exact ⟨_,rfl⟩
  obtain ⟨A,hA⟩ := hlow
  obtain ⟨C,hC⟩ := hhigh
  simp only [frameWindow_operands, hA, hC, List.zipWith_cons_cons, List.tail_cons]

private theorem right_target_head (f : CapFrame) (c d v : Nat) (R : List Nat) :
    (rightFrame f c d v).targetLeft ++ ([v,v]++R) ++
      (rightFrame f c d v).targetRight =
    v :: ((rightFrame f c d v).targetLeft ++ ([v,v]++R) ++
      (rightFrame f c d v).targetRight).tail := by
  simp only [rightFrame]
  cases f.targetLeft.length <;>
    simp only [List.replicate_zero, List.replicate_succ, List.nil_append,
      List.cons_append, List.tail_cons]

private theorem targets_splice (f : CapFrame) (c d v n : Nat)
    (P R : List Nat) (hf : Shape f) :
    ((leftFrame f c d v).targetLeft ++ (P++[v,v]) ++
      (leftFrame f c d v).targetRight) ++ List.replicate n v ++
    ((rightFrame f c d v).targetLeft ++ ([v,v]++R) ++
      (rightFrame f c d v).targetRight).tail =
    f.targetLeft ++ (P++List.replicate (n+4) v++R) ++ f.targetRight := by
  have h := target_join f.targetLeft f.targetRight (P++[v,v]) ([v,v]++R)
    v n hf.targetSum ⟨v::R,rfl⟩
  simpa only [leftFrame, rightFrame, collar_join_eq] using h

/-- Original acceptance at an aligned uniform cut forces both exact cap
transitions. The right cap width requires no additional assumption. -/
theorem collar_split (f : CapFrame) (P R P' R' : List Nat) (u c d n : Nat)
    (hf : Shape f) (hu : u ≤ 18)
    (hreset : ∀ b, b ≤ 1 → (u+b)/10 = c) (hd : (u+c)%10 = d)
    (hlenP : P.length=P'.length)
    (h : Accept f (P++List.replicate (n+4) u++R)
      (P'++List.replicate (n+4) (d+d)++R')) :
    Accept (leftFrame f c d (d+d)) (P++[u,u]) (P'++[d+d,d+d]) ∧
    Accept (rightFrame f c d (d+d)) ([u,u]++R) ([d+d,d+d]++R') := by
  let FL := leftFrame f c d (d+d)
  let FR := rightFrame f c d (d+d)
  let A := P++[u,u]
  let B := [u,u]++R
  let WL := FL.targetLeft ++ (P'++[d+d,d+d]) ++ FL.targetRight
  let WR := FR.targetLeft ++ ([d+d,d+d]++R') ++ FR.targetRight
  have hc : c ≤ 1 := by have h0 := hreset 0 (by decide); omega
  have hP : bounded P := by
    intro x hx
    exact h.1 x (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hx))))
  have hR : bounded R := by
    intro x hx
    exact h.1 x (List.mem_append.mpr (Or.inr hx))
  have hA : bounded A := by
    intro x hx
    simp only [A, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, or_self] at hx
    rcases hx with hx | rfl
    · exact hP x hx
    · exact hu
  have hB : bounded B := by
    intro x hx
    simp only [B, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, or_self] at hx
    rcases hx with rfl | hx
    · exact hu
    · exact hR x hx
  obtain ⟨hEA,hEB,hDR,hHR⟩ := collar_interfaces f P R u c d hf hP hR hc hreset hd
  have hn := normalizations_join A B u c f.lowIn f.highIn n hEA hEB (hreset c hc)
  have hj := frameWindow_join f A B u c d n hf hEA hEB (hreset c hc) hd hDR hHR
  have hexlo := hn.2.2.1
  have hexhi := hn.2.2.2
  dsimp only [A,B] at hj hexlo hexhi
  rw [collar_join_eq] at hj hexlo hexhi
  have he : frameWindow FL A ++ (List.replicate n (d+d) ++ (frameWindow FR B).tail) =
      WL ++ (List.replicate n (d+d) ++ WR.tail) := by
    have hh := hj.symm.trans h.2.2.1
    have ht := targets_splice f c d (d+d) n P' R' hf
    have he := hh.trans ht.symm
    simpa only [FL,FR,A,B,WL,WR,List.append_assoc] using he
  have hlen : (frameWindow FL A).length=WL.length := by
    change (frameWindow (leftFrame f c d (d+d)) (P++[u,u])).length = _
    rw [left_window_length_source f u c d (d+d) P hf]
    change P.length+3 =
      ((leftFrame f c d (d+d)).targetLeft ++ (P'++[d+d,d+d]) ++
        (leftFrame f c d (d+d)).targetRight).length
    rw [left_target_length f c d (d+d) P' hf, hlenP]
  have hWL : frameWindow FL A=WL := List.append_inj_left he hlen
  have htails : (frameWindow FR B).tail=WR.tail :=
    List.append_cancel_left (List.append_inj_right he hlen)
  have hWR : frameWindow FR B=WR := by
    calc
      frameWindow FR B = (d+d)::(frameWindow FR B).tail :=
        right_window_head f c d (d+d) B hDR hHR
      _ = (d+d)::WR.tail := congrArg (List.cons (d+d)) htails
      _ = WR := (right_target_head f c d (d+d) R').symm
  constructor
  · refine ⟨hA,?_,hWL,?_⟩
    · have hg := h.2.1
      rw [hexhi] at hg
      exact hg
    · simp only [leftFrame,ite_self]
  · refine ⟨hB,?_,hWR,?_⟩
    · simp only [rightFrame,ite_self]
    · have hg := h.2.2.2
      rw [hexlo] at hg
      exact hg

/-- Exact one-edge cap reduction, using the already proved gluing direction. -/
theorem collar_accept_iff (f : CapFrame) (P R P' R' : List Nat) (u c d n : Nat)
    (hf : Shape f) (hu : u ≤ 18)
    (hreset : ∀ b, b ≤ 1 → (u+b)/10 = c) (hd : (u+c)%10 = d)
    (hlenP : P.length=P'.length) :
    Accept f (P++List.replicate (n+4) u++R)
      (P'++List.replicate (n+4) (d+d)++R') ↔
    Accept (leftFrame f c d (d+d)) (P++[u,u]) (P'++[d+d,d+d]) ∧
    Accept (rightFrame f c d (d+d)) ([u,u]++R) ([d+d,d+d]++R') := by
  constructor
  · exact collar_split f P R P' R' u c d n hf hu hreset hd hlenP
  · rintro ⟨hL,hR⟩
    exact collar_accept f P R P' R' u c d n hf hu hreset hd hL hR

#print axioms collar_split
#print axioms collar_accept_iff
end N76UniformCapConverse
