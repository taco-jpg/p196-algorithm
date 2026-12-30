import P196.W20ScalarT240.Terminal53IncomingBoundsActual
import P196.W20ScalarT240.Terminal53Low58IncomingActual

namespace W20ScalarT240.Terminal56SixFifteenEightIncomingClosed
open ExceptionalPrefix ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤65) : base+s<240 := by
  omega

private theorem prefix_width (q p : List Nat) (width n : Nat)
    (hq : q.length=width) (hp : q.take n=p) (hn : p.length=n) : n≤width := by
  have h := congrArg List.length hp
  rw [List.length_take,hq,hn] at h
  omega

private theorem prior_width (width : Nat) (rows : List (List Nat)) (base : Nat)
    (hlen : (rows.getD (base+55) []).length=width)
    (prior : Terminal55ThreeFiveSevenFourteen.LowPrior width rows base) : 7≤width := by
  obtain ⟨i,y,z,g,A,B,C,D,v,f,r,s,t,u,w,alpha,beta,a,b,c,p⟩ := prior
  exact prefix_width _ _ width 7 hlen p.prior.q55 (by rfl)

private def Seed (i k l x : Nat) : Prop :=
  (i=0 ∧ k=1) ∨ (i=0 ∧ k=6 ∧ l=2 ∧ x=4) ∨
    (i=1 ∧ k=11 ∧ l=1) ∨ (i=1 ∧ k=15) ∨ i=2

/-- Structural projection only; no old finite classifier is evaluated. -/
private theorem seed_of_selection (i k l x a b c v : Nat)
    (h : Terminal53Low58Incoming.Selection i k l x a b c v) : Seed i k l x := by
  simp only [Terminal53Low58Incoming.Selection,List.mem_cons,
    List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with h | h | h | h | h | h | h | h | h
  · exact Or.inl ⟨h.1,h.2.1⟩
  · exact Or.inl ⟨h.1,h.2.1⟩
  · exact Or.inr (Or.inl ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h.1,h.2.1,h.2.2.1⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨h.1,h.2.1,h.2.2.1⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1,h.2.1⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h.1)))

private def SourceRows (q : List Nat) : Prop :=
  q.take 4=[12,10,5,1] ∨ q.take 6=[12,10,5,6,2,4] ∨
    q.take 5=[12,14,10,11,1] ∨ q.take 4=[12,14,10,15] ∨
    q.take 3=[12,14,15]

private theorem source_rows
    (rows : List (List Nat)) (base : Nat) (i : Fin 3) (k l x v : Fin 19)
    (a b c d : Fin 2)
    (p : Terminal53Low58Incoming.ActualProfile rows base i k l x v a b c d) :
    SourceRows (rows.getD (base+53) []) := by
  have seed := seed_of_selection i.val k.val l.val x.val a.val b.val c.val v.val p.scalar
  rcases seed with ⟨hi,hk⟩ | ⟨hi,hk,hl,hx⟩ | ⟨hi,hk,hl⟩ | ⟨hi,hk⟩ | hi
  · apply Or.inl
    simpa only [List.take_take,Terminal53Low58Incoming.source53,hi,hk,↓reduceIte]
      using congrArg (List.take 4) p.q53
  · apply Or.inr
    apply Or.inl
    simpa only [Terminal53Low58Incoming.source53,hi,hk,hl,hx,↓reduceIte] using p.q53
  · apply Or.inr
    apply Or.inr
    apply Or.inl
    simpa only [List.take_take,Terminal53Low58Incoming.source53,hi,hk,hl,↓reduceIte]
      using congrArg (List.take 5) p.q53
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inl
    simpa only [List.take_take,Terminal53Low58Incoming.source53,hi,hk,↓reduceIte]
      using congrArg (List.take 4) p.q53
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    simpa only [List.take_take,Terminal53Low58Incoming.source53,hi,↓reduceIte]
      using congrArg (List.take 3) p.q53

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem crop_four (q : List Nat) (a b c d : Nat)
    (h : q.take 4=[a,b,c,d]) : q.take 3=[a,b,c] := by
  simpa only [List.take_take] using congrArg (List.take 3) h

/-- The original low58 caller is closed through its SAME incoming52 word.
Every width and suffix condition is obtained from its retained actual profiles. -/
theorem caps_phase56_six_fifteen_eight_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h15 : (rows.getD (base+56) []).getD 4 0=15)
    (h8 : (rows.getD (base+56) []).getD 5 0=8) : False := by
  have prior := Terminal53Low58Incoming.caps_phase56_six_fifteen_eight_incoming53
    width rows hc base hb h56 h15 h8
  have edge55 := actual_edge width rows hc (base+55)
    (phase_lt base 55 hb (by decide))
  have len55 := (edge_ports width (base+55) _ _ edge55).1
  have hw7 := prior_width width rows base len55 prior.prior.prior
  obtain ⟨i,k,l,x,v,a,b,c,d,p⟩ := prior.incoming53
  have alternatives := source_rows rows base i k l x v a b c d p
  rcases alternatives with q | q | q | q | q
  · have h3 := crop_four _ _ _ _ _ q
    have lower := Terminal53IncomingBounds.caps_phase53_five_fourth_lower
      width rows hc base hb h3
    have value : (rows.getD (base+53) []).getD 3 0=1 :=
      take_value _ _ 4 3 (by decide) q
    rw [value] at lower
    exact (by decide : ¬ 2≤1) lower
  · exact Terminal53IncomingBounds.caps_phase53_five_six_two_four_excluded
      width rows hc base hb hw7 q
  · exact Terminal53IncomingBounds.caps_phase53_ten_eleven_one_excluded
      width rows hc base hb hw7 q
  · have h3 := crop_four _ _ _ _ _ q
    have upper := Terminal53IncomingBounds.caps_phase53_ten_fourth_upper
      width rows hc base hb h3
    have value : (rows.getD (base+53) []).getD 3 0=15 :=
      take_value _ _ 4 3 (by decide) q
    rw [value] at upper
    exact (by decide : ¬ 15≤14) upper
  · exact Terminal53IncomingBounds.caps_phase53_fifteen_excluded
      width rows hc base hb q

#print axioms seed_of_selection
#print axioms caps_phase56_six_fifteen_eight_excluded
end W20ScalarT240.Terminal56SixFifteenEightIncomingClosed
