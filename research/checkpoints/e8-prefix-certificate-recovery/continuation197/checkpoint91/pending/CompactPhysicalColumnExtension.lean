import CompactSpatialTwelveExtension

/-! Exact physical assembly for one original spatial column.
The coefficient-padding frame is explicitly the accepted Extension.frame.
The inner row and its successor are the same rows used by compactOK and
compactStep; no donor equality or new column existence is assumed. -/
namespace Rec0Rotation.CompactPhysicalColumnExtension
open Agent120.Neutral W20Spatial
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem pairs_sandwich (a b : Nat) (D : List Nat) :
    pairs ([a] ++ D ++ [b]) = [a+b] ++ pairs D ++ [a+b] := by
  simp only [pairs,List.append_assoc,List.singleton_append,
    List.reverse_cons,List.reverse_append,List.reverse_nil,List.nil_append]
  change (a+b) :: List.zipWith (fun u v : Nat => u+v) (D++[b]) (D.reverse++[a]) =
    (a+b) :: (List.zipWith (fun u v : Nat => u+v) D D.reverse ++ [a+b])
  rw [List.zipWith_append (by simp)]
  simp [Nat.add_comm]

private theorem head_shape (D : List Nat) (d : Nat)
    (h : D.head?=some d) : D=d::D.tail := by
  cases D with
  | nil => simp at h
  | cons a ds =>
    have ha : a=d := Option.some.inj h
    subst a
    rfl

private theorem frame_norm (p q : Port) (x : Nat) (C : List Nat)
    (hl : (x+p.lo)/10=q.lo)
    (hm : (norm 10 C q.lo).2=q.hi)
    (hh : (x+q.hi)/10=p.hi) :
    norm 10 (Rec0Rotation.CompactSpatialTwelveExtension.frame x C) p.lo =
      ([(x+p.lo)%10] ++ (norm 10 C q.lo).1 ++ [(x+q.hi)%10],p.hi) := by
  change norm 10 (x::(C++[x])) p.lo = _
  rw [norm_cons,hl,norm_append,hm]
  change ((x+p.lo)%10 :: ((norm 10 C q.lo).1 ++ [(x+q.hi)%10]),
    (x+q.hi)/10) = _
  rw [hh]
  rfl

/-- One original Step propagates the original flag and the exact padded row. -/
theorem step_frame (t : Nat) (p q : Port) (x y : Nat) (C : List Nat)
    (hstep : Step t p x y q) (hok : compactOK t q C=true) :
    compactOK t p (Rec0Rotation.CompactSpatialTwelveExtension.frame x C)=true ∧
    compactStep t p (Rec0Rotation.CompactSpatialTwelveExtension.frame x C)=
      Rec0Rotation.CompactSpatialTwelveExtension.frame y (compactStep t q C) := by
  rcases hstep with ⟨hp,hx,hy,hl,hh,he,hbind⟩
  have hc : (norm 10 C q.lo).2=q.hi := by
    have h := hok
    simp only [compactOK,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1
  have hn := frame_norm p q x C hl hc hh
  by_cases h0 : t%4=0
  · have h2 : t%2=0 := by omega
    have ha : (x+p.lo)%10=p.delay := by
      simpa [Emit,W20ScalarT240.clock,W20ScalarT240.advance,h0,h2] using he
    have hy' : (x+q.hi)%10+q.delay=y := by
      simpa [W20Spatial.Bind,W20ScalarT240.advance,h0] using hbind
    have hy'' : q.delay+(x+q.hi)%10=y := by omega
    have hhead : (norm 10 C q.lo).1.head?=some q.delay := by
      have h := hok
      simp only [compactOK,h0,ite_true,Bool.and_eq_true,decide_eq_true_eq] at h
      exact h.2
    have hs := head_shape (norm 10 C q.lo).1 q.delay hhead
    constructor
    · simp [compactOK,hn,h0,ha]
    · simp only [compactStep,hn,h0,ite_true,Prod.fst,
        List.append_assoc,List.singleton_append,List.tail_cons]
      rw [hs]
      simp only [List.tail_cons]
      simpa only [Rec0Rotation.CompactSpatialTwelveExtension.frame,hy''] using
        pairs_sandwich q.delay ((x+q.hi)%10) (norm 10 C q.lo).1.tail
  · by_cases h2 : t%2=0
    · have hy' : (x+p.lo)%10+p.delay=y := by
        simpa [Emit,W20ScalarT240.clock,W20ScalarT240.advance,h0,h2] using he
      have hb : q.delay=(x+q.hi)%10 := by
        simpa [W20Spatial.Bind,W20ScalarT240.clock,W20ScalarT240.advance,h0,h2]
          using hbind
      constructor
      · simp [compactOK,hn,h0]
      · simp only [compactStep,hn,h0,ite_false,h2,ite_true,Prod.fst]
        rw [hb]
        simpa only [Rec0Rotation.CompactSpatialTwelveExtension.frame,
          List.append_assoc,hy'] using
          pairs_sandwich ((x+p.lo)%10) p.delay
            ((norm 10 C q.lo).1 ++ [(x+q.hi)%10])
    · have hy' : (x+p.lo)%10+(x+q.hi)%10=y := by
        simpa [Emit,W20ScalarT240.clock,W20ScalarT240.advance,h0,h2] using he
      constructor
      · simp [compactOK,hn,h0]
      · simp only [compactStep,hn,h0,ite_false,h2,Prod.fst]
        simpa only [Rec0Rotation.CompactSpatialTwelveExtension.frame,hy'] using
          pairs_sandwich ((x+p.lo)%10) ((x+q.hi)%10) (norm 10 C q.lo).1

/-- A SAME Time240 Link assembles the physical successor, including239 to0. -/
theorem link_frame (p q : Profile) (x : Column) (C : Time → List Nat)
    (hlink : Link p x q)
    (hinner : ∀ i : Time,
      compactOK i.val (q i) (C i)=true ∧
      compactStep i.val (q i) (C i)=C (tick i)) :
    ∀ i : Time,
      Valid i.val (p i) ∧
      compactOK i.val (p i)
        (Rec0Rotation.CompactSpatialTwelveExtension.frame (x i) (C i))=true ∧
      compactStep i.val (p i)
        (Rec0Rotation.CompactSpatialTwelveExtension.frame (x i) (C i))=
        Rec0Rotation.CompactSpatialTwelveExtension.frame (x (tick i)) (C (tick i)) := by
  intro i
  have h := step_frame i.val (p i) (q i) (x i) (x (tick i)) (C i)
    (hlink i) (hinner i).1
  refine ⟨(hlink i).1,h.1,?_⟩
  exact h.2.trans (congrArg
    (Rec0Rotation.CompactSpatialTwelveExtension.frame (x (tick i))) (hinner i).2)

/-- The full terminal-port family can be extended by any actual incoming Link. -/
theorem terminal_family_extension (E : Time → Fin 2) (p : Profile) (x : Column)
    (hlink : Link p x
      (fun i => Rec0Rotation.CompactSpatialTwelvePorts.portFamily i.val (E i))) :
    ∀ i : Time,
      Valid i.val (p i) ∧
      compactOK i.val (p i)
        (Rec0Rotation.CompactSpatialTwelveExtension.frame (x i)
          (Rec0Rotation.CompactSpatialTwelveInner.terminalRow i.val))=true ∧
      compactStep i.val (p i)
        (Rec0Rotation.CompactSpatialTwelveExtension.frame (x i)
          (Rec0Rotation.CompactSpatialTwelveInner.terminalRow i.val))=
        Rec0Rotation.CompactSpatialTwelveExtension.frame (x (tick i))
          (Rec0Rotation.CompactSpatialTwelveInner.terminalRow (tick i).val) := by
  have h := (Rec0Rotation.CompactSpatialTwelvePorts.terminal_profile_iff
    (fun i => Rec0Rotation.CompactSpatialTwelvePorts.portFamily i.val (E i))).mpr
      ⟨E,fun _ => rfl⟩
  exact link_frame p _ x
    (fun i => Rec0Rotation.CompactSpatialTwelveInner.terminalRow i.val)
    hlink (fun i => ⟨(h i).2.1,(h i).2.2⟩)

#print axioms step_frame
#print axioms link_frame
#print axioms terminal_family_extension
end Rec0Rotation.CompactPhysicalColumnExtension
