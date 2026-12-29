import P196.W20ScalarT240.Terminal33SmallExcludedActual
import P196.W20ScalarT240.Terminal33TripleFutureActual
import P196.W20ScalarT240.Terminal29FourthActual

namespace W20ScalarT240.Terminal37HighThird
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem first_tail_bad (u x : Nat) (hu : u≤1)
    (p : x=10*u ∨ (u=1 ∧ (x=9 ∨ x=14))) :
    Terminal33SmallExcluded.BadSmall u 0 x ∨ Terminal29Fourth.Bad33 u 0 x := by
  unfold Terminal33SmallExcluded.BadSmall Terminal29Fourth.Bad33
  omega

private theorem high_tail (u v x a c h : Nat) (q35 q36 q37 : List Nat)
    (p : Terminal33TripleFuture.TailProfile u v x a c h q35 q36 q37)
    (hu : u≤1) (hh : h=1)
    (small : ¬Terminal33SmallExcluded.BadSmall u v x)
    (old : ¬Terminal29Fourth.Bad33 u v x) :
    q36=[13,8,16] ∨ q36=[13,17,7] := by
  rcases p with p | p | p | p | p | p
  · have choice : x=10*u ∨ (u=1 ∧ (x=9 ∨ x=14)) := by
      rcases p.2.2.2.1 with s | s
      · exact Or.inl s.1
      · exact Or.inr ⟨s.1,s.2.1⟩
    rcases first_tail_bad u x hu choice with bad | bad
    · exact False.elim (small (by rw [p.1]; exact bad))
    · exact False.elim (old (by rw [p.1]; exact bad))
  · have impossible : (0:Nat)=1 := p.2.2.1.symm.trans hh
    cases impossible
  · exact Or.inl p.2.2.2.2.2.1
  · have impossible : (0:Nat)=1 := p.2.2.1.symm.trans hh
    cases impossible
  · exact Or.inr p.2.2.2.2.2.1
  · have impossible : (0:Nat)=1 := p.2.2.1.symm.trans hh
    cases impossible

theorem caps_phase36_high_prefix
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hh : highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 2=1) :
    (rows.getD (base+36) []).take 3=[13,8,16] ∨
    (rows.getD (base+36) []).take 3=[13,17,7] := by
  obtain ⟨u,v,x,a,b,c,d,h,p⟩ :=
    Terminal33TripleFuture.caps_phase33_triple_profile width rows hc base hb
  have small : ¬Terminal33SmallExcluded.BadSmall u.val v.val x.val := by
    simpa only [p.ucut,p.vcut,p.xval] using
      Terminal33SmallExcluded.caps_phase33_small_cases_excluded width rows hc base hb
  have old : ¬Terminal29Fourth.Bad33 u.val v.val x.val := by
    simpa only [p.ucut,p.vcut,p.xval] using
      Terminal29Fourth.caps_phase33_bad_cases_excluded width rows hc base hb
  exact high_tail u.val v.val x.val a.val c.val h.val _ _ _ p.reduced.2.2
    (Nat.le_of_lt_succ u.isLt) (p.hcut.trans hh) small old

private theorem low_next_bound : ∀ x : Fin 19, ∀ d : Fin 2,
    ((step 36 [13,8,16,x.val] d.val).take 3).getD 2 0≠18 := by decide +kernel
private theorem high_next_bound : ∀ x : Fin 19, ∀ d : Fin 2,
    ((step 36 [13,17,7,x.val] d.val).take 3).getD 2 0≠18 := by decide +kernel

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_succ_getD (q : List Nat) (n : Nat) (hn : n<q.length) :
    q.take (n+1)=q.take n ++ [q.getD n 0] := by
  induction q generalizing n with
  | nil => simp at hn
  | cons z zs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      exact congrArg (fun p : List Nat => z::p)
        (ih n (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn))

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

theorem caps_phase37_high_third_ne_eighteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hh : highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 2=1) :
    (rows.getD (base+37) []).getD 2 0≠18 := by
  have hw := Terminal25WidthBoundary.caps_width_four width rows hc
  have lt36 : base+36<240 := by rcases hb with rfl | rfl | rfl <;> decide
  have ports36 := edge_ports width (base+36) _ _ (actual_edge width rows hc (base+36) lt36)
  have hi : 3<(rows.getD (base+36) []).length := by
    rw [ports36.1]; exact Nat.lt_of_lt_of_le (by decide) hw
  let x := (rows.getD (base+36) []).getD 3 0
  have append : (rows.getD (base+36) []).take 4=
      (rows.getD (base+36) []).take 3 ++ [x] := take_succ_getD _ 3 hi
  have xb : x≤18 := ports36.2.2.1 x
    (List.mem_of_mem_take (by rw [append]; simp))
  let X : Fin 19 := ⟨x,Nat.lt_succ_of_le xb⟩
  obtain ⟨d,dcut,e36⟩ := caps_forward_prefix width rows hc base hb
    36 (by decide) 4 (by decide) hw 3 (by decide)
  change (rows.getD (base+37) []).take 3=
    (step 36 ((rows.getD (base+36) []).take 4) d.val).take 3 at e36
  have source := caps_phase36_high_prefix width rows hc base hb hh
  intro bad
  rcases source with source | source
  · have q36 : (rows.getD (base+36) []).take 4=[13,8,16,X.val] := by
      rw [append,source]; rfl
    rw [q36] at e36
    have val := take_value _ _ 3 2 (by decide) e36
    exact low_next_bound X d (val.symm.trans bad)
  · have q36 : (rows.getD (base+36) []).take 4=[13,17,7,X.val] := by
      rw [append,source]; rfl
    rw [q36] at e36
    have val := take_value _ _ 3 2 (by decide) e36
    exact high_next_bound X d (val.symm.trans bad)

theorem caps_phase37_high_third_thirteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hh : highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 2=1) :
    (rows.getD (base+37) []).getD 2 0=13 := by
  have cover := Terminal37TripleFuture.caps_phase37_third_cover width rows hc base hb
  rw [hh] at cover
  rcases cover with yes | no | impossible
  · exact yes
  · exact False.elim (caps_phase37_high_third_ne_eighteen width rows hc base hb hh no)
  · cases impossible.1

#print axioms caps_phase36_high_prefix
#print axioms caps_phase37_high_third_ne_eighteen
#print axioms caps_phase37_high_third_thirteen
end W20ScalarT240.Terminal37HighThird
