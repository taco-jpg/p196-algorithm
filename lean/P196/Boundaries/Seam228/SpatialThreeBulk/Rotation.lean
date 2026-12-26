import P196.Boundaries.Seam228.SpatialThreeBulk.Caps
import P196.Boundaries.PeriodicCaps.PeriodicCapGluing.Rotation
import P196.Boundaries.PeriodicCaps.PeriodicCapGluing.Boundary

/-! Exact spatial cut changes for the original-clock spatial-three bulk.
The general physical-cap extension theorem and the existing frame crop
identity are reused. Cap existence is still an explicit hypothesis. -/
namespace N228SpatialThreeBulk
open N76LiteralBridge PeriodicCapGluing
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem cell_bound (t s : Nat) : cell t s ≤ 18 :=
  (actual_bulk_facts t s).1 _ (by simp [word])

private theorem reset_cell (t s b : Nat) (hb : b≤1) :
    (cell t s+b)/10=cell t s/10 := by
  have h := cell_bound t s
  have hn := (actual_bulk_facts t s).2.1
  omega

private theorem lowIn_bound (t s : Nat) : N228SpatialThreeBulk.lowIn t s≤1 :=
  (actual_bulk_facts t s).2.2.1

private theorem highIn_bound (t s : Nat) : N228SpatialThreeBulk.highIn t s≤1 :=
  (actual_bulk_facts t s).2.2.2.1

/-- The first coefficient of the already verified full bulk window. -/
theorem boundary_coefficient (t s : Nat) :
    lowDigit t s +
      (if (tableFrame (t%76)).highLeft0.length=0 then highDigit t s
        else highDigit t (s+2)) =
      (if (tableFrame (t%76)).targetLeft.length=0 then cell (t+1) s
        else cell (t+1) (s+2)) := by
  have hl := (actual_bulk_facts t s).2.2.2.2.2.2.1
  have hh := (actual_bulk_facts t s).2.2.2.2.2.2.2.1
  have he := congrArg (fun W : List Nat => W.headD 0) (actual_clock_window t s)
  rw [PeriodicCapGluing.SpatialFour.target_move_length]
  unfold bulkWindow targetWindow window at he
  rw [hl,hh] at he
  by_cases hH : (tableFrame (t%76)).highLeft0.length=0 <;>
    by_cases hm : (tableFrame (t%76)).move=0 <;>
    simpa only [hH,hm,if_pos,if_neg,word,List.nil_append,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,List.append_assoc] using he

theorem highDigit_three (t s : Nat) : highDigit t (s+3)=highDigit t s := by
  unfold highDigit N228SpatialThreeBulk.highIn
  rw [cell_three,show s+3+1=(s+1)+3 from by omega,cell_three]

theorem left_shift_word (P : List Nat) (t s : Nat) :
    (P++[cell t s])++word t (s+1)=(P++word t s)++[cell t s] := by
  simp only [word,List.append_assoc,List.cons_append,List.nil_append,
    Nat.add_assoc,show 1+1=2 from rfl,show 1+2=3 from rfl,cell_three]

theorem right_shift_word (R : List Nat) (t s : Nat) :
    word t (s+2)++(cell t (s+2)::R)=cell t (s+2)::(word t s++R) := by
  have h1 : cell t (s+2+1)=cell t s := by
    simpa only [Nat.add_assoc] using cell_three t s
  have h2 : cell t (s+2+2)=cell t (s+1) := by
    simpa only [Nat.add_assoc] using cell_three t (s+1)
  simp only [word,h1,h2,List.cons_append,List.nil_append]

/-- Shift the left cut right by one determined bulk coefficient. -/
theorem left_cap_shift (t s : Nat) (P P' : List Nat)
    (h : Accept (leftFrameAt t s) (P++word t s) (P'++word (t+1) s)) :
    Accept (leftFrameAt t (s+1))
      ((P++[cell t s])++word t (s+1))
      ((P'++[cell (t+1) s])++word (t+1) (s+1)) := by
  rw [left_frame_formula] at h ⊢
  have hP : bounded P := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hf := N76UniformCapGluing.table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hR : (cell t s+N228SpatialThreeBulk.highIn t (s+1))/10=
      N228SpatialThreeBulk.highIn t s :=
    reset_cell t s _ (highIn_bound t (s+1))
  have hb : lowDigit t (s+1)+
      (if (tableFrame (t%76)).highLeft0.length=0 then highDigit t (s+1)
        else highDigit t s)=
      (if (tableFrame (t%76)).targetLeft.length=0 then cell (t+1) (s+1)
        else cell (t+1) s) := by
    simpa only [Nat.add_assoc,show 1+2=3 from rfl,highDigit_three,cell_three]
      using boundary_coefficient t (s+1)
  have he := PeriodicCapGluing.left_accept_extend (tableFrame (t%76))
    (P++word t s) (P'++word (t+1) s)
    (cell t s) (N228SpatialThreeBulk.lowIn t s)
    (N228SpatialThreeBulk.highIn t s) (N228SpatialThreeBulk.highIn t (s+1))
    (lowDigit t s) (lowDigit t (s+1)) (highDigit t s) (highDigit t (s+1))
    (cell (t+1) s) (cell (t+1) (s+1))
    (cell_bound t s) hf.highLeft hf.highSum hf.targetSum
    ((tile t s).left_exit P _ hP hf.lowIn) rfl hR rfl hb h
  rw [left_shift_word,left_shift_word]
  exact he

/-- Shift the right cut left by one cell, represented by s+2 modulo3. -/
theorem right_cap_shift (t s : Nat) (R R' : List Nat)
    (h : Accept (rightFrameAt t s) (word t s++R) (word (t+1) s++R')) :
    Accept (rightFrameAt t (s+2))
      (word t (s+2)++(cell t (s+2)::R))
      (word (t+1) (s+2)++(cell (t+1) (s+2)::R')) := by
  rw [right_frame_formula] at h ⊢
  have hR : bounded R := by
    intro x hx
    exact h.1 x (List.mem_append_right _ hx)
  have hf := N76UniformCapGluing.table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hL : (cell t (s+2)+N228SpatialThreeBulk.lowIn t (s+2))/10=
      N228SpatialThreeBulk.lowIn t s :=
    reset_cell t (s+2) _ (lowIn_bound t (s+2))
  have hd : (cell t (s+2)+N228SpatialThreeBulk.highIn t s)%10=
      highDigit t (s+2) := by
    simp only [highDigit,N228SpatialThreeBulk.highIn,Nat.add_assoc,
      show 2+1=3 from rfl,cell_three]
  have he := PeriodicCapGluing.right_accept_extend (tableFrame (t%76))
    (word t s++R) (word (t+1) s++R') (cell t (s+2))
    (N228SpatialThreeBulk.lowIn t s) (N228SpatialThreeBulk.lowIn t (s+2))
    (N228SpatialThreeBulk.highIn t s) (lowDigit t (s+2))
    (highDigit t (s+2)) (highDigit t (s+2+2))
    (cell (t+1) (s+2)) (cell (t+1) (s+2+2))
    (cell_bound t (s+2)) hf.highSum hf.targetSum hL rfl
    ((tile t s).right_exit R _ hR hf.highIn) hd
    (boundary_coefficient t (s+2)) h
  rw [right_shift_word,right_shift_word]
  exact he

theorem cell_mod228 (t s : Nat) : cell (t%228) s=cell t s := by
  have h : (t%228)%114=t%114 := by omega
  simp only [cell,h]

def shiftLeft (P : Nat → List Nat) (s t : Nat) : List Nat := P t++[cell t s]
def shiftRight (R : Nat → List Nat) (s t : Nat) : List Nat := cell t (s+2)::R t

theorem leftCaps228_shift (P : Nat → List Nat) (s : Nat) (h : LeftCaps228 P s) :
    LeftCaps228 (shiftLeft P s) (s+1) := by
  intro t ht
  have he := left_cap_shift t s (P t) (P ((t+1)%228)) (h t ht)
  simpa only [shiftLeft,cell_mod228] using he

theorem rightCaps228_shift (R : Nat → List Nat) (s : Nat) (h : RightCaps228 R s) :
    RightCaps228 (shiftRight R s) (s+2) := by
  intro t ht
  have he := right_cap_shift t s (R t) (R ((t+1)%228)) (h t ht)
  simpa only [shiftRight,cell_mod228] using he

theorem shiftLeft_length (P : Nat → List Nat) (s t : Nat) :
    (shiftLeft P s t).length=(P t).length+1 := by
  simp only [shiftLeft,List.length_append,List.length_cons,List.length_nil]

theorem shiftRight_length (R : Nat → List Nat) (s t : Nat) :
    (shiftRight R s t).length=(R t).length+1 := by
  simp only [shiftRight,List.length_cons]

def extendLeft (P : Nat → List Nat) (s : Nat) : Nat → Nat → List Nat
  | 0 => P
  | n+1 => shiftLeft (extendLeft P s n) (s+n)

def extendRight (R : Nat → List Nat) (s : Nat) : Nat → Nat → List Nat
  | 0 => R
  | n+1 => shiftRight (extendRight R s n) (s+2*n)

theorem leftCaps228_extend (P : Nat → List Nat) (s n : Nat)
    (h : LeftCaps228 P s) : LeftCaps228 (extendLeft P s n) (s+n) := by
  induction n with
  | zero => simpa only [extendLeft,Nat.add_zero] using h
  | succ n ih =>
    simpa only [extendLeft,Nat.add_assoc] using
      leftCaps228_shift (extendLeft P s n) (s+n) ih

theorem rightCaps228_extend (R : Nat → List Nat) (s n : Nat)
    (h : RightCaps228 R s) : RightCaps228 (extendRight R s n) (s+2*n) := by
  induction n with
  | zero => simpa only [extendRight,Nat.mul_zero,Nat.add_zero] using h
  | succ n ih =>
    simpa only [extendRight,Nat.mul_succ,Nat.add_assoc] using
      rightCaps228_shift (extendRight R s n) (s+2*n) ih

theorem extendLeft_length (P : Nat → List Nat) (s n t : Nat) :
    (extendLeft P s n t).length=(P t).length+n := by
  induction n with
  | zero => simp only [extendLeft,Nat.add_zero]
  | succ n ih => simp only [extendLeft,shiftLeft_length,ih,Nat.add_assoc]

theorem extendRight_length (R : Nat → List Nat) (s n t : Nat) :
    (extendRight R s n t).length=(R t).length+n := by
  induction n with
  | zero => simp only [extendRight,Nat.add_zero]
  | succ n ih => simp only [extendRight,shiftRight_length,ih,Nat.add_assoc]

theorem leftCaps228_cut_congr (P : Nat → List Nat) (s r : Nat)
    (hc : s%3=r%3) : LeftCaps228 P s ↔ LeftCaps228 P r := by
  simp only [LeftCaps228,ResetTiles.LeftCaps228,ResetTiles.leftFrameAt,
    tile,ResetTile.highPort,ResetTile.lowDigit,ResetTile.lowPort,
    ResetTile.highDigit,word,cell,Nat.add_mod,Nat.mod_mod,hc]

theorem rightCaps228_cut_congr (R : Nat → List Nat) (s r : Nat)
    (hc : s%3=r%3) : RightCaps228 R s ↔ RightCaps228 R r := by
  simp only [RightCaps228,ResetTiles.RightCaps228,ResetTiles.rightFrameAt,
    tile,ResetTile.lowPort,ResetTile.lastDigit,ResetTile.highPort,
    word,cell,Nat.add_mod,Nat.mod_mod,hc]

/-- Any desired left cut is reached with at most two added cells. -/
theorem leftCaps228_align (P : Nat → List Nat) (s r : Nat) (h : LeftCaps228 P s) :
    ∃ n, n<3 ∧ ∃ P', LeftCaps228 P' r ∧
      ∀ t, (P' t).length=(P t).length+n := by
  let n := (r+2*s)%3
  have hn : n<3 := Nat.mod_lt _ (by decide)
  have hc : (s+n)%3=r%3 := by dsimp only [n]; omega
  refine ⟨n,hn,extendLeft P s n,?_,?_⟩
  · exact (leftCaps228_cut_congr _ _ _ hc).mp (leftCaps228_extend P s n h)
  · exact extendLeft_length P s n

/-- Right cuts align independently with the same two-cell bound. -/
theorem rightCaps228_align (R : Nat → List Nat) (s r : Nat) (h : RightCaps228 R s) :
    ∃ n, n<3 ∧ ∃ R', RightCaps228 R' r ∧
      ∀ t, (R' t).length=(R t).length+n := by
  let n := (s+2*r)%3
  have hn : n<3 := Nat.mod_lt _ (by decide)
  have hc : (s+2*n)%3=r%3 := by dsimp only [n]; omega
  refine ⟨n,hn,extendRight R s n,?_,?_⟩
  · exact (rightCaps228_cut_congr _ _ _ hc).mp (rightCaps228_extend R s n h)
  · exact extendRight_length R s n

/-- Independent complete physical cap streams, at unrelated spatial cuts,
supply an ordinary positive decimal Lychrel witness through original First228. -/
theorem lychrel_of_independent_cuts (P R : Nat → List Nat) (s r : Nat)
    (hL : LeftCaps228 P s) (hR : RightCaps228 R r) :
    ∃ m, 0<m ∧ Agent120.Neutral.Lychrel 10 m := by
  obtain ⟨nL,hnL,P',hL',hlenL⟩ := leftCaps228_align P s 0 hL
  obtain ⟨nR,hnR,R',hR',hlenR⟩ := rightCaps228_align R r 0 hR
  exact ⟨N76CycleLift.seed (seam P' R' 0) 2 2,
    lychrel_of_caps P' R' 0 hL' hR' 2 2 (by decide) (by decide)⟩

#print axioms boundary_coefficient
#print axioms left_cap_shift
#print axioms right_cap_shift
#print axioms leftCaps228_shift
#print axioms rightCaps228_shift
#print axioms leftCaps228_align
#print axioms rightCaps228_align
#print axioms lychrel_of_independent_cuts
end N228SpatialThreeBulk

