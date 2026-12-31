import P196.Boundaries.Scalar240.Core.Spec

/-! Exact terminal-column consequences for the fixed W20/scalar T240 frame.
The local arithmetic specializes established nonneutral normalization inverses.
The substantive target is binding it to every edge of the physical checker. -/
namespace W20ScalarT240
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private theorem norm_append (A B : List Nat) (c : Nat) :
    norm (A ++ B) c =
      let r := norm A c
      let s := norm B r.2
      (r.1 ++ s.1, s.2) := by
  induction A generalizing c with
  | nil => rfl
  | cons x A ih => simp only [List.cons_append, norm, ih]

private theorem norm_length (A : List Nat) (c : Nat) :
    (norm A c).1.length = A.length := by
  induction A generalizing c with
  | nil => rfl
  | cons x A ih => simp only [norm, List.length_cons, ih]

private theorem norm_carry_le (A : List Nat) (c : Nat)
    (hA : ∀ x ∈ A, x ≤ 18) (hc : c ≤ 1) : (norm A c).2 ≤ 1 := by
  induction A generalizing c with
  | nil => exact hc
  | cons x A ih =>
    have hx := hA x (by simp)
    have hAc : ∀ y ∈ A, y ≤ 18 := by intro y hy; exact hA y (by simp [hy])
    exact ih ((x+c)/10) hAc (by omega)

private theorem leftLow_le (t j : Nat) : leftLow t j ≤ 1 := by
  have hrows : ∀ t : Fin 8, ∀ x ∈ leftRow t.val, x ≤ 18 := by decide
  have ht : t % 8 < 8 := Nat.mod_lt _ (by decide)
  have hrow : ∀ x ∈ leftRow t, x ≤ 18 := by
    simpa only [leftRow, Nat.mod_mod] using hrows ⟨t%8,ht⟩
  apply norm_carry_le
  · intro x hx
    exact hrow x (List.mem_of_mem_take hx)
  · apply norm_carry_le
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx <;> exact hrow x hx
    · decide

private theorem scalar_facts (t : Nat) :
    scalar t ≤ 18 ∧ scalarCarry t ≤ 1 ∧
    (scalar t + scalarCarry t)/10 = scalarCarry t ∧
    scalar ((t+1)%240) = 2*scalarDigit t := by
  have hm : ((t+1)%240)%6=(t+1)%6 := by omega
  have ht : t%6=0 ∨ t%6=1 ∨ t%6=2 ∨ t%6=3 ∨ t%6=4 ∨ t%6=5 := by omega
  rcases ht with h|h|h|h|h|h <;>
    have hn : (t+1)%6=(t%6+1)%6 := by omega
  all_goals simp [scalar, scalarCarry, scalarDigit, hm, hn, h]

private theorem scalar_digit_inverse (s x a c : Nat)
    (hs : s≤18) (hx : x≤18) (ha : a≤1) (_hc : c≤1)
    (hsq : (s+c)/10=c) (hxq : (x+a)/10=c)
    (hd : (x+c)%10=(s+c)%10) : x=s := by omega

private theorem scalar_pair_inverse (s x a c : Nat)
    (_hs : s≤18) (_hx : x≤18) (ha : a≤1) (hc : c≤1)
    (hsq : (s+c)/10=c) (hxq : (x+a)/10=c)
    (hd : (x+a)%10+(x+c)%10=2*((s+c)%10)) :
    x=s ∧ a=c := by
  have ha' : a=0 ∨ a=1 := by omega
  have hc' : c=0 ∨ c=1 := by omega
  rcases ha' with rfl|rfl <;> rcases hc' with rfl|rfl <;> omega

private theorem getD_snoc (A : List Nat) (x : Nat) :
    (A ++ [x]).getD A.length 0 = x := by
  simp [List.getElem?_append_right]

private theorem raw_terminal (width t : Nat) (src : List Nat) :
    (rawWindow width t src).getD width 0 =
      scalarDigit t + (if clock t=0 then scalarDigit t else
        ((norm src.reverse (scalarCarry t)).1.reverse).getD (width-1) 0) := by
  simp [rawWindow, List.getElem?_append_right]

private theorem raw_at (width t i : Nat) (src : List Nat) (hi : i<width) :
    (rawWindow width t src).getD i 0 =
      (norm src (leftLow t (cut t))).1.getD i 0 +
      (if clock t=0 then ((norm src.reverse (scalarCarry t)).1.reverse).getD i 0
       else if i=0 then leftHighDigit t (cut t+19)
       else ((norm src.reverse (scalarCarry t)).1.reverse).getD (i-1) 0) := by
  simp [rawWindow, List.getElem?_append_left, hi]

def tailDigit (width : Nat) (src : List Nat) : Nat := src.getD (width-1) 0
def tailLow (width t : Nat) (src : List Nat) : Nat :=
  (norm (src.take (width-1)) (leftLow t (cut t))).2

theorem edge_tail_data (width t : Nat) (src dst : List Nat)
    (h : edgeB width t src dst = true) :
    tailDigit width src ≤ 18 ∧ tailLow width t src ≤ 1 ∧
    (tailDigit width src + tailLow width t src)/10 = scalarCarry t ∧
    (clock t=1 →
      scalarDigit t + (tailDigit width src + scalarCarry t)%10 =
        if advance t=1 then tailDigit width dst else scalar ((t+1)%240)) ∧
    (clock t=0 → advance t=0 →
      tailDigit width dst =
        (tailDigit width src + tailLow width t src)%10 +
        (tailDigit width src + scalarCarry t)%10) := by
  simp only [edgeB, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hw, hs⟩, hd⟩, hb⟩, _⟩, hlo⟩, _⟩, hout⟩
  have hb' : ∀ x ∈ src, x≤18 := by simpa only [List.all_eq_true, decide_eq_true_eq] using hb
  obtain hn | ⟨U,x,hU⟩ := List.eq_nil_or_concat src
  · subst src; simp at hs; omega
  rw [List.concat_eq_append] at hU
  subst src
  have hlen : U.length=width-1 := by simp only [List.length_append,List.length_singleton] at hs; omega
  have hx : x≤18 := hb' x (by simp)
  have hUb : ∀ y ∈ U, y≤18 := by intro y hy; exact hb' y (by simp [hy])
  have ha : (norm U (leftLow t (cut t))).2≤1 :=
    norm_carry_le U _ hUb (leftLow_le _ _)
  have htail : tailDigit width (U++[x])=x := by rw [tailDigit,←hlen,getD_snoc]
  have hcarry : tailLow width t (U++[x])=(norm U (leftLow t (cut t))).2 := by
    simp only [tailLow,←hlen,List.take_left]
  have hlow : (norm (U++[x]) (leftLow t (cut t))).1.getD (width-1) 0 =
      (x+(norm U (leftLow t (cut t))).2)%10 := by
    rw [norm_append]
    simp only [norm]
    rw [←hlen,←norm_length U (leftLow t (cut t)),getD_snoc]
  have hhigh : ((norm (U++[x]).reverse (scalarCarry t)).1.reverse).getD (width-1) 0 =
      (x+scalarCarry t)%10 := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.singleton_append,norm,List.reverse_cons]
    have hnlen : ((norm U.reverse ((x+scalarCarry t)/10)).1.reverse).length=width-1 := by
      rw [List.length_reverse,norm_length,List.length_reverse,hlen]
    rw [←hnlen,getD_snoc]
  have hquot : (x+(norm U (leftLow t (cut t))).2)/10=scalarCarry t := by
    simpa only [norm_append,norm] using hlo
  refine ⟨by simpa [htail] using hx, by simpa [hcarry] using ha,
    by simpa [htail,hcarry] using hquot, ?_, ?_⟩
  · intro hg
    have he := raw_terminal width t (U++[x])
    rw [hg] at he
    simp only [Nat.one_ne_zero,↓reduceIte,hhigh] at he
    by_cases hm : advance t=1
    · simp only [hm,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hout
      have hh := congrArg (fun A : List Nat => A.getD (width-1) 0) hout.2
      have heq : 1+(width-1)=width := by omega
      simp only [List.getD_eq_getElem?_getD,List.getElem?_drop,heq] at hh
      rw [htail,if_pos hm]
      exact he.symm.trans (by simpa only [tailDigit,List.getD_eq_getElem?_getD] using hh)
    · simp only [hm,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hout
      rw [htail,if_neg hm]
      exact he.symm.trans hout.2
  · intro hg hm
    have hm' : ¬ advance t=1 := by omega
    simp only [hm',↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hout
    have hh := congrArg (fun A : List Nat => A.getD (width-1) 0) hout.1
    have hi : width-1<width := by omega
    have he := raw_at width t (width-1) (U++[x]) hi
    rw [hg] at he
    simp only [if_pos rfl,hlow,hhigh] at he
    simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] at hh
    rw [htail,hcarry]
    exact hh.symm.trans he


private theorem edge_tail_phase_two (width t : Nat) (src dst : List Nat)
    (h : edgeB width t src dst=true) (hp : t%4=2) :
    tailDigit width src=scalar t := by
  have hd := edge_tail_data width t src dst h
  have hs := scalar_facts t
  have hg : clock t=1 := by simp [clock, show t%2=0 by omega]
  have hm : advance t=0 := by simp [advance,hp]
  have he := hd.2.2.2.1 hg
  simp only [hm,Nat.zero_ne_one,↓reduceIte] at he
  rw [hs.2.2.2] at he
  apply scalar_digit_inverse (scalar t) _ _ (scalarCarry t)
    hs.1 hd.1 hd.2.1 hs.2.1 hs.2.2.1 hd.2.2.1
  dsimp [scalarDigit] at he
  omega

private theorem edge_tail_phase_zero (width t : Nat) (src dst : List Nat)
    (h : edgeB width t src dst=true) (hp : t%4=0)
    (hn : tailDigit width dst=scalar ((t+1)%240)) :
    tailDigit width src=scalar t := by
  have hd := edge_tail_data width t src dst h
  have hs := scalar_facts t
  have hg : clock t=1 := by simp [clock, show t%2=0 by omega]
  have hm : advance t=1 := by simp [advance,hp]
  have he := hd.2.2.2.1 hg
  simp only [hm,↓reduceIte,hn,hs.2.2.2] at he
  apply scalar_digit_inverse (scalar t) _ _ (scalarCarry t)
    hs.1 hd.1 hd.2.1 hs.2.1 hs.2.2.1 hd.2.2.1
  dsimp [scalarDigit] at he
  omega

private theorem edge_tail_odd (width t : Nat) (src dst : List Nat)
    (h : edgeB width t src dst=true) (hp : t%2=1)
    (hn : tailDigit width dst=scalar ((t+1)%240)) :
    tailDigit width src=scalar t ∧ tailLow width t src=scalarCarry t := by
  have hd := edge_tail_data width t src dst h
  have hs := scalar_facts t
  have hg : clock t=0 := by simp [clock,hp]
  have hm : advance t=0 := by simp [advance, show t%4≠0 by omega]
  have he := hd.2.2.2.2 hg hm
  rw [hn,hs.2.2.2] at he
  exact scalar_pair_inverse (scalar t) _ _ (scalarCarry t)
    hs.1 hd.1 hd.2.1 hs.2.1 hs.2.2.1 hd.2.2.1 he.symm

/-- Every phase of a complete accepted T240 cap cycle ends in the adjacent
six-phase scalar. The true 239-to-0 edge is used in the backwards argument. -/
theorem caps_scalar_tail (width : Nat) (rows : List (List Nat))
    (h : capsB width rows=true) (t : Nat) (ht : t<240) :
    tailDigit width (rows.getD t [])=scalar t := by
  have he : ∀ i : Nat, i<240 →
      edgeB width i (rows.getD i []) (rows.getD ((i+1)%240) [])=true := by
    simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at h
    intro i hi
    exact (List.all_eq_true.mp h.2) i (List.mem_range.mpr hi)
  have htwo : ∀ i : Nat, i<240 → i%4=2 →
      tailDigit width (rows.getD i [])=scalar i := by
    intro i hi hp
    exact edge_tail_phase_two width i _ _ (he i hi) hp
  have hone : ∀ i : Nat, i<240 → i%4=1 →
      tailDigit width (rows.getD i [])=scalar i := by
    intro i hi hp
    exact (edge_tail_odd width i _ _ (he i hi) (by omega)
      (htwo ((i+1)%240) (by omega) (by omega))).1
  have hzero : ∀ i : Nat, i<240 → i%4=0 →
      tailDigit width (rows.getD i [])=scalar i := by
    intro i hi hp
    exact edge_tail_phase_zero width i _ _ (he i hi) hp
      (hone ((i+1)%240) (by omega) (by omega))
  have hp : t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 := by omega
  rcases hp with hp|hp|hp|hp
  · exact hzero t ht hp
  · exact hone t ht hp
  · exact htwo t ht hp
  · exact (edge_tail_odd width t _ _ (he t ht) (by omega)
      (hzero ((t+1)%240) (by omega) (by omega))).1

/-- Odd phases also fix the actual low carry immediately before the tail.
The even-phase low carry is intentionally unrestricted here. -/
theorem caps_odd_tail_carry (width : Nat) (rows : List (List Nat))
    (h : capsB width rows=true) (t : Nat) (ht : t<240) (hodd : t%2=1) :
    tailLow width t (rows.getD t [])=scalarCarry t := by
  have hn := caps_scalar_tail width rows h ((t+1)%240) (by omega)
  have he : edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
    simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at h
    exact (List.all_eq_true.mp h.2) t (List.mem_range.mpr ht)
  exact (edge_tail_odd width t _ _ he hodd hn).2

/-! Public aliases for the normalization helpers already verified in
research/checkpoints/4363-w20-t240/Tail.lean at a351479a.
The underlying statements and proof bodies are unchanged. -/

theorem norm_append_eq (A B : List Nat) (c : Nat) :
    norm (A ++ B) c =
      let r := norm A c
      let s := norm B r.2
      (r.1 ++ s.1, s.2) :=
  norm_append A B c

theorem norm_carry_le_one (A : List Nat) (c : Nat)
    (hA : ∀ x ∈ A, x ≤ 18) (hc : c ≤ 1) :
    (norm A c).2 ≤ 1 :=
  norm_carry_le A c hA hc

theorem scalarCarry_le_one (t : Nat) : scalarCarry t ≤ 1 :=
  (scalar_facts t).2.1

theorem rawWindow_getD (width t i : Nat) (src : List Nat) (hi : i < width) :
    (rawWindow width t src).getD i 0 =
      (norm src (leftLow t (cut t))).1.getD i 0 +
      (if clock t = 0 then
         ((norm src.reverse (scalarCarry t)).1.reverse).getD i 0
       else if i = 0 then leftHighDigit t (cut t + 19)
       else ((norm src.reverse (scalarCarry t)).1.reverse).getD (i - 1) 0) :=
  raw_at width t i src hi

#print axioms norm_append_eq
#print axioms norm_carry_le_one
#print axioms scalarCarry_le_one
#print axioms rawWindow_getD

#print axioms edge_tail_data
#print axioms caps_scalar_tail
#print axioms caps_odd_tail_carry

/-- Public reuse of the already verified normalization length fact. -/
theorem norm_length_eq (A : List Nat) (c : Nat) :
    (norm A c).1.length = A.length :=
  norm_length A c

/-- Public reuse of the already verified actual W20 lower-port bound. -/
theorem leftLow_le_one (t j : Nat) : leftLow t j ≤ 1 :=
  leftLow_le t j

/-- Public reuse of the existing full six-phase scalar arithmetic tuple. -/
theorem scalar_facts_all (t : Nat) :
    scalar t ≤ 18 ∧ scalarCarry t ≤ 1 ∧
    (scalar t + scalarCarry t)/10 = scalarCarry t ∧
    scalar ((t+1)%240) = 2*scalarDigit t :=
  scalar_facts t

#print axioms norm_length_eq
#print axioms leftLow_le_one
#print axioms scalar_facts_all

end W20ScalarT240

