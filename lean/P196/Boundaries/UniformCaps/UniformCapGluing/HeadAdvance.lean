import P196.Boundaries.UniformCaps.UniformCapGluing.HeadRelation

/-! The canonical advancing right-cap equations couple two source cells
to the actual next head. The first source coefficient resets both carries. -/
namespace N76UniformCapGluing
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

/-- Complete advancing right-cap acceptance forces the first coefficient
to reset both carries, independently of the high-alignment choice. -/
theorem accepted_advancing_head_reset (f : CapFrame) (H : Bool)
    (u c d x y : Nat) (T Z : List Nat)
    (hu : u ≤ 18) (hr : ∀ a, a ≤ 1 → (u+a)/10=c) (hd : (u+c)%10=d)
    (hh : f.highIn ≤ 1)
    (hH : f.highLeft0.length = if H then 1 else 0) (hM : f.targetLeft.length=1)
    (hcap : Accept (rightFrame f c d (d+d))
      ([u,u]++(x::T)) ([d+d,d+d]++(y::Z))) :
    x≠9 ∧ (x+c)/10=(x+exitCarry T.reverse f.highIn)/10 := by
  have hc : c ≤ 1 := by have h := hr 0 (by decide); omega
  have hx : x ≤ 18 := hcap.1 x (by simp)
  have hTr : bounded T.reverse := by
    intro a ha
    exact hcap.1 a (by simp [List.mem_reverse.mp ha])
  have hb := exit_bound T.reverse f.highIn hh hTr
  have hxn : x≠9 := by
    cases H with
    | false =>
      have he := (accepted_right_head_pin f u c d x T (y::Z)
        hu hr hd hh hH hM hcap).1
      have h0 := hr 0 (by decide)
      have h1 := hr 1 (by decide)
      omega
    | true =>
      exact (accepted_right_shifted_head_options f u c d x y T Z
        hu hr hd hh hH hM hcap).2
  exact ⟨hxn,by omega⟩

/-- The fourth actual output cell gives the next advancing cap head,
coupling both source coefficients with their actual inward carry. -/
theorem accepted_right_advancing_head (f : CapFrame) (H : Bool)
    (u c d x z y : Nat) (T Z : List Nat)
    (hu : u ≤ 18) (hr : ∀ a, a ≤ 1 → (u+a)/10=c) (hd : (u+c)%10=d)
    (hh : f.highIn ≤ 1)
    (hH : f.highLeft0.length = if H then 1 else 0) (hM : f.targetLeft.length=1)
    (hcap : Accept (rightFrame f c d (d+d))
      ([u,u]++(x::z::T)) ([d+d,d+d]++(y::Z))) :
    let k := exitCarry T.reverse f.highIn
    let b := (z+k)/10
    let a := (x+b)/10
    (x+c)/10=a ∧
      y=(z+a)%10+(if H then (x+b)%10 else (z+k)%10) := by
  have hc : c ≤ 1 := by have h := hr 0 (by decide); omega
  have hR : bounded (x::z::T) := by
    intro a ha
    exact hcap.1 a (List.mem_append_right _ ha)
  have hx : x ≤ 18 := hR x (by simp)
  have hz : z ≤ 18 := hR z (by simp)
  have hTr : bounded T.reverse := by
    intro a ha
    exact hR a (by simp [List.mem_reverse.mp ha])
  have hk := exit_bound T.reverse f.highIn hh hTr
  have hb : (z+exitCarry T.reverse f.highIn)/10 ≤ 1 := by omega
  have ha : (x+(z+exitCarry T.reverse f.highIn)/10)/10 ≤ 1 := by omega
  have hra := hr ((x+(z+exitCarry T.reverse f.highIn)/10)/10) ha
  have hhi : (digits (u::u::x::z::T).reverse f.highIn).reverse =
      d :: (u+(x+(z+exitCarry T.reverse f.highIn)/10)/10)%10 ::
        (x+(z+exitCarry T.reverse f.highIn)/10)%10 ::
          (z+exitCarry T.reverse f.highIn)%10 :: (digits T.reverse f.highIn).reverse := by
    simp only [List.reverse_cons,digits_append,exit_append,exitCarry,digits,
      List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.append_nil,List.cons_append,List.singleton_append,hra,hd]
  have hcarry2 : exitCarry (z::T).reverse f.highIn =
      (z+exitCarry T.reverse f.highIn)/10 := by
    simp only [List.reverse_cons,exit_append,exitCarry]
  have hlo : digits (u::u::x::z::T) c =
      d::d::((x+c)%10)::((z+(x+c)/10)%10)::digits T ((z+(x+c)/10)/10) := by
    simp only [digits,hr c hc,hd]
  have he := (accepted_advancing_head_reset f H u c d x y (z::T) Z
    hu hr hd hh hH hM hcap).2
  rw [hcarry2] at he
  have hpre := congrArg (fun A : List Nat => A.take 4) hcap.2.2.1
  cases H <;>
    simp only [frameWindow,rightFrame,hH,hM,List.replicate_zero,List.replicate_succ,
      Bool.false_eq_true,↓reduceIte,ite_self,window,List.nil_append,List.cons_append,
      hlo,hhi,List.zipWith_cons_cons,List.take_succ_cons,List.take_zero] at hpre
  · have ho : d+(u+(x+(z+exitCarry T.reverse f.highIn)/10)/10)%10=d+d ∧
        (x+c)%10+(x+(z+exitCarry T.reverse f.highIn)/10)%10=d+d ∧
        (z+(x+c)/10)%10+(z+exitCarry T.reverse f.highIn)%10=y := by
      simpa using hpre
    exact ⟨he,by simpa only [he] using ho.2.2.symm⟩
  · have ho : (x+c)%10+(u+(x+(z+exitCarry T.reverse f.highIn)/10)/10)%10=d+d ∧
        (z+(x+c)/10)%10+(x+(z+exitCarry T.reverse f.highIn)/10)%10=y := by
      simpa using hpre
    exact ⟨he,by simpa only [he] using ho.2.symm⟩

/-- Canonical complete returning caps obey the advancing two-cell
recurrence at every moving phase, including the final-to-first edge. -/
theorem right_caps_advancing_head (P R : Nat → List Nat) (U C D : Nat → Nat)
    (h : Caps228 P R U C D) (t x z y : Nat) (T Z : List Nat) (ht : t < 228)
    (hm : (tableFrame (t%76)).targetLeft.length=1)
    (hword : R t=x::z::T) (hnextword : R ((t+1)%228)=y::Z) :
    let f := tableFrame (t%76)
    let k := exitCarry T.reverse f.highIn
    let b := (z+k)/10
    let a := (x+b)/10
    (x+C t)/10=a ∧
      y=(z+a)%10+(if decide (f.highLeft0.length=1) then (x+b)%10 else (z+k)%10) := by
  have hc := h.right t ht
  rw [hword,hnextword,h.next t ht] at hc
  have hs := table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hHlen : (tableFrame (t%76)).highLeft0.length ≤ 1 := by
    have hsum := hs.highSum
    omega
  have hflag : (tableFrame (t%76)).highLeft0.length =
      if decide ((tableFrame (t%76)).highLeft0.length=1) then 1 else 0 := by
    by_cases he : (tableFrame (t%76)).highLeft0.length=1
    · simp [he]
    · have hz : (tableFrame (t%76)).highLeft0.length=0 := by omega
      simp [hz]
  exact accepted_right_advancing_head (tableFrame (t%76)) _
    (U t) (C t) (D t) x z y T Z (h.bound t ht) (h.reset t ht) (h.digit t ht)
    hs.highIn hflag hm hc

#print axioms accepted_advancing_head_reset
#print axioms accepted_right_advancing_head
#print axioms right_caps_advancing_head
end N76UniformCapGluing
