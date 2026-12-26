import P196.Boundaries.V3Junctions.RefillSources.Shifted

/-! Transfer the published cap-factor obstruction to actual even middle
words. The carry-setting padding is only an auxiliary bounded cap used to
invoke the existing theorem; no independent carry is assigned to an actual
junction, and no cap census or new local forbidden-factor arithmetic occurs. -/
namespace V3RefillReturn
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3RefillSources
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private def shifted (R : List Nat) (e c z : Nat) : List Nat :=
  List.zipWith (· + ·) (norm 10 R e).1
    (z :: (norm 10 R.reverse c).1.reverse)

private def padded (R : List Nat) (e c : Nat) : List Nat :=
  (10*e) :: (R ++ [10*c])

private theorem shifted_cons (x : Nat) (R : List Nat) (e c z : Nat) :
    shifted (x::R) e c z = ((x+e)%10+z) ::
      shifted R ((x+e)/10) c ((x+(norm 10 R.reverse c).2)%10) := by
  simp [shifted,norm_cons,norm_append]

private theorem shifted_tail_independent (R : List Nat) (e c z z' : Nat) :
    (shifted R e c z).tail = (shifted R e c z').tail := by
  cases R with
  | nil => simp [shifted]
  | cons x R => simp only [shifted_cons,List.tail_cons]

private theorem padded_bound (R : List Nat) (e c : Nat)
    (hR : ∀ v ∈ R, v≤18) (he : e≤1) (hc : c≤1) :
    ∀ v ∈ padded R e c, v≤18 := by
  intro v hv
  simp only [padded,List.mem_cons,List.mem_append,List.mem_singleton,
    List.not_mem_nil,or_false] at hv
  rcases hv with rfl | hv | rfl
  · omega
  · exact hR v hv
  · omega

private theorem padded_prefix (t : Nat) (R : List Nat) (e c : Nat)
    (ht : t%2=0) (hR : ∀ v ∈ R, v≤18) (he : e≤1) (hc : c≤1) :
    ∃ h, (capNext t (padded R e c)).take (R.length+1) =
      h :: shifted R e c (norm 10 R.reverse c).2 := by
  have hd := norm_carry_le_one 10 (by decide) R.reverse c
    (by intro v hv; exact hR v (List.mem_reverse.mp hv)) hc
  have hl := norm_carry_le_one 10 (by decide) R e hR he
  have hr := rightCarry_le t
  have hce : (10*c+rightCarry t)/10=c := by omega
  have hde : (10*e+(norm 10 R.reverse c).2)/10=e := by omega
  have hdm : (10*e+(norm 10 R.reverse c).2)%10=(norm 10 R.reverse c).2 := by omega
  have hel : (10*e+(1-e))/10=e := by omega
  have hemod : (10*e+(1-e))%10=1-e := by omega
  have hcl : (10*c+(norm 10 R e).2)/10=c := by omega
  have hcm : (10*c+(norm 10 R e).2)%10=(norm 10 R e).2 := by omega
  have hhigh : norm 10 (padded R e c).reverse (rightCarry t) =
      (((10*c+rightCarry t)%10) ::
        ((norm 10 R.reverse c).1 ++ [(norm 10 R.reverse c).2]),e) := by
    simp [padded,List.reverse_append,norm_append,norm_cons,hce,hde,hdm]
  have hlow : norm 10 (padded R e c) (1-e) =
      ((1-e) :: ((norm 10 R e).1 ++ [(norm 10 R e).2]),c) := by
    simp [padded,norm_append,norm_cons,hel,hemod,hcl,hcm]
  have hh : highCarry t (padded R e c)=e := by
    exact congrArg Prod.snd hhigh
  have hi : capIn t (padded R e c)=1-e := by simp only [capIn,hh]
  have hshape : capNext t (padded R e c) =
      ((1-e)+9*(1-e)) ::
        List.zipWith (· + ·) ((norm 10 R e).1 ++ [(norm 10 R e).2])
          (((norm 10 R.reverse c).2 :: (norm 10 R.reverse c).1.reverse) ++
            [(10*c+rightCarry t)%10]) := by
    rw [even_cap_whole t (padded R e c) ht,hi,hh,hlow,hhigh]
    simp only [List.reverse_cons,List.reverse_append,List.reverse_nil,List.nil_append,
      List.singleton_append,List.zipWith_cons_cons,Prod.fst,List.append_assoc]
  refine ⟨(1-e)+9*(1-e),?_⟩
  rw [hshape]
  simp only [List.take_succ_cons,List.cons.injEq,true_and]
  rw [List.take_zipWith]
  have hleft : ((norm 10 R e).1 ++ [(norm 10 R e).2]).take R.length =
      (norm 10 R e).1 := by
    exact List.take_left' (by simp [norm_length])
  have hright :
      (((norm 10 R.reverse c).2 :: (norm 10 R.reverse c).1.reverse) ++
        [(10*c+rightCarry t)%10]).take R.length =
      ((norm 10 R.reverse c).2 :: (norm 10 R.reverse c).1.reverse).take R.length := by
    exact List.take_append_of_le_length (by simp [norm_length])
  rw [hleft,hright]
  have hlen : (shifted R e c (norm 10 R.reverse c).2).length=R.length := by
    simp [shifted,norm_length]
  have htake := List.take_of_length_le (l := shifted R e c (norm 10 R.reverse c).2)
    (show (shifted R e c (norm 10 R.reverse c).2).length≤R.length by omega)
  have htakeR : (norm 10 R e).1.take R.length = (norm 10 R e).1 :=
    List.take_of_length_le (by simp [norm_length])
  simpa only [shifted,List.take_zipWith,htakeR] using htake

private theorem shifted_tail_no_factor (t : Nat) (R P T : List Nat) (e c z : Nat)
    (ht : t%2=0) (hR : ∀ v ∈ R, v≤18) (he : e≤1) (hc : c≤1) :
    (shifted R e c z).tail ≠ P ++ (0::14::1::T) := by
  intro h
  cases R with
  | nil => simp [shifted] at h
  | cons x R =>
    obtain ⟨a,ha⟩ := padded_prefix t (x::R) e c ht hR he hc
    have htail := (shifted_tail_independent (x::R) e c
      (norm 10 (x::R).reverse c).2 z).trans h
    simp only [shifted_cons,List.tail_cons] at htail
    have hnew : shifted (x::R) e c (norm 10 (x::R).reverse c).2 =
        ((x+e)%10+(norm 10 (x::R).reverse c).2) :: (P ++ (0::14::1::T)) := by
      rw [shifted_cons,htail]
    let W := capNext t (padded (x::R) e c)
    have hfull : W =
        ([a,(x+e)%10+(norm 10 (x::R).reverse c).2] ++ P) ++
          (0::14::1::(T ++ W.drop ((x::R).length+1))) := by
      calc
        W = W.take ((x::R).length+1) ++ W.drop ((x::R).length+1) :=
          (List.take_append_drop _ _).symm
        _ = _ := by rw [ha,hnew]; simp [List.append_assoc]
    exact even_cap_no_zero_fourteen_one t (padded (x::R) e c)
      ([a,(x+e)%10+(norm 10 (x::R).reverse c).2] ++ P)
      (T ++ W.drop ((x::R).length+1)) ht (padded_bound _ _ _ hR he hc) hfull

private theorem even_middle_shifted (t x : Nat) (A : List Nat) :
    evenMiddle t A x = shifted (A++[x]) (mwcU 10 (B t) (U t)) (rightCarry t)
      ((norm 10 (U t).reverse (mweJb 10 (B t) (U t) (A++[x]) (V t) (C t))).1.headD 0) := by
  have hlen : (norm 10 (A++[x]) (mwcU 10 (B t) (U t))).1.length =
      ((norm 10 (U t).reverse (mweJb 10 (B t) (U t) (A++[x]) (V t) (C t))).1.headD 0 ::
        (norm 10 A.reverse ((x+rightCarry t)/10)).1.reverse).length := by
    simp [norm_length]
  have hz := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := []) (l₂' := [(x+rightCarry t)%10]) hlen
  simpa [shifted,evenMiddle,norm_cons,List.reverse_append,List.append_assoc] using hz.symm

/-- The old cap obstruction applies after the first coefficient of every
actual even middle word, with its original low carry and high-U digit. -/
theorem even_middle_tail_no_zero_fourteen_one (t x : Nat) (A P T : List Nat)
    (ht : t%2=0) (hJ : ∀ v ∈ A++[x], v≤18) :
    (evenMiddle t A x).tail ≠ P ++ (0::14::1::T) := by
  rw [even_middle_shifted]
  exact shifted_tail_no_factor t (A++[x]) P T _ _ _ ht hJ
    (background_hyp t (A++[x]) hJ).cU_le (rightCarry_le t)

#print axioms even_middle_tail_no_zero_fourteen_one
end V3RefillReturn
