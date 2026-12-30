import P196.CarryArithmetic.PhysicalModulo101.Repeated

/-! The five-copy source difference is a theorem about the original
normalizer. The block ports below are computed carries, and the two
reset facts determine them before any modular algebra is applied. -/

namespace PaperPhysical101

open Agent120.Neutral PaperBulkLinearCharges

def repeatedWord (A U C V Z : List Nat) (k : Nat) : List Nat :=
  A++copies U k++C++copies V k++Z

/-- The source contributed by a literal block after its actual prefix. -/
def regionSource (pre block : List Nat) : Int :=
  (-10)^pre.length*carrySource block (norm 10 pre 0).2

theorem regionSource_actual (pre block : List Nat) :
    regionSource pre block=carrySource (pre++block) 0-carrySource pre 0 := by
  rw [carrySource_append]
  unfold regionSource
  omega

theorem repeated_prefix_carries (A U C V : List Nat)
    (hA : ∀ x∈A,x≤18) (hU : ∀ x∈U,x≤18) (hC : ∀ x∈C,x≤18)
    (hV : ∀ x∈V,x≤18) (hrU : Resets U) (hrV : Resets V)
    (k : Nat) (hk : 0<k) :
    (norm 10 (A++copies U k) 0).2=beta U ∧
    (norm 10 (A++copies U k++C) 0).2=(norm 10 C (beta U)).2 ∧
    (norm 10 (A++copies U k++C++copies V k) 0).2=beta V := by
  have ha : (norm 10 A 0).2≤1 := norm_carry_le_one 10 (by decide) A 0 hA (by decide)
  have hb : (norm 10 C (beta U)).2≤1 :=
    norm_carry_le_one 10 (by decide) C (beta U) hC (beta_bound U hU)
  have hp : (norm 10 (A++copies U k) 0).2=beta U := by
    rw [norm_append]
    exact copies_carry U hU hrU k _ hk ha
  have hq : (norm 10 (A++copies U k++C) 0).2=(norm 10 C (beta U)).2 := by
    rw [norm_append,hp]
  refine ⟨hp,hq,?_⟩
  rw [norm_append,hq]
  exact copies_carry V hV hrV k _ hk hb

theorem repeated_source_decomposition (A U C V Z : List Nat)
    (hA : ∀ x∈A,x≤18) (hU : ∀ x∈U,x≤18) (hC : ∀ x∈C,x≤18)
    (hV : ∀ x∈V,x≤18) (hrU : Resets U) (hrV : Resets V)
    (lU : U.length=3) (lV : V.length=3) (k : Nat) (hk : 0<k) :
    carrySource (repeatedWord A U C V Z k) 0=
      carrySource A 0+(-10)^A.length*carrySource (copies U k) (norm 10 A 0).2+
      (-10)^(A.length+3*k)*carrySource C (beta U)+
      (-10)^(A.length+3*k+C.length)*carrySource (copies V k) (norm 10 C (beta U)).2+
      (-10)^(A.length+3*k+C.length+3*k)*carrySource Z (beta V) := by
  have hp := repeated_prefix_carries A U C V hA hU hC hV hrU hrV k hk
  unfold repeatedWord
  rw [carrySource_append,hp.2.2,carrySource_append,hp.2.1,
    carrySource_append,hp.1,carrySource_append]
  simp only [List.length_append,copies_length,lU,lV]

private theorem shifted_right_algebra (p a b g h : Int) :
    (10*p)*(a+(h-1)*b)-p*(a+(g-1)*b)=
      p*(9*a+(10*(h-1)-(g-1))*b) := by
  simp only [Int.mul_add,Int.mul_sub,Int.sub_mul,Int.mul_one,Int.one_mul,Int.mul_assoc]
  rw [Int.mul_left_comm p 9 a,Int.mul_left_comm p 10 (h*b),Int.mul_left_comm p 10 b]
  omega

theorem right_band_delta (V : List Nat) (hV : ∀ x∈V,x≤18) (hrV : Resets V)
    (lV : V.length=3) (k b t : Nat) (hk : 0<k) (hb : b≤1) :
    Eq101 ((-10)^(t+15)*carrySource (copies V (k+5)) b-
      (-10)^t*carrySource (copies V k) b)
      ((-10)^t*(9*carrySource V b+(1-2*geom k)*carrySource V (beta V))) := by
  have hn := cong_mul (power_shift_fifteen t)
    (source_copies_first V hV hrV lV (k+5) b (by omega) hb)
  have ho := (source_copies_first V hV hrV lV k b hk hb).mul_left ((-10)^t)
  have hh := hn.sub ho
  rw [shifted_right_algebra] at hh
  exact hh.trans (((Cong.refl 101 (9*carrySource V b)).add
    ((geom_right_delta k).mul_right (carrySource V (beta V)))).mul_left ((-10)^t))

theorem five_copy_source_delta (A U C V Z : List Nat)
    (hA : ∀ x∈A,x≤18) (hU : ∀ x∈U,x≤18) (hC : ∀ x∈C,x≤18)
    (hV : ∀ x∈V,x≤18) (hrU : Resets U) (hrV : Resets V)
    (lU : U.length=3) (lV : V.length=3) (k : Nat) (hk : 0<k) :
    let s:=A.length+3*k
    let t:=s+C.length
    let z:=t+3*k
    let b:=(norm 10 C (beta U)).2
    Eq101 (carrySource (repeatedWord A U C V Z (k+5)) 0-
      carrySource (repeatedWord A U C V Z k) 0)
      ((-10)^s*carrySource U (beta U)+9*((-10)^s*carrySource C (beta U))+
        (-10)^t*(9*carrySource V b+(1-2*geom k)*carrySource V (beta V))-
        2*((-10)^z*carrySource Z (beta V))) := by
  dsimp only
  have ha : (norm 10 A 0).2≤1 := norm_carry_le_one 10 (by decide) A 0 hA (by decide)
  have hb : (norm 10 C (beta U)).2≤1 :=
    norm_carry_le_one 10 (by decide) C (beta U) hC (beta_bound U hU)
  have hU' := (source_five_new U hU hrU lU k (norm 10 A 0).2 hk ha).mul_left ((-10)^A.length)
  rw [Int.mul_sub,←Int.mul_assoc,←int_pow_add] at hU'
  have hC' := ((power_shift_fifteen (A.length+3*k)).mul_right (carrySource C (beta U))).sub
    (Cong.refl 101 ((-10)^(A.length+3*k)*carrySource C (beta U)))
  have hC'' : Eq101
      ((-10)^(A.length+3*k+15)*carrySource C (beta U)-
        (-10)^(A.length+3*k)*carrySource C (beta U))
      (9*((-10)^(A.length+3*k)*carrySource C (beta U))) := by
    apply hC'.trans
    apply cong_of_eq
    rw [Int.mul_assoc]
    omega
  have hV' := right_band_delta V hV hrV lV k _ (A.length+3*k+C.length) hk hb
  have hZ' := ((power_shift_thirty (A.length+3*k+C.length+3*k)).mul_right (carrySource Z (beta V))).sub
    (Cong.refl 101 ((-10)^(A.length+3*k+C.length+3*k)*carrySource Z (beta V)))
  have hZ'' : Eq101
      ((-10)^(A.length+3*k+C.length+3*k+30)*carrySource Z (beta V)-
        (-10)^(A.length+3*k+C.length+3*k)*carrySource Z (beta V))
      (-2*((-10)^(A.length+3*k+C.length+3*k)*carrySource Z (beta V))) := by
    apply hZ'.trans
    apply cong_of_eq
    rw [Int.neg_mul]
    omega
  rw [repeated_source_decomposition A U C V Z hA hU hC hV hrU hrV lU lV (k+5) (by omega),
    repeated_source_decomposition A U C V Z hA hU hC hV hrU hrV lU lV k hk]
  have hs : A.length+3*(k+5)=A.length+3*k+15 := by omega
  have ht : A.length+3*(k+5)+C.length=A.length+3*k+C.length+15 := by omega
  have hz : A.length+3*(k+5)+C.length+3*(k+5)=A.length+3*k+C.length+3*k+30 := by omega
  rw [hz,ht,hs]
  have hh := ((hU'.add hC'').add hV').add hZ''
  have he : -2*((-10)^(A.length+3*k+C.length+3*k)*carrySource Z (beta V))=
      -(2*((-10)^(A.length+3*k+C.length+3*k)*carrySource Z (beta V))) := by omega
  rw [he,←Int.sub_eq_add_neg] at hh
  exact (cong_of_eq (by omega)).trans hh

theorem motif_source_delta (A C Z : List Nat) (a : Fin 10) (r : Fin 3)
    (hA : ∀ x∈A,x≤18) (hC : ∀ x∈C,x≤18) (k : Nat) (hk : 0<k) :
    let U:=motif a r
    let V:=U.reverse
    let s:=A.length+3*k
    let t:=s+C.length
    let z:=t+3*k
    let b:=(norm 10 C (beta U)).2
    Eq101 (carrySource (repeatedWord A U C V Z (k+5)) 0-
      carrySource (repeatedWord A U C V Z k) 0)
      ((-10)^s*carrySource U (beta U)+9*((-10)^s*carrySource C (beta U))+
        (-10)^t*(9*carrySource V b+(1-2*geom k)*carrySource V (beta V))-
        2*((-10)^z*carrySource Z (beta V))) := by
  have hf:=motif_facts a r
  exact five_copy_source_delta A (motif a r) C (motif a r).reverse Z
    hA hf.2.1 hC (by simpa only [List.mem_reverse] using hf.2.1)
    hf.2.2.2.1 hf.2.2.2.2 hf.1 (by simpa only [List.length_reverse] using hf.1) k hk

end PaperPhysical101
