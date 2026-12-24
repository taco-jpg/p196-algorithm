import P196.Bands.Interfaces.IsolatedInterfaces.FiniteLists

/-! The two-sided update of the zero-extended finite word is exactly its
actual ordinary full-word normalize-and-refold step, including overflow. -/

namespace PaperIsolatedInterfaces

open Agent109 PaperRunRewrite

theorem finite_emission_nat (W : Word) (h : Bounded W) (n : Nat) :
    g (extend W n) (finiteLeft W n)=extend (normalize W 0) n := by
  have hc:=norm_carry_le W 0 h (by omega)
  by_cases hn : n<W.length
  · rw [extend_nat,finiteLeft_nat W n (by omega),extend_nat,normalize_eq_norm,
      List.getElem?_append_left (by rw [norm_length]; exact hn)]
    exact (norm_digit W 0 n hn).symm
  · by_cases he : n=W.length
    · subst n
      rw [extend_high _ _ (by omega),finiteLeft_nat W W.length (by omega),
        prefixCarry,List.take_length,extend_nat,normalize_eq_norm,
        List.getElem?_append_right (by simp [norm_length]),norm_length,Nat.sub_self]
      rcases (show (norm W 0).2=0 ∨ (norm W 0).2=1 by omega) with hz|hz <;>
        simp [hz,carryWord,g]
    · rw [extend_high _ _ (by omega),finiteLeft_high _ _ (by omega),
        extend_high _ _ (by rw [normalize_length W h]; omega)]
      rfl

theorem finite_emission (W : Word) (h : Bounded W) (i : Int) :
    g (extend W i) (finiteLeft W i)=extend (normalize W 0) i := by
  by_cases hi : i<0
  · rw [extend_negative _ _ hi,finiteLeft_negative _ _ hi,extend_negative _ _ hi]
    rfl
  · obtain ⟨n,rfl⟩ : ∃ n : Nat,i=(n:Int):=⟨i.toNat,by omega⟩
    exact finite_emission_nat W h n

theorem finite_symmetry (W : Word) (hs : W.reverse=W) (i : Int) :
    extend W i=extend W ((W.length:Int)-1-i) := by
  have he:=extend_reverse W i
  rwa [hs] at he

theorem finite_right (W : Word) (h : Bounded W) (hs : W.reverse=W) :
    (finiteProfile W h).right=fun i=>finiteLeft W ((W.length:Int)-1-i) := by
  apply (finiteProfile W h).right_eq
  refine ⟨fun i=>finiteLeft_bit W h _,?_⟩
  intro i
  change finiteLeft W ((W.length:Int)-1-(i-1))=
    f (extend W i) (finiteLeft W ((W.length:Int)-1-i))
  rw [show (W.length:Int)-1-(i-1)=((W.length:Int)-1-i)+1 by omega,
    finiteLeft_rec W h,←finite_symmetry W hs i]

/-- The supplied mode is tied to the actual final quotient carry. The
identity holds at every integer coordinate, including both finite edges. -/
theorem actual_finite_step (W : Word) (h : Bounded W) (hs : W.reverse=W)
    (d : Bool) (hclock : (norm W 0).2=if d then 1 else 0) :
    ((finiteProfile W h).update d).row=extend (stepWord W) := by
  have hlen : ((normalize W 0).length:Int)=(W.length:Int)+offset d := by
    rw [normalize_length W h,hclock]
    cases d <;> simp [offset]
  funext i
  change updateRow d (finiteProfile W h) i=extend (stepWord W) i
  unfold updateRow
  rw [finite_left W h,finite_right W h hs]
  change g (extend W i) (finiteLeft W i)+
    g (extend W (i-offset d)) (finiteLeft W ((W.length:Int)-1-(i-offset d)))=_
  rw [finite_symmetry W hs (i-offset d),finite_emission W h i,
    finite_emission W h ((W.length:Int)-1-(i-offset d)),stepWord,extend_pair]
  rw [hlen,show (W.length:Int)-1-(i-offset d)=(W.length:Int)+offset d-1-i by omega]

end PaperIsolatedInterfaces

#print axioms PaperIsolatedInterfaces.finite_emission
#print axioms PaperIsolatedInterfaces.finite_right
#print axioms PaperIsolatedInterfaces.actual_finite_step
