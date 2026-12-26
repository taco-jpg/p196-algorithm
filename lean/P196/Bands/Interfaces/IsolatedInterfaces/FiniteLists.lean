import P196.Bands.Interfaces.IsolatedInterfaces.Isolation

/-! Zero extension of literal coefficient and digit lists. These bridges
retain the actual final carry and the actual normalization length. -/

namespace PaperIsolatedInterfaces

open Agent109 PaperRunRewrite

def extend (W : Word) : Row := fun i=>if 0≤i then (W[i.toNat]?).getD 0 else 0

theorem extend_nat (W : Word) (i : Nat) : extend W i=(W[i]?).getD 0 := by
  simp [extend]

theorem extend_negative (W : Word) (i : Int) (hi : i<0) : extend W i=0 := by
  simp [extend,show ¬0≤i by omega]

theorem extend_high (W : Word) (i : Int) (hi : (W.length:Int)≤i) : extend W i=0 := by
  have hn : W.length≤i.toNat := by omega
  simp only [extend,if_pos (show 0≤i by omega),List.getElem?_eq_none hn,Option.getD_none]

theorem extend_bound (W : Word) (h : Bounded W) : ∀ i,extend W i≤18 := by
  intro i
  by_cases hi : 0≤i
  · by_cases hj : i.toNat<W.length
    · simp only [extend,if_pos hi,List.getElem?_eq_getElem hj,Option.getD_some]
      exact h _ (List.getElem_mem hj)
    · rw [extend_high W i (by omega)]; omega
  · rw [extend_negative W i (by omega)]; omega

theorem extend_reverse (W : Word) (i : Int) :
    extend W.reverse i=extend W ((W.length:Int)-1-i) := by
  by_cases hi : i<0
  · rw [extend_negative _ _ hi,extend_high _ _ (by omega)]
  · by_cases hj : (W.length:Int)≤i
    · rw [extend_high _ _ (by simpa using hj),extend_negative _ _ (by omega)]
    · have hn : i.toNat<W.length := by omega
      have hm : 0≤(W.length:Int)-1-i := by omega
      have he : ((W.length:Int)-1-i).toNat=W.length-1-i.toNat := by omega
      simp only [extend,if_pos (show 0≤i by omega),if_pos hm,
        List.getElem?_reverse hn,he]

theorem extend_zipAdd (A B : Word) (h : A.length=B.length) (i : Int) :
    extend (zipAdd A B) i=extend A i+extend B i := by
  by_cases hi : i<0
  · simp only [extend_negative _ _ hi]
  · have hi0 : 0≤i := by omega
    by_cases hj : i.toNat<A.length
    · rw [zipAdd_eq_zipWith]
      simp only [extend,if_pos hi0,List.getElem?_zipWith,
        List.getElem?_eq_getElem hj,List.getElem?_eq_getElem (show i.toNat<B.length by omega)]
      rfl
    · rw [extend_high _ _ (by rw [zipAdd_length _ _ h]; omega),
        extend_high _ _ (by omega),extend_high _ _ (by omega)]

theorem extend_pair (W : Word) (i : Int) :
    extend (pair W) i=extend W i+extend W ((W.length:Int)-1-i) := by
  rw [pair,extend_zipAdd _ _ (by simp),extend_reverse]

def prefixCarry (W : Word) (e n : Nat) : Nat := (norm (W.take n) e).2

theorem prefixCarry_zero (W : Word) (e : Nat) : prefixCarry W e 0=e := rfl

theorem prefixCarry_succ (W : Word) (e n : Nat) (hn : n<W.length) :
    prefixCarry W e (n+1)=f ((W[n]?).getD 0) (prefixCarry W e n) := by
  simp only [prefixCarry,List.take_succ_eq_append_getElem hn,norm_append,norm,
    List.getElem?_eq_getElem hn,Option.getD_some,f]

theorem norm_digit (W : Word) (e n : Nat) (hn : n<W.length) :
    ((norm W e).1[n]?).getD 0=g ((W[n]?).getD 0) (prefixCarry W e n) := by
  induction W generalizing e n with
  | nil => simp at hn
  | cons x xs ih =>
      cases n with
      | zero => rfl
      | succ n =>
          simpa only [norm,List.getElem?_cons_succ,prefixCarry,List.take_succ_cons] using
            ih ((x+e)/10) n (by simpa using hn)

def finiteLeft (W : Word) : Row := fun i=>
  if 0≤i ∧ i≤(W.length:Int) then prefixCarry W 0 i.toNat else 0

theorem finiteLeft_nat (W : Word) (n : Nat) (hn : n≤W.length) :
    finiteLeft W n=prefixCarry W 0 n := by
  simp [finiteLeft,hn]

theorem finiteLeft_negative (W : Word) (i : Int) (hi : i<0) : finiteLeft W i=0 := by
  simp [finiteLeft,show ¬0≤i by omega]

theorem finiteLeft_high (W : Word) (i : Int) (hi : (W.length:Int)<i) : finiteLeft W i=0 := by
  simp [finiteLeft,show ¬i≤(W.length:Int) by omega]

theorem prefixCarry_bit (W : Word) (h : Bounded W) (n : Nat) : prefixCarry W 0 n≤1 := by
  apply norm_carry_le _ _ _ (by omega)
  intro x hx
  exact h x (List.mem_of_mem_take hx)

theorem finiteLeft_bit (W : Word) (h : Bounded W) : ∀ i,finiteLeft W i≤1 := by
  intro i
  unfold finiteLeft
  split
  · exact prefixCarry_bit W h _
  · omega

theorem finiteLeft_rec (W : Word) (h : Bounded W) :
    ∀ i,finiteLeft W (i+1)=f (extend W i) (finiteLeft W i) := by
  intro i
  by_cases hi : i<0
  · rw [extend_negative W i hi,finiteLeft_negative W i hi]
    by_cases hj : i+1<0
    · rw [finiteLeft_negative W (i+1) hj]; rfl
    · have he : i+1=0 := by omega
      rw [he]
      change finiteLeft W (0:Nat)=_
      rw [finiteLeft_nat W 0 (by omega),prefixCarry_zero]
      rfl
  · have hi0 : 0≤i := by omega
    have he : ((i.toNat:Nat):Int)=i := by omega
    by_cases hn : i.toNat<W.length
    · have hj : i+1=((i.toNat+1:Nat):Int) := by omega
      rw [hj,←he,finiteLeft_nat _ _ (by omega),finiteLeft_nat _ _ (by omega),extend_nat]
      have hm : max i 0=i := by omega
      simpa [hm] using prefixCarry_succ W 0 i.toNat hn
    · by_cases heq : i=(W.length:Int)
      · rw [heq,finiteLeft_high _ _ (by omega),extend_high _ _ (by omega),
          finiteLeft_nat W W.length (by omega)]
        have hb:=prefixCarry_bit W h W.length
        unfold f
        omega
      · rw [finiteLeft_high _ _ (by omega),finiteLeft_high _ _ (by omega),
          extend_high _ _ (by omega)]
        rfl

def finiteProfile (W : Word) (h : Bounded W) : Profile where
  row:=extend W
  bounded:=extend_bound W h
  lo:=0
  hi:=W.length
  ordered:=by omega
  low:=0
  high:=0
  low_non9:=by decide
  high_non9:=by decide
  left_tail:=extend_negative W
  right_tail:=extend_high W

theorem finite_left (W : Word) (h : Bounded W) :
    (finiteProfile W h).left=finiteLeft W :=
  (finiteProfile W h).left_eq _ ⟨finiteLeft_bit W h,finiteLeft_rec W h⟩

theorem normalize_length (W : Word) (h : Bounded W) :
    (normalize W 0).length=W.length+(norm W 0).2 := by
  rw [normalize_eq_norm,List.length_append,norm_length]
  have hc:=norm_carry_le W 0 h (by omega)
  unfold carryWord
  split <;> simp_all <;> omega

end PaperIsolatedInterfaces

#print axioms PaperIsolatedInterfaces.extend_pair
#print axioms PaperIsolatedInterfaces.finite_left
#print axioms PaperIsolatedInterfaces.normalize_length
