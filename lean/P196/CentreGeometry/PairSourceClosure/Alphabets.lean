import P196.BulkCarryArithmetic.LinearCharges.Congruence

/-! The two exact outer alphabets in Agent3PairSourceClosure. Their
parameters are the correlated midpoint digit and binary carries within
one pair. Membership here does not assert an ordinary orbit realization. -/

namespace PaperPairSourceClosure

open PaperBulkLinearCharges

def high (d : Int) : Int := if 5≤d then 1 else 0
def evenSource (d u : Int) : Int := 2*d+u-10*high d
def oddSource (k v : Int) : Int := -40*k-18*high k-9*v

def evenAlphabet : List Int := (List.range 10).map (fun k : Nat=>(k:Int))
def oddAlphabet : List Int :=
  (List.range 10).flatMap (fun k : Nat=>[oddSource k 0%99,oddSource k 1%99])

theorem even_source_bounds (d u : Int) (hd : 0≤d ∧ d<10) (hu : u=0 ∨ u=1) :
    0≤evenSource d u ∧ evenSource d u<10 := by
  unfold evenSource high
  split <;> omega

theorem even_alphabet_iff (z : Int) : z∈evenAlphabet ↔ 0≤z ∧ z<10 := by
  constructor
  · intro hz
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hz
    have h:=List.mem_range.mp hj
    omega
  · intro hz
    exact List.mem_map.mpr ⟨z.toNat,List.mem_range.mpr (by omega),by omega⟩

theorem even_alphabet_parameters (z : Int) :
    z∈evenAlphabet ↔ ∃ d u,0≤d ∧ d<10 ∧ (u=0 ∨ u=1) ∧ evenSource d u=z := by
  constructor
  · intro hz
    have hb:=(even_alphabet_iff z).mp hz
    refine ⟨z/2,z%2,by omega,by omega,by omega,?_⟩
    have h : ¬5≤z/2 := by omega
    simp only [evenSource,high,h,if_false,Int.mul_zero,Int.sub_zero]
    omega
  · rintro ⟨d,u,hd0,hd1,hu,rfl⟩
    exact (even_alphabet_iff _).mpr (even_source_bounds d u ⟨hd0,hd1⟩ hu)

theorem odd_alphabet_parameters (z : Int) :
    z∈oddAlphabet ↔ ∃ k v,0≤k ∧ k<10 ∧ (v=0 ∨ v=1) ∧ oddSource k v%99=z := by
  constructor
  · intro hz
    obtain ⟨j,hj,hz⟩:=List.mem_flatMap.mp hz
    have hb:=List.mem_range.mp hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with hz|hz
    · exact ⟨j,0,by omega,by omega,Or.inl rfl,hz.symm⟩
    · exact ⟨j,1,by omega,by omega,Or.inr rfl,hz.symm⟩
  · rintro ⟨k,v,hk0,hk1,hv,hz⟩
    apply List.mem_flatMap.mpr
    refine ⟨k.toNat,List.mem_range.mpr (by omega),?_⟩
    have he : (k.toNat:Int)=k := by omega
    rw [he]
    rcases hv with rfl|rfl <;> simp [←hz]

theorem alphabet_counts :
    evenAlphabet.Nodup ∧ evenAlphabet.length=10 ∧
    oddAlphabet.Nodup ∧ oddAlphabet.length=20 := by
  decide +kernel

theorem alphabet_bounds (even : Bool) (z : Int)
    (hz : z∈if even then evenAlphabet else oddAlphabet) : 0≤z ∧ z<99 := by
  cases even
  · obtain ⟨k,v,_,_,_,rfl⟩:=(odd_alphabet_parameters z).mp hz
    exact ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩
  · have hh:=(even_alphabet_iff z).mp hz
    omega

theorem alphabet_covers_mod9 (even : Bool) :
    ∀ r : Int,0≤r → r<9 → ∃ z,z∈(if even then evenAlphabet else oddAlphabet) ∧ z%9=r := by
  have data : ∀ e : Bool,∀ r : Nat,r<9 →
      ∃ z,z∈(if e then evenAlphabet else oddAlphabet) ∧ z%9=(r:Int) := by
    decide +kernel
  intro r hr0 hr1
  simpa only [show (r.toNat:Int)=r by omega] using data even r.toNat (by omega)

theorem odd_alphabet_covers_mod11 :
    ∀ r : Int,0≤r → r<11 → ∃ z,z∈oddAlphabet ∧ z%11=r := by
  have data : ∀ r : Nat,r<11 → ∃ z,z∈oddAlphabet ∧ z%11=(r:Int) := by
    decide +kernel
  intro r hr0 hr1
  simpa only [show (r.toNat:Int)=r by omega] using data r.toNat (by omega)

theorem even_alphabet_mod11 (z : Int) :
    (∃ v,v∈evenAlphabet ∧ Cong 11 z v) ↔ z%11≠10 := by
  constructor
  · rintro ⟨v,hv,hz⟩
    have hb:=(even_alphabet_iff v).mp hv
    have hh:=(cong_iff_emod 11 z v).mp hz
    omega
  · intro hz
    have h0:=Int.emod_nonneg z (by decide : (11:Int)≠0)
    have h1:=Int.emod_lt_of_pos z (by decide : (0:Int)<11)
    exact ⟨z%11,(even_alphabet_iff _).mpr (by omega),(cong_mod 11 z).symm⟩

end PaperPairSourceClosure
