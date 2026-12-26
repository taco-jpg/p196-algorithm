import Std

/-! Exact alternating coefficient intervals and their complete mod101
residue sets. Every point in the interval has an actual bounded-word
witness of the prescribed length, including length zero. -/

namespace PaperPhysical101

def altSum : List Nat→Int
  | [] => 0
  | a::w => (a:Int)-altSum w

def Coefficients (w : List Nat) : Prop := ∀ a,a∈w → a≤18

def lower (n : Nat) : Int := -18*((n/2:Nat):Int)

def scalarResidues (n : Nat) : List Int :=
  (List.range (min 101 (18*n+1))).map (fun j : Nat=>(lower n+(j:Int))%101)

theorem lower_succ (n : Nat) : lower (n+1)= -lower n-18*(n:Int) := by
  unfold lower
  omega

theorem upper_succ (n : Nat) : lower (n+1)+18*((n+1:Nat):Int)=18-lower n := by
  rw [lower_succ]
  simp only [Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one]
  omega

theorem altSum_bounds (w : List Nat) (h : Coefficients w) :
    lower w.length≤altSum w ∧ altSum w≤lower w.length+18*(w.length:Int) := by
  induction w with
  | nil => decide
  | cons a w ih =>
    have ha:=h a (by simp)
    have ht:=ih (fun b hb=>h b (List.mem_cons_of_mem a hb))
    change lower (w.length+1)≤(a:Int)-altSum w ∧
      (a:Int)-altSum w≤lower (w.length+1)+18*((w.length+1:Nat):Int)
    rw [upper_succ,lower_succ]
    omega

theorem realize_interval (n : Nat) (z : Int)
    (hz : lower n≤z ∧ z≤lower n+18*(n:Int)) :
    ∃ w,w.length=n ∧ Coefficients w ∧ altSum w=z := by
  induction n generalizing z with
  | zero =>
    have he : z=0 := by unfold lower at hz; omega
    subst z
    exact ⟨[],rfl,by intro a h; contradiction,rfl⟩
  | succ n ih =>
    have hlo : -lower n-18*(n:Int)≤z := by rw [←lower_succ]; exact hz.1
    have hhi : z≤18-lower n := by rw [←upper_succ]; exact hz.2
    by_cases hcase : z≤ -lower n
    · obtain ⟨w,hlen,hcoeff,hvalue⟩:=ih (-z) ⟨by omega,by omega⟩
      refine ⟨0::w,by simp only [List.length_cons,hlen],?_,?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · omega
        · exact hcoeff a ha
      · simp only [altSum,Int.natCast_zero,hvalue,Int.zero_sub,Int.neg_neg]
    · let a : Nat := (z+lower n).toNat
      have ha : (a:Int)=z+lower n := by dsimp only [a]; omega
      have ha18 : a≤18 := by omega
      obtain ⟨w,hlen,hcoeff,hvalue⟩:=ih (lower n) ⟨Int.le_refl _,by omega⟩
      refine ⟨a::w,by simp only [List.length_cons,hlen],?_,?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl|hb
        · exact ha18
        · exact hcoeff b hb
      · simp only [altSum,hvalue]
        omega

theorem integer_interval_iff (n : Nat) (z : Int) :
    (∃ w,w.length=n ∧ Coefficients w ∧ altSum w=z) ↔
      lower n≤z ∧ z≤lower n+18*(n:Int) := by
  constructor
  · rintro ⟨w,hlen,hcoeff,hvalue⟩
    simpa only [hlen,hvalue] using altSum_bounds w hcoeff
  · exact realize_interval n z

theorem consecutive_residues_injective (l : Int) (i j : Nat)
    (hi : i<101) (hj : j<101) (h : (l+(i:Int))%101=(l+(j:Int))%101) : i=j := by
  omega

theorem scalarResidues_nodup (n : Nat) : (scalarResidues n).Nodup := by
  unfold scalarResidues
  apply List.pairwise_map.mpr
  apply (List.nodup_range (n:=min 101 (18*n+1))).imp_of_mem
  intro i j hi hj hne heq
  have hi' := List.mem_range.mp hi
  have hj' := List.mem_range.mp hj
  exact hne (consecutive_residues_injective (lower n) i j (by omega) (by omega) heq)

theorem scalarResidues_length (n : Nat) : (scalarResidues n).length=min 101 (18*n+1) := by
  simp only [scalarResidues,List.length_map,List.length_range]

theorem mem_scalarResidues (n : Nat) (z : Int) :
    z∈scalarResidues n ↔ ∃ w,w.length=n ∧ Coefficients w ∧ altSum w%101=z := by
  constructor
  · intro hz
    obtain ⟨j,hj,hvalue⟩:=List.mem_map.mp hz
    have hj' := List.mem_range.mp hj
    obtain ⟨w,hlen,hcoeff,hs⟩:=realize_interval n (lower n+(j:Int)) ⟨by omega,by omega⟩
    exact ⟨w,hlen,hcoeff,by rw [hs]; exact hvalue⟩
  · rintro ⟨w,hlen,hcoeff,hvalue⟩
    have hb := altSum_bounds w hcoeff
    rw [hlen] at hb
    let d : Nat := (altSum w-lower n).toNat
    let j : Nat := d%101
    have hd : (d:Int)=altSum w-lower n := by dsimp only [d]; omega
    have hd' : d≤18*n := by omega
    have hj : j<min 101 (18*n+1) := by
      have hlt := Nat.mod_lt d (by decide : 0<101)
      have hle := Nat.mod_le d 101
      dsimp only [j]
      omega
    have hjvalue : (lower n+(j:Int))%101=z := by
      dsimp only [j]
      omega
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr hj,hjvalue⟩

theorem scalarResidues_exact (n : Nat) :
    (scalarResidues n).Nodup ∧ (scalarResidues n).length=min 101 (18*n+1) ∧
    ∀ z,z∈scalarResidues n ↔ ∃ w,w.length=n ∧ Coefficients w ∧ altSum w%101=z :=
  ⟨scalarResidues_nodup n,scalarResidues_length n,mem_scalarResidues n⟩

theorem all_scalar_residues (n : Nat) (hn : 6≤n) (z : Int) (hz : 0≤z ∧ z<101) :
    ∃ w,w.length=n ∧ Coefficients w ∧ altSum w%101=z := by
  apply (mem_scalarResidues n z).mp
  let j : Nat := ((z-lower n)%101).toNat
  have hmod0 : 0≤(z-lower n)%101 := Int.emod_nonneg _ (by decide)
  have hmod1 : (z-lower n)%101<101 := Int.emod_lt_of_pos _ (by decide)
  have hj : (j:Int)=(z-lower n)%101 := by dsimp only [j]; omega
  have hbound : j<min 101 (18*n+1) := by omega
  have hvalue : (lower n+(j:Int))%101=z := by omega
  exact List.mem_map.mpr ⟨j,List.mem_range.mpr hbound,hvalue⟩

end PaperPhysical101

#print axioms PaperPhysical101.altSum_bounds
#print axioms PaperPhysical101.realize_interval
#print axioms PaperPhysical101.integer_interval_iff
#print axioms PaperPhysical101.scalarResidues_nodup
#print axioms PaperPhysical101.scalarResidues_length
#print axioms PaperPhysical101.mem_scalarResidues
#print axioms PaperPhysical101.scalarResidues_exact
#print axioms PaperPhysical101.all_scalar_residues
