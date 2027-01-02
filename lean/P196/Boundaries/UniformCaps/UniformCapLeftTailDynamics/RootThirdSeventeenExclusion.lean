import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.Phase227MovingThird
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.OpeningThirdLists
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.DomainCertificate

/-! A root third coefficient17 is incompatible with the actual closing
edge and its immediately preceding edge. Only the existing phase226 last
domain is used. The moving extraction explicitly permits free width3,
so no nonexistent fourth cell is substituted at the minimal boundary. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open OpeningThirdInternal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem closing_pair62_forces_last_twelve (w z x k : Nat)
    (h : TwoTailStep false true 10 z x w k 6 2) :
    x=12 ∧ (z+(w+k)/10)/10=1 := by
  dsimp only [TwoTailStep] at h
  rcases h with ⟨_,hz,hx,hw,hk,_,_,hlast,_,hpen⟩
  let a := (w+k)/10
  let b := (z+a)/10
  let e := (x+b)/10
  have ha : a≤1 := by dsimp [a]; omega
  have hb : b≤1 := by dsimp [b]; omega
  have he : e≤1 := by dsimp [e]; omega
  change 2=(10+e)%10+1 at hlast
  change 6=(x+b)%10+(x+1)%10 at hpen
  have he1 : e=1 := by omega
  have hxc : x=12 ∧ b=1 :=
    nonnine_cell_unique x 12 1 b 1
      hx (by decide) (by decide) hb (by decide)
      (by change e=1; exact he1) (by omega) (by omega)
  exact ⟨hxc.1,hxc.2⟩

private theorem phase226_z_candidates (z a : Nat)
    (hz : z≤18) (ha : a≤1)
    (he : (z+a)/10+z%10=7 ∨ (z+a)/10+(z+1)%10=8) :
    z=7 ∨ z=16 := by
  rcases he with h5 | h14
  · by_cases hsmall : z<10
    · have hm : z%10=z := Nat.mod_eq_of_lt hsmall
      rw [hm] at h5
      have hz7 : z≤7 := by omega
      have hc : (z+a)/10=0 := by omega
      left
      omega
    · have hz10 : 10≤z := by omega
      have hc : (z+a)/10=1 := by omega
      have hm : z%10=z-10 := by omega
      rw [hc,hm] at h5
      right
      omega
  · by_cases hsmall : z<9
    · have hc : (z+a)/10=0 := by omega
      have hm : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
      rw [hc,hm] at h14
      left
      omega
    · by_cases hz9 : z=9
      · subst z
        have hc : (9+a)/10≤1 := by omega
        change (9+a)/10+0=8 at h14
        omega
      · have hz10 : 10≤z := by omega
        have hc : (z+a)/10=1 := by omega
        have hm : (z+1)%10=z-9 := by omega
        rw [hc,hm] at h14
        right
        omega

private theorem phase226_penultimate_bound (w k z x z' : Nat)
    (h : TwoTailStep true false 14 z x w k z' 12)
    (hdom : x=5 ∨ x=14) : z'≤17 := by
  dsimp only [TwoTailStep] at h
  rcases h with ⟨_,hz,hx,hw,hk,_,_,_,hlast,hpen⟩
  let a := (w+k)/10
  let b := (z+a)/10
  have ha : a≤1 := by dsimp [a]; omega
  have hb : b≤1 := by dsimp [b]; omega
  have hlast' := hlast rfl
  change 12=(x+b)%10+(z+(x+1)/10)%10 at hlast'
  change z'=(z+a)%10+(w+(z+(x+1)/10)/10)%10 at hpen
  have hzcase : z=7 ∨ z=16 := by
    apply phase226_z_candidates z a hz ha
    rcases hdom with rfl|rfl
    · change 12=(5+b)%10+z%10 at hlast'
      have hm : (5+b)%10=5+b := Nat.mod_eq_of_lt (by omega)
      rw [hm] at hlast'
      left
      change b+z%10=7
      omega
    · change 12=(14+b)%10+(z+1)%10 at hlast'
      have hm : (14+b)%10=4+b := by omega
      rw [hm] at hlast'
      right
      change b+(z+1)%10=8
      omega
  have hcarry : (x+1)/10≤1 := by omega
  rcases hzcase with rfl|rfl
  · have hh : (7+(x+1)/10)/10=0 := by omega
    have hm : (7+a)%10=7+a := Nat.mod_eq_of_lt (by omega)
    rw [hh,Nat.add_zero,hm] at hpen
    have hwmod : w%10<10 := Nat.mod_lt _ (by decide)
    omega
  · have hh : (16+(x+1)/10)/10=1 := by omega
    have hm : (16+a)%10=6+a := by omega
    rw [hh,hm] at hpen
    have hwmod : (w+1)%10<10 := Nat.mod_lt _ (by decide)
    omega

/-- Every actual root ending[17,6,2] is excluded. The displayed suffix
itself supplies width>=3; the empty-prefix case is retained throughout. -/
theorem returning_left_no_third_seventeen (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (P : List Nat) :
    Q 0≠P++[17,6,2] := by
  intro hroot
  have hwidth : 3≤(Q 0).length := by
    rw [hroot]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  let k227 := exitCarry (prefix3 (Q 227)) (tableFrame 75).lowIn
  have hp227 := returning_left_two_tail 0 Q h hwidth 227 (by decide)
  change TwoTailStep false true 10
    (tail1 (Q 227)) (tail0 (Q 227)) (tail2 (Q 227)) k227
    (tail1 (Q 0)) (tail0 (Q 0)) at hp227
  have ht0 := opening_append_tails P 17 6 2
  rw [hroot,ht0.2.2.1,ht0.2.2.2] at hp227
  have hclose := closing_pair62_forces_last_twelve
    (tail2 (Q 227)) (tail1 (Q 227)) (tail0 (Q 227)) k227 hp227
  have hp226 := returning_left_two_tail 0 Q h hwidth 226 (by decide)
  change TwoTailStep true false 14
    (tail1 (Q 226)) (tail0 (Q 226)) (tail2 (Q 226))
    (exitCarry (prefix3 (Q 226)) (tableFrame 74).lowIn)
    (tail1 (Q 227)) (tail0 (Q 227)) at hp226
  rw [hclose.1] at hp226
  have hD := UniformCapLeftTailDomains.returning_left_domain
    ⟨0,by decide⟩ Q h ⟨226,by decide⟩
  have hd : UniformCapLeftTailDomains.admissibleLast 0 226=[5,14] := by
    decide +kernel
  change tail0 (Q 226)∈UniformCapLeftTailDomains.admissibleLast 0 226 at hD
  rw [hd] at hD
  have hdom : tail0 (Q 226)=5 ∨ tail0 (Q 226)=14 := by
    simpa only [List.mem_cons,List.mem_singleton,List.mem_nil_iff,or_false] using hD
  have hpenB : tail1 (Q 227)≤17 := phase226_penultimate_bound
    (tail2 (Q 226))
    (exitCarry (prefix3 (Q 226)) (tableFrame 74).lowIn)
    (tail1 (Q 226)) (tail0 (Q 226)) (tail1 (Q 227)) hp226 hdom
  have hw227 : 3≤(Q 227).length := by
    rw [returning_left_constant_width 0 Q h 227 (by decide)]
    exact hwidth
  have hsplit := opening_split_three (Q 227) hw227
  have hc227 := h 227 (by decide)
  change Accept (leftFrame (tableFrame 75) 1 1 2)
    (Q 227++[10,10]) (Q 0++[2,2]) at hc227
  rw [hsplit,hroot] at hc227
  have hthird := phase227_moving_third_tail (prefix3 (Q 227)) P
    (tail2 (Q 227)) (tail1 (Q 227)) (tail0 (Q 227)) 17 6 2
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hc227)
  change 17=(tail1 (Q 227)+(tail2 (Q 227)+k227)/10)%10+
    (tail1 (Q 227)+(tail0 (Q 227)+1)/10)%10 at hthird
  rw [hclose.1] at hthird
  change 17=(tail1 (Q 227)+(tail2 (Q 227)+k227)/10)%10+
    (tail1 (Q 227)+1)%10 at hthird
  have hbnds := hp227
  dsimp only [TwoTailStep] at hbnds
  rcases hbnds with ⟨_,hzB,_,hwB,hkB,_,_,_,_,_⟩
  have ha : (tail2 (Q 227)+k227)/10≤1 := by omega
  have hsource : tail1 (Q 227)=18 ∧ (tail2 (Q 227)+k227)/10=0 :=
    nonnine_cell_unique (tail1 (Q 227)) 18 1
      ((tail2 (Q 227)+k227)/10) 0
      hzB (by decide) (by decide) ha (by decide)
      (by simpa only using hclose.2) (by omega) (by omega)
  omega

theorem checked_left_no_third_seventeen (rows : List (List Nat))
    (h : leftRowsB 0 rows=true) (P : List Nat) :
    rowFn rows 0≠P++[17,6,2] := by
  exact returning_left_no_third_seventeen (rowFn rows)
    (returning_left_of_checked 0 rows h) P

#print axioms closing_pair62_forces_last_twelve
#print axioms phase226_penultimate_bound
#print axioms returning_left_no_third_seventeen
#print axioms checked_left_no_third_seventeen
end UniformCapLeftTailDynamics
