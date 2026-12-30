import P196.MovingWallRegeneration.CoefficientNineRefill.Gate

/-! The single entry parameter selected by the mirror phase2/phase4 carries.
These are the existing opposed-inlet cap transforms, not a whole trajectory. -/
namespace V3NineRefill
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail V3NeutralChannel
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem mirror_entry_selected (t a : Nat) (ht : t%6=0) (ha : a≤7)
    (h2 : highCarry (t+2) [2*a,2*a+4,9,2,9,10]=1)
    (h4 : highCarry (t+4)
      (capNext (t+3) (capNext (t+2) [2*a,2*a+4,9,2,9,10]))=1) : a=7 := by
  have hp2 := nine_entry_phase2_high t a ht ha
  have ha5 : 5≤a := by
    by_cases h : a≤4
    · rw [if_pos h] at hp2
      omega
    · omega
  have hp4 := nine_entry_mirror_phase4_high t a ht ha5 ha
  by_cases h : a=7
  · exact h
  · rw [if_neg h] at hp4
    omega

def nineMirrorCap : Nat → List Nat
  | 0 => nineEntrySource 7
  | n+1 => capNext n (nineMirrorCap n)

theorem mirror_entry_cap_rows :
    nineMirrorCap 2=[14,18,9,2,9,10] ∧
    nineMirrorCap 4=[10,8,18,5,5,1] ∧
    nineMirrorCap 8=[5,5,11,14,4,10] ∧
    nineMirrorCap 11=[1,3,7,11,14,10] := by decide +kernel

theorem mirror_entry_cap_first_eleven_ports :
    ∀ i : Fin 11, capPort i.val (nineMirrorCap i.val)=V (i.val+1) := by decide +kernel

theorem mirror_entry_cap_bounded :
    ∀ i : Fin 12, ∀ v ∈ nineMirrorCap i.val, v≤18 := by
  have h : ∀ i : Fin 12, (nineMirrorCap i.val).all (fun v => decide (v≤18))=true := by
    decide +kernel
  intro i v hv
  exact of_decide_eq_true (List.all_eq_true.mp (h i) v hv)

theorem mirror_entry_phase11_no_splice (D K : List Nat)
    (hJ : ∀ v ∈ D++nineMirrorCap 11, v≤18) :
    mwNextJ 10 (B 11) (U 11) (D++nineMirrorCap 11) (V 11) (C 11) ≠
      U 12 ++ (K++V 12) := by
  have hr := mirror_entry_cap_rows.2.2.2
  have hshape : D++nineMirrorCap 11=(D++[1,3,7,11,14])++[10] := by simp [hr]
  intro h
  rw [hshape] at h
  have hb : ∀ v ∈ (D++[1,3,7,11,14])++[10], v≤18 := by simpa only [←hshape] using hJ
  have hc := tail_constraint 11 (D++[1,3,7,11,14]) K 10 hb h
  simp [tailAllowed] at hc
  omega

#print axioms mirror_entry_selected
#print axioms mirror_entry_cap_rows
#print axioms mirror_entry_cap_first_eleven_ports
#print axioms mirror_entry_cap_bounded
#print axioms mirror_entry_phase11_no_splice
end V3NineRefill
