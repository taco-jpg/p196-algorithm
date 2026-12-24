import P196.Dynamics.RepunitQuotients.Predecessors.Actual
import P196.Dynamics.RepunitQuotients.Renewal.Source

/-! The literal doubling family supplies its actual quotient width and
four-pair complementary prefix. No outer-digit hypothesis is assumed. -/

namespace PaperX07Predecessors

open PaperX07Renewal Agent120.Neutral LatticeBand
open X07GuardBridge DecimalQuantitativeMass

private def middle (u v : Nat) : List Nat :=
  rp (digitBlock 0) u ++ digitBlock v ++ rp (digitBlock 0) u

private theorem middle_head (u v : Nat) : (middle u v).head?=some 7 := by
  cases u with
  | zero => simp [middle,rp,digitBlock]
  | succ u => simp [middle,rp,digitBlock,List.head?_append]

private theorem middle_last (u v : Nat) : (middle u v).getLast?=some 0 := by
  have hd (w : Nat) : (digitBlock w).getLast?=some 0 := by
    unfold digitBlock
    rw [List.getLast?_append,List.getLast?_append]
    rfl
  cases u with
  | zero => simpa only [middle,rp,List.nil_append,List.append_nil] using hd v
  | succ u =>
    simp only [middle,rp_succ',List.getLast?_append,hd]
    rfl

private theorem source_shape (u v : Nat) :
    sourceA u v=[7,adjustA u v,adjustB u v] ++ middle u v ++
      [2+adjustB u v,5+adjustA u v,0] := by
  simp [sourceA,aDigits,middle,List.append_assoc]

private theorem value_bound (w : List Nat) (hw : ∀ d∈w,d<10) :
    val 10 w<10^w.length := by
  have hc := comp_value w hw
  omega

theorem doubling_source_blocks (u v : Nat) :
    val 10 (sourceA u v)%10000=7007+10*adjustA u v+100*adjustB u v ∧
    val 10 (sourceA u v)/10^(sourceWidth u v-4)=
      10*(2+adjustB u v)+100*(5+adjustA u v) := by
  have ha := (adjustment_bounds u v).1
  have hb := (adjustment_bounds u v).2.1
  constructor
  · obtain ⟨tail,htail⟩ := List.head?_eq_some_iff.mp (middle_head u v)
    have hs : sourceA u v=[7,adjustA u v,adjustB u v,7] ++
        (tail ++ [2+adjustB u v,5+adjustA u v,0]) := by
      rw [source_shape,htail]
      simp
    rw [hs,val_append]
    simp only [val_cons,val_nil,Nat.mul_zero,Nat.add_zero,
      List.length_cons,List.length_nil,Nat.reduceAdd,show 10^4=10000 by decide]
    omega
  · let front := [7,adjustA u v,adjustB u v] ++
      (middle u v).take ((middle u v).length-1)
    have hm : (middle u v).take ((middle u v).length-1) ++ [0]=middle u v := by
      have he := List.take_append_getLast? (middle u v)
      simpa only [middle_last,Option.toList_some] using he
    have hs : sourceA u v=front ++ [0,2+adjustB u v,5+adjustA u v,0] := by
      rw [source_shape]
      calc
        _ = [7,adjustA u v,adjustB u v] ++
            ((middle u v).take ((middle u v).length-1) ++ [0]) ++
            [2+adjustB u v,5+adjustA u v,0] :=
          congrArg (fun w => [7,adjustA u v,adjustB u v] ++ w ++
            [2+adjustB u v,5+adjustA u v,0]) hm.symm
        _ = _ := by simp [front,List.append_assoc]
    have hl : front.length=sourceWidth u v-4 := by
      have h := sourceA_length u v
      rw [hs,List.length_append] at h
      simp only [List.length_cons,List.length_nil] at h
      omega
    have hf : ∀ d∈front,d<10 := by
      intro d hd
      apply sourceA_bounded u v d
      rw [hs]
      exact List.mem_append_left _ hd
    have hv := value_bound front hf
    rw [hs,val_append,← hl,Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt hv,Nat.zero_add]
    simp only [val_cons,val_nil,Nat.mul_zero,Nat.add_zero]
    omega

theorem doubling_source_length (u v : Nat) :
    decimalLength (quotient u v)=sourceWidth u v := by
  have hw : 14≤sourceWidth u v := by unfold sourceWidth; omega
  have hq := source_guard u v
  have hlen := guarded_digit_bounds (sourceWidth u v) (quotient u v) hq
  have hblock := (doubling_source_blocks u v).2
  have ha := (adjustment_bounds u v).1
  have hb := (adjustment_bounds u v).2.1
  have hd : 0<10^(sourceWidth u v-4) := Nat.pow_pos (by decide)
  have hA : val 10 (sourceA u v)<10^(sourceWidth u v-1) := by
    have hdiv : val 10 (sourceA u v)/10^(sourceWidth u v-4)<1000 := by omega
    have hlt := (Nat.div_lt_iff_lt_mul hd).mp hdiv
    have hp : 10^(sourceWidth u v-1)=1000*10^(sourceWidth u v-4) := by
      rw [show sourceWidth u v-1=(sourceWidth u v-4)+3 by omega,Nat.pow_add]
      simp [Nat.mul_comm]
    omega
  have hp : 10^sourceWidth u v=10*10^(sourceWidth u v-1) := by
    rw [show sourceWidth u v=(sourceWidth u v-1)+1 by omega,Nat.pow_succ]
    simp [Nat.mul_comm,show sourceWidth u v-1+1-1=sourceWidth u v-1 by omega]
  have hlo : 10^(sourceWidth u v-1)≤quotient u v := by
    unfold quotient
    rw [hp]
    omega
  by_cases he : decimalLength (quotient u v)=sourceWidth u v
  · exact he
  · have hle : decimalLength (quotient u v)≤sourceWidth u v-1 := by omega
    have he := Nat.pow_le_pow_right (by decide : 0<10) hle
    omega

theorem doubling_source_complement (u v : Nat) :
    complementOf (quotient u v)=val 10 (sourceA u v) := by
  unfold complementOf
  rw [doubling_source_length]
  have hv := source_complement_value u v
  unfold quotient
  omega

theorem doubling_source_prefix (u v : Nat) : prefixOf (quotient u v)=doubling := by
  have ha := (adjustment_bounds u v).1
  have hb := (adjustment_bounds u v).2.1
  obtain ⟨hl,hh⟩ := doubling_source_blocks u v
  unfold prefixOf outer
  rw [doubling_source_length,doubling_source_complement,hl,hh]
  have hA : adjustA u v=0 ∨ adjustA u v=1 ∨ adjustA u v=2 ∨
      adjustA u v=3 ∨ adjustA u v=4 := by omega
  have hB : adjustB u v=0 ∨ adjustB u v=1 ∨ adjustB u v=2 ∨
      adjustB u v=3 ∨ adjustB u v=4 := by omega
  rcases hA with hA | hA | hA | hA | hA <;>
    rcases hB with hB | hB | hB | hB | hB <;>
    rw [hA,hB] <;> decide +kernel

end PaperX07Predecessors

#print axioms PaperX07Predecessors.doubling_source_blocks
#print axioms PaperX07Predecessors.doubling_source_length
#print axioms PaperX07Predecessors.doubling_source_complement
#print axioms PaperX07Predecessors.doubling_source_prefix
