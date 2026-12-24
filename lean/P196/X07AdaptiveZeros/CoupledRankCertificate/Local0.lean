import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem local_row_0 : localLineCheck 0=true := by
  decide +kernel

private theorem local_row_1 : localLineCheck 1=true := by
  decide +kernel

private theorem local_row_2 : localLineCheck 2=true := by
  decide +kernel

private theorem local_row_3 : localLineCheck 3=true := by
  decide +kernel

private theorem local_row_4 : localLineCheck 4=true := by
  decide +kernel

private theorem local_row_5 : localLineCheck 5=true := by
  decide +kernel

private theorem local_row_6 : localLineCheck 6=true := by
  decide +kernel

private theorem local_row_7 : localLineCheck 7=true := by
  decide +kernel

private theorem local_row_8 : localLineCheck 8=true := by
  decide +kernel

private theorem local_row_9 : localLineCheck 9=true := by
  decide +kernel

private theorem local_row_10 : localLineCheck 10=true := by
  decide +kernel

private theorem local_row_11 : localLineCheck 11=true := by
  decide +kernel

private theorem local_row_12 : localLineCheck 12=true := by
  decide +kernel

private theorem local_row_13 : localLineCheck 13=true := by
  decide +kernel

private theorem local_row_14 : localLineCheck 14=true := by
  decide +kernel

private theorem local_row_15 : localLineCheck 15=true := by
  decide +kernel

private theorem local_row_16 : localLineCheck 16=true := by
  decide +kernel

private theorem local_row_17 : localLineCheck 17=true := by
  decide +kernel

private theorem local_row_18 : localLineCheck 18=true := by
  decide +kernel

private theorem local_row_19 : localLineCheck 19=true := by
  decide +kernel

private theorem local_row_20 : localLineCheck 20=true := by
  decide +kernel

private theorem local_row_21 : localLineCheck 21=true := by
  decide +kernel

private theorem local_row_22 : localLineCheck 22=true := by
  decide +kernel

private theorem local_row_23 : localLineCheck 23=true := by
  decide +kernel

private theorem local_row_24 : localLineCheck 24=true := by
  decide +kernel

private theorem local_row_25 : localLineCheck 25=true := by
  decide +kernel

private theorem local_row_26 : localLineCheck 26=true := by
  decide +kernel

private theorem local_row_27 : localLineCheck 27=true := by
  decide +kernel

private theorem local_row_28 : localLineCheck 28=true := by
  decide +kernel

private theorem local_row_29 : localLineCheck 29=true := by
  decide +kernel

private theorem local_row_30 : localLineCheck 30=true := by
  decide +kernel

private theorem local_row_31 : localLineCheck 31=true := by
  decide +kernel

private theorem local_row_32 : localLineCheck 32=true := by
  decide +kernel

private theorem local_row_33 : localLineCheck 33=true := by
  decide +kernel

private theorem local_row_34 : localLineCheck 34=true := by
  decide +kernel

private theorem local_row_35 : localLineCheck 35=true := by
  decide +kernel

private theorem local_row_36 : localLineCheck 36=true := by
  decide +kernel

private theorem local_row_37 : localLineCheck 37=true := by
  decide +kernel

private theorem local_row_38 : localLineCheck 38=true := by
  decide +kernel

private theorem local_row_39 : localLineCheck 39=true := by
  decide +kernel

private theorem local_row_40 : localLineCheck 40=true := by
  decide +kernel

private theorem local_row_41 : localLineCheck 41=true := by
  decide +kernel

private theorem local_row_42 : localLineCheck 42=true := by
  decide +kernel

private theorem local_row_43 : localLineCheck 43=true := by
  decide +kernel

private theorem local_row_44 : localLineCheck 44=true := by
  decide +kernel

private theorem local_row_45 : localLineCheck 45=true := by
  decide +kernel

private theorem local_row_46 : localLineCheck 46=true := by
  decide +kernel

private theorem local_row_47 : localLineCheck 47=true := by
  decide +kernel

theorem local_slice_0 : ∀ i : Nat, 0≤i → i<48 →
    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by
  have hh : ∀ j∈List.range 48, localLineCheck (0+j)=true := by
    intro j hi
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_row_0
    · exact local_row_1
    · exact local_row_2
    · exact local_row_3
    · exact local_row_4
    · exact local_row_5
    · exact local_row_6
    · exact local_row_7
    · exact local_row_8
    · exact local_row_9
    · exact local_row_10
    · exact local_row_11
    · exact local_row_12
    · exact local_row_13
    · exact local_row_14
    · exact local_row_15
    · exact local_row_16
    · exact local_row_17
    · exact local_row_18
    · exact local_row_19
    · exact local_row_20
    · exact local_row_21
    · exact local_row_22
    · exact local_row_23
    · exact local_row_24
    · exact local_row_25
    · exact local_row_26
    · exact local_row_27
    · exact local_row_28
    · exact local_row_29
    · exact local_row_30
    · exact local_row_31
    · exact local_row_32
    · exact local_row_33
    · exact local_row_34
    · exact local_row_35
    · exact local_row_36
    · exact local_row_37
    · exact local_row_38
    · exact local_row_39
    · exact local_row_40
    · exact local_row_41
    · exact local_row_42
    · exact local_row_43
    · exact local_row_44
    · exact local_row_45
    · exact local_row_46
    · exact local_row_47
  intro i hlo hhi
  refine SevenColumn.Certificate.checked_range
    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)
    0 48 ?_ i hlo hhi
  intro k b v hb hv
  exact local_line_sound (0+k.val)
    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)

#print axioms local_slice_0
end X07AdaptiveZeros.CoupledRank
