import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem local_row_960 : localLineCheck 960=true := by
  decide +kernel

private theorem local_row_961 : localLineCheck 961=true := by
  decide +kernel

private theorem local_row_962 : localLineCheck 962=true := by
  decide +kernel

private theorem local_row_963 : localLineCheck 963=true := by
  decide +kernel

private theorem local_row_964 : localLineCheck 964=true := by
  decide +kernel

private theorem local_row_965 : localLineCheck 965=true := by
  decide +kernel

private theorem local_row_966 : localLineCheck 966=true := by
  decide +kernel

private theorem local_row_967 : localLineCheck 967=true := by
  decide +kernel

private theorem local_row_968 : localLineCheck 968=true := by
  decide +kernel

private theorem local_row_969 : localLineCheck 969=true := by
  decide +kernel

private theorem local_row_970 : localLineCheck 970=true := by
  decide +kernel

private theorem local_row_971 : localLineCheck 971=true := by
  decide +kernel

private theorem local_row_972 : localLineCheck 972=true := by
  decide +kernel

private theorem local_row_973 : localLineCheck 973=true := by
  decide +kernel

private theorem local_row_974 : localLineCheck 974=true := by
  decide +kernel

private theorem local_row_975 : localLineCheck 975=true := by
  decide +kernel

private theorem local_row_976 : localLineCheck 976=true := by
  decide +kernel

private theorem local_row_977 : localLineCheck 977=true := by
  decide +kernel

private theorem local_row_978 : localLineCheck 978=true := by
  decide +kernel

private theorem local_row_979 : localLineCheck 979=true := by
  decide +kernel

private theorem local_row_980 : localLineCheck 980=true := by
  decide +kernel

private theorem local_row_981 : localLineCheck 981=true := by
  decide +kernel

private theorem local_row_982 : localLineCheck 982=true := by
  decide +kernel

private theorem local_row_983 : localLineCheck 983=true := by
  decide +kernel

private theorem local_row_984 : localLineCheck 984=true := by
  decide +kernel

private theorem local_row_985 : localLineCheck 985=true := by
  decide +kernel

private theorem local_row_986 : localLineCheck 986=true := by
  decide +kernel

private theorem local_row_987 : localLineCheck 987=true := by
  decide +kernel

private theorem local_row_988 : localLineCheck 988=true := by
  decide +kernel

private theorem local_row_989 : localLineCheck 989=true := by
  decide +kernel

private theorem local_row_990 : localLineCheck 990=true := by
  decide +kernel

private theorem local_row_991 : localLineCheck 991=true := by
  decide +kernel

private theorem local_row_992 : localLineCheck 992=true := by
  decide +kernel

private theorem local_row_993 : localLineCheck 993=true := by
  decide +kernel

private theorem local_row_994 : localLineCheck 994=true := by
  decide +kernel

private theorem local_row_995 : localLineCheck 995=true := by
  decide +kernel

private theorem local_row_996 : localLineCheck 996=true := by
  decide +kernel

private theorem local_row_997 : localLineCheck 997=true := by
  decide +kernel

private theorem local_row_998 : localLineCheck 998=true := by
  decide +kernel

private theorem local_row_999 : localLineCheck 999=true := by
  decide +kernel

private theorem local_row_1000 : localLineCheck 1000=true := by
  decide +kernel

private theorem local_row_1001 : localLineCheck 1001=true := by
  decide +kernel

private theorem local_row_1002 : localLineCheck 1002=true := by
  decide +kernel

private theorem local_row_1003 : localLineCheck 1003=true := by
  decide +kernel

private theorem local_row_1004 : localLineCheck 1004=true := by
  decide +kernel

private theorem local_row_1005 : localLineCheck 1005=true := by
  decide +kernel

private theorem local_row_1006 : localLineCheck 1006=true := by
  decide +kernel

private theorem local_row_1007 : localLineCheck 1007=true := by
  decide +kernel

theorem local_slice_20 : ∀ i : Nat, 960≤i → i<1008 →
    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by
  have hh : ∀ j∈List.range 48, localLineCheck (960+j)=true := by
    intro j hi
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_row_960
    · exact local_row_961
    · exact local_row_962
    · exact local_row_963
    · exact local_row_964
    · exact local_row_965
    · exact local_row_966
    · exact local_row_967
    · exact local_row_968
    · exact local_row_969
    · exact local_row_970
    · exact local_row_971
    · exact local_row_972
    · exact local_row_973
    · exact local_row_974
    · exact local_row_975
    · exact local_row_976
    · exact local_row_977
    · exact local_row_978
    · exact local_row_979
    · exact local_row_980
    · exact local_row_981
    · exact local_row_982
    · exact local_row_983
    · exact local_row_984
    · exact local_row_985
    · exact local_row_986
    · exact local_row_987
    · exact local_row_988
    · exact local_row_989
    · exact local_row_990
    · exact local_row_991
    · exact local_row_992
    · exact local_row_993
    · exact local_row_994
    · exact local_row_995
    · exact local_row_996
    · exact local_row_997
    · exact local_row_998
    · exact local_row_999
    · exact local_row_1000
    · exact local_row_1001
    · exact local_row_1002
    · exact local_row_1003
    · exact local_row_1004
    · exact local_row_1005
    · exact local_row_1006
    · exact local_row_1007
  intro i hlo hhi
  refine SevenColumn.Certificate.checked_range
    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)
    960 48 ?_ i hlo hhi
  intro k b v hb hv
  exact local_line_sound (960+k.val)
    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)

#print axioms local_slice_20
end X07AdaptiveZeros.CoupledRank
