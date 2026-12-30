import P196.ReturnGuardCertificates.SealFamilies.Insertion

/-! Literal phases extracted from the current REPORT_203 tables. -/

namespace PaperSealFamilies

set_option maxRecDepth 4096

def phase11 (i : Fin 6) : Phase := match i.val with
  | 0 => ofMS "1246277" 10 "A170352495681825A5026571A506181864A5143171" 0 "0872542"
  | 1 => ofMS "3698A48" 0 "0883768431399986541A1092545899A41337673890" 10 "8498963"
  | 2 => ofMS "7286895" 10 "1757424762898860994812839A1688872685237661" 0 "5996816"
  | 3 => ofMS "1246277" 10 "A331374A51557661297853458882266745249484123" 0 "0872542"
  | 4 => ofMS "3698A48" 0 "2546113376A23184075296A356A3923196843105462" 10 "8498963"
  | _ => ofMS "7286895" 10 "509012685283646802A6928602A8636492476220905" 0 "5996816"

theorem legal11 : ∀ i : Fin 6,Legal 11 (phase11 i) := by decide

theorem edges11 : ∀ i : Fin 6,
    EdgeOK 11 (phase11 i) (phase11 ⟨(i.val+1)%6,Nat.mod_lt _ (by decide)⟩)
      (decide (i.val+1=6)) := by decide

def witness11 (i : Fin 6) : Nat := ([0, 4, 0, 0, 4, 0][i.val]?).getD 0

theorem witnesses11 : ∀ i : Fin 6,
    witness11 i<(phase11 i).L.length ∧
      (phase11 i).L[witness11 i]?≠(phase11 i).R.reverse[witness11 i]? := by decide

def phase17 (i : Fin 6) : Phase := match i.val with
  | 0 => ofMS "10023AB83E3B983CFGEC556G4G010" 0 "0FGCG10FG505GF020CGF" 16 "GG11G4F655DDGGB299B3D38BB320G"
  | 1 => ofMS "10025F52C00F41AFCFDB0AC544020" 16 "GGFBD11GF4565EF21DCEG" 0 "0021444BB1BDFBEB23F0GC34E5210"
  | 2 => ofMS "1128328FB0G16D8ABC7CC4G985221" 0 "GEB7E40E3AAB4DG3F8BEF" 16 "02258A04BD8CBA7C71F1BE9327211"
  | 3 => ofMS "224F561D52E2E8G467G96902GA442" 0 "FC5GC80A85448AG8CG6CE" 16 "144B02G978G863G8D3E26D055F422"
  | 4 => ofMS "449DAB29B5B6B0F7CGG0E1G504884" 0 "D7CG8003G98A04008FC8C" 16 "3894G501E1FFC8G0A6B4C91BBD844"
  | _ => ofMS "891A55426A5D41EG8FE2B2GAG90G8" 0 "8G8EG0080302G7010F7G8" 16 "8008GAG3B2FF7GE14D5A71465A088"

theorem legal17 : ∀ i : Fin 6,Legal 17 (phase17 i) := by decide

theorem edges17 : ∀ i : Fin 6,
    EdgeOK 17 (phase17 i) (phase17 ⟨(i.val+1)%6,Nat.mod_lt _ (by decide)⟩)
      (decide (i.val+1=6)) := by decide

def witness17 (i : Fin 6) : Nat := ([0, 0, 3, 5, 2, 1][i.val]?).getD 0

theorem witnesses17 : ∀ i : Fin 6,
    witness17 i<(phase17 i).L.length ∧
      (phase17 i).L[witness17 i]?≠(phase17 i).R.reverse[witness17 i]? := by decide

def phase26 (i : Fin 4) : Phase := match i.val with
  | 0 => ofMS "1N5ELA6C" 25 "P6E7" 0 "0D59ME5N"
  | 1 => ofMS "P2KB4FJD" 0 "6KL6" 25 "CJG5AK2O"
  | 2 => ofMS "1N5ELA6C" 25 "PDGFD" 0 "0D59ME5N"
  | _ => ofMS "P2KB4FJD" 0 "D373C" 25 "CJG5AK2O"

theorem legal26 : ∀ i : Fin 4,Legal 26 (phase26 i) := by decide

theorem edges26 : ∀ i : Fin 4,
    EdgeOK 26 (phase26 i) (phase26 ⟨(i.val+1)%4,Nat.mod_lt _ (by decide)⟩)
      (decide (i.val+1=4)) := by decide

def witness26 (i : Fin 4) : Nat := ([0, 0, 0, 0][i.val]?).getD 0

theorem witnesses26 : ∀ i : Fin 4,
    witness26 i<(phase26 i).L.length ∧
      (phase26 i).L[witness26 i]?≠(phase26 i).R.reverse[witness26 i]? := by decide

end PaperSealFamilies
