from pathlib import Path
import re
root=Path(__file__).resolve().parent/'source/P196/W20ScalarT240'
out=root/'Terminal5ThreeEightActual.lean'
if out.exists(): raise SystemExit('Output already exists')
src=(root/'Terminal5ThreeFourthActual.lean').read_text()
src=src.replace('import P196.W20ScalarT240.Terminal5ThreeFourthGate','import P196.W20ScalarT240.Terminal5ThreeEightGate',1)
src=src.replace('import P196.W20ScalarT240.Terminal11OneSecondActual','import P196.W20ScalarT240.Terminal11OneTwoNineExcluded',1)
prefix,body=src.split('theorem caps_phase5_7103_selected_fourth_excluded',1)
old='    (n : Nat) (hn : n=3 ∨ n=5 ∨ n=7 ∨ n=10)\n'
assert body.count(old)==1
body=body.replace(old,'')
body=re.sub(r'\bn\b','8',body)
old='  have nn : 8<19 := by omega\n  obtain ⟨shape,bound,exclude⟩ := selected_fourth_certificate ⟨8,nn⟩ hn a b c d e f g\n'
assert body.count(old)==1
body=body.replace(old,'  obtain ⟨shape,bound,reduce⟩ := eight_certificate a b c d e f g\n')
old='  exact exclude (out10.symm.trans actual10) gate\n'
assert body.count(old)==1
body=body.replace(old,'  have final : (rows.getD (base+11) []).take 3=[1,2,9] :=\n    q11.trans (reduce (out10.symm.trans actual10) gate)\n  exact Terminal11OneTwoNineExcluded.caps_phase11_129_excluded\n    width rows hc base hb (Nat.le_trans (by decide : 3≤4) hw) final\n')
body=body.replace('caps_phase5_7103_selected_fourth_excluded','caps_phase5_71038_excluded')
out.write_text(prefix+'theorem caps_phase5_71038_excluded'+body)
print(out)
