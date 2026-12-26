from pathlib import Path
import re
B=Path('/home/agent/uniform_u14four_zero_0001')
p=Path('/workspace/scratch/f86b97150128/current-recovery/four-fifteenth-full/prior_fourth/OuterElevenTenEightSeventeenFourteenFourthColumn.lean')
s=p.read_text()
a=s.index('private theorem actual_fourteen_fourth_column')
z=s.index('\ntheorem actual196_',a)
old=s[a:z]
new=old.replace('private theorem actual_fourteen_fourth_column','private theorem actual_incoming_zero_bound',1)
left=new.index('    FourteenTwoColumnPlateau')
right=new.index('  have hContinuation',left)
new=new[:left]+'''    columnSum d L 10 = 14 → columnSum d L 11 = 9 →
    columnSum d L 12 = 9 → columnSum d L 13 = 9 →
    columnSum d L 14 = 4 → columnSum d L 15 = 0 →
    18 ≤ L ∧ columnSum d L 16 ≤ 10 := by
  intro hUfour hUfive hUseven hUeight hUnine hU10 hU11 hU12 hU13 hU14 hU15
'''+new[right:]
a=new.index('      have hW15 :')
z=new.index('      have hIncoming :=',a)
new=new[:a]+'''      have hW16 : 16 ≤ W := by omega
'''+new[z:]
a=new.index('      have hLower14 :')
z=new.index('    · have hcontr',a)
new=new[:a]+'''      obtain ⟨hW17,hBound⟩ := incoming_zero_sixteenth_bound
        (columnSum a V) (columnSum p W) (columnSum d L) V W
        hAad hPad hV14 hW16 hGrowA hGrowP hAP hPU
        hA8 hALow8 hP8 hPLow8 hP9 hPHigh10 hP1
        hU10 hU11 hU12 hU13 hU14 hU15
      exact ⟨by omega,hBound⟩
'''+new[z:]
(B/'actual.lean.part').write_text(new.rstrip()+'\n\n')
print(len(new.encode()))
