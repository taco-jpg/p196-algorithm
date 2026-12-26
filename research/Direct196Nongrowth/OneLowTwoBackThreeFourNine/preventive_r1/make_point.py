from pathlib import Path
import re,json
P=Path(__file__).resolve().parent
s=(P/'context/RepeatZero.lean.txt').read_text()
n='actual_reflected_one_zero_following'
m=re.search(r'(?m)^theorem '+n+r'\b',s);assert m
t=s[m.start():];end=re.search(r'\n(?=(?:private theorem|theorem|def|end)\b)',t)
original=t[:end.start()].rstrip('\n')+'\n\n'
current=original;edits=[]
def edit(a,b):
 global current
 assert current.count(a)==1,(a,current.count(a))
 edits.append([a,b]);current=current.replace(a,b,1)
edit('theorem actual_reflected_one_zero_following','theorem actual_low_zero_zero_one_back_one_one_zero')
edit('(hRBack : carry (nextColumns (nextColumns u L) L) (L-i) = 1)',
     '(hRBack : carry (nextColumns (nextColumns u L) L) (L-i) = 0)')
edit('(hUpper : u i ≤ 10)','(hUpper : u i ≤ 11)')
edit('u i=9 ∧ T i=9 ∧ R i=9 ∧ Q i=0 ∧','u i=9 ∧ T i=9 ∧ R i=9 ∧ Q i=9 ∧')
edit('carry u (L-(i+1))=1 ∧ carry T (L-(i+1))=1 ∧ carry R (L-(i+1))=1 ∧',
     'carry u (L-(i+1))=1 ∧ carry T (L-(i+1))=1 ∧ carry R (L-(i+1))=0 ∧')
edit('have hRB : carry R (L-i) = 1 := hRBack','have hRB : carry R (L-i) = 0 := hRBack')
edit('change 1 = (R i+phi)/10 at hRBq','change 0 = (R i+phi)/10 at hRBq')
edit('''  have hUNine : u i=9 := by
    by_cases hNine : u i=9
    · exact hNine
    · have hTen : u i=10 := by omega
      have hTEta : T i=eta := by
        rw [hTen] at hTF
        omega
      have hTLe : T i≤1 := by omega
      omega
''','''  have hUNine : u i=9 := by
    by_cases hNine : u i=9
    · exact hNine
    · have hTen : 10≤u i := by omega
      have hUpper12 : u i+eta≤12 := by omega
      have hLeft : u i%10=u i-10 := by omega
      have hRight : (u i+eta)%10=u i+eta-10 := by omega
      have hTLe : T i≤3 := by
        rw [hLeft,hRight] at hTF
        omega
      omega
''')
edit('''  have hPhiOne : phi=1 := by omega
  have hQZero : Q i=0 := by
    rw [hRNine,hPhiOne] at hQF
    omega
''','''  have hPhiZero : phi=0 := by omega
  have hQNine : Q i=9 := by
    rw [hRNine,hPhiZero] at hQF
    omega
''')
edit('⟨hUNine,hTNine,hRNine,hQZero,hEtaOne,hThetaOne,hPhiOne,hUNext,hTNext,hRNext⟩',
     '⟨hUNine,hTNine,hRNine,hQNine,hEtaOne,hThetaOne,hPhiZero,hUNext,hTNext,hRNext⟩')
(P/'PublicPoint.lean.inc').write_text(current)
(P/'POINT_ADAPTER.json').write_text(json.dumps({'original_supplier':'ElevenFiveFourFiveRepeatZero.actual_reflected_one_zero_following','original_source_git_blob':'a807c9a9a3a98a78ab2a65cb772f3b5a66dcf40c','original':original,'edits':edits,'current':current,'qualification':'Exact accepted source is an adapter template only. The modified port and upper11 theorem is new source, not inherited acceptance.'},indent=2,ensure_ascii=False)+'\n')
