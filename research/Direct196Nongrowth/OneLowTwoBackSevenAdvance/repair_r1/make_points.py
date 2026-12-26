from pathlib import Path
import json,re,hashlib
P=Path(__file__).resolve().parent
def read(n):return(P/n).read_text()
def pin(s):
 b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def decl(s,n):
 m=re.search(r'(?m)^(?:private )?theorem '+re.escape(n)+r'\b',s);assert m,n
 tail=s[m.start():];end=re.search(r'\n(?=(?:private theorem|theorem|def|end)\b)',tail)
 return(tail[:end.start()] if end else tail).rstrip('\n')+'\n\n'
adapters=[]
def transform(original,edits,name):
 current=original
 for old,new in edits:
  assert current.count(old)==1,(name,old,current.count(old))
  current=current.replace(old,new,1)
 adapters.append({'name':name,'original':original,'current':current,'edits':edits,'original_pin':pin(original),'current_pin':pin(current)})
 return current

original=decl(read('context/ThreeAdvance.lean.txt'),'actual_low_zero_zero_one_back_zero_one_zero')
edits=[
 ('actual_low_zero_zero_one_back_zero_one_zero','actual_low_zero_one_one_back_zero_one_zero'),
 ('(hTL : carry (nextColumns u L) i=0)','(hTL : carry (nextColumns u L) i=1)'),
 ('ThreeNextRows (u i)','SevenNextRows (u i)'),
 ('carry T (i+1)=T i/10','carry T (i+1)=(T i+1)/10'),
 ('rw [hIndex,hTL,Nat.add_zero] at hRF','rw [hIndex,hTL] at hRF'),
 ('have hRows := three_scalar','have hRows := seven_scalar'),
 ('  · change (T i+carry T i)/10=T i/10\n    rw [hTL,Nat.add_zero]','  · change (T i+carry T i)/10=(T i+1)/10\n    rw [hTL]')
]
point=transform(original,edits,'actual_low_zero_one_one_back_zero_one_zero')
(P/'PublicPoint.lean.inc').write_text(point)

original=decl(read('context/ParentSource.lean.txt'),'actual_low_zero_zero_one_back_one_one_zero')
old_tail=original[original.index('  have hRNine :'):]
new_tail='''  have hRZero : R i=0 := by
    simpa only [hTNine,hThetaOne] using hRF
  have hPhiMod : phi%10=phi := Nat.mod_eq_of_lt (by omega)
  have hQEqual : Q i=phi := by
    simpa only [hRZero,Nat.zero_add,Nat.zero_mod,hPhiMod] using hQF
  have hQSmall : Q i≤1 := by
    rw [hQEqual]
    exact hPhi
  exact ⟨hUNine,hTNine,hRZero,hQSmall⟩

'''
edits=[
 ('actual_low_zero_zero_one_back_one_one_zero','actual_low_zero_one_zero_back_one_one_small'),
 ('(hTLow : carry (nextColumns u L) i = 0)','(hTLow : carry (nextColumns u L) i = 1)'),
 ('(hRLow : carry (nextColumns (nextColumns u L) L) i = 1)','(hRLow : carry (nextColumns (nextColumns u L) L) i = 0)'),
 ('    (hRBack : carry (nextColumns (nextColumns u L) L) (L-i) = 0)\n',''),
 ('    u i=9 ∧ T i=9 ∧ R i=9 ∧ Q i=9 ∧\n    carry u (L-(i+1))=1 ∧ carry T (L-(i+1))=1 ∧ carry R (L-(i+1))=0 ∧\n    carry u (i+1)=0 ∧ carry T (i+1)=0 ∧ carry R (i+1)=1 := by',
  '    u i=9 ∧ T i=9 ∧ R i=0 ∧ Q i≤1 := by'),
 ('  have hTL : carry T i = 0 := hTLow','  have hTL : carry T i = 1 := hTLow'),
 ('  have hRL : carry R i = 1 := hRLow','  have hRL : carry R i = 0 := hRLow'),
 ('  have hRB : carry R (L-i) = 0 := hRBack\n',''),
 ('  have hTAdm : Admissible L T := by\n    simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu\n  have hRAdm : Admissible L R := by\n    simpa [nextWidth,hTNG] using NormalizationBridge.admissible_next T L hTAdm',
  '  have hWU : nextWidth u L=L := by\n    unfold nextWidth\n    exact if_pos (show carry u L=0 from hU0)\n  have hWT : nextWidth T L=L := by\n    unfold nextWidth\n    exact if_pos (show carry T L=0 from hTNG)\n  have hTAdm : Admissible L T := by\n    simpa only [hWU] using NormalizationBridge.admissible_next u L hu\n  have hRAdm : Admissible L R := by\n    simpa only [hWT] using NormalizationBridge.admissible_next T L hTAdm'),
 ('  have hRBq := back_equation R L i hRAdm hi\n',''),
 ('  rw [hRB] at hRBq\n',''),
 ('  change 0 = (R i+phi)/10 at hRBq\n',''),
 (old_tail,new_tail)
]
edits.append((read('history/OriginalArithmeticTail.lean.inc'),read('SmallPointCall.lean.inc')))
point=transform(original,edits,'actual_low_zero_one_zero_back_one_one_small')
(P/'PublicSmall.lean.inc').write_text(point)
(P/'POINT_ADAPTERS.json').write_text(json.dumps(adapters,ensure_ascii=False,indent=2)+'\n')
