"""Text-only construction of the already derived finite conditional profiles.
This does not enumerate carry assignments and does not invoke Lean.
"""
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
VARS = ['v', 't', 'r', 'q', 'eta', 'theta', 'phi', 'ul', 'tl', 'rl']
TABLES = {
    'Four': [
        [9,9,9,9,1,1,1,0,0,0],
        [14,9,9,9,1,1,1,1,0,0],
        [17,14,9,9,0,1,1,1,1,0],
        [17,15,10,0,1,0,0,1,1,1],
        [17,15,10,1,1,0,1,1,1,1],
        [17,15,11,2,1,1,0,1,1,1],
        [18,16,12,4,0,0,0,1,1,1],
        [18,17,14,9,1,0,1,1,1,1]],
    'Seven': [
        [7,14,9,9,0,0,1,0,1,0],
        [7,14,10,0,0,1,0,0,1,1],
        [7,14,10,1,0,1,1,0,1,1],
        [7,15,11,2,1,0,0,0,1,1],
        [7,15,12,4,1,1,0,0,1,1],
        [8,16,14,9,0,1,1,0,1,1]],
    'Eight': [
        [9,9,9,0,1,0,1,0,1,1],
        [12,4,9,0,0,0,1,1,0,1],
        [12,4,10,1,0,1,0,1,0,1],
        [12,4,10,2,0,1,1,1,0,1],
        [12,5,11,4,1,0,1,1,0,1],
        [13,6,14,9,0,1,0,1,0,1]],
}
COVERS = {'Four':[9,14,17,18], 'Seven':[7,8], 'Eight':[9,12,13]}

def or_term(index, size, value):
    if size == 1:
        return value
    if index == 0:
        return 'Or.inl (' + value + ')'
    return 'Or.inr (' + or_term(index-1, size-1, value) + ')'

def scalar_body(kind):
    cover = ' ∨ '.join('v='+str(n) for n in COVERS[kind])
    rows = ['('+' ∧ '.join(v+'='+str(n) for v,n in zip(VARS,row))+')' for row in TABLES[kind]]
    return '('+cover+') ∧\n    ('+' ∨\n     '.join(rows)+')'

actual = {
    'v':'u w', 't':'T w', 'r':'R w', 'q':'Q w',
    'eta':'carry u (L-(w+1))', 'theta':'carry T (L-(w+1))',
    'phi':'carry R (L-(w+1))', 'ul':'carry u (w+1)',
    'tl':'carry T (w+1)', 'rl':'carry R (w+1)'}
import re
def subst(s,mapping):
    return re.sub(r'\b(?:'+'|'.join(re.escape(k) for k in mapping)+r')\b',lambda m:mapping[m[0]],s)

defs=[]
for kind in TABLES:
    defs.append('def AfterFourNine'+kind+'Outgoing (u : Nat → Nat) (L w : Nat) : Prop :=\n'
        '  let T := nextColumns u L\n  let R := nextColumns T L\n  let Q := nextColumns R L\n  '+
        subst(scalar_body(kind),actual)+'\n')

defs.append('''def AfterFourNineFourIncoming (a e u : Nat → Nat) (A E w k : Nat) : Prop :=
  ((u w=9 ∧ e w=9 ∧ carry e (w+1)=1 ∧ carry e (E-(w+1))=0) ∨
   (u w=14 ∧ e w=4 ∧ carry e (w+1)=0) ∨
   (u w=17 ∧ e w=7 ∧ carry e (w+1)=0) ∨
   (u w=18 ∧ e w=8 ∧ carry e (w+1)=0)) ∧
  carry e (E-w)=0 ∧
  (k=4 → a w=u w ∧ carry a (A-w)=1 ∧ carry a (w+1)=u w/10 ∧
    (u w=9 → carry a (A-(w+1))=1)) ∧
  (k=5 → a w=e w+9*carry a (A-w) ∧ carry a (w+1)=carry a (A-w) ∧
    (e w=9 → carry a (A-w)=0 → carry a (A-(w+1))=0))
''')
defs.append('''def AfterFourNineSevenIncoming (a e u : Nat → Nat) (A E w k : Nat) : Prop :=
  e w+2=u w ∧ carry e (E-w)=0 ∧ carry e (w+1)=0 ∧
  (k=4 → a w+3=e w+9*carry a (A-w) ∧ carry a (w+1)=carry a (A-w)) ∧
  (k=5 → a w+2=e w+9*carry a (A-w) ∧ carry a (w+1)=carry a (A-w))
''')
defs.append('''def AfterFourNineEightIncoming (a e u : Nat → Nat) (A E L w k : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  ((u w=9 ∧ e w=6 ∧ carry e (E-w)=0 ∧ carry e (w+1)=0) ∨
   (u w=12 ∧ e w=9 ∧ carry e (E-w)=0 ∧ carry e (E-(w+1))=0 ∧ carry e (w+1)=0) ∨
   (u w=13 ∧ e w=9 ∧ carry e (E-w)=1 ∧ carry e (E-(w+1))=1 ∧ carry e (w+1)=0)) ∧
  (k=4 → a w+4=e w+9*carry a (A-w) ∧ carry a (w+1)=carry a (A-w)) ∧
  (k=5 → u w=9 ∧ T w=9 ∧ R w=9 ∧ Q w=0 ∧
    carry u (L-(w+1))=1 ∧ carry T (L-(w+1))=0 ∧ carry R (L-(w+1))=1 ∧
    carry u (w+1)=0 ∧ carry T (w+1)=1 ∧ carry R (w+1)=1 ∧
    e w=6 ∧ a w+3=e w+9*carry a (A-w) ∧ carry a (w+1)=carry a (A-w))
''')
defs.append('''def AfterFourNineContinuation (a e u : Nat → Nat) (A E L z k : Nat) : Prop :=
  (u z=4 → AfterFourNineFourOutgoing u L (z+1) ∧
    AfterFourNineFourIncoming a e u A E (z+1) k) ∧
  (u z=7 → AfterFourNineSevenOutgoing u L (z+1) ∧
    AfterFourNineSevenIncoming a e u A E (z+1) k) ∧
  (u z=8 → AfterFourNineEightOutgoing u L (z+1) ∧
    AfterFourNineEightIncoming a e u A E L (z+1) k)
''')

def finish(kind,index,indent):
    row=TABLES[kind][index]
    lines=[]
    for v,n in zip(VARS,row):
        lines.append(indent+'have h_'+v+' : '+v+'='+str(n)+' := by omega')
    cov=or_term(COVERS[kind].index(row[0]),len(COVERS[kind]),'h_v')
    tup='⟨'+','.join('h_'+v for v in VARS)+'⟩'
    cases=or_term(index,len(TABLES[kind]),tup)
    lines.append(indent+'exact ⟨'+cov+','+cases+'⟩')
    return '\n'.join(lines)+'\n'

headers={
 'Four':'''    (_hUB : 1=(v+eta)/10) (_hTB : 1=(t+theta)/10) (_hRB : 1=(r+phi)/10)
    (_hUL : ul=v/10) (_hTL : tl=t/10) (_hRL : rl=r/10)
    (_hUT : t+10*(ul+1)=2*v+eta)
    (_hTR : r+10*(tl+1)=2*t+theta)
    (_hRQ : q+10*(rl+1)=2*r+phi)
''',
 'Seven':'''    (_hUB : 0=(v+eta)/10) (_hTB : 1=(t+theta)/10) (_hRB : 1=(r+phi)/10)
    (_hUL : ul=v/10) (_hTL : tl=(t+1)/10) (_hRL : rl=r/10)
    (_hUT : t+10*ul=2*v+eta)
    (_hTR : r+10*(tl+1)=2*t+1+theta)
    (_hRQ : q+10*(rl+1)=2*r+phi)
''',
 'Eight':'''    (_hv13 : v≤13)
    (_hUB : 1=(v+eta)/10) (_hTB : 0=(t+theta)/10) (_hRB : 1=(r+phi)/10)
    (_hUL : ul=v/10) (_hTL : tl=(t+1)/10) (_hRL : rl=(r+1)/10)
    (_hUT : t+10*(ul+1)=2*v+eta)
    (_hTR : r+10*tl=2*t+1+theta)
    (_hRQ : q+10*(rl+1)=2*r+1+phi)
'''}
scalars=[]
for kind in TABLES:
    s='private theorem next_'+kind.lower()+'_scalar\n'+'''    (v t r q eta theta phi ul tl rl : Nat)
    (_heta : eta≤1) (_htheta : theta≤1) (_hphi : phi≤1)
    (_hv : v≤18) (_ht : t≤18) (_hr : r≤18)
'''+headers[kind]+'''    (hQ : q=0 ∨ q=1 ∨ q=2 ∨ q=4 ∨ q=9) :
    '''+scalar_body(kind)+' := by\n'
    if kind=='Four':
        s+='  by_cases hv9 : v≤9\n  ·\n'+finish(kind,0,'    ')
        s+='  · have hul1 : ul=1 := by omega\n    by_cases ht9 : t≤9\n    ·\n'+finish(kind,1,'      ')
        s+='    · have htl1 : tl=1 := by omega\n      by_cases hr9 : r≤9\n      ·\n'+finish(kind,2,'        ')
        s+='      · have hrl1 : rl=1 := by omega\n        rcases hQ with hq0 | hq1 | hq2 | hq4 | hq9\n'
        for index in range(3,8):
            s+='        ·\n'+finish(kind,index,'          ')
    elif kind=='Seven':
        s+='''  have hv9 : v≤9 := by omega
  have hul0 : ul=0 := by omega
  have ht10 : 10≤t := by
    by_cases ht9 : t≤9
    · have htEq : t=9 := by omega
      have htl1 : tl=1 := by omega
      have hr0 : r=0 := by omega
      omega
    · omega
  have htl1 : tl=1 := by omega
  by_cases hr9 : r≤9
  ·
'''+finish(kind,0,'    ')
        s+='  · have hrl1 : rl=1 := by omega\n    rcases hQ with hq0 | hq1 | hq2 | hq4 | hq9\n'
        for index in range(1,6):s+='    ·\n'+finish(kind,index,'      ')
    else:
        s+='  by_cases hv9 : v≤9\n  ·\n'+finish(kind,0,'    ')
        s+='''  · have hul1 : ul=1 := by omega
    have ht7 : t≤7 := by omega
    have htl0 : tl=0 := by omega
    have hrl1 : rl=1 := by omega
    rcases hQ with hq0 | hq1 | hq2 | hq4 | hq9
'''
        for index in range(1,6):s+='    ·\n'+finish(kind,index,'      ')
    scalars.append(s)

scalars.append('''private theorem incoming_offset_scalar
    (a e al b bn c : Nat)
    (_hb : b≤1) (_hbn : bn≤1) (_hal : al≤1)
    (_hBack : b=(a+bn)/10)
    (_hBalance : e+10*al=a+c+b)
    (_hLower : c≤e) (_hUpper : e≤c+9) :
    a+c=e+9*b ∧ al=b := by
  by_cases hb0 : b=0
  · have hal0 : al=0 := by omega
    exact ⟨by omega,by omega⟩
  · have hb1 : b=1 := by omega
    have hal1 : al=1 := by omega
    exact ⟨by omega,by omega⟩

private theorem next_four_e_scalar
    (v e el ebn : Nat)
    (_hel : el≤1) (_hebn : ebn≤1)
    (_hBack : 0=(e+ebn)/10) (_hBalance : v+10*el=e+10)
    (hV : v=9 ∨ v=14 ∨ v=17 ∨ v=18) :
    (v=9 ∧ e=9 ∧ el=1 ∧ ebn=0) ∨
    (v=14 ∧ e=4 ∧ el=0) ∨
    (v=17 ∧ e=7 ∧ el=0) ∨
    (v=18 ∧ e=8 ∧ el=0) := by
  rcases hV with h9 | h14 | h17 | h18
  · exact Or.inl ⟨h9,by omega,by omega,by omega⟩
  · exact Or.inr (Or.inl ⟨h14,by omega,by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h17,by omega,by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h18,by omega,by omega⟩))

private theorem next_four_phase_four_a_scalar
    (v e a al abn : Nat)
    (_ha : a≤18) (_habn : abn≤1) (_hBack : 1=(a+abn)/10)
    (_hLow : al=a/10) (_hBalance : e+10*al=a)
    (hPair : (v=9 ∧ e=9) ∨ (v=14 ∧ e=4) ∨
      (v=17 ∧ e=7) ∨ (v=18 ∧ e=8)) :
    a=v ∧ al=v/10 ∧ (v=9 → abn=1) := by
  rcases hPair with ⟨h9,he9⟩ | ⟨h14,he4⟩ | ⟨h17,he7⟩ | ⟨h18,he8⟩
  · exact ⟨by omega,by omega,by intro _; omega⟩
  · exact ⟨by omega,by omega,by intro h; omega⟩
  · exact ⟨by omega,by omega,by intro h; omega⟩
  · exact ⟨by omega,by omega,by intro h; omega⟩

private theorem next_seven_e_scalar
    (v e el eb ebn : Nat)
    (_he13 : e≤13) (heb : eb≤1) (hebn : ebn≤1) (hel : el≤1)
    (hBack : eb=(e+ebn)/10) (hBalance : v+10*el=e+2+eb)
    (hV : v=7 ∨ v=8) :
    e+2=v ∧ eb=0 ∧ el=0 := by
  have hvLow : 2≤v := by rcases hV with h7 | h8 <;> omega
  have hvHigh : v≤2+9 := by rcases hV with h7 | h8 <;> omega
  obtain ⟨hEq,hLow⟩ := incoming_offset_scalar e v el eb ebn 2
    heb hebn hel hBack hBalance hvLow hvHigh
  have heb0 : eb=0 := by rcases hV with h7 | h8 <;> omega
  exact ⟨by omega,heb0,by omega⟩

private theorem next_eight_e_scalar
    (v e el eb ebn : Nat)
    (_he13 : e≤13) (_heb : eb≤1) (_hebn : ebn≤1) (_hel : el≤1)
    (_hBack : eb=(e+ebn)/10) (_hBalance : v+10*el=e+3+eb)
    (hV : v=9 ∨ v=12 ∨ v=13) :
    (v=9 ∧ e=6 ∧ eb=0 ∧ el=0) ∨
    (v=12 ∧ e=9 ∧ eb=0 ∧ ebn=0 ∧ el=0) ∨
    (v=13 ∧ e=9 ∧ eb=1 ∧ ebn=1 ∧ el=0) := by
  rcases hV with h9 | h12 | h13
  · obtain ⟨hEq,hLow⟩ := incoming_offset_scalar e v el eb ebn 3
      _heb _hebn _hel _hBack _hBalance (by omega) (by omega)
    have hb0 : eb=0 := by
      by_cases hb : eb=0
      · exact hb
      · have hb1 : eb=1 := by omega
        rw [hb1,h9] at hEq
        omega
    exact Or.inl ⟨h9,by omega,hb0,by omega⟩
  · obtain ⟨hEq,hLow⟩ := incoming_offset_scalar e v el eb ebn 3
      _heb _hebn _hel _hBack _hBalance (by omega) (by omega)
    have hb0 : eb=0 := by
      by_cases hb : eb=0
      · exact hb
      · have hb1 : eb=1 := by omega
        rw [hb1,h12] at hEq
        omega
    have he9 : e=9 := by omega
    have hbn0 : ebn=0 := by
      rw [hb0,he9] at _hBack
      omega
    exact Or.inr (Or.inl ⟨h12,he9,hb0,hbn0,by omega⟩)
  · have hl0 : el=0 := by omega
    have hb1 : eb=1 := by
      by_cases hb : eb=0
      · have he10 : e=10 := by omega
        rw [hb,he10] at _hBack
        omega
      · omega
    have he9 : e=9 := by omega
    have hbn1 : ebn=1 := by
      rw [hb1,he9] at _hBack
      omega
    exact Or.inr (Or.inr ⟨h13,he9,hb1,hbn1,hl0⟩)
''')

(ROOT/'PROFILE_DEFINITIONS.lean.txt').write_text('\n'.join(defs))
(ROOT/'SCALAR_HELPERS.lean.txt').write_text('\n'.join(scalars))
(ROOT/'DERIVED_TABLES.json').write_text(json.dumps({'origin':'manually derived conditional tables; no assignment enumeration','variables':VARS,'tables':TABLES,'covers':COVERS},indent=2)+'\n')
print(json.dumps({'definitions':len(defs),'private_scalar_lemmas':8,'tables':{k:len(v) for k,v in TABLES.items()}}))
