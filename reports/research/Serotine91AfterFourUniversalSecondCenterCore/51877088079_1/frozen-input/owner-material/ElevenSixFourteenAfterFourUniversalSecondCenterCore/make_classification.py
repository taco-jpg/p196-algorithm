from pathlib import Path

ROOT = Path(__file__).resolve().parent
Q = 'nextColumns (nextColumns (nextColumns u L) L) L'
cuts = '''    (_hU : carry u (L-(w+1))=carry u (w+1))
    (_hT : carry (nextColumns u L) (L-(w+1))=carry (nextColumns u L) (w+1))
    (_hR : carry (nextColumns (nextColumns u L) L) (L-(w+1))=
      carry (nextColumns (nextColumns u L) L) (w+1))'''
text = '''private def OddCenterEquations (e u : Nat → Nat) (L w : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  u (w+1)=2*((e w+carry e (w+1))%10) ∧
  T (w+1)=2*((u (w+1)+carry u (w+1))%10) ∧
  R (w+1)=2*((T (w+1)+carry T (w+1))%10) ∧
  Q (w+1)=2*((R (w+1)+carry R (w+1))%10) ∧
  carry u (L-(w+1))=(u (w+1)+carry u (w+1))/10 ∧
  carry T (L-(w+1))=(T (w+1)+carry T (w+1))/10 ∧
  carry R (L-(w+1))=(R (w+1)+carry R (w+1))/10

'''
counts = {'Four': 8, 'Seven': 6, 'Eight': 6}
for kind, n in counts.items():
    result = {'Four': 'False', 'Seven': f'{Q} w=1 ∨ {Q} w=9', 'Eight': f'{Q} w=4'}[kind]
    text += f'''private theorem even_{kind.lower()}_classification
    (u : Nat → Nat) (L w : Nat)
    (hRows : {kind}CenterOutgoing u L w)
{cuts} :
    {result} := by
  rcases hRows.2 with ''' + ' | '.join(['h'] * n) + '''
  all_goals
    rcases h with ⟨_hu,_ht,_hr,_hq,_hub,_htb,_hrb,_hul,_htl,_hrl⟩
    omega

'''
for kind, n in counts.items():
    result = f'OddCResidual e u E L w' if kind == 'Eight' else f'{Q} w=2 ∧ {Q} (w+1)=6'
    text += f'''private theorem odd_{kind.lower()}_classification
    (e u : Nat → Nat) (E L w : Nat)
    (hRows : {kind}CenterOutgoing u L w)
    (hE : {kind}CenterIncoming e u E w)
    (hEq : OddCenterEquations e u L w) :
    {result} := by
  obtain ⟨_hUc,_hTc,_hRc,_hQc,_hUBc,_hTBc,_hRBc⟩ := hEq
'''
    if kind == 'Four':
        text += '''  rcases hE.1 with ⟨_hev,_he,_hEl,_hEBn⟩ | ⟨_hev,_he,_hEl⟩ |
    ⟨_hev,_he,_hEl⟩ | ⟨_hev,_he,_hEl⟩
'''
    elif kind == 'Seven':
        text += '''  obtain ⟨_he,_hEB,_hEl⟩ := hE
'''
    else:
        text += '''  rcases hE with ⟨_hev,_he,_hEB,_hEl⟩ | ⟨_hev,_he,_hEB,_hEBn,_hEl⟩ |
    ⟨_hev,_he,_hEB,_hEBn,_hEl⟩
  all_goals
    change e w=6 ∧ carry e (w+1)=0 ∧ carry e (E-w)=0 ∧
      u w=9 ∧ nextColumns u L w=9 ∧ nextColumns (nextColumns u L) L w=9 ∧
      nextColumns (nextColumns (nextColumns u L) L) L w=0 ∧
      carry u (w+1)=0 ∧ carry u (L-(w+1))=1 ∧
      carry (nextColumns u L) (w+1)=1 ∧ carry (nextColumns u L) (L-(w+1))=0 ∧
      carry (nextColumns (nextColumns u L) L) (w+1)=1 ∧
      carry (nextColumns (nextColumns u L) L) (L-(w+1))=1
'''
    text += '  all_goals rcases hRows.2 with ' + ' | '.join(['h'] * n) + '''
  all_goals
    rcases h with ⟨_hu,_ht,_hr,_hq,_hub,_htb,_hrb,_hul,_htl,_hrl⟩
    omega

'''
(ROOT / 'CLASSIFICATION.lean.txt').write_text(text)
print(len(text.encode()))
