"""Source-only sparse risk dispatch, with exact quiet/risk checks separate."""
from pathlib import Path
import json,re
p=Path(__file__).resolve().parent;ns='Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data'
def hdr(ms):return ''.join('import '+m+'\n'for m in ms)+f'''namespace {ns}
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
'''
end=f'end {ns}\n'
d=json.load(open('hc-parity-reuse-diagnostic.json'))['graphs']['H']
quiet=set(map(int,re.findall(r'\d+',','.join(re.findall(r'\:= \[([^\]]+)\]',Path('HCParityQuietCompat.lean').read_text().split('def hcQuietHPrefixes')[0])))))
old={tuple(v):i for v,i in d['oldVertices']};risk=set()
for (v,r),rs in d['terminals']:
 if v[2]not in quiet and any(safe for z,e,w,safe,oldmask in rs):risk.add((old[tuple(v)],r))
assert len(risk)==250
risk=sorted(risk);body=hdr(['HCParityQuietCompat']);parts=[]
for j in range(0,len(risk),16):
 k=j//16+1;name=f'hcRiskHPart{k}';parts.append(name)
 body+=f'def {name} : List (Fin HCGraphHCount × Fin 2) := ['+','.join(f'({i},{r})'for i,r in risk[j:j+16])+']\n'
body+='def hcRiskHPairs : List (Fin HCGraphHCount × Fin 2) := '+' ++ '.join(parts)+'\n'
body+='''
def HCParityHSelectGate (i : Fin HCGraphHCount) (r : Fin 2) : Prop :=
  (hcParitySupportHData i r).1=0 ∨ (hcGraphHNode i).2.2∈hcQuietHPrefixes ∨ (i,r)∈hcRiskHPairs
instance (i : Fin HCGraphHCount) (r : Fin 2) : Decidable (HCParityHSelectGate i r) := by
  unfold HCParityHSelectGate; infer_instance
def HCParityHJointGate (i : Fin HCGraphHCount) (r : Fin 2) : Prop :=
  HCParitySupportHGate i r ∧ HCParityHSelectGate i r
instance (i : Fin HCGraphHCount) (r : Fin 2) : Decidable (HCParityHJointGate i r) := by
  unfold HCParityHJointGate; infer_instance
theorem hc_H_select_sound (i : Fin HCGraphHCount) (r : Fin 2)
    (hRisk : ∀ x∈hcRiskHPairs, HCParityHCompatGate x.1 x.2)
    (hg : HCParityHSelectGate i r) : HCParityHCompatGate i r := by
  rcases hg with h0|hq|hr
  · exact Or.inl h0
  · exact Or.inr (Or.inl hq)
  · exact hRisk (i,r) hr
#print axioms hc_H_select_sound
'''
(p/'HCParitySupportSelection.lean').write_text(body+end)
print('risk pairs',len(risk),'parts',len(parts))
