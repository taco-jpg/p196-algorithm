"""Source-only quiet/risk allocation; checks must consume actual Lean rank/step."""
from pathlib import Path
import json,gzip,base64,collections
p=Path(__file__).resolve().parent
D=json.loads(gzip.decompress(base64.b64decode((p.parent.parent/'depth3-compact/depth3-data.json.gz.b64').read_bytes())))
H=json.loads((p/'head1-table-data.json').read_text());T=D['compactTr'];U=H['miniTr']
ids={(0,0):0};q=collections.deque(ids)
while q:
 a,b=q.popleft()
 for j in range(19):
  x=T[a][j],U[b][j]
  if x not in ids:ids[x]=len(ids);q.append(x)
assert len(ids)==622
ov={k[1]for k,_,_ in json.loads((p/'hc-parity-rerank-diagnostic.json').read_text())['overrides']}
g=json.loads((p/'hc-parity-reuse-diagnostic.json').read_text())['graphs']['H']
used=collections.Counter()
for (v,r), rows in g['terminals']:
 for z,e,w,safe,oldmask in rows:
  if safe:used[v[2]]+=1
quiet=[];risky=[]
for x in sorted(used):
 a,b=divmod(x,29)
 if ids[a,b]not in ov and all(ids[T[a][j],U[b][j]]not in ov for j in range(19)):quiet.append(x)
 else:risky.append(x)
assert len(quiet)==152 and len(risky)==44 and sum(used[x]for x in quiet)==12390
ns='Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data'
header=f'import HCParitySupportConsumer\nnamespace {ns}\nopen Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer\nopen NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 40000\nset_option maxHeartbeats 5000000\n'
end=f'end {ns}\n';out=header
qs=[]
for j in range(0,len(quiet),16):
 k=j//16+1;n=f'hcQuietHPart{k}';qs.append(n)
 out+=f'def {n} : List (Fin (223*29)) := ['+','.join(map(str,quiet[j:j+16]))+']\n'
out+='def hcQuietHPrefixes : List (Fin (223*29)) := '+' ++ '.join(qs)+'\n'
out+= '''
def HCParityHCompatGate (i : Fin HCGraphHCount) (r : Fin 2) : Prop :=
  let m := (hcParitySupportHData i r).1
  m=0 ∨ (hcGraphHNode i).2.2∈hcQuietHPrefixes ∨
    ∀ z : Fin 11, m.testBit z.val=true → RiskHBitGate i z r
instance (i : Fin HCGraphHCount) (r : Fin 2) : Decidable (HCParityHCompatGate i r) := by
  unfold HCParityHCompatGate; infer_instance
theorem hc_compat_gate_sound (i : Fin HCGraphHCount) (z : Fin 11) (r : Fin 2)
    (hquiet : ∀ b∈hcQuietHPrefixes, QuietH b) (hg : HCParityHCompatGate i r)
    (hb : (hcParitySupportHData i r).1.testBit z.val=true) : OldHParityCompatible i z r := by
  rcases hg with h0|hq|hr
  · rw [h0] at hb; simp at hb
  · exact quiet_old_H_compatible i z r (hquiet _ hq)
  · exact risk_H_compatible i z r (hr z hb)
#print axioms hc_compat_gate_sound
'''
(p/'HCParityQuietCompat.lean').write_text(out+end)
print('quiet',len(quiet),'risky',len(risky),'bits',sum(used[x]for x in quiet),sum(used[x]for x in risky))
