from pathlib import Path
import json
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'sources/P196/N228Head1816'
d=json.loads((ROOT/'data/reduced_certificate.json').read_text())
def lit(x):return '['+','.join(map(lit,x))+']' if isinstance(x,list) else str(x)
HEADER='''namespace N228Head1816
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
'''
def put(name,text):(OUT/(name+'.lean')).write_text(text)
body='import P196.N228RootPrefix1817.Refresh\nimport P196.N76LiteralBridge.PeriodicAdapter\n\n'+HEADER
body+='\n/- Literal necessary forbidden cylinders for 24 original opening edges. -/\n'
for t,s in enumerate(d['stages']):
 for kind in ['direct','refresh']:body+=f'def {kind}{t:02} : List (List Nat) := {lit(s[kind])}\n\n'
 body+=f'def states{t:02} : List (List Nat) := direct{t:02} ++ refresh{t:02}\n\n'
pairs=[(p[2],p[3]) for p in d['allowed']]
body+='def allowedPairs : List (Nat × Nat) := ['+','.join(f'({a},{b})' for a,b in pairs)+']\n\nend N228Head1816\n'
put('Data',body)
for block in range(6):
 b='import P196.N228Head1816.Transfer\n\n'+HEADER+'\n'
 for t in range(block*4,block*4+4):
  b+=f'''theorem directCheck{t:02} :
    stepCheck (tableFrame {t}) direct{t:02} states{t+1:02} = true := by
  decide +kernel
theorem refreshCheck{t:02} :
    stepCheck (tableFrame {t}) (N228RootPrefix1817.extendOne refresh{t:02}) states{t+1:02} = true := by
  decide +kernel
theorem step{t:02} (Q Z : List Nat) (hw : 5 ≤ Q.length)
    (hp : HasPrefix states{t:02} Q)
    (hE : Accept (tableFrame {t}) Q Z) : HasPrefix states{t+1:02} Z := by
  exact transfer_with_refresh (tableFrame {t}) direct{t:02} refresh{t:02} states{t+1:02}
    Q Z (by decide) (by decide) (by decide) (by decide) (by decide)
    directCheck{t:02} refreshCheck{t:02} hw hp hE
#print axioms directCheck{t:02}
#print axioms refreshCheck{t:02}
#print axioms step{t:02}

'''
 b+='end N228Head1816\n';put(f'Certificate{block}',b)
print(json.dumps({'generated_files':len(list(OUT.glob('*.lean')))}))
