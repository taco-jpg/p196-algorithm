#!/usr/bin/env python3
"""Extract the critical nine-origin certificate from saved graph data.
No transition arithmetic or model query is executed.
"""
from pathlib import Path
import gzip, hashlib, json
ROOT = Path(__file__).resolve().parent
OLD = ROOT / 'refine5'
OUT = ROOT / 'fifth-lower'
OUT.mkdir(exist_ok=True)
result_path = OLD / 'result.json'
result = json.loads(result_path.read_text())
ids = [i for i,p in enumerate(result['starts']) if p[:4]==[18,16,9,9] and p[4]<9]
assert len(ids)==9
assert [result['starts'][i][4] for i in ids]==list(range(9))
assert all(result['first_failure_phase'][i]==9 for i in ids)
mask = sum(1 << i for i in ids)
states, inputs = [], {}
for t in range(10):
    path = OLD / 'phases' / f'phase{t:02d}.json.gz'
    raw = path.read_bytes()
    inputs[str(path.relative_to(ROOT))] = hashlib.sha256(raw).hexdigest()
    phase = json.loads(gzip.decompress(raw))
    source = sorted(p for p,origins in phase['source_states'] if int(origins,16)&mask)
    target = sorted(p for p,origins in phase['target_states'] if int(origins,16)&mask)
    if t: assert states[-1]==source
    else: states.append(source)
    states.append(target)
assert states[-1]==[]
literal=lambda x:json.dumps(x,separators=(',',':'))
lines = '''import P196.N152CarrySeparation.ShortRenewalGate
import P196.N76LiteralBridge.PeriodicAdapter

namespace N228Head1816FifthLower
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-! Nine forbidden fifth coefficients from the saved graph. The same five
actual cells survive until edge7 crops to four; no extra cell is refreshed. -/
'''.splitlines()
for i,s in enumerate(states):
    lines.append(f'def S{i:02d} : List (List Nat) := {literal(s)}')
lines.append('')
for t in range(10):
    lines += [f'theorem check{t:02d} : stepCheck (tableFrame {t}) S{t:02d} S{t+1:02d} = true := by',
              '  decide +kernel',f'#print axioms check{t:02d}','']
lines += '''theorem root_mem (c : Fin 9) : [18,16,9,9,c.val] ∈ S00 := by
  revert c
  decide +kernel

theorem opening_no_small_fifth (Q : Nat → List Nat) (c : Nat) (T : List Nat)
    (hc : c<9) (hroot : Q 0 = [18,16,9,9,c] ++ T)
    (hE : ∀ i, i<10 → Accept (tableFrame i) (Q i) (Q (i+1))) : False := by
  have p00 : HasPrefix S00 (Q 0) := ⟨[18,16,9,9,c],root_mem ⟨c,hc⟩,T,hroot⟩'''.splitlines()
for t in range(10):
    lines += [f'  have p{t+1:02d} := transfer (tableFrame {t}) S{t:02d} S{t+1:02d}',
              f'    (Q {t}) (Q {t+1}) (by decide) (by decide) (by decide)',
              f'    check{t:02d} p{t:02d} (hE {t} (by decide))']
lines += '''  obtain ⟨P,hP,_,_⟩ := p10
  exact List.not_mem_nil hP

theorem first228_fifth_at_least_nine (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (c : Nat) (T : List Nat)
    (hroot : Q (76*k.val) = [18,16,9,9,c] ++ T) : 9≤c := by
  by_cases hc : 9≤c
  · exact hc
  apply False.elim
  have hl := (literal_first228_iff_original Q).mpr h
  apply opening_no_small_fifth (fun i => Q (76*k.val+i)) c T (by omega)
    (by simpa only [Nat.add_zero] using hroot)
  intro i hi
  have ht : 76*k.val+i<228 := by omega
  have hm : (76*k.val+i)%76=i := by omega
  have hz : (76*k.val+i+1)%228=76*k.val+(i+1) := by omega
  simpa only [hm,Nat.mod_eq_of_lt ht,hz] using hl (76*k.val+i) ht

#print axioms root_mem
#print axioms opening_no_small_fifth
#print axioms first228_fifth_at_least_nine
end N228Head1816FifthLower
'''.splitlines()
source = '\n'.join(lines)+'\n'
(OUT / 'LowerNine.lean.txt').write_text(source)
manifest = {
 'status':'UNCOMPILED_SOURCE_ONLY_EXTRACTED_SAVED_GRAPH',
 'origin_indices':ids,'origin_prefixes':[result['starts'][i] for i in ids],
 'source_result_sha256':hashlib.sha256(result_path.read_bytes()).hexdigest(),
 'phase_input_sha256':inputs,'extracted_frontier_sizes':[len(s) for s in states],
 'states':states,'source_sha256':hashlib.sha256(source.encode()).hexdigest(),
 'source_bytes':len(source.encode()),'module':'P196.N228Head1816Fifth.LowerNine',
 'namespace':'N228Head1816FifthLower','public_theorem_count':13,
 'new_searches':0,'new_transition_evaluations':0,'native_invocations':0,
 'extraction_script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
(OUT / 'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({k:manifest[k] for k in ['status','extracted_frontier_sizes','source_sha256','source_bytes','public_theorem_count','new_searches','new_transition_evaluations']}))
