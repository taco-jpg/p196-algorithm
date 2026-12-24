"""Render the immutable prefix17 discovery as direct Lean kernel certificates.

This renderer does not import or evaluate the prefix transition routine.
"""
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
DISCOVERY = HERE.parent / 'prefix1741317_once'
digest = lambda b: hashlib.sha256(b).hexdigest()
literal = lambda x: json.dumps(x, separators=(',', ':'))
raw = (DISCOVERY / 'result.json').read_bytes()
assert digest(raw) == 'c97731431a6b1dfbd902167a2c16cd6978cb54939900ac65f44262849081c364'
r = json.loads(raw)
states = r['states']
assert r['status'] == 'EMPTY_EXACT_PREFIX_RELAXATION'
assert states[0] == [[17, 4, 13, 17]] and states[-1] == []
assert len(states) == 11 and max(map(len, states)) == 23
ns = 'N228RootPrefix1741317'
module = 'P196.' + ns
header = f'''namespace {ns}
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

'''
files = {}
endpoints = {}
files['Data'] = 'import Init\n\nnamespace ' + ns + '\n\n'
files['Data'] += '\n'.join(
    f'def prefixes{t} : List (List Nat) := {literal(rows)}\n'
    for t, rows in enumerate(states))
files['Data'] += '\nend ' + ns + '\n'
for start in (0, 4, 8):
    name = f'Phase{start:02d}'
    if start == 0:
        source = f'''import {module}.Data
import P196.N152CarrySeparation.ShortRenewalGate
import P196.N76LiteralBridge.PeriodicAdapter

'''
    else:
        source = f'import {module}.Phase{start-4:02d}\n\n'
    source += header
    for t in range(start, min(start + 4, 10)):
        source += f'''theorem checked{t} :
    stepCheck (tableFrame {t}) prefixes{t} prefixes{t+1} = true := by
  decide +kernel

theorem step{t} (Q Z : List Nat) (hE : Accept (tableFrame {t}) Q Z)
    (hp : HasPrefix prefixes{t} Q) : HasPrefix prefixes{t+1} Z :=
  transfer (tableFrame {t}) prefixes{t} prefixes{t+1} Q Z
    (by decide) (by decide) (by decide) checked{t} hp hE

'''
        endpoints[f'{ns}.checked{t}'] = f'{module}.{name}'
    source += ''.join(f'#print axioms checked{t}\n' for t in range(start, min(start + 4, 10)))
    files[name] = source + f'end {ns}\n'
source = f'import {module}.Phase08\n\n' + header
source += '''/-- Ten actual original opening edges exclude this four-cell prefix,
with arbitrary remaining physical tail and no width, mass, or entry premise. -/
theorem no_literal_ten (Q : Nat → List Nat) (T : List Nat)
    (hroot : Q 0 = [17,4,13,17] ++ T)
    (hE : ∀ t, t < 10 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have h0 : HasPrefix prefixes0 (Q 0) := ⟨[17,4,13,17],by decide,T,hroot⟩
'''
for t in range(10):
    source += f'  have h{t+1} := step{t} (Q {t}) (Q {t+1}) (hE {t} (by decide)) h{t}\n'
source += '''  obtain ⟨S,hS,_,_⟩ := h10
  exact List.not_mem_nil hS

theorem no_original_ten (Q : Nat → List Nat) (T : List Nat)
    (hroot : Q 0 = [17,4,13,17] ++ T)
    (hE : ∀ t, t < 10 → mwedgeOK 10 (localEdge t (Q t) (Q (t+1))) = true) : False := by
  apply no_literal_ten Q T hroot
  intro t ht
  exact (table_accept_iff_original t (by omega) _ _).mpr (hE t ht)

/-- Roots0,76,152 are independently indexed; their words need not coincide. -/
theorem first228_no_prefix1741317 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat) :
    Q (76*k.val) ≠ [17,4,13,17] ++ T := by
  intro hroot
  have hl := (literal_first228_iff_original Q).mpr h
  apply no_literal_ten (fun i => Q (76*k.val+i)) T
    (by simpa only [Nat.add_zero] using hroot)
  intro i hi
  have ht : 76*k.val+i < 228 := by omega
  have ht' : 76*k.val+i+1 < 228 := by omega
  have hm : (76*k.val+i)%76=i := by omega
  have hz : (76*k.val+i+1)%228 = 76*k.val+(i+1) := by omega
  have he := hl (76*k.val+i) ht
  simpa only [hm,Nat.mod_eq_of_lt ht,hz] using he

#print axioms no_literal_ten
#print axioms no_original_ten
#print axioms first228_no_prefix1741317
end N228RootPrefix1741317
'''
files['Basic'] = source
for name in ('no_literal_ten', 'no_original_ten', 'first228_no_prefix1741317'):
    endpoints[f'{ns}.{name}'] = f'{module}.Basic'
folder = HERE / 'P196' / ns
folder.mkdir(parents=True, exist_ok=False)
rows = []
for name, text in files.items():
    path = folder / f'{name}.lean'
    path.write_text(text)
    rows.append({'module': f'{module}.{name}', 'path': f'P196/{ns}/{name}.lean',
                 'sha256': digest(text.encode()), 'bytes': len(text.encode()),
                 'imports': [line[7:] for line in text.splitlines() if line.startswith('import ')]})
manifest = {
    'schema': 'p196-prepared-original-prefix-proof-v1', 'status': 'PREPARED_NOT_COMPILED',
    'namespace': ns,
    'scope': 'For every original First228 Q and independent k:Fin3, Q(76*k.val) cannot begin [17,4,13,17], with arbitrary remaining physical tail. Ten actual opening edges; no width/fifth/equal-root premise.',
    'sources': rows, 'endpoint_modules': endpoints,
    'saved_result_sha256': digest(raw), 'counts': r['counts'],
    'new_discovery_transition_evaluations': 162,
    'transition_recomputations_during_preparation': 0,
    'maximum_source_rows_per_check': 23, 'kernel_step_checks': 10,
    'generator_sha256': digest(Path(__file__).read_bytes()),
    'renderer_reference': {'git_blob': 'ef89a40a84aa29f5402f3c51366a60ffb0ce2afb',
                          'sha256': 'c93850ccf1f7b6a1d240e7f939c78165c4aecc2ab88f126ab50e9af013297501',
                          'adaptation': 'Ten saved phases partitioned into4,4,2 edges; each source family has at most23 rows, so no chunk association or index calculation is needed.'},
    'adapter_reference': {'git_blob': 'cf482fef0235467ae7de69abcd8953d94eb2b9fb',
                          'sha256': 'e574272091eca969a4796e240eb04f7ce0b1f7a1d55ac9415d80b993440c789b',
                          'changes': 'Namespace/prefix, ten-edge cutoff, and local step names; original all3-root adapter body preserved.'},
    'original_queries': 0, 'Lean_launches': 0, 'retirement_allowed': False,
    'P196_status': 'UNRESOLVED'}
(HERE / 'prepared_manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
print(json.dumps(manifest))
