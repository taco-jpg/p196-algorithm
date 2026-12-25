from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parent
PARENT = ROOT.parent / 'after_first_four' / 'final'
MOD = 'P196.Direct196Nongrowth.ElevenSixFourteenAfterFirstFourCenterGap'
PARENT_MOD = 'P196.Direct196Nongrowth.ElevenSixFourteenAfterFirstFour'
NAME = 'same_rows_first_four_center_gap'
ENDPOINT = MOD + '.' + NAME
SOURCE_NAME = 'ElevenSixFourteenAfterFirstFourCenterGap.lean.txt'

def pin(text):
    raw = text.encode('utf-8')
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}

def dump(name, data):
    (ROOT / name).write_text(json.dumps(data, ensure_ascii=False, indent=2) + '\n')

parent_source = (PARENT / 'ElevenSixFourteenAfterFirstFour.lean.txt').read_text()
parent_audit = (PARENT / 'ImportedAudit.lean.txt').read_text()
parent_meta = json.loads((PARENT / 'ENDPOINTS.json').read_text())
parent_inputs = json.loads((PARENT / 'HELPER_INPUTS.json').read_text())
assert pin(parent_source)['sha256'] == '5f6c2678bee2d50483bb71b7298109587eb9bc8e8619097fa3c6144d8550142c'
assert pin(parent_audit)['sha256'] == 'd46a12a41eb165c85b6ef4900e128ecc033d36e7e30824a045e04b05be3ae67a'
public = parent_inputs['public']['type'].split('\n', 1)[1]
params, parent_goal = public.split(' :\n', 1)
expanded = parent_meta['type_examples'][0].removeprefix('example\n').split(' := by\n', 1)[0]
audit_params, audit_parent_goal = expanded.split(' :\n', 1)
old_argument = '    (hFour : u (i+1) = 4)\n'
extra_argument = old_argument + '    (hhalf : i+1<A/2)\n'
assert params.count(old_argument) == audit_params.count(old_argument) == 1
new_params = params.replace(old_argument, extra_argument)
new_audit_params = audit_params.replace(old_argument, extra_argument)
goal = '    (\n' + parent_goal + '\n    ) ∧ (i+1)+1<A/2'
audit_goal = '    (\n' + audit_parent_goal + '\n    ) ∧ (i+1)+1<A/2'
opens = '''open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
open P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun
open P196.Direct196Nongrowth.ElevenSixFourteenUniformFirstFourTransition
open P196.Direct196Nongrowth.ElevenSixFourteenAfterFirstFour
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
'''
helpers = (ROOT / 'HELPERS.lean.txt').read_text()
body = (ROOT / 'PUBLIC_PROOF.lean.txt').read_text()
source = 'import ' + PARENT_MOD + '\n\nnamespace ' + MOD + '\n' + opens + '\n'
source += helpers + '\n' + 'theorem ' + NAME + '\n' + new_params + ' :\n' + goal + ' := by\n' + body
source += '\n#print axioms ' + NAME + '\n\nend ' + MOD + '\n'
audit_header = 'import ' + MOD + '\n' + opens + '\n'
example = 'example\n' + new_audit_params + ' :\n' + audit_goal + ' := by\n'
example += '  exact ' + ENDPOINT + ' a e u A E L i k ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hroom hstate hFour hhalf hNextRoom hNextQ\n'
audit = audit_header + example + '\n#print axioms ' + ENDPOINT + '\n'
(ROOT / SOURCE_NAME).write_text(source)
(ROOT / 'ImportedAudit.lean.txt').write_text(audit)
dump('ENDPOINTS.json', {'module': MOD, 'imports': [PARENT_MOD], 'endpoints': [ENDPOINT],
     'audit_layout': 'batched', 'audit_header': audit_header, 'type_examples': [example],
     'source': pin(source), 'audit': pin(audit),
     'status': 'SOURCE_ONLY_FULL_PARENT_CENTER_GAP_NATIVE_PENDING'})
dump('CONSTRUCTION.json', {'parent': PARENT_MOD, 'parent_source': pin(parent_source),
     'parent_audit': pin(parent_audit), 'original_params': params,
     'original_expanded_params': audit_params, 'new_params': new_params,
     'new_expanded_params': new_audit_params, 'parent_conclusion': parent_goal,
     'expanded_parent_conclusion': audit_parent_goal, 'conclusion': goal,
     'expanded_conclusion': audit_goal, 'added_premise': 'i+1<A/2',
     'added_conclusion': '(i+1)+1<A/2', 'native_executions': 0})
(ROOT / 'context').mkdir(exist_ok=True)
for name in ['ElevenSixFourteenAfterFirstFour.lean.txt', 'ImportedAudit.lean.txt',
             'ENDPOINTS.json', 'HELPER_INPUTS.json']:
    (ROOT / 'context' / name).write_text((PARENT / name).read_text())
(ROOT / 'lean_source.py').write_text((PARENT / 'lean_source.py').read_text())
print(json.dumps({'module': MOD, 'source': pin(source), 'audit': pin(audit)}, indent=2))
