from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
PARENT = ROOT.parent / '1889-incoming' / 'OneEightEightNineIncoming.lean'
SOURCE = ROOT / 'TenSevenTenEightIncoming.lean'
NS = 'P196.Actual196NongrowthAdjacency.TenSevenTenEightIncoming'
FIRST = 'actual196_ten_seven_ten_eight_growing_history'
SECOND = 'actual196_one_eight_eight_nine_zero_history'

def raw_type(text, name):
    match = re.search(r'^theorem ' + re.escape(name) + r'(?P<raw>[\s\S]+?) := by\n', text, re.M)
    assert match, name
    return match.group('raw')

text = SOURCE.read_text()
first_raw = raw_type(text, FIRST)
parent_raw = raw_type(PARENT.read_text(), 'actual196_one_eight_eight_nine_growing_selection')
conclusion = first_raw.split(' :\n', 1)[1]
rename = {'e': 'a', 'K': 'N', 'k': '(k-1)', 'W': 'K', 'd': 'e'}
inner = re.sub(r'\b(e|K|k|W|d)\b', lambda m: rename[m.group()], conclusion)
inner = '\n'.join('    ' + line for line in inner.splitlines())
second_raw = parent_raw + ' ∧\n      (p=0 →\n' + inner + ')'
proof = '''
  obtain ⟨e,K,p,r,can,ad,width,room,hp,hr,next,join,one,word,
    low1,low2,low3,low4,high1,high2,high3,tail,selected,center⟩ :=
    OneEightEightNineIncoming.actual196_one_eight_eight_nine_growing_selection
      k W d hW hcanon hprefix
  refine ⟨e,K,p,r,can,ad,width,room,hp,hr,next,join,one,word,
    low1,low2,low3,low4,high1,high2,high3,tail,selected,center,?_⟩
  intro pZero
  have rZero := selected pZero
  have entrance : wordPrefix (columnSum e K) 4=[10,7,10,8] := by
    simpa only [pZero,rZero,Nat.mul_zero,Nat.add_zero] using word
  exact actual196_ten_seven_ten_eight_growing_history
    (k-1) K e (by omega) can entrance
'''
if re.search(r'^theorem ' + SECOND + r'\b', text, re.M):
    assert raw_type(text, SECOND) == second_raw
else:
    marker = '\nend ' + NS + '\n'
    assert text.count(marker) == 1
    text = text.replace(marker, '\ntheorem ' + SECOND + second_raw + ' := by\n' + proof + marker)
    text += '\n#print axioms ' + NS + '.' + SECOND + '\n'
    SOURCE.write_text(text)

callers = ['k', 'W', 'd', 'hW', 'hcanon', 'hprefix']
endpoints = [{'name': NS + '.' + name, 'raw_type': raw_type(text, name), 'callers': callers}
             for name in [FIRST, SECOND]]
header = text[text.index('open Lychrel196'):text.index('\ntheorem ')]
audit = 'import ' + NS + '\n\nnamespace P196.Root95TenSevenTenEightAudit\n' + header + '\n'
for ep in endpoints:
    audit += '\nexample' + ep['raw_type'] + ' := by\n  exact ' + ep['name'] + ' ' + ' '.join(ep['callers']) + '\n'
audit += '\nend P196.Root95TenSevenTenEightAudit\n\n'
audit += '\n'.join('#print axioms ' + ep['name'] for ep in endpoints) + '\n'
(ROOT / 'ImportedAudit.lean').write_text(audit)

def pin(path):
    data = path.read_bytes()
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}

record = {'status': 'SOURCE_ONLY_UNCOMPILED', 'source': pin(SOURCE),
          'audit': pin(ROOT / 'ImportedAudit.lean'), 'endpoints': endpoints,
          'whole_1889_parent_type_is_literal_prefix': second_raw.startswith(parent_raw),
          'whole_1889_parent_type_bytes': len(parent_raw.encode()),
          'suppliers': [
              {'module': 'P196.Actual196NongrowthAdjacency.OneEightEightNineIncoming',
               'commit': '77474e1f1a0072907737d024384d88a1f17b0ce0',
               'source_git_blob': '447c0becd84cf264013edfffec38398273a2dccb',
               'source_review_commit': '04022bda90d9c939098e2a8056b70d23ffb5ffa5',
               'object': None},
              {'module': 'P196.Actual196NongrowthAdjacency.TenSevenTenGrowingSelection',
               'commit': '77474e1f1a0072907737d024384d88a1f17b0ce0',
               'source_git_blob': '773a1687312de5e4fea8dbc080581ee8a015eae4',
               'source_review_commit': '49ff95304c154f1b130391ef875ef8349c31066b',
               'native_status': 'COMPILE_REPLAY_FULL_AUDIT_PASS',
               'native_evidence_relative_path': 'research/checkpoints/actual196-ten-seven-ten-growing-selection/native',
               'object': {'bytes': 313608,
                  'git_blob': 'bf0eec0f6eb7513ec7b756fe3da3f0bb7fa8a830',
                  'sha256': '2ccf6e2053c54b1cbf0b5160cfc9a01a9d7631437448f0545e9ede47ad75b9c4'}}],
          'accepted_balance_supplier': 'bf6ea72174ebcf444e78c7c3650fa047d792c54d',
          'accepted_general_head10_frame_supplier': '8d8d557958d24134f4f81794039e78aa48672d59',
          'accepted_provider_map': {'commit': '284ff6eee29ac38cdd60aa4e71c37ca5ab96231a',
             'path': 'research/checkpoints/actual196-10710-strict-lint-repair/REVIEWED_REPAIR_MANIFEST.json',
             'git_blob': 'ca2adece8e0e5be70e9a77dbc3db4ff1f8f03883'}}
(ROOT / 'API_BINDINGS.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps({'source': record['source'], 'audit': record['audit'],
    'public_type_bytes': [len(e['raw_type'].encode()) for e in endpoints],
    'caller_counts': [len(e['callers']) for e in endpoints],
    'parent_literal': record['whole_1889_parent_type_is_literal_prefix']}))
