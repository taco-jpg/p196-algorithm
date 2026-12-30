from pathlib import Path
import hashlib, json, re

ROOT = Path('/workspace/scratch/494839441414')
HERE = ROOT / 'cp83_elevenfourteen1'
MODULE = 'Terminal16ElevenFourteenOneCut'

def pin(data):
    if isinstance(data, str):
        data = data.encode()
    return {'git_blob': hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),
            'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()}

def decl(path, name):
    text = path.read_text()
    start = re.search(r'^private theorem '+re.escape(name)+r'\b', text, re.M).start()
    tail = text[start:]
    end = re.search(r'\n(?:private theorem |theorem |/\*|/--|end W20ScalarT240\.)', tail)
    return (tail[:end.start()] if end else tail).rstrip()+'\n'

specs = [
    ('cp80_sources/Terminal20ThreeThreeTailRefinement.lean', 'ad1283c4f03dad2d7329dff05f4ab7359a049472',
     ['caps_edge','moving_output','stationary_output','partial_bounds','take_succ_getD']),
    ('cp82_elevenfourteen12/Terminal16ElevenFourteenTwelveCut.lean', '194a530d17a9dfbd447e0f442ef2a604b3aea6a3',
     ['phase14_seventeen_to_fifteen']),
    ('cp82_phase14lower/Terminal14SecondLowerBound.lean', '849c89e656da1a21d35d46f5c863705cb2975450',
     ['phase12_five_fourteen']),
    ('cp82_elevenfive10/Terminal16ElevenFiveThreeCut.lean', '265b28e16d817224bfab0ca5f328bc992f5589f4',
     ['phase12_eight_domain']),
]
helpers, records = [], []
for rel, source_blob, names in specs:
    source = ROOT / rel
    assert pin(source.read_bytes())['git_blob'] == source_blob
    for name in names:
        text = decl(source, name)
        helpers.append(text)
        records.append({'name': name, 'source_git_blob': source_blob,
                        'source_local_path': rel, 'declaration': pin(text),
                        'identity': 'Exact complete declaration text; no name or proof edits.'})
imports = ['PrefixWindowCaps','ExceptionalHead','WidthSix','JointPhysical',
           'MovingNineTail','Terminal14SecondLowerBound']
header = '\n'.join('import P196.W20ScalarT240.'+x for x in imports)+'\n\n'
header += '/-! Original16 [17,11,14,1] forces an actual12 moving regular-nine obstruction.\n'
header += 'Complete source only; native elaboration, kernel replay and axiom audit remain pending. -/\n'
header += 'namespace W20ScalarT240.'+MODULE+'\n'
header += 'open ExceptionalPrefix PrefixWindow45 JointChargeSupport\n'
header += 'set_option autoImplicit false\nset_option Elab.async false\n'
header += 'set_option maxHeartbeats 2000000\nset_option maxRecDepth 10000\n\n'
header += '\n'.join(helpers)+'\n'
(HERE/'HEADER.lean.txt').write_text(header)
scalars = (HERE/'SCALARS.lean').read_text()
scalars = scalars[scalars.index('private theorem '):scalars.rindex('\nend W20ScalarT240.')].rstrip()+'\n'
source = header+scalars+'\n'
for f in ['PRIOR14.lean.txt','PRIOR13.lean.txt','PRIOR12.lean.txt','PUBLIC.lean.txt']:
    source += (HERE/f).read_text().rstrip()+'\n\n'
source = source.rstrip()+'\n'
assert len(re.findall(r'^(?:private )?theorem ', source, re.M)) == 18
assert not re.search(r'\b(?:sorry|admit|native_decide)\b', source)
(HERE/(MODULE+'.lean')).write_text(source)
(HERE/'HELPER_IDENTITY.json').write_text(json.dumps({'schema':'p196-complete-helper-identity-v1',
    'source':pin(source),'copied_declarations':records,'count':8,
    'new_scalar_lemmas':6,'new_original_row_adapters':3,'public_endpoints':1},indent=2)+'\n')
print(json.dumps({'source':pin(source),'declarations':18,'imports':imports}))
