from pathlib import Path
import hashlib, json

ROOT = Path('/workspace/scratch/494839441414')
OUT = ROOT / 'semantic_third79_certificate_preparation'
OLD = ROOT / 'semantic_terminal79_preparation'
FIN = ROOT / 'semantic_terminal79_finite_preparation/generated_attempt01'

def pin(b):
    if isinstance(b, str): b = b.encode()
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(),
            'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest()}

def save(name, obj):
    text = json.dumps(obj, ensure_ascii=False, indent=2) + '\n'
    (OUT/name).write_text(text)
    return pin(text)

def record(text, module, path, name, kind, end_marker):
    start = text.index(kind + ' ' + name)
    end = text.index(end_marker, start)
    while text[end-1].isspace(): end -= 1
    end += 1
    full = text[start:end]
    delim = ':= by' if kind == 'theorem' else ':='
    a, b = full.split(delim, 1)
    return {'name': name, 'kind': kind, 'module': module, 'source_file': path,
            'source': pin(text), 'start_byte': len(text[:start].encode()),
            'end_byte': len(text[:end].encode()), 'full': full, 'type': a.rstrip(),
            'body': b, 'delimiter': delim, 'full_pin': pin(full),
            'type_pin': pin(a.rstrip()), 'body_pin': pin(b), 'private': False}

source_path = 'source/P196/W20ScalarT240/Terminal53Stronger79CertificateConsumer.lean.txt'
source = (OUT/source_path).read_text()
assert pin(source)['git_blob'] == '11cf5894b3c3615bbf750ecfb00db3b6034cfb09'
module = 'P196.W20ScalarT240.Terminal53Stronger79CertificateConsumer'
own = [record(source, module, source_path, 'terminalGuard', 'def', '\n/-- The endpoint'),
       record(source, module, source_path, 'caps_terminal_guard', 'theorem', '\n/-- Conditional'),
       record(source, module, source_path, 'caps_late_negative_certificate_excluded', 'theorem', '\n#print axioms')]
prior = json.loads((OLD/'COMPLETE_API.json').read_text())
names = {'headGuard', 'caps_actual_head_guard79', 'capsB', 'advance', 'PrefixTree',
         'members', 'treeStepClaim', 'caps_tree_forward_mem78'}
called = [a for a in prior['own']+prior['called'] if a['name'] in names]
actual_path = 'source/P196/W20ScalarT240/Terminal65FourPrefixThrough79Actual.lean.txt'
actual = (FIN/actual_path).read_text()
assert pin(actual)['git_blob'] == 'f2cd8ac3f316754d6d27d288944e0017496b431a'
called.append(record(actual, 'P196.W20ScalarT240.Terminal65FourPrefixThrough79Actual',
                     'reference/Terminal65FourPrefixThrough79Actual.lean.txt',
                     'caps_phase65_retained_four_prefix', 'theorem', '\ntheorem caps_phase65_excluded'))
files = {}
checks = []
for a in called:
    if a['source_file'] == 'reference/Terminal65FourPrefixThrough79Actual.lean.txt': raw = actual.encode()
    else: raw = (OLD/a['source_file']).read_bytes()
    assert pin(raw) == a['source']
    assert raw[a['start_byte']:a['end_byte']].decode() == a['full']
    assert pin(a['full']) == a['full_pin']
    assert pin(a['type']) == a['type_pin']
    assert pin(a['body']) == a['body_pin']
    target = OUT/'called_sources'/Path(a['source_file']).name
    target.parent.mkdir(parents=True,exist_ok=True); target.write_bytes(raw)
    files[str(target.relative_to(OUT))] = a['source']
    checks.append({'name':a['name'],'source':a['source'],'complete_interval':True,
                   'full_type_body_pins':True})

api = save('COMPLETE_API.json', {'schema':'p196-third79-conditional-late-consumer-api-v1',
    'status':'AUTHOR_COMPLETE_SOURCE_ONLY_NOT_INVOKED','own':own,'called':called,
    'direct_called_count':len(called),'source_files':files,
    'namespace':'W20ScalarT240.Terminal53Stronger79',
    'standard_names':['Bool.and_eq_true','decide_eq_true_eq','List.not_mem_nil'],
    'type_split':'Theorem separators are complete := by boundaries, not inner let assignments.',
    'native_status':'NOT_INVOKED'})
comparison = save('AUTHOR_COMPARISON.json', {'schema':'p196-third79-conditional-late-consumer-author-checks-v1',
    'status':'STATIC_SOURCE_INTERVAL_CHECKS_PASS','checks':checks,
    'own_declarations':len(own),'full_called_declarations':len(called),
    'actual_transport_phases':list(range(53,65)),
    'same_row':'Every source and target is rows.getD(b+s), with the original actual carry supplied by caps_tree_forward_mem78.',
    'finite_certificate_replays':0,'Lean_invocations':0,'query_invocations':0})
argument = save('ARGUMENT_AND_OBLIGATIONS.json', {
    'schema':'p196-third79-conditional-late-consumer-obligations-v1',
    'existing_endpoint':{'theorem':'W20ScalarT240.Terminal65FourPrefixThrough79.caps_phase65_retained_four_prefix',
                         'source':pin(actual),'hypotheses':'capsB=true, b=0 or80 or160, width>=4'},
    'new_source':pin(source),'source_status':'NOT_INVOKED',
    'purpose':'Consume the existing complete phase65 live45 predicate on the SAME actual four-prefix at the end of a late53..65 negative certificate.',
    'retained_hypotheses':['The same capsB width rows=true','The same base b=0 or80 or160','Explicit 15<=width'],
    'no_original15_width_derivation':True,
    'depth_schedule':{str(s):7-(s-53)//4 for s in range(53,66)},
    'remaining_obligations':[
      'Twelve complete finite treeStepClaim certificates, source phases53..64, using terminalGuard.',
      'The terminal tree has members=[] at65.',
      'The earlier third-column certificate supplies actual Q53.take7 membership, retaining the SAME original incoming preimage and c22/c23/c24 context.',
      'Every reused one/two-column dead branch has its existing complete implication available; absent or pending memo entries are not negatives.',
      'All newly emitted finite source obligations still require independent source review and native verification.'
    ],
    'conditional_conclusion':'Actual Q53.take7 cannot be a member of the supplied negative tree.',
    'not_claimed':['No stronger79 root exclusion is claimed by this conditional source.','No complete cap construction is asserted.','No query, recurrence, census, fixture or compiler was invoked.'],
    'completed_result_independence':'This source was prepared before the sole stronger79 result and does not import computational classifications.',
    'prior_peers':{'finite126':'eeadeab083b34964fa4bacd4f2d94e33aed34e30','terminal_data':'0c345584e7e24d25673ca7ea0c68c071ef3ac0c2'},
    'publication_scope':'New source and author metadata only; no native cohort mutation.'})
manifest = save('MANIFEST.json', {'schema':'p196-third79-conditional-late-consumer-manifest-v1',
    'status':'AUTHOR_SOURCE_PACKET_PENDING_INDEPENDENT_PEER','source':pin(source),'module':module,
    'namespace':'W20ScalarT240.Terminal53Stronger79','own_declarations':3,'prints':2,
    'api':api,'comparison':comparison,'argument':argument,'Lean_invocations':0,'query_invocations':0})
entries=[]
for p in sorted(OUT.rglob('*')):
    if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json','PUBLICATION.json']:
        entries.append({'path':str(p.relative_to(OUT)),**pin(p.read_bytes())})
index=save('INDEX.json',{'schema':'p196-exact-file-index-v1','files':entries})
handoff=save('HANDOFF.json',{'schema':'p196-third79-conditional-late-consumer-handoff-v1',
    'manifest':manifest,'index':index,'source':pin(source),'api':api,'argument':argument,
    'source_status':'NOT_INVOKED','independent_peer':'PENDING',
    'next_priority':'Independent saved-data audit of the sole stronger79 result24ce, then concrete certificate extraction without query replay.'})
print(json.dumps({'source':pin(source),'api':api,'manifest':manifest,'index':index,'handoff':handoff,'files':len(entries)},indent=2))
