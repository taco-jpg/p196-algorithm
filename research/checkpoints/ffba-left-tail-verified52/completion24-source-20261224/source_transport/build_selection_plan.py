"""Bind reviewed source bytes to the original Completion23 nonpass set.

This is metadata assembly. It never executes Lean, a checker, or a census.
"""
from pathlib import Path
import hashlib, importlib.util, json, re, sys
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
PROV = HERE.parent
OLD = PROV / 'completion23_source_preparation/frozen'
P = 'P196.UniformCapLeftTailDynamics.'
sha = lambda b: hashlib.sha256(b).hexdigest()
enc = lambda j: (json.dumps(j, indent=2, sort_keys=True, ensure_ascii=False)+'\n').encode()
def js(p): return json.loads(Path(p).read_bytes())
def pin(p, expected=None):
    b = Path(p).read_bytes(); b.decode('utf-8')
    assert expected is None or sha(b) == expected, (str(p), sha(b), expected)
    return sha(b)
lexer_path = PROV/'accepted311_intake_preparation/frozen/prior298/prior289/prior284/prior278/prior270/prior255/lean_source.py'
pin(lexer_path, '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764')
spec = importlib.util.spec_from_file_location('selection24_lexer', lexer_path)
lexer = importlib.util.module_from_spec(spec); spec.loader.exec_module(lexer)
def endpoints(path):
    scopes=[]; out=[]
    for line in lexer.strip(Path(path).read_text()).splitlines():
        m=re.match(r'^\s*namespace\s+([A-Za-z0-9_.]+)\s*$', line)
        if m: scopes.append(m.group(1)); continue
        if re.match(r'^\s*section(?:\s+[A-Za-z0-9_.]+)?\s*$', line): scopes.append(None); continue
        if re.match(r'^\s*end(?:\s+[A-Za-z0-9_.]+)?\s*$', line): assert scopes; scopes.pop(); continue
        m=re.match(r'^\s*#print\s+axioms\s+([A-Za-z0-9_.\x27]+)\s*$', line)
        if m:
            n=m.group(1); pre='.'.join(s for s in scopes if s)
            out.append(n if n.startswith('UniformCapLeftTailDynamics.') else pre+'.'+n if pre else n)
    assert not scopes and len(out)==len(set(out))
    return out
def review(path, expected):
    pin(path, expected); r=js(path)
    assert any(str(r.get(k,'')).startswith('PASS') for k in ['verdict','status'])
    return {'path':str(path), 'sha256':expected}
def hist(path, rel): return {'path':str(path), 'archive_path':rel, 'sha256':pin(path)}
old=js(OLD/'manifest.json'); oldrows={r['module']:r for r in old['targets']}
gate_path=PROV/'completion23_root_terminal/original_gate.json'
pin(gate_path, 'f98cb3937009cd83001e59d6e8ceec6763bbf4ff0452f6c807713eed8939ea4b')
gate=js(gate_path)
repairs={}
root_review=PROV/'completion23_root_repairs_static_review_d3e6_56b0/review.json'
for short, expected in [
 ('RootEightClosingSixEighteenPhaseEightPredecessor','56b094392681e104180573e6f944ba60db31923cf3fb5e80ff78844756a573f8'),
 ('RootEightClosingSixLateNineArm','d3e6e18fa08bace2e96935922497d1eecc53e77ecd866b22c5f1f769b9e0f4d1')]:
    folder=PROV/'completion23_root_repairs'/short
    repairs[P+short]=(folder/'source.lean', expected,
        review(root_review,'43f0526cded56b8bd25e07b7b9baabb4682997e969ccdb607fffeb1229d0cdc4'),
        [hist(p,p.name) for p in sorted(folder.iterdir()) if p.is_file() and p.name not in ['source.lean','source_before.lean','original_receipt.json','original_compile.log']],
        {'commit':'9b05f7982fa3e3aa96b594b6225a7ffdab86e28b','prefix':'research/checkpoints/ffba-left-tail-verified52/completion23-terminal-51701830893-20261224/repairs'})
for short,folder,filename,expected,peer,peerpin in [
 ('RootEightFifthFourPhaseFive','fifth_four_phase5_completion23_quotient_repair','RootEightFifthFourPhaseFive.lean','10c4ea54ee322982b2349ae1742976cb2e95a9683ffa9bd024366bb05db90379','fifth_four_phase5_static_review_10c4ea54/review.json','eb0a7acf174e12dba525c7e01706c0c7e3d0e2eb1ffe045c69f070dc55ada548'),
 ('RootEightClosingSeventeenEighteenRelay','j17_relay_completion23_no_goals_repair','RootEightClosingSeventeenEighteenRelay.lean','739d4a3b7f9d18bb73f51a126aef42531ab99ed572db3c775313ac21075c3313','j17_relay_static_review_739d4a3b/review.json','bef29e1e4bd941a5fbffd8ac1d126040f57cd65c9308d2f6dff8b1394d6e6ada')]:
    folder=PROV/folder
    repairs[P+short]=(folder/filename,expected,review(PROV/peer,peerpin),
        [hist(p,p.name) for p in sorted(folder.iterdir()) if p.is_file() and p.name in ['repair.json','proof_only.diff','repair_before_header_count.json','header_count_correction.json']],
        {'local_reviewed_packet':str(folder),'publication_status':'EXACT_REVIEWED_BYTES_PRESERVED_IN_THIS_PACKET',
         'independent_review_adoption_commit':'07d6caf2b8819f0f7e63c21592c0edbc95996f81'})
previous=[]
preventive_path=HERE/'blocked_preventive_sources.json'
preventive=js(preventive_path) if preventive_path.exists() else {}
for record in gate['targets']:
    if record['status']=='PASSED': continue
    module=record['module']; r=oldrows[module]
    if record['status']=='FAILED_NOT_ACCEPTED':
        path,expected,peer,history,origin=repairs[module]; pin(path,expected)
        previous.append({'module':module,'source_path':str(path),'source_sha256':expected,'reviews':[peer],'history_files':history,'origin':origin})
    else:
        assert record['status']=='BLOCKED_MISSING_ACCEPTED_IMPORTS'
        if module in preventive:
            entry=preventive[module]
            assert entry['original_source_sha256']==r['source_sha256']
            pin(entry['source_path'],entry['source_sha256'])
            assert entry['source_sha256']!=r['source_sha256']
            for item in entry['reviews']: review(Path(item['path']),item['sha256'])
            for item in entry['history_files']: pin(item['path'],item['sha256'])
            previous.append({'module':module,**entry,'preventive_delta':True})
        else:
            previous.append({'module':module,'source_path':str(OLD/r['source_path']),'source_sha256':r['source_sha256'],'reviews':[],'history_files':[],'origin':r['provenance']})
assert len(previous)==16 and len(repairs)==4
new=[]; lineage=[]
def group(folder, rows, peer, peerpin, scope, origin):
    peer_record=review(PROV/peer,peerpin)
    for short,expected in rows:
        path=PROV/folder/(short+'.lean'); pin(path,expected)
        eps=endpoints(path); assert eps
        new.append({'module':P+short,'source_path':str(path),'source_sha256':expected,
            'endpoints':eps,'reviews':[peer_record],'scope':scope,
            'origin':{**origin,'source_file':short+'.lean'}})
group('head_pullback_static_review_772a_f7de',[
    ('RootEightClosingSeventeenHeadEdges','772ac8878d677aba1e6e3c99d466667b4ccf09e649b5786609eb64bdda07f8bf'),
    ('RootEightClosingSeventeenEighteenHeads','f7dec389e846a88cb90332628eae1cee02a27c77e619f689c3c926a59069edc3')],
    'head_pullback_static_review_772a_f7de/review.json','9916b567c57093db8911d6f7d26c0b9e9d10acdede7b2d7abfe6a5bbfdaaf819',
    'new_same_Q_j17_closing_opening_head_coupling',
    {'commit':'ee08ce94d91f6dc97f8d7c8639f8ad9da77b5a04','prefix':'research/checkpoints/ffba-left-tail-verified52/completion22-tail-repairs-and-reviews-20261224/head_pullback','review_publication':'69a25a233fc51958e2fbb8057e71ca2ba5db72e9'})
group('completion23_root_continuation/head_port_controls',[
    ('RootEightClosingOpeningHeadControls','6ecfe861e91c5ac8559ca424e477dabed0a57968977692eb23d9589d20ab9e8a')],
    'closing_opening_head_controls_static_review_6ecfe861/review.json','7756748089b77e55b5b7f59ef9d442b39b703eee7ea79d76940e0cce24427aa9',
    'new_local_word_algebra_controls_no_physical_return_claim',
    {'commit':'69a25a233fc51958e2fbb8057e71ca2ba5db72e9','prefix':'research/checkpoints/ffba-left-tail-verified52/j17-head-review-and-local-controls-20261224'})
group('fifth_four_closing_prefix_candidate',[
    ('RootEightClosingFourPrefixEdges','3ad41098a3fd1c7bb63575a6241ecd8438bb9475f76ba037055e8a9a2e43e3d7'),
    ('RootEightClosingFourPrefix','799ec7571f8749e8144b92ba19c8d9bedec75435ea658b97db2579ca8f41d591')],
    'fifth_four_closing_prefix_static_review_3ad41098_799ec757/review.json','8d567f95f111004c914ea7101e3d43184d6a79a4de5d3a11bd8c48b452a2a276',
    'new_same_Q_fifth_four_full_closing_prefix',
    {'source_comment':'https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8052059237','source_comment_sha256':'04dbe61883d395d8f04b9fe953d56b10dc4fc2be569848e8bccce4217f3cdbf6','publication_status':'EXACT_REVIEWED_BYTES_PRESERVED_IN_THIS_PACKET'})
group('completion23_root_continuation/j18_head_coupling',[
    ('RootEightClosingSixEighteenHeadEdges','81f9d7548ad1b795d3b7e7c15e38b32969945072834976fd9932bb05f0f5e795'),
    ('RootEightClosingSixEighteenHeads','d546c14df80d49a1530c0db0bee4fbaf9d8518c84cb78e364b0629c65725c81b')],
    'j18_head_coupling_static_review_81f9_d546/review.json','899641568cd402e88b013f9b2ba82008b31cd139672552395d9ff04774cfa614',
    'new_same_Q_j18_closing_opening_head_coupling',
    {'local_packet':'provenance/completion23_root_continuation/j18_head_coupling','publication_status':'EXACT_REVIEWED_BYTES_PRESERVED_IN_THIS_PACKET'})
# Optional complete sources must arrive with their exact independent reviews.
# No unfinished mathematical draft is discovered or selected automatically.
optional_path=HERE/'optional_reviewed_sources.json'
if optional_path.exists():
    optional=js(optional_path)
    for row in optional['targets']:
        path=Path(row['source_path']); pin(path,row['source_sha256'])
        assert endpoints(path)==row['endpoints']
        for r in row['reviews']: review(Path(r['path']),r['sha256'])
        new.append(row)
    for item in optional.get('lineage_files',[]):
        pin(item['path'],item['sha256']); lineage.append(item)
for folder,names in [
    ('fifth_four_closing_prefix_candidate',['manifest.json','axiom_registry.json','original_eleven_output_receipt.json']),
    ('fifth_four_closing_prefix_static_review_3ad41098_799ec757',['dependency_bindings.json','source_readbacks.json']),
    ('completion23_root_continuation/j18_head_coupling',['manifest.json']),
    ('completion23_root_continuation/head_port_controls',['computational_diagnostics.json'])]:
    for name in names:
        path=PROV/folder/name
        assert path.exists(),str(path)
        lineage.append(hist(path,folder+'/'+name))
context=js(HERE/'context_binding.json')
plan={'schema':'p196-completion24-source-selection-plan/v1',
    'accepted352_core_sha256':context['accepted352_core_sha256'],
    'original_completion23_source_commit':'e5038d8a6064d18d1dcc58534195b414ca837719',
    'previous_targets':previous,'new_targets':new,'lineage_files':lineage,
    'excluded':['All fifteen actual Completion23 passes and all prior337 accepted modules',
        'Any unreviewed or unfinished late-prefix source not explicitly listed in optional_reviewed_sources.json',
        'Superseded failed source bytes selected only as immutable failure history'],
    'scope_notes':['Every physical consumer retains the SAME original Q, returning-family closure and actual shared-prefix carries.',
        'An explicitly reviewed preventive delta retains its original BLOCKED status and does not assert an own compilation failure.',
        'The three local head controls are conditional word-algebra witnesses, not physical-cap or full-return witnesses.',
        'The historical08b3 raw template is separately accepted outside the original337 core; it is not a new direct import.',
        'All four original failed sources and full original diagnostics remain in lineage; no failed predecessor is promoted.']}
(HERE/'selection_plan.json').write_bytes(enc(plan))
print(json.dumps({'previous_nonpasses':len(previous),'new_reviewed':len(new),
    'selected_modules':len(previous)+len(new),
    'endpoint_audits':sum(len(oldrows[r['module']]['endpoints']) for r in previous)+sum(len(r['endpoints']) for r in new),
    'plan_sha256':sha(enc(plan)),'compiler_calls':0,'checker_calls':0,'queries':0},indent=2))
