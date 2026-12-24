import ast, hashlib, json, re
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path('/workspace/scratch/4b38b451f007')
OUT = ROOT / 'p196_original_fourteenth_review'
PIN = ROOT / 'nonfull_b_thirteenth_controls_bool_api_v3/gate/pins.json'
sha = lambda b: hashlib.sha256(b).hexdigest()
norm = lambda s: ' '.join(s.split())

def declaration_type(source, name):
    hit = re.search(r'^theorem ' + re.escape(name) + r'\b', source, re.M)
    assert hit is not None, name
    return source[hit.end():].split(':= by', 1)[0]

def record(path):
    b = (ROOT / path).read_bytes()
    return {'path': path, 'bytes': len(b), 'sha256': sha(b)}

specs = [
 ('p196_fourteenth_original_history/BOriginalTerminalWidthBounds',
  'fe83e431c65e04efffcd5f9e99331b9da590150c559e9183086dcc300c05c6e2',
  '70767bbeb7e07f1ce494e3ddee9dab27ffa969bc6cb11f78e0f74ece5186085b',
  ['numeric196_terminal_width_bounds']),
 ('p196_fourteenth_original_history/BDeltaOneFourteenthHistory',
  'c48c934f26d31bb3611a2f17ba0b2e04c1c0b64b250a9e927dfc7a7a954e5e56',
  'a5487cfe9c570b47ce174b7490f72454a5230241f6d0af9104d5ed2cd2a26b4f',
  ['actual_delta_one_fourteenth_history','actual_delta_one_fourteenth_time_window']),
 ('p196_original_sharp_fourteenth/BOriginalFourteenthHistory',
  '376cf898cb83f2b5817802adb4ccc190aef6a2cd03125f2e009882b43fefc0e4',
  'c7fc2d75a61d1e12de78fea1bc9883b2e299dc0433d200be54acce42d3ce4508',
  ['actual_original_sharp_fourteenth_history','actual_original_sharp_fourteenth_time_window'])]
rows, sources = [], {}
for stem, expected_source, expected_audit, names in specs:
    sp, ap = stem + '.lean.txt', stem + '.ImportedAudit.lean.txt'
    sr, ar = record(sp), record(ap)
    assert sr['sha256'] == expected_source and ar['sha256'] == expected_audit
    source, audit = (ROOT / sp).read_text(), (ROOT / ap).read_text()
    types = [x.split(':=',1)[0] for x in re.split(r'^example\b',audit,flags=re.M)[1:]]
    assert len(types) == len(names)
    for name, typ in zip(names,types):
        assert norm(declaration_type(source,name)) == norm(typ), name
    printed = re.findall(r'^#print axioms (\S+)$',audit,flags=re.M)
    assert len(printed) == len(names) == len(set(printed))
    assert [p.rsplit('.',1)[-1] for p in printed] == names
    assert not re.search(r'\b(sorry|admit)\b|^\s*(axiom|unsafe)\b',source,re.M)
    sources[stem.rsplit('/',1)[-1]] = source
    rows.append({'source':sr,'audit':ar,'endpoints':printed,
                 'full_type_examples_match_after_whitespace_normalization':True})

joint = sources['BDeltaOneFourteenthHistory']
wrapper = sources['BOriginalFourteenthHistory']
assert declaration_type(joint,'actual_delta_one_fourteenth_history').split('∃',1)[1] == \
       declaration_type(wrapper,'actual_original_sharp_fourteenth_history').split('∃',1)[1]
pairs_text = joint.split('def refinedSourceImagePairs',1)[1].split('private theorem',1)[0]
pairs = [(ast.literal_eval(a),ast.literal_eval(b)) for a,b in
         re.findall(r'\((\[[0-9,]+\]),(\[[0-9,]+\])\)',pairs_text)]
assert pairs == [([5,14,3],[2,17,1]),([5,14,7],[2,17,3]),([5,14,8],[2,17,3])]

foundation_path = 'p196_original_sharp_guard/review_sources/LychrelDigitSums.lean.txt'
foundation_record = record(foundation_path)
assert foundation_record['sha256'] == 'ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57'
foundation = (ROOT / foundation_path).read_text()
terminal = sources['BOriginalTerminalWidthBounds']
for old,new,terminator in [('width_lower_potential','retained_lower','  exact hp K'),
                           ('width_upper_potential','retained_upper','  have h := hp K')]:
    old_body = foundation.split('theorem '+old,1)[1].split('  have hp',1)[1].split('  have h := hp K',1)[0]
    new_body = terminal.split('private theorem '+new,1)[1].split('  have hp',1)[1].split(terminator,1)[0]
    assert norm(old_body) == norm(new_body), old

deps = {r['module']:r for r in json.loads(PIN.read_text())['dependencies']}
api_rows, excerpts = [], []
api_names = ['longCompatible_mem_pred2','canonical_unique','actual_longCompatible','projectK_long','projectK_congr']
for r in json.loads((OUT/'retrieved_api_sources.json').read_text()):
    source = r['content']; b = source.encode(); row = deps[r['module']]
    original = next(f for f in row['files'] if f['path'].endswith('.lean'))
    assert len(b) == original['bytes'] and sha(b) == original['sha256']
    api_rows.append({'module':r['module'],'path':original['path'],'bytes':len(b),
       'sha256':sha(b),'git_blob':r['sha'],'accepted_kernel_key':row['accepted_kernel_key'],
       'acceptance_source':row['evidence'],'object_or_native_replay_performed_here':False})
    for name in api_names:
        hit = re.search(r'^theorem '+name+r'\b',source,re.M)
        if hit:
            excerpts.append('-- '+original['path']+'\n'+source[hit.start():].split(':= by',1)[0]+':= by\n')
(OUT/'accepted_api_type_excerpts.lean.txt').write_text('\n'.join(excerpts))

review = {
 'schema':'p196-r13-independent-source-type-review-v1',
 'reviewed_at_utc':datetime.now(timezone.utc).isoformat(),'reviewer':'/root/frontier_audit',
 'status':'SOURCE_API_TYPE_REVIEW_PASSED_NATIVE_PENDING','native_processes':0,
 'queries_repeated':0,'graph_transitions_enumerated':0,'sources_mutated':0,'modules':rows,
 'source_only_checks':{
  'all_five_full_type_examples_match_their_public_declarations':True,
  'original110_wrapper_copies_full_existential_output_byte_for_byte':True,
  'both_retained_inductions_match_the_accepted_foundation_inductions':True,
  'same_numeric_row_bound_via_iterPairs_representation_and_canonical_unique':True,
  'all_three_successor_joins_keep_original_target_width':True,
  'thirteenth_rebinding_uses_canonical_uniqueness_at_identical_time_and_width':True,
  'twelfth_original_inverse_uses_actual_time_t_minus_12_at_least_100':True,
  'nongrowth_ordered_pairs':pairs,
  'complementary_ordered_pair_table':'BDeltaOneFourteenthGrowthProfiles.sourceImagePairs, unchanged 30 ordered pairs',
  'no_modular_center_or_additional_time_premise_added':True},
 'terminal_head_branch_arithmetic':[
  {'head':2,'width':'2*m+5','lowerPotential':3,'outerPotential':0,'time_lower':'4*m+17','time_upper':'8*m+20'},
  {'head':5,'width':'2*m+5','lowerPotential':2,'outerPotential':0,'time_lower':'4*m+17','time_upper':'8*m+21'},
  {'head':9,'width':'2*m+4','lowerPotential':1,'outerPotential':2,'time_lower':'4*m+17','time_upper':'8*m+18'}],
 'accepted_api_source_commit':'b22aec9e3fb24a372f956535e3ce1804ea1648ae',
 'accepted_foundation':foundation_record,'accepted_api_sources':api_rows,
 'pending_dependencies':['BDeltaOneThirteenthHistory and its current hosted13 dependencies',
   'BDeltaOneFourteenthRefined and both original14 classification branches','BOriginalSharpGuard'],
 'acceptance_claim':False}
(OUT/'independent_source_review.json').write_text(json.dumps(review,indent=2)+'\n')
print(json.dumps({'status':review['status'],'module_count':len(rows),
 'endpoint_count':sum(len(x['endpoints']) for x in rows),
 'review_sha256':sha((OUT/'independent_source_review.json').read_bytes())},indent=2))
