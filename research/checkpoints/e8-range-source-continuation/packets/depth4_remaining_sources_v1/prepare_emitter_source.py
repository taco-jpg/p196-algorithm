#!/usr/bin/env python3
"""Prepare the D4 emitter source only; never import or invoke that emitter."""
from pathlib import Path
import ast
import difflib
import hashlib
import json
import pprint
import re

ROOT=Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native')
OUT=ROOT/'tooling/depth4_remaining_sources_v1'
BASE=ROOT/'tooling/native10_d3_complete_sources_v1'
BASE_SHA='28ff06080f18b174e4fa6b664aa23adaf1ee1b4203d649e2611d8c8e985c6af0'

INPUTS={
 'accepted_map':('intakes/native316/modules.json','ab4639cb504240a75c2d2757cdc4f639beef07b9c4647905a8e97d2419b21324'),
 'accepted_receipt':('intakes/native316/intake_receipt.json','4ad88619ed2060557bc2d9581ba8f8128b0fda772c07ab208bb56215a7635a06'),
 'accepted_input_plan':('intakes/native316/source_pins.json','22a4cf82125c1f239e828cc0efcf4a8ca9c2e3419a4efa7d2c2e40ce41254d9f'),
 'first_source':('tooling/depth4_remaining_source_prototype_v1/source/P196/NeutralNineCap/DepthChainProduction/Depth4/Source001088Count001024.lean','f9a777a7e4f4f267802cb811d9505d1bbff99b8a22a03401545d1c168017f2e1'),
 'prototype_scope':('tooling/depth4_remaining_source_prototype_v1/PROTOTYPE_AND_SCOPE.json','b35d42a046f804602627ecb833864a3b73cebc556f18d8e8d5a81085dc91634a'),
 'first_review':('tooling/depth4_remaining_prototype_review_v1/source_review.spatial_cap_search.json','ecb62d6f2b41351f27320b9824a1a020fa522713d1e3acf0c29ca60b6ef30d1d'),
 'packed_api':('intakes/native316/payload/sources/P196/PackedRankData.lean','90d0df45f4b8c8bdbd1858bb5a874bf56c3d62d8627c45b85238a337f03ccdc9'),
 'accepted_depth3_api':('intakes/native316/payload/sources/P196/NeutralNineCap/EightBulkDepthChainProduction/Depth3.lean','8fad50294bb2d515c5ee19a22b3d89be8beef2a9365893bca960ddc37c5622f4'),
 'pending_production_api':('tooling/depth4_split_repair_v1/source/P196/NeutralNineCap/EightBulkDepthChainProduction/Depth4.lean','100d226a5b260c9a29a746599762c9a55bbc9ca92c0a7c7218a98cd8678e62b7'),
 'pending_production_review':('tooling/depth4_split_repair_review_v1/source_review.periodic_gluing.json','cdbc0c2ef9864f41c7810bf683d7fd146202ae1c27f3d5cea2de6e989a0708f7'),
 'pending_dependency_scope':('tooling/depth4_packet_scope_v1/THREE_MODULE_SCOPE.json','ffea0829a2a0317a4a40e67d51e5608f6a153ac5cb3bea0afab16f197ed52d6f'),
 'd2_api':('intakes/native316/payload/sources/P196/NeutralNineCap/EightBulkDepthTwoProduction.lean','556a4bf505cd3932eebf7f9c3642466615f3d6b9279a9f2cbf6fad6eaccfedc4'),
 'retained_api':('intakes/native316/payload/sources/P196/NeutralNineCap/RangeAssemblies/DepthTwoRetained.lean','95a0e860e82aaa30c55b5068d90572da890d15520595cd7b682bdffc1a24779d'),
 'accepted256_template':('intakes/native316/payload/sources/P196/NeutralNineCap/DepthChainProduction/Depth3/Source000064Count000256.lean','f9badb40625aa7a024370e9950be77a75c5998ffb9b58ae51dbc94eff72c6a2e'),
 'prepared64_source':('tooling/depth4_calibration_sources_v1/source/P196/NeutralNineCap/DepthChainProduction/Depth4/Source000000Count000064.lean','b1edecccd3c8d93edf76dba7ccfbf320a588d4d4e37d1a1d2ad040ea6a11be67'),
 'prepared1024_source':('tooling/depth4_calibration_sources_v1/source/P196/NeutralNineCap/DepthChainProduction/Depth4/Source000064Count001024.lean','002a253e6fd3a2dfb6f0d0ba3711735da9814c3e91e87aa5ef4db0d6011d673d'),
 'prepared_source_review':('tooling/depth4_calibration_source_review_v1/source_review.periodic_gluing.json','66e5992567cf55f818a41d13f2c35f56979381d1a60789e7c686cea99bb3692e'),
}
PENDING={
 'P196.NeutralNineCap.RankDataRecovered.Depth4':'f29801e379f6037f3637261ce46ace0055018fdd730252d5dbf0e2e954912c1a',
 'P196.NeutralNineCap.RetainedTreeRecovered.Depth4':'090b257aee4ee528767279f6f1441d9721ad6e321d8979563c993517e47ac57f',
 'P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4':'100d226a5b260c9a29a746599762c9a55bbc9ca92c0a7c7218a98cd8678e62b7',
}
SOURCE_INPUTS={'first_source','packed_api','accepted_depth3_api','pending_production_api',
               'd2_api','retained_api','accepted256_template','prepared64_source','prepared1024_source'}

VALIDATE=r'''def validate_inputs(raws):
    modules = json.loads(raws['accepted_map'])
    receipt = json.loads(raws['accepted_receipt'])
    input_plan = json.loads(raws['accepted_input_plan'])
    scope = json.loads(raws['prototype_scope'])
    first_review = json.loads(raws['first_review'])
    production_review = json.loads(raws['pending_production_review'])
    dependencies = json.loads(raws['pending_dependency_scope'])
    prepared_review = json.loads(raws['prepared_source_review'])
    need(first_review['status'] == 'PASS_SOURCE_API_AND_METADATA_REVIEW_ONLY_KERNEL_PENDING' and
         first_review['source']['sha256'] == FIXED_INPUTS['first_source'] and
         first_review['scope']['sha256'] == FIXED_INPUTS['prototype_scope'],
         'actual prototype source-review binding mismatch')
    need(isinstance(modules, dict) and len(modules) == 316, 'accepted map is not the exact316 map')
    need(receipt['status'] == 'EXACT_SOURCE_BOUND_PASSED_TARGETS_RESTORED_NO_PROOF_EXECUTION',
         'accepted intake status mismatch')
    need(receipt['pairs'] == 316 and receipt['accepted_target_count'] == 34,
         'accepted intake count mismatch')
    need(receipt['source_plan_sha256'] == FIXED_INPUTS['accepted_input_plan'] and
         receipt['modules_sha256'] == FIXED_INPUTS['accepted_map'], 'accepted intake binding mismatch')
    need(receipt['all_original_bytes_unchanged'] is True and
         receipt['new_mathematical_results_in_this_intake'] == 0,
         'metadata-only intake provenance mismatch')
    need(all(receipt[k] == 0 for k in ('compilers_invoked', 'checkers_invoked', 'graph_queries_invoked')),
         'unexpected intake execution provenance')
    need(isinstance(input_plan, dict), 'invalid original input plan')
    need(scope['schema'] == 'e8-depth4-remaining-source-prototype-scope-v1' and
         scope['prototype_sha256'] == FIXED_INPUTS['first_source'] and
         scope['prototype_bytes'] == len(raws['first_source']), 'prototype scope binding mismatch')
    need(scope['future_gap'] == list(GAP) and scope['future_modules'] == 231 and
         scope['new_indices'] == 236355 and scope['private_decisions'] == 924 and
         scope['joins'] == 693, 'prototype source-only scope mismatch')
    need(scope['prior_prepared_ranges_excluded'] == [[a, a+n] for a, n in PREPARED_RANGES] and
         scope['prior_prepared_ranges_accepted'] is False and scope['accepted_D4_indices'] == 0,
         'prepared calibration ranges must not acquire acceptance')
    need(not any(m.startswith(MODULE_PREFIX + '.') for m in modules),
         'frozen generic input map unexpectedly contains a D4 source certificate')
    checks = {
        'P196.PackedRankData': 'packed_api',
        'P196.NeutralNineCap.EightBulkDepthChainProduction.Depth3': 'accepted_depth3_api',
        'P196.NeutralNineCap.EightBulkDepthTwoProduction': 'd2_api',
        RETAINED: 'retained_api',
        'P196.NeutralNineCap.DepthChainProduction.Depth3.Source000064Count000256': 'accepted256_template',
    }
    for m, key in checks.items():
        need(modules[m]['source_sha256'] == FIXED_INPUTS[key] == digest(raws[key]),
             'accepted generic source/API identity mismatch: ' + m)
    need(production_review['status'] == 'PASS_SOURCE_API_AND_GATE_SCOPE_REVIEW_ONLY_KERNEL_PENDING' and
         production_review['source']['sha256'] == FIXED_INPUTS['pending_production_api'] and
         production_review['three_module_scope']['sha256'] == FIXED_INPUTS['pending_dependency_scope'],
         'pending production source review mismatch')
    need(production_review['bindings']['accepted_Depth3_source'] == FIXED_INPUTS['accepted_depth3_api'] and
         production_review['bindings']['accepted_Depth3_object'] ==
         modules['P196.NeutralNineCap.EightBulkDepthChainProduction.Depth3']['object_sha256'],
         'accepted predecessor pair differs from pending source review')
    need(dependencies['status'] == 'COMPLETE_SOURCE_METADATA_REVIEWED_NO_GATE_STAGED' and
         dependencies['target_order'] == list(PENDING_DEPENDENCIES),
         'pending dependency order/scope mismatch')
    pending = {x['module']: x for x in dependencies['modules']}
    need(set(pending) == set(PENDING_DEPENDENCIES), 'pending dependency set mismatch')
    for module, pin in PENDING_DEPENDENCIES.items():
        need(module not in modules and pending[module]['sha256'] == pin and
             pending[module]['accepted_in_actual316'] is False,
             'pending D4 source must not be promoted into accepted metadata')
    need(digest(raws['pending_production_api']) == PENDING_DEPENDENCIES[PRODUCTION],
         'pending production bytes mismatch')
    production_text = raws['pending_production_api'].decode('utf-8')
    need('abbrev D2Inverse : Prop :=' in raws['accepted_depth3_api'].decode('utf-8') and
         'def sourceCheck4 (hI : D2Inverse) : Nat → Bool :=' in production_text,
         'production API does not expose the same inherited parameter/predicate')
    need(re.findall(r'^import (\S+)$', production_text, re.M) == pending[PRODUCTION]['imports'],
         'pending production imports differ from exact reviewed scope')
    need('theorem all_retained_inverse' in raws['d2_api'].decode('utf-8') and
         'theorem full_range' in raws['retained_api'].decode('utf-8'),
         'accepted closed inverse APIs missing')
    template = raws['accepted256_template'].decode('utf-8')
    need('private theorem checked (hI : D2Inverse)' in template and
         '  change rangeCheck (sourceCheck3\n' in template and
         'NeutralNineCap.RangeAssemblies.DepthTwoRetained.full_range' in template and
         template.count('  decide +kernel') == 1, 'accepted closed-inverse template drift')
    need(prepared_review['status'] == 'PASS_SOURCE_API_AND_TEMPLATE_REVIEW_ONLY_KERNEL_PENDING',
         'prepared calibration source review status mismatch')
    reviewed = {x['module']: x for x in prepared_review['sources']}
    selected = {}
    for (a, n), key in zip(PREPARED_RANGES, ['prepared64_source', 'prepared1024_source']):
        module = module_name(a, n)
        need(module not in modules and reviewed[module]['sha256'] == FIXED_INPUTS[key] == digest(raws[key]),
             'prepared calibration source binding mismatch')
        need(reviewed[module]['range'] == {'kind':'source','depth':4,'start':a,'count':n,'parameter':PARAMETER},
             'prepared calibration interval/parameter changed')
        text = raws[key].decode('utf-8')
        need(re.findall(r'^import (\S+)$', text, re.M) == [PRODUCTION, RETAINED] and
             re.findall(r'^set_option .+$', text, re.M) == OPTIONS,
             'prepared calibration imports/options changed')
        need('theorem valid (hI : D2Inverse) : ValidRange (sourceCheck4 hI) %d %d' % (a, n) in text,
             'prepared calibration public type changed')
        selected[module] = {'source_sha256':FIXED_INPUTS[key], 'bytes':len(raws[key]),
                            'input_key':key, 'source_review_sha256':FIXED_INPUTS['prepared_source_review']}
    need(set(reviewed) == set(selected), 'prepared calibration inventory changed')
    return modules, selected, scope'''

PRIOR=r'''        prior = []
        for m in sorted(selected, key=parse_source_module):
            item = selected[m]
            a, n = parse_source_module(m)
            prior.append({'module': m, 'start': a, 'count': n, 'status': STATUS,
                          'source_sha256': item['source_sha256'], 'bytes':item['bytes'],
                          'source_review_sha256':item['source_review_sha256'],
                          'input_key':item['input_key'], 'accepted':False,
                          'object_sha256':None, 'accepted_receipt_sha256':None})
'''

def sha(b):
    return hashlib.sha256(b).hexdigest()

def jbytes(value):
    return (json.dumps(value,indent=2,sort_keys=True,ensure_ascii=False)+'\n').encode()

def put(path,b):
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open('xb') as f:f.write(b)
    assert path.read_bytes()==b

def main():
    if not __debug__:
        raise RuntimeError('Optimized Python is unsupported')
    baseline=(BASE/'emit_complete_d3_sources.py').read_bytes()
    assert sha(baseline)==BASE_SHA
    source=baseline.decode();edits=[]
    def change(old,new,count=None):
        nonlocal source
        n=source.count(old);assert n>0 and (count is None or n==count),(old[:120],n)
        source=source.replace(old,new)
        edits.append({'kind':'literal','before':old,'after':new,'count':n})
    def number(old,new):
        nonlocal source
        pattern=r'(?<![A-Za-z0-9_])'+str(old)+r'(?![A-Za-z0-9_])'
        n=len(re.findall(pattern,source));assert n>0,(old,n)
        source=re.sub(pattern,str(new),source)
        edits.append({'kind':'integer_token','before':str(old),'after':str(new),'count':n})
    change('D3','D4')
    change('Emit bounded uncompiled D4 certificates from exact accepted metadata.',
           'Emit bounded uncompiled D4 certificates from accepted generic and pending D4 source metadata.',1)
    change('Depth3','Depth4')
    change('sourceCheck3','sourceCheck4')
    change('depth-three','depth-four')
    for a,b in [(230,693),(77,231),(76,230),(307,924),(306,923),(564,835),(52,67),(80,233),(78388,236355),(576,1088)]:
        number(a,b)
    change('DOMAIN = 78964','DOMAIN = 237443',1)
    change('GAP = (320, 78708)','GAP = (1088, 237443)',1)
    change('ACCEPTED_RANGES','PREPARED_RANGES')
    change('PREPARED_RANGES = [(0, 64), (64, 256), (78708, 256)]',
           'PREPARED_RANGES = [(0, 64), (64, 1024)]',1)
    change("'e8-native10-complete-d3-source-spec-v1'", "'e8-depth4-remaining-source-spec-v1'", 1)
    change("'e8-native10-complete-d3-uncompiled-source-manifest-v1'", "'e8-depth4-remaining-uncompiled-source-manifest-v1'", 1)
    change("'e8-native10-d3-source-emission-started-v1'", "'e8-depth4-remaining-source-emission-started-v1'", 1)
    change("'e8-native10-d3-source-emission-receipt-v1'", "'e8-depth4-remaining-source-emission-receipt-v1'", 1)
    change("'e8-native10-d3-source-emission-failure-v1'", "'e8-depth4-remaining-source-emission-failure-v1'", 1)
    change('emit_complete_d3_sources.py','emit_remaining_d4_sources.py')
    tree=ast.parse(source)
    fixed=next(n for n in tree.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='FIXED_INPUTS' for t in n.targets))
    fixed_text=ast.get_source_segment(source,fixed)
    fixed_value={k:v[1] for k,v in INPUTS.items()}
    change(fixed_text,'FIXED_INPUTS = '+pprint.pformat(fixed_value,width=110,sort_dicts=False)+'\nPENDING_DEPENDENCIES = '+pprint.pformat(PENDING,width=110,sort_dicts=False),1)
    tree=ast.parse(source);node=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=='validate_inputs')
    change(ast.get_source_segment(source,node),VALIDATE,1)
    change("'accepted/new metadata partition gap or overlap'","'prepared/new metadata partition gap or overlap'",1)
    old="""    need(spec['accepted_input_pairs'] == 316 and
         spec['accepted_D4_ranges'] == [list(x) for x in PREPARED_RANGES], 'accepted input scope changed')
"""
    new="""    need(spec['accepted_input_pairs'] == 316 and spec['accepted_D4_ranges'] == [] and
         spec['prepared_D4_ranges'] == [list(x) for x in PREPARED_RANGES] and
         spec['prepared_D4_ranges_accepted'] is False and
         spec['pending_D4_dependencies'] == PENDING_DEPENDENCIES and
         spec['pending_D4_dependencies_accepted'] is False, 'generic/prepared input scope changed')
"""
    change(old,new,1)
    change("        source_inputs = {'first_source', 'packed_api', 'production_api',\n                         'd2_api', 'retained_api', 'accepted256_template'}",
           "        source_inputs = {'first_source', 'packed_api', 'accepted_depth3_api', 'pending_production_api',\n                         'd2_api', 'retained_api', 'accepted256_template', 'prepared64_source', 'prepared1024_source'}",1)
    start=source.index('        prior = []\n');end=source.index('        manifest = {',start)
    change(source[start:end],PRIOR,1)
    change("'prior_accepted_blocks': prior, 'prior_accepted_indices': 1088,",
           "'prior_prepared_blocks': prior, 'prior_prepared_indices': 1088,\n            'prior_prepared_blocks_accepted': False, 'prior_accepted_D4_indices': 0,\n            'pending_D4_dependencies': PENDING_DEPENDENCIES, 'pending_D4_dependencies_accepted': False,",1)
    change("'status': 'READ_ONLY_ACCEPTED_METADATA_BINDING_NO_PROOF_RERUN',",
           "'status': 'READ_ONLY_PREPARED_RANGE_METADATA_NO_ACCEPTANCE',",1)
    change("'accepted_ranges': [list(x) for x in PREPARED_RANGES], 'accepted_indices': 1088,",
           "'prepared_ranges': [list(x) for x in PREPARED_RANGES], 'prepared_indices': 1088,\n            'accepted_D4_ranges': [], 'accepted_D4_indices': 0, 'prepared_ranges_accepted': False,",1)
    change("'accepted_earlier_D4_indices': 1088, 'original_prototype_copied_exactly': True,",
           "'accepted_earlier_D4_indices': 0, 'prepared_prior_D4_indices': 1088,\n            'pending_D4_dependencies_accepted': False, 'original_prototype_copied_exactly': True,",1)
    change("'depth': 3", "'depth': 4")
    inverse=source
    for edit in reversed(edits):
        if edit['kind']=='literal':
            assert inverse.count(edit['after'])==edit['count'],edit['after'][:120]
            inverse=inverse.replace(edit['after'],edit['before'])
        else:
            pattern=r'(?<![A-Za-z0-9_])'+edit['after']+r'(?![A-Za-z0-9_])'
            assert len(re.findall(pattern,inverse))==edit['count'],edit
            inverse=re.sub(pattern,edit['before'],inverse)
    assert inverse.encode()==baseline
    parsed=ast.parse(source)
    def functions(s):
        return {n.name:ast.get_source_segment(s,n) for n in ast.parse(s).body if isinstance(n,ast.FunctionDef)}
    before,after=functions(baseline.decode()),functions(source)
    unchanged=sorted(n for n in before if before[n]==after[n])
    generic=['need','digest','json_bytes','exact_int','safe_relative','read_bound','leaf_id','module_name','namespace_name','theorem_name']
    assert all(n in unchanged for n in generic)
    assert not any(isinstance(n,(ast.Import,ast.ImportFrom)) and any(x.name.split('.')[0] in {'subprocess','os','socket','requests','urllib'} for x in n.names) for n in ast.walk(parsed))
    raw_inputs={}
    for key,(rel,pin) in INPUTS.items():
        p=ROOT/rel;assert p.resolve()==p and p.is_file() and not p.is_symlink()
        b=p.read_bytes();assert sha(b)==pin and len(b)<=2*1024*1024,(key,sha(b));raw_inputs[key]=b
    put(OUT/'history/emit_complete_d3_sources.28ff.py',baseline)
    old_spec=(BASE/'INPUT_SPEC.json').read_bytes();assert sha(old_spec)=='edf0965343c6641ec9d7142772d16be5e635208b814c78790f1c3dd25bf8cf3d'
    put(OUT/'history/INPUT_SPEC.d3.edf096.json',old_spec)
    put(OUT/'emit_remaining_d4_sources.py',source.encode())
    bindings={};provenance=[]
    for key,b in raw_inputs.items():
        ext='.lean' if key in SOURCE_INPUTS else '.json';path=OUT/'references'/(key+ext)
        put(path,b);bindings[key]={'path':str(path),'sha256':sha(b),'bytes':len(b)}
        provenance.append({'key':key,'original_path':str(ROOT/INPUTS[key][0]),'preserved_path':str(path),'sha256':sha(b),'bytes':len(b),'copied_byte_exact':True})
    spec={'schema':'e8-depth4-remaining-source-spec-v1','status':'SOURCE_ONLY_EMITTER_NOT_RUN',
        'producer_sha256':sha(source.encode()),'accepted_input_pairs':316,'accepted_D4_ranges':[],
        'prepared_D4_ranges':[[0,64],[64,1024]],'prepared_D4_ranges_accepted':False,
        'pending_D4_dependencies':PENDING,'pending_D4_dependencies_accepted':False,
        'domain':237443,'gap':[1088,237443],
        'bounds':{'modules':231,'new_indices':236355,'private_decisions':924,'joins':693,
                  'maximum_indices_per_module':1024,'maximum_private_decisions_per_module':4,
                  'maximum_indices_per_decision':256,'maximum_balanced_join_depth':2,'maximum_source_bytes':4096},
        'predicate':'NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4',
        'parameter':'NeutralNineCap.EightBulkDepthChainProduction.D2Inverse',
        'options':['set_option autoImplicit false','set_option Elab.async false','set_option maxHeartbeats 12000000','set_option maxRecDepth 1000'],
        'emitter_may_invoke_proofs':False,'emitter_may_stage_gate':False,'native9_success_assumed':False,'inputs':bindings}
    put(OUT/'INPUT_SPEC.json',jbytes(spec))
    put(OUT/'REFERENCE_PROVENANCE.json',jbytes({'schema':'e8-depth4-emitter-input-provenance-v1','status':'EXACT_SOURCE_METADATA_COPIES_ONLY','inputs':provenance,'literal_arrays_read_or_decoded':False,'accepted_object_bytes_scanned':False,'compiler_checker_intake_predicate_or_graph_calls':0}))
    put(OUT/'EXACT_INVERSE.json',jbytes({'schema':'e8-depth4-emitter-exact-source-inverse-v1','baseline_sha256':BASE_SHA,'source_sha256':sha(source.encode()),'source_bytes':len(source.encode()),'edits':edits,'inverse_byte_exact':True,'unchanged_helpers':unchanged,'ten_generic_helpers_exact':generic,'AST_ONLY_PASS':True,'emitter_imported_or_invoked':False}))
    diff=''.join(difflib.unified_diff(baseline.decode().splitlines(True),source.splitlines(True),fromfile='original28ff/emit_complete_d3_sources.py',tofile='pending_d4/emit_remaining_d4_sources.py'))
    put(OUT/'original28ff_to_pending_d4.diff',diff.encode())
    contract={'schema':'e8-depth4-remaining-emitter-source-contract-v1','status':'SOURCE_ONLY_AWAITING_INDEPENDENT_REVIEW_EMITTER_NOT_RUN',
        'source_sha256':sha(source.encode()),'source_bytes':len(source.encode()),'spec_sha256':sha(jbytes(spec)),'baseline_sha256':BASE_SHA,
        'scope':{'prepared_prior_ranges':[[0,64],[64,1088]],'prepared_ranges_are_accepted':False,'accepted_D4_indices':0,'new_gap':[1088,237443],'new_modules':231,'new_indices':236355,'private_decisions':924,'joins':693,'final_module_count':835,'final_private_count':67},
        'first_prototype':{'sha256':INPUTS['first_source'][1],'bytes':len(raw_inputs['first_source']),'copied_byte_exactly_if_invoked':True,'actual_source_review_sha256':INPUTS['first_review'][1]},
        'accepted_generic_basis':{'pairs':316,'map_sha256':INPUTS['accepted_map'][1],'receipt_sha256':INPUTS['accepted_receipt'][1],'source_plan_sha256':INPUTS['accepted_input_plan'][1]},
        'pending_D4_dependencies':PENDING,'pending_production_review_sha256':INPUTS['pending_production_review'][1],
        'controls':['All ten generic input/path/hash/JSON/name helpers remain byte-identical28ff; remaining unchanged helpers are listed in EXACT_INVERSE.','The exact prototype review, pending production review and two prepared calibration source bindings are mandatory. No D4 source is represented as accepted.','Original source bounds1024/four private/256 per decision/4096bytes and proof options12M/1000 remain. Every check retains universal hI and changes only its proof argument to the accepted complete-retained inverse.','Fresh direct child of owned generated/ only; no overwrite, resume, symlink path, input overlap, subprocess or network. All inputs and outputs receive post-write byte checks; partial output remains on failure.','First prototype is copied byte-for-byte. Other future sources preserve SAME sourceCheck4/hI, closed inverse and balanced accepted joins. No predicate is evaluated during emission.','Original a703/28ff/87ff/b9fc/b00/3207 and proof source checkouts remain untouched. A future actual gate must accept Data4/Tree4/Production4 before any D4 certificate; this specification stages no gate.'],
        'execution':{'emitter_imports':0,'emitter_invocations':0,'bulk_interval_sources_emitted':0,'compiler_calls':0,'checker_calls':0,'intake_calls':0,'predicate_evaluations':0,'graph_queries':0,'root_checkout_mutations':0},
        'future_argv':['python3',str(OUT/'emit_remaining_d4_sources.py'),'--spec',str(OUT/'INPUT_SPEC.json'),'--spec-sha256',sha(jbytes(spec)),'--output',str(ROOT/'generated/depth4_remaining_sources_v1')],
        'future_invocation_requires':'Closed independent source review and root authorization. This packet is source preparation only.'}
    put(OUT/'CONTRACT.json',jbytes(contract))
    files=[]
    for p in sorted(OUT.rglob('*')):
        if p.is_file():
            b=p.read_bytes();files.append({'path':str(p.relative_to(OUT)),'sha256':sha(b),'bytes':len(b)})
    packet={'schema':'e8-depth4-remaining-emitter-source-packet-v1','status':'SOURCE_ONLY_AST_PASS_EMITTER_NOT_IMPORTED_OR_INVOKED','source_sha256':sha(source.encode()),'spec_sha256':sha(jbytes(spec)),'contract_sha256':sha(jbytes(contract)),'files':files,'bulk_interval_sources_emitted':0,'future_source_count':231}
    put(OUT/'SOURCE_PACKET.json',jbytes(packet))
    print(json.dumps({'status':packet['status'],'source_sha256':packet['source_sha256'],'source_bytes':len(source.encode()),'spec_sha256':packet['spec_sha256'],'contract_sha256':packet['contract_sha256'],'packet_sha256':sha(jbytes(packet)),'edit_groups':len(edits),'unchanged_helpers':unchanged},sort_keys=True))

if __name__=='__main__':
    main()
