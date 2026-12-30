from pathlib import Path
import hashlib
import json
import re
import shutil

ROOT = Path(__file__).resolve().parent
AUTHOR = ROOT.parent / 'root_native195_repairs'
DIAGNOSTIC = ROOT.parent / 'frontier_incoming_two_column_arithmetic_repair/original/DIAGNOSTIC_HANDOFF.json'
checks = []

def pin(raw):
    if isinstance(raw, str):
        raw = raw.encode('utf-8')
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest(),
            'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}

def strict(text):
    def pairs(items):
        out = {}
        for k, v in items:
            if k in out:
                raise ValueError('duplicate JSON key: ' + k)
            out[k] = v
        return out
    return json.loads(text, object_pairs_hook=pairs)

def check(name, ok, **detail):
    checks.append({'name': name, 'pass': bool(ok), **detail})
    if not ok:
        raise AssertionError(name)

def write(name, value):
    p = ROOT / name
    p.parent.mkdir(parents=True, exist_ok=True)
    raw = (json.dumps(value, ensure_ascii=False, indent=2) + '\n').encode() if not isinstance(value, str) else value.encode()
    p.write_bytes(raw)
    return {'path': name, **pin(raw)}

def pin_eq(raw, record):
    return pin(raw) == {k: record[k] for k in ['git_blob', 'bytes', 'sha256']}

def complete_declarations(text):
    starts = list(re.finditer(r'^(def|theorem) ([A-Za-z0-9_]+)\b', text, re.M))
    commands = list(re.finditer(r'^(?:/--|def |theorem |#print |end |namespace |open |set_option |import )', text, re.M))
    out = []
    for m in starts:
        end = next((a.start() for a in commands if a.start() > m.start()), len(text))
        full = text[m.start():end]
        sep = ':= by' if m.group(1) == 'theorem' else ':='
        i = full.index(sep)
        ty = full[:i]
        body = full[i + 2:]
        out.append({'kind': m.group(1), 'name': m.group(2), 'full': full, 'type': ty, 'body': body,
                    'full_pin': pin(full), 'type_pin': pin(ty), 'body_pin': pin(body)})
    return out

index_text = (AUTHOR / 'INDEX.json').read_text()
index = strict(index_text)
manifest = strict((AUTHOR / 'MANIFEST.json').read_text())
author_types = strict((AUTHOR / 'PUBLIC_TYPES.json').read_text())
inputs = strict((AUTHOR / 'INPUTS.json').read_text())
check('author index identity', pin(index_text)['git_blob'] == '9e1a2462a7bbc4e3c1c01d533668e6dc68bb8e2e')
check('author manifest identity', pin((AUTHOR / 'MANIFEST.json').read_bytes())['git_blob'] == 'fcf2f353ba0e56e58a587801b77a5bb1f31e2190')
check('author complete public types identity', pin((AUTHOR / 'PUBLIC_TYPES.json').read_bytes())['git_blob'] == '5b5b8c46924d19c488bceb21e5ef347f93624b27')
check('author indexed paths unique', len(index['files']) == len({x['path'] for x in index['files']}) == 47)
for x in index['files']:
    raw = (AUTHOR / x['path']).read_bytes()
    check('whole author file ' + x['path'], pin_eq(raw, x))
    dst = ROOT / 'history/author' / x['path']
    dst.parent.mkdir(parents=True, exist_ok=True)
    dst.write_bytes(raw)
shutil.copyfile(AUTHOR / 'INDEX.json', ROOT / 'history/author/INDEX.json')
diagnostic_raw = DIAGNOSTIC.read_bytes()
check('complete recovered diagnostic handoff identity', pin(diagnostic_raw)['git_blob'] == 'a4ffeecacd603f4a177a902cdaff34644da1bfb6')
(ROOT / 'history/DIAGNOSTIC_HANDOFF.json').write_bytes(diagnostic_raw)

check('exact sixteen source order', [r['module'] for r in manifest['rows']] == [r['module'] for r in inputs['rows']] and len(manifest['rows']) == 16)
check('source-only status and no unrelated changes', manifest['status'] == 'SOURCE_ONLY_NOT_INVOKED' and manifest['source_or_Lean_invocations'] == 0 and manifest['old_leaf_certificate_changes'] == 0 and manifest['new_axioms'] == 0 and manifest['resource_changes'] == 0 and manifest['previous_native_results_rewritten'] is False)
check('exact source diagnostic counts', manifest['counts'] == {'sources':16,'observed_error_repairs':11,'same_pattern_without_original_outcome':5,'public_types':36,'prints':36})

rows = []
all_theorems = []
all_declarations = []
all_inverses = []
all_imports = []
diagnostics = []
for r, inp in zip(manifest['rows'], inputs['rows']):
    module = r['module']
    short = module.split('.')[-1]
    old = (AUTHOR / r['original']['path']).read_text()
    new = (AUTHOR / r['repair']['path']).read_text()
    check(module + ': input original source bytes', old == inp['source_text'] and pin_eq(old, inp['source']))
    expected_edits = ([{'old':'have prefix :','new':'have hprefix :'},
                       {'old':'(phase22Ten V K) prefix','new':'(phase22Ten V K) hprefix'}]
                      if short == 'Terminal22ThirteenPrefixScaffold' else
                      [{'old':'simp only [List.all_append, Bool.and_eq_true]',
                        'new':'simp only [List.all_append, Bool.and_eq_true, and_assoc]'}])
    check(module + ': exact permitted edit list', r['inverse_edits'] == expected_edits)
    forward = old
    for j, e in enumerate(expected_edits):
        check(module + ': unique forward site ' + str(j), forward.count(e['old']) == 1)
        forward = forward.replace(e['old'], e['new'], 1)
    check(module + ': complete forward equality', forward == new)
    inverse = new
    for j, e in enumerate(reversed(expected_edits)):
        check(module + ': unique inverse site ' + str(j), inverse.count(e['new']) == 1)
        inverse = inverse.replace(e['new'], e['old'], 1)
    check(module + ': complete inverse equality', inverse == old)
    all_inverses.append({'module':module,'original':r['original'],'current':r['repair'],
                         'edits':expected_edits,'whole_forward_exact':True,'whole_inverse_exact':True})
    old_decls, new_decls = complete_declarations(old), complete_declarations(new)
    check(module + ': complete declaration order', [(x['kind'],x['name']) for x in old_decls] == [(x['kind'],x['name']) for x in new_decls])
    for a, b in zip(old_decls, new_decls):
        check(module + ':' + b['name'] + ': full public type equality', a['type'] == b['type'])
        expected_body = a['body']
        for e in expected_edits:
            expected_body = expected_body.replace(e['old'], e['new'])
        check(module + ':' + b['name'] + ': complete body comparison', expected_body == b['body'])
        row = {'module':module, 'original':a, 'current':b, 'type_unchanged':True}
        all_declarations.append(row)
        if b['kind'] == 'theorem':
            all_theorems.append({'module':module,'name':b['name'],'type':b['type'],'type_pin':b['type_pin'],'old_type_exact':True})
    old_imports = re.findall(r'^import (\S+)', old, re.M)
    new_imports = re.findall(r'^import (\S+)', new, re.M)
    check(module + ': exact full import list', old_imports == new_imports == r['imports'])
    check(module + ': namespace and scope unchanged', re.findall(r'^(?:namespace|open|end) .+$', old,re.M) == re.findall(r'^(?:namespace|open|end) .+$',new,re.M))
    check(module + ': resource and elaboration options unchanged', re.findall(r'^set_option .+$',old,re.M) == re.findall(r'^set_option .+$',new,re.M))
    old_prints = re.findall(r'^#print axioms (\S+)',old,re.M)
    new_prints = re.findall(r'^#print axioms (\S+)',new,re.M)
    check(module + ': exact complete print list', old_prints == new_prints == r['prints'])
    check(module + ': no proof escape syntax', not re.search(r'\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b',new,re.M))
    check(module + ': repaired source not invoked', r['native_status'] == 'REPAIRED_SOURCE_NOT_COMPILED')
    all_imports.append({'module':module,'imports':new_imports,'prints':new_prints,'old_qualification':{k:inp[k] for k in ['prior_status','original_final_process_record','qualification'] if k in inp},'new_native_status':r['native_status']})
    detail = {'module':module,'original':r['original'],'current':r['repair'],'declarations':len(new_decls),'prints':len(new_prints)}
    if short.endswith('Scaffold'):
        check('Scaffold: one renamed local binding and one use only', old.count('have prefix :') == 1 and old.count('(phase22Ten V K) prefix') == 1 and new.count('hprefix') == 2)
        check('Scaffold: all six literal definitions unchanged', [d['full'] for d in old_decls if d['kind']=='def'] == [d['full'] for d in new_decls if d['kind']=='def'] and len([d for d in new_decls if d['kind']=='def']) == 6)
        changed = [d['name'] for d,e in zip(old_decls,new_decls) if d['full'] != e['full']]
        check('Scaffold: only intended theorem body differs', changed == ['caps_original22_eleven'])
        check('Scaffold: original complete hypothesis interface retained', len(new_prints)==6 and '(hw11 : 11≤width)' in new and 'JointChargeSupport' in new)
    else:
        s = int(re.search(r'Step(\d+)$',short).group(1))
        p, step = new_decls
        check(module + ': expected two declaration names', [p['name'],step['name']] == [f'partition{s}',f'step{s}'])
        leaf_names = re.findall(r'rows\d+_\d+',p['type'])
        proof_names = re.findall(r'part\d+_\d+ c',step['body'])
        expected_leaves = [f'rows{s}_{j:03d}' for j in range(len(leaf_names))]
        expected_calls = [f'part{s}_{j:03d} c' for j in range(len(leaf_names))]
        check(module + ': ordered source chunks unchanged and contiguous', leaf_names == expected_leaves and len(leaf_names)>=3)
        check(module + ': all same-carry leaf calls match source chunks', proof_names == expected_calls)
        check(module + ': all chunk-import groups match exactly', new_imports == [f'P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts{s}_{j:02d}' for j in range((len(leaf_names)+7)//8)])
        check(module + ': exact complete step proof shape', step['body'].strip() == '\n'.join([
            'by','  intro c',f'  rewrite [partition{s}]',
            '  simp only [List.all_append, Bool.and_eq_true, and_assoc]',
            '  exact ⟨'+','.join(expected_calls)+'⟩']))
        check(module + ': all original guard and destination arguments retained', step['type'] == f'theorem step{s} : treeStepClaim {s} pAt{s} pTree{s+1} (extendedGuard {s+1}) ')
        check(module + ': entire partition proof unchanged', p['full'] == old_decls[0]['full'] and p['body'].strip() == 'by\n  decide +kernel')
        detail['parts'] = len(leaf_names)
        detail['same_carry_calls'] = expected_calls
        detail['source_partition_order'] = expected_leaves
        detail['right_association_contract'] = {'old_goal':'left-associated conjunction of the ordered chunk obligations',
            'current_goal':'right-associated conjunction in the identical chunk order',
            'proof':'The added and_assoc normalizes the conjunction, matching Lean nested angle-bracket constructor syntax. No finite obligation or carry changes.'}
    if r['diagnostic'] is not None:
        diag = (AUTHOR / r['diagnostic']['path']).read_text()
        check(module + ': complete original diagnostic preserved', diag == inp['diagnostic_text'] and pin_eq(diag,inp['diagnostic']))
        check(module + ': no invented final process record', inp['original_final_process_record'] == 'UNAVAILABLE_IN_RECOVERED_LOG' and inp['qualification'] == 'CONCRETE_ORIGINAL_DIAGNOSTIC_ONLY_NO_FABRICATED_EXIT_STATUS')
        check(module + ': diagnostic identifies source and error', short+'.lean:' in diag and 'error:' in diag)
        if short.endswith('Scaffold'):
            check(module + ': exact reserved-token diagnostic', "unexpected token 'prefix'" in diag)
        else:
            check(module + ': exact conjunction-constructor diagnostic', 'application type mismatch' in diag and 'And.intro (part' in diag and 'invalid constructor' in diag)
        diagnostics.append({'module':module,'pin':r['diagnostic'],'complete_text':diag,
                            'qualification':'CONCRETE_ORIGINAL_DIAGNOSTIC_ONLY_NO_FABRICATED_EXIT_STATUS',
                            'original_final_process_record':'UNAVAILABLE_IN_RECOVERED_LOG'})
    else:
        check(module + ': outcome remains unobserved', 'Step4' in short and inp['diagnostic'] is None and inp.get('diagnostic_text') is None and r['reason'] == 'Same exact unqualified conjunction pattern; original outcome not observed')
    rows.append(detail)

check('complete author public type table matches independently extracted types', all_theorems == author_types['declarations'])
check('exact full declarations and prints counts', len(all_declarations)==42 and len(all_theorems)==36 and sum(x['prints'] for x in rows)==36)
check('exact reused chunk count', sum(x.get('parts',0) for x in rows)==278)
check('exact eleven observed diagnostics and five unobserved outcomes', len(diagnostics)==11 and sum(r['diagnostic'] is None for r in manifest['rows'])==5)

comparison = {'schema':'p196-native195-root-repair-independent-comparison-v1',
 'status':'PASS_STATIC_FULL_SOURCE_TYPE_BODY_AND_WHOLE_INVERSE',
 'scope':'Scaffold and Steps30..44 proof-only source repairs; no successful finite-group replay',
 'author_index':pin(index_text),'author_manifest':pin((AUTHOR/'MANIFEST.json').read_bytes()),
 'counts':{'checks':len(checks),'sources':16,'complete_declarations':42,'theorems_and_prints':36,
           'source_edit_regions':17,'reused_ordered_chunk_calls':278,'diagnostics_observed':11,'original_outcomes_unobserved':5},
 'checks':checks,'sources':rows,'whole_source_inverses':all_inverses,
 'complete_declaration_comparisons':all_declarations,'complete_import_and_status_comparison':all_imports,
 'complete_original_diagnostics':diagnostics,
 'limits':{'Lean_invocations':0,'subject_or_generator_invocations':0,'finite_evaluations':0,'model_queries':0,
           'object_or_original_artifact_access':0},
 'qualification':'This is an independent static review of exact proof-only repairs, not a compiler success, runtime result, or re-certification of unchanged finite leaves. The eleven retained diagnostics do not contain complete final process records; the five later original outcomes remain unobserved.'}
comp = write('COMPARISON.json', comparison)
inverse = write('WHOLE_SOURCE_INVERSES.json', {'schema':'p196-native195-root-repair-independent-inverse-v1','operations':all_inverses,'operation_count':17,'all_complete_forward_and_inverse_exact':True})
api = write('COMPLETE_DECLARATIONS.json', {'schema':'p196-native195-root-repair-independent-declarations-v1','declarations':all_declarations,'count':42,'theorems':36})
review = {'schema':'p196-native195-root-repair-independent-review-v1',
 'status':'CLOSED_PASS_FULL_SOURCE_MATH_API_AND_EXACT_INVERSES',
 'author':'494839/root','reviewer':'494839/frontier_audit',
 'author_index':pin(index_text),'author_manifest':pin((AUTHOR/'MANIFEST.json').read_bytes()),
 'author_public_types':pin((AUTHOR/'PUBLIC_TYPES.json').read_bytes()),
 'comparison':{k:v for k,v in comp.items() if k!='path'},'complete_declarations':{k:v for k,v in api.items() if k!='path'},
 'inverse':{k:v for k,v in inverse.items() if k!='path'},'utility':pin(Path(__file__).read_bytes()),
 'counts':comparison['counts'],
 'findings':[
   'The Scaffold change is solely a bound-proof alpha rename at its declaration and its use, fixing the observed reserved prefix token. Its six full literal definitions, six public theorem types, all other proof bodies, imports, namespaces, options and prints are exact.',
   'Every Step30..44 change adds only and_assoc to the existing simp-only list. List.all_append and Bool.and_eq_true expose a left-associated conjunction; and_assoc converts it to the right-associated goal consumed by the unchanged nested constructor. All 278 ordered chunk proofs retain the same Fin2 variable c, source rows, destination tree and guard.',
   'All 36 public theorem types and print commands are byte-exact. Every whole-source forward and inverse is exact. No finite row list, partition proof, guard, successful leaf group, resource limit or previous result is edited.',
   'Eleven exact recovered stdout diagnostics support the source errors. Steps40..44 are narrow same-pattern repairs with no observed original outcome. No missing final exit status, timing, object or axiom result is inferred.',
   'Current repaired sources remain NOT_INVOKED; this source review does not assert that Lean has accepted them.'
 ],'current_blockers':[],'native_status':'NOT_INVOKED','actions':comparison['limits']}
review_file = write('REVIEW.json', review)
files = []
for p in sorted(ROOT.rglob('*')):
    if p.is_file() and p.relative_to(ROOT).as_posix() not in {'INDEX.json','HANDOFF.json','PUBLICATION.json','UPLOAD_BUNDLE.json'}:
        files.append({'path':p.relative_to(ROOT).as_posix(),**pin(p.read_bytes())})
index_file = write('INDEX.json', {'schema':'p196-native195-root-repair-independent-index-v1','files':files,'file_count':len(files)})
handoff = write('HANDOFF.json', {'schema':'p196-native195-root-repair-independent-handoff-v1',
 'status':review['status'],'review':{k:v for k,v in review_file.items() if k!='path'},
 'comparison':{k:v for k,v in comp.items() if k!='path'},'index':{k:v for k,v in index_file.items() if k!='path'},
 'author_index':pin(index_text),'source_count':16,'checks':len(checks),'source_status':'NOT_INVOKED',
 'qualification':'11 concrete original diagnostics with final process records unavailable; 5 later original outcomes unobserved; no successful finite group or native repeat.'})
bundle = [{**x,'text':(ROOT/x['path']).read_text()} for x in files+[index_file,handoff]]
(ROOT/'UPLOAD_BUNDLE.json').write_text(json.dumps(bundle,ensure_ascii=False))
print(json.dumps({'review':review_file,'comparison':comp,'index':index_file,'handoff':handoff,'counts':comparison['counts'],'bundle_files':len(bundle),'bundle_bytes':(ROOT/'UPLOAD_BUNDLE.json').stat().st_size}))
