import hashlib
import json
import pathlib
import re

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent
SOURCE_COMMIT = 'e62c56c438cf1ac017cb59250ce132ca46ce3e49'
PREFIX = 'research/checkpoints/actual196-fwd-w3-ten-removal'

def pin(data):
    return {'bytes': len(data), 'git_blob': hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(), 'sha256': hashlib.sha256(data).hexdigest()}

def file_pin(path):
    return pin(pathlib.Path(path).read_bytes())

checks = []
def check(name, good, detail=None):
    checks.append({'name': name, 'passed': bool(good), 'detail': detail})
    assert good, name

source = (HERE/'FwdW3TenRemoval.lean').read_text()
audit = (HERE/'ImportedAudit.lean').read_text()
api = json.loads((HERE/'API_BINDINGS.json').read_text())
closure = json.loads((HERE/'IMPORT_CLOSURE.json').read_text())
check('remote source is whole exact', file_pin(HERE/'FwdW3TenRemoval.lean') == api['source'])
check('remote audit is whole exact', file_pin(HERE/'ImportedAudit.lean') == api['audit'])
check('no unsupported proof escape', not re.search(r'\b(sorry|admit|native_decide|axiom)\b', source+'\n'+audit))
types = dict(re.findall(r'^theorem\s+(\w+)(.*?) := by', source, re.M|re.S))
check('exact eight closed endpoints', len(types) == 8 and len(api['endpoints']) == 8)
for endpoint in api['endpoints']:
    name, typ = endpoint['name'], endpoint['raw_type']
    check(name+' full type and zero callers', types[name.rsplit('.',1)[1]] == typ and endpoint['callers'] == [] and 'example'+typ+' := by\n  exact '+name in audit)
    check(name+' both axiom commands', source.count('#print axioms '+name) == 1 and audit.count('#print axioms '+name) == 1)
check('all nine complete definitions bound', len(api['complete_named_predicates']) == 9 and all(body in source for body in api['complete_named_predicates'].values()))
check('ten definition equation examples', len(re.findall(r'example[^\n]*(?:\n(?!example)[^\n]*)*? := rfl', audit)) == 10)

native = ROOT/'fwd-count-split-native-run-1/p196-root95-evidence/targets/FwdW3SevenRemoval'
accepted = json.loads((native/'RESULT.json').read_text())
intake = json.loads((native/'INPUT.json').read_text())
old_source = (native/'source.lean.txt').read_text()
check('accepted seven-removal original receipt', accepted['accepted'] and accepted['status'] == 'COMPILE_REPLAY_FULL_AUDIT_PASS' and accepted['source']['git_blob'] == '16952fa0061982fdbe3b45f78874dfc27bf96ba1' and accepted['object']['git_blob'] == '5b053bcca66e4195bf143ef8d6ed8e691bc61530')
check('all accepted parent actions passed', len(accepted['stages']) == 3 and all(x['status'] == 'PASS' and x['returncode'] == 0 and x['only_permitted_axioms'] for x in accepted['stages']))
check('all five accepted endpoints reused', all('FwdW3SevenRemoval.'+n in source for n in ['first_layer','second_layer','original_count','remaining_count','required_targets_remain']))
check('parent source is exact original', pin(old_source.encode()) == accepted['source'])
check('seventeen-provider closure', len(closure['providers']) == 17 and closure['base_provider_count'] == 16 and closure['accepted_provider_count'] == 17)
expected_old = set((v['bytes'],v['git_blob'],v['sha256']) for v in intake['current_imported_files'].values())
seen_old = set()
modules = {x['module'] for x in closure['providers']}
physical = []
supplier_sources = {}
for row in closure['providers']:
    check(row['module']+' import closure', set(row['imports']) <= modules | {'Std','Lean','Init'})
    for role in ['source','object']:
        item = row[role]
        local_path = pathlib.Path(item['path'])
        if row['module'].endswith('.FwdW3SevenRemoval'):
            local_path = native/'source.lean.txt' if role == 'source' else native/'objects'/pathlib.Path(row['module'].replace('.','/')+'.olean')
        observed = file_pin(local_path)
        check(row['module']+' '+role+' physical bytes', all(observed[k] == item[k] for k in ['bytes','git_blob','sha256']))
        physical.append({'module':row['module'],'role':role,'declared_origin':item['path'],'path':str(local_path),**observed})
        if row['module'].endswith('.FwdW3SevenRemoval'):
            check('accepted parent '+role+' original receipt match', observed == accepted[role])
        else:
            seen_old.add((observed['bytes'],observed['git_blob'],observed['sha256']))
    supplier_sources[row['module']] = old_source if row['module'].endswith('.FwdW3SevenRemoval') else pathlib.Path(row['source']['path']).read_text()
check('all original thirty-two provider roles literal', seen_old == expected_old and len(expected_old) == 32)
check('only direct parent import', re.findall(r'^import (.+)$',source,re.M) == ['P196.Actual196NongrowthAdjacency.FwdW3SevenRemoval'])
leafs = re.findall(r'private theorem leaf(\d{4})_additional_count :\n(.*?) := by decide',source,re.S)
check('sixteen new leaf contributions', len(leafs) == 16 and [int(n) for n,_ in leafs] == list(range(16)))
values = [int(re.search(r'= (\d+)\s*$',t).group(1)) for _,t in leafs]
check('new contribution is exactly three', values == [0,0,0,1,0,0,0,0,0,2,0,0,0,0,0,0])
check('structural partition used instead of old count recomputation', 'have hsplit := count_append' in source and 'rw [newly_removed_count, FwdW3SevenRemoval.remaining_count] at hsplit' in source and 'exact FwdW3SevenRemoval.original_count' in source)
check('original count helper has both node branches', 'if bad.contains c then 0 else if more.contains c then 1 else 0' in source and 'induction tree with' in source)
check('row monotonicity keeps original inverse and tree', 'lookupC Agent124.FwdW3.fset (wordCode p)' in source and 'List.mem_append_left more' in source and 'rowCheck_append _ _ _ old.1' in source)
check('five accepted retained edges preserved', all('retainedEdge_of_old _ _ h'+str(i)+' (by decide) (by decide)' in source for i in range(1,6)))
check('initial coefficient word protected', 'retained [8,8,13] = true' in source)
check('carry soundness is original inductive NoOverflow', 'exact NoOverflow.cons ha hbCarry houter hx' in source and '(NoOverflow.nil (carry c (carry b (carry a 0))) e)' in source)
check('no actual-orbit endpoint or finite fixed-point claim', all('Canonical' not in t and 'orbit' not in t for t in types.values()) and 'remaining-set invariant' in source)

semantic = [
 {'topic':'count partition','assessment':'Each original CodeTree node is counted once. A previously deleted key contributes zero to both sides. A new deletion contributes one only to countNewlyRemoved. A retained key contributes one only to countUnremoved. Induction adds the two child identities; no uniqueness or balance property is assumed.'},
 {'topic':'literal deletion list','assessment':'The accepted bad2 list is extended by exactly621,1243,1242. key_bindings fixes the three codes and the combined length/Nodup. The finite result does not independently certify actual-orbit exclusion of these seeds.'},
 {'topic':'finite inverse layers','assessment':'The singleton original inverse of1242 is621. The old first and second rows are transported under append monotonicity in the original fset. The base graph is not regenerated.'},
 {'topic':'retained witnesses','assessment':'The parent five retained edges are transported by excluding their endpoints from the new three-word list. Initial8813 is checked directly. Both palindrome-entrance words and their immediate finite witnesses remain.'},
 {'topic':'carry relation','assessment':'fixedNG3 exposes a,b,c,e bounds, high exterior carry0, and all three scalar digit equations. Its helper constructs precisely three original NoOverflow.cons constructors and the correct terminal NoOverflow.nil. The explicit terminal high inlets are0,0,1. This is a finite relation witness, not a full actual numeral realization.'},
 {'topic':'scope','assessment':'All eight public endpoints are closed finite statements. No claimed residual fixed point, actual196 invariant, all-time palindrome exclusion, or completed P196 proof is present. Source/API review is not native acceptance.'}
]
report = {'schema':'p196-independent-source-api-review-v1','status':'SOURCE_API_PASS_NATIVE_PENDING','reviewer':'Root95','source_author':'Serotine651 / root/receiver_review','reviewed_commit':SOURCE_COMMIT,'module':api['module'],'source':api['source'],'audit':api['audit'],'source_origin':{'commit':SOURCE_COMMIT,'path':PREFIX+'/FwdW3TenRemoval.lean'},'audit_origin':{'commit':SOURCE_COMMIT,'path':PREFIX+'/ImportedAudit.lean'},'endpoints':api['endpoints'],'complete_named_predicates':api['complete_named_predicates'],'additional_definition_equation_examples':10,'checks':checks,'checks_passed':len(checks),'checks_failed':0,'semantic_review':semantic,'accepted_parent':accepted,'accepted_provider_count':17,'physical_provider_roles':physical,'closure_pin':file_pin(HERE/'IMPORT_CLOSURE.json'),'source_edited':False,'native_invocations':0,'accepted_provider_builds':0,'accepted_provider_replays':0,'independent_graph_execution':0,'author_guidance_disclosure':'Root requested the finite ten-removal scope and structural reuse of the already accepted seven-removal result; Serotine651 wrote the complete Lean implementation. This review independently examines that source, complete interfaces, original dependency roles and proof scope.'}
(HERE/'COMBINED_REVIEW.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks_passed':len(checks),'checks_failed':0,'report':file_pin(HERE/'COMBINED_REVIEW.json')},ensure_ascii=False))
