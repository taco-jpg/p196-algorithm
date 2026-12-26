from pathlib import Path
import ast
import hashlib
import importlib.util
import json
import re

ROOT = Path(__file__).resolve().parent
BASE = ROOT.parent
PARENT = BASE / 'after_four_no_second_return'
GENERIC = BASE / 'swapped_r_nine_run'
UNIVERSAL = BASE / 'after_four_universal_second_center_actual'
PARENT_MOD = 'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineNoSecondReturn'
PARENT_NAME = 'actual196_q_sixteen_five_nine_no_second_return'
GENERIC_MOD = 'P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun'
MOD = 'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRRun'
NAME = 'actual196_q_sixteen_five_nine_swapped_r_run'
SOURCE_NAME = 'ElevenSixFourteenQSixteenFiveNineSwappedRRun.lean.txt'
ENDPOINT = MOD + '.' + NAME


def pin(raw):
    b = raw.encode() if isinstance(raw, str) else raw
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}


def dump(name, value):
    (ROOT / name).write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n')


def atom(s, p):
    while p < len(s) and s[p].isspace():
        p += 1
    start = p
    if s[p] == '(':
        depth = 0
        while True:
            depth += (s[p] == '(') - (s[p] == ')')
            p += 1
            if depth == 0:
                return s[start:p], p
            assert p < len(s), 'unclosed type argument'
    m = re.match(r"[A-Za-z_][A-Za-z0-9_']*|[0-9]+", s[p:])
    assert m, s[p:p+100]
    return m.group(), p+len(m.group())


def expand_type(raw, definitions):
    for name in definitions:
        raw = raw.replace('ElevenSixFourteenSwappedRNineRun.'+name, name)
    names = sorted(definitions, key=len, reverse=True)
    rx = re.compile(r'\b('+'|'.join(names)+r')\b')
    replacements = []
    while m := rx.search(raw):
        assert len(replacements) < 1000
        definition = definitions[m.group()]
        args, end = [], m.end()
        for _ in definition['parameters']:
            a, end = atom(raw, end)
            args.append(a)
        body = '(\n'+''.join('let '+p+' := '+a+';\n'
                            for p, a in zip(definition['parameters'], args))
        body += re.sub(r'^(\s*let [^\n]+)$', r'\1;', definition['body'], flags=re.M)+'\n)'
        replacements.append({'name':m.group(),'arguments':args,'application':raw[m.start():end]})
        raw = raw[:m.start()]+body+raw[end:]
    raw = raw.replace('ElevenSixFourteenSwappedRNineRun.alternatingPhase',
                      GENERIC_MOD+'.alternatingPhase')
    return raw, replacements


parent = (PARENT/'ElevenSixFourteenQSixteenFiveNineNoSecondReturn.lean.txt').read_text()
parent_meta_raw = (PARENT/'ENDPOINTS.json').read_text()
parent_meta = json.loads(parent_meta_raw)
parent_audit = (PARENT/'ImportedAudit.lean.txt').read_text()
parent_con_raw = (PARENT/'CONSTRUCTION.json').read_text()
parent_con = json.loads(parent_con_raw)
generic = (GENERIC/'ElevenSixFourteenSwappedRNineRun.lean.txt').read_text()
generic_meta_raw = (GENERIC/'ENDPOINTS.json').read_text()
generic_meta = json.loads(generic_meta_raw)
generic_audit = (GENERIC/'ImportedAudit.lean.txt').read_text()
generic_defs_raw = (GENERIC/'TYPE_EXPANSIONS.json').read_text()
definitions = json.loads(generic_defs_raw)['definitions']
canonical_original = (UNIVERSAL/'COPIED_CANONICAL_HELPERS.lean.txt').read_text()
universal_proof = (UNIVERSAL/'PUBLIC_PROOF.lean.txt').read_text()
assert pin(parent)['sha256'] == '78a5019a778d1e86f97362a4176690f67ee24a0c5008ef403a94de3dc7258023'
assert pin(parent_audit)['sha256'] == 'add3d86d601217412f210e42fe43009772a2bb62918f889264bc379e3f9d1383'
assert pin(generic)['sha256'] == 'b152915a56d9e3a3963c3b0df4547edf98c01955965d82bb2538b5981dd16446'
assert pin(generic_audit)['sha256'] == '64a6cfa02e425379146ddb175fa041b932287ea81727a05a4a53eb3194a54b5c'
parent_type = parent.split('theorem '+PARENT_NAME+'\n',1)[1].split(' := by\n',1)[0]
premises, parent_goal = parent_type.split(' :\n',1)
audit_decl = parent_meta['type_examples'][0].removeprefix('example\n').split(' := by\n',1)[0]
audit_premises, expanded_parent_goal = audit_decl.split(' :\n',1)
assert audit_premises == premises

new_piece = (ROOT/'NEW_CONCLUSION.lean.txt').read_text().rstrip()
expanded_new_piece, replacements = expand_type(new_piece, definitions)
added = parent_con['added_conclusion'].rstrip()+' ∧\n'+new_piece
expanded_added = parent_con['expanded_added_conclusion'].rstrip()+' ∧\n'+expanded_new_piece
goal = '    (\n'+parent_goal+'\n    ) ∧ (\n'+added+'\n    )'
expanded_goal = '    (\n'+expanded_parent_goal+'\n    ) ∧ (\n'+expanded_added+'\n    )'
opens = parent_meta['audit_header'].split('\n',1)[1]
header = ('import '+PARENT_MOD+'\nimport '+GENERIC_MOD+'\n\n'
          '/-! SAME selected first-four witness and conditional modified-R finite run.\n'
          'The full original conclusion is retained. At U(x+2)=13, the exact saved\n'
          'Eight6 profile initializes phase 5. The first new exit retains its full\n'
          'point data, every earlier nine, and the surviving odd-center Q=1 family.\n'
          'No predecessor-to-F bridge is asserted. -/\n'
          'namespace '+MOD+'\n'+opens)
canonical = (ROOT/'CANONICAL_CONTEXT.lean.txt').read_text()
initializer = (ROOT/'FRAME_INITIALIZER.lean.txt').read_text()
proof = (ROOT/'PUBLIC_PROOF.lean.txt').read_text()
public_header = 'theorem '+NAME+'\n'+premises+' :\n'+goal+' := by\n'
sections = [header, canonical, initializer, public_header, proof,
            '\n#print axioms '+NAME+'\n\nend '+MOD+'\n']
source = ''.join(sections)
audit_header = 'import '+MOD+'\n'+opens
example = ('example\n'+premises+' :\n'+expanded_goal+' := by\n  exact '+ENDPOINT+
           ' t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n')
audit = audit_header+example+'\n#print axioms '+ENDPOINT+'\n'
meta = {'module':MOD,'imports':[PARENT_MOD,GENERIC_MOD],
        'endpoints':[ENDPOINT],'audit_layout':'batched','audit_header':audit_header,
        'type_examples':[example],'source':pin(source),'audit':pin(audit),
        'status':'SOURCE_ONLY_SAME_SELECTED_WITNESS_MODIFIED_R_FINITE_RUN_CANONICAL_PENDING'}
(ROOT/SOURCE_NAME).write_text(source)
(ROOT/'ImportedAudit.lean.txt').write_text(audit)
(ROOT/'ADDED_CONCLUSION.lean.txt').write_text(added+'\n')
(ROOT/'PARENT_PUBLIC_TYPE.lean.txt').write_text(parent_type+'\n')
dump('ENDPOINTS.json',meta)
dump('TYPE_EXPANSIONS.json',{'definition_source':pin(generic),'definitions':definitions,
                           'replacement_count':len(replacements),'replacements':replacements,
                           'new_piece':new_piece,'expanded_new_piece':expanded_new_piece})
guard_raw=(PARENT/'lean_source.py').read_text()
(ROOT/'lean_source.py').write_text(guard_raw)
spec=importlib.util.spec_from_file_location('actual_swapped_guard',ROOT/'lean_source.py')
guard=importlib.util.module_from_spec(spec)
spec.loader.exec_module(guard)
checks=[]


def check(label,ok):
    checks.append({'name':label,'passed':bool(ok)})


check('exact frozen NoSecondReturn parent source',pin(parent)['bytes']==21202)
check('exact parent full1 audit',pin(parent_audit)['bytes']==79198)
check('exact full3 modified-R source',pin(generic)['bytes']==51722)
check('exact current full3 modified-R audit',pin(generic_audit)['bytes']==23282)
check('public premises byte-identical to parent',source.split('theorem '+NAME+'\n',1)[1].split(' :\n',1)[0]==premises)
check('audit premises byte-identical',audit_premises==premises)
check('complete parent first conjunct verbatim',goal.startswith('    (\n'+parent_goal+'\n    ) ∧ (\n'))
check('complete expanded parent first conjunct verbatim',expanded_goal.startswith('    (\n'+expanded_parent_goal+'\n    ) ∧ (\n'))
check('entire selected-parent conclusion retained',added.startswith(parent_con['added_conclusion'].rstrip()+' ∧\n'))
check('entire expanded selected-parent conclusion retained',expanded_added.startswith(parent_con['expanded_added_conclusion'].rstrip()+' ∧\n'))
check('same selected x r extracted only once',proof.count('hparent.2 h16 hU10 hQ11 f a e F A E hf ha he')==1)
check('same selected x r and all old fields returned', 'hNo,hNext,hSecondGap,hNoSecond,?_⟩' in proof)
check('no fresh selected witness choice',not re.search(r'\bchoose\b|Classical\.choose',proof))
check('new condition remains within conclusion',new_piece.startswith('        (Q (x+1)=9 → u (x+2)=13 →'))
check('no new public orbit assumptions',all(s not in premises for s in ['hThirteen','hBeforeCenter','SwappedRFrame']))
check('only retained Six-Eight rows projected', 'rcases hRows.2 with h | h | h | h | h | h' in initializer)
check('initialization excludes existing Four and Seven covers only','(hContinuation.1 hFour).1.1' in initializer and '(hContinuation.2.1 hSeven).1.1' in initializer)
check('original phase4 forced from retained phase5 implication','(hIncoming.2.2 hFive).1' in initializer)
check('new phase5 balance comes from exact E9 and A equation','hIncoming.2.1 hPhase' in initializer and 'a (z+1)=5+9*carry a (A-(z+1))' in initializer)
check('all actual U T R cuts retained in initializer','hUL,hUB,hTL,hTB,hRL,hRB⟩,hPorts,hQNine' in initializer)
check('exact original phase function remains distinct','alternatingPhase 4 r=4' in new_piece and 'ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 n' in new_piece)
check('same three-growth widths and carries exposed',all(s in new_piece for s in ['A=F+1','carry (columnSum f F) F=1','carry (columnSum a A) A=1','carry (columnSum e E) E=1']))
check('same three-growth row agreements exposed',all(s in new_piece for s in ['nextColumns (columnSum f F) F j=columnSum a A j','nextColumns (columnSum a A) A j=columnSum e E j','nextColumns (columnSum e E) E j=u j']))
check('no predecessor-to-F row or new P interface','t-4' not in source and 'GrowingBoundary' not in source)
check('existing next_agrees private helper byte-identical',canonical.split('private theorem internal_age',1)[0].rstrip()==canonical_original.split('private theorem canonical_growth_context',1)[0].rstrip())
check('all three canonical agreements use same supplied witnesses',all(s in canonical for s in ['next_agrees (orbit 196 (t-3)) f a F A hf haStep','next_agrees (orbit 196 (t-2)) a e A E ha heStep','next_agrees (orbit 196 (t-1)) e d E L he hdStep']))
check('age derived internally from accepted numeric width upper bound','internal_age t L N hL hLN hhi' in canonical and '2*N≤t+7' in canonical)
check('initial center room derived from existing parent','hSecondGap hQNextNine' in proof)
check('global W-small uses exact ancestral same-row projection','have hContinuationParent := hparent.1.1' in proof and 'have hGeneric := (hAttachment.2.2 h16).1' in proof)
check('finite run uses existing public theorem once',proof.count('same_rows_swapped_r_first_exit')==1)
check('first exit four or five preserved','u (((x+2)+n)+1)=4 ∨ u (((x+2)+n)+1)=5' in new_piece)
check('all preceding nine values preserved','∀ j, j<n → u (((x+2)+j)+1)=9' in new_piece)
check('all preceding complete profiles preserved','∀ j, j≤n → ElevenSixFourteenSwappedRNineRun.SwappedRPoint' in new_piece)
check('odd-center terminal alternative preserved','OddCenterExitProfile' in new_piece and 'hTerminal' in proof)
check('all three SAME F terminal families expanded',expanded_new_piece.count('f (i-1)=')==3)
check('U5 following uses existing public endpoint once',proof.count('same_rows_swapped_r_five_following')==1)
check('following room derived internally without added public hypothesis','following_room A (x+2) n hA4 hBeforeCenter hn' in proof)
check('following SAME A14 E4 U10 profile expanded','a j=14 ∧ e j=4 ∧ u j=10' in expanded_new_piece)
check('source imports only exact parent and generic endpoint module',guard.imports(source)==[PARENT_MOD,GENERIC_MOD])
check('audit imports new target only',guard.imports(audit)==[MOD])
check('one public endpoint',re.findall(r'^theorem (\w+)',source,re.M)==[NAME])
check('one expanded imported example',len(re.findall(r'^example$',audit,re.M))==1)
check('all new profile predicates fully expanded',all(not re.search(r'\b'+name+r'\b',expanded_new_piece) for name in definitions))
check('all inherited profile predicates remain expanded',not re.search(r'\b(?:AfterFourNine\w+|NineRunState|OutgoingNineProfile|FirstFourPhaseProfile|AfterFourOutgoingProfile|AfterFourEProfile|AfterFourAProfile|OrdinaryNinePorts|OrdinaryNineStepProfile)\b',example))
check('new public phase function qualified without false recursion rewrite',GENERIC_MOD+'.alternatingPhase' in expanded_new_piece)
check('native batched renderer exact',audit==audit_header+'\n'.join(meta['type_examples'])+'\n'+''.join('#print axioms '+n+'\n' for n in meta['endpoints']))
check('trimmed two-LF renderer exact',audit==audit_header+example.rstrip()+'\n\n#print axioms '+ENDPOINT+'\n')
check('single metadata example-terminal LF',example.endswith('\n') and not example.endswith('\n\n'))
check('source and audit parentheses balanced',source.count('(')==source.count(')') and audit.count('(')==audit.count(')'))
check('source lexical guard',not list(guard.banned_matches(guard.strip(source))) and not list(guard.meta_matches(guard.strip(source))))
check('audit lexical guard',not list(guard.banned_matches(guard.strip(audit))) and not list(guard.meta_matches(guard.strip(audit))))
check('no assignment search or trajectory evaluation',not re.search(r'#eval|native_decide|interval_cases',source))
ast.parse(Path(__file__).read_text())
check('generator syntax parsed',True)
assert all(c['passed'] for c in checks),[c['name'] for c in checks if not c['passed']]
activity={'compiler_processes':0,'checker_processes':0,'old_native_executions':0,
          'assignment_searches':0,'inverse_orbit_queries':0,'ref_mutations':0,
          'canonical_acceptance_claim':False}
dump('AUTHOR_CHECKS.json',{'status':'PASS_STATIC_ONLY_FULL_SOURCE_NATIVE_PENDING',
                         'count':len(checks),'checks':checks,'source':pin(source),'audit':pin(audit),**activity})
dump('CONSTRUCTION.json',{'module':MOD,'original_public_arguments':premises,
                         'retained_parent_goal':parent_goal,'retained_expanded_parent_goal':expanded_parent_goal,
                         'added_conclusion':added,'expanded_added_conclusion':expanded_added,
                         'new_piece':new_piece,'expanded_new_piece':expanded_new_piece,
                         'source_sections':sections,'source':pin(source),'audit':pin(audit)})
dump('PROVENANCE.json',{'status':'SOURCE_ONLY_INDEPENDENT_REVIEW_AND_CANONICAL_NATIVE_PENDING',
                       'author':'direct196_frontier','source':pin(source),'audit':pin(audit),
                       'direct_parents':[
                           {'module':PARENT_MOD,'owner':None,'packet_blob':'69df1ad532bf1ac95f2b1c358ce0c9f0d245380e',
                            'source':pin(parent),'audit':pin(parent_audit),
                            'independent_review':{'blob':'7c1ebe793b9f3807b10f618bb8370efa1b7cf75f','bytes':100713,
                             'sha256':'0363292ce6789192e62b1e20f031cbeaa7c1a015eddd3f1fceceb1954f47b688','checks':'98+14'},
                            'canonical_status':'PENDING'},
                           {'module':GENERIC_MOD,'owner':None,'packet_blob':'dbd24bf362de0f3a33443e4ab8bbd1a3d4d37aa3',
                            'source':pin(generic),'audit':pin(generic_audit),'independent_review':'PENDING_FULL3',
                            'canonical_status':'PENDING','local_diagnostic':'FULL3_PASS_RUNTIME_MANIFEST_UNBOUND'}],
                       'scope':'Original actual premises, full parent and SAME selected x/r retained. Conditional Q(x+1)=9 and U(x+2)=13 initializes phase5 and invokes existing finite-run and following-five endpoints. No predecessor-to-F bridge.',
                       **activity})
contexts={
 'NoSecondReturn.lean.txt':parent,'NoSecondReturn.ENDPOINTS.json':parent_meta_raw,
 'NoSecondReturn.ImportedAudit.lean.txt':parent_audit,'NoSecondReturn.CONSTRUCTION.json':parent_con_raw,
 'SwappedRNineRun.lean.txt':generic,'SwappedRNineRun.ENDPOINTS.json':generic_meta_raw,
 'SwappedRNineRun.ImportedAudit.lean.txt':generic_audit,'SwappedRNineRun.TYPE_EXPANSIONS.json':generic_defs_raw,
 'ActualUniversal.COPIED_CANONICAL_HELPERS.lean.txt':canonical_original,
 'ActualUniversal.PUBLIC_PROOF.lean.txt':universal_proof,
 'SwappedRNineRun.DIAGNOSTIC_RESULT.json':(GENERIC/'diagnostics/audit_r2/RESULT.json').read_text()}
(ROOT/'context').mkdir(exist_ok=True)
for name,raw in contexts.items():
    (ROOT/'context'/name).write_text(raw)
names=[SOURCE_NAME,'ImportedAudit.lean.txt','ENDPOINTS.json','FRAME_INITIALIZER.lean.txt',
       'CANONICAL_CONTEXT.lean.txt','PUBLIC_PROOF.lean.txt','NEW_CONCLUSION.lean.txt',
       'ADDED_CONCLUSION.lean.txt','PARENT_PUBLIC_TYPE.lean.txt','TYPE_EXPANSIONS.json',
       'AUTHOR_CHECKS.json','CONSTRUCTION.json','PROVENANCE.json','PROOF.md','build_source.py','lean_source.py']
names+=['context/'+name for name in contexts]
files={n:(ROOT/n).read_text() for n in names}
dump('SOURCE_PACKET.json',{'schema':'p196-actual-selected-swapped-r-source-v1',
                          'status':'SOURCE_ONLY_REVIEW_AND_NATIVE_PENDING','module':MOD,
                          'files':files,'pins':{n:pin(s) for n,s in files.items()},
                          'file_count':len(files),'author_check_count':len(checks),
                          'source':pin(source),'audit':pin(audit),**activity})
dump('FREEZE.json',{'module':MOD,'source':pin(source),'audit':pin(audit),
                   'metadata':pin((ROOT/'ENDPOINTS.json').read_bytes()),
                   'packet':pin((ROOT/'SOURCE_PACKET.json').read_bytes()),
                   'files':len(files),'checks':len(checks),**activity})
print((ROOT/'FREEZE.json').read_text())
