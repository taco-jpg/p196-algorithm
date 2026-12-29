import hashlib
import json
import re


def pin(value):
    data = value.encode('utf-8') if isinstance(value, str) else value
    return {'blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest(),
            'sha256': hashlib.sha256(data).hexdigest(), 'bytes': len(data)}


def emit(value):
    return json.dumps(value, ensure_ascii=False, indent=2) + '\n'


def mask_lean(source):
    out = list(source)
    i, depth, quoted = 0, 0, False
    while i < len(source):
        if depth:
            if source.startswith('/-', i):
                out[i:i+2] = [' ', ' ']; depth += 1; i += 2; continue
            if source.startswith('-/', i):
                out[i:i+2] = [' ', ' ']; depth -= 1; i += 2; continue
            if source[i] != '\n': out[i] = ' '
            i += 1; continue
        if quoted:
            if source[i] == '\\' and i+1 < len(source):
                out[i:i+2] = [' ', ' ']; i += 2; continue
            if source[i] == '"': quoted = False
            if source[i] != '\n': out[i] = ' '
            i += 1; continue
        if source.startswith('/-', i):
            out[i:i+2] = [' ', ' ']; depth = 1; i += 2; continue
        if source.startswith('--', i):
            j = source.find('\n', i)
            if j < 0: j = len(source)
            out[i:j] = [' '] * (j-i); i = j; continue
        if source[i] == '"': out[i] = ' '; quoted = True
        i += 1
    return ''.join(out)


def declarations(source, module):
    masked = mask_lean(source)
    pattern = re.compile(r'^(?:(private|protected)\s+)?(theorem|lemma|def|abbrev|structure|inductive|class|opaque)\s+([A-Za-z_][\w.\'!?]*)|^(namespace|section|end)\b([^\n]*)|^(#print|set_option|open|import)\b', re.M)
    events = list(pattern.finditer(masked))
    stack, rows = [], []
    for i, match in enumerate(events):
        if match.group(4):
            command, suffix = match.group(4), match.group(5).strip()
            if command in ['namespace', 'section']: stack.append((command, suffix))
            elif stack: stack.pop()
            continue
        if not match.group(2): continue
        start = match.start()
        end = events[i+1].start() if i+1 < len(events) else len(source)
        prefix = source[:end].rstrip()
        if prefix.endswith('-/'):
            opening = prefix.rfind('/--')
            if opening > start and not mask_lean(source[opening:end]).strip(): end = opening
        while end > start and source[end-1].isspace(): end -= 1
        span = source[start:end]
        delimiter = re.search(r':=\s*by\b', masked[start:end])
        if delimiter:
            header_end = delimiter.end(); header_kind = 'FULL_STATEMENT_THROUGH_PROOF_DELIMITER'
        elif match.group(2) in ['structure', 'class']:
            where = re.search(r'\bwhere\b', masked[start:end])
            header_end = where.end() if where else len(span); header_kind = 'FULL_RECORD_HEADER_THROUGH_WHERE'
        else:
            header_end = len(span); header_kind = 'WHOLE_DEFINITION_NO_PROOF_HEADER_SPLIT'
        namespace = '.'.join(v for k, v in stack if k == 'namespace'); name = match.group(3)
        rows.append({'module': module, 'namespace': namespace, 'name': name,
                     'qualified_name': (namespace+'.' if namespace else '')+name,
                     'kind': match.group(2), 'visibility': match.group(1) or 'public',
                     'char_start': start, 'char_end': end,
                     'byte_start': len(source[:start].encode()), 'byte_end': len(source[:end].encode()),
                     'complete_span': span, 'span_pin': pin(span),
                     'complete_header': span[:header_end], 'header_pin': pin(span[:header_end]),
                     'header_semantics': header_kind, 'complete_body': span[header_end:], 'body_pin': pin(span[header_end:])})
    return rows


def document(source, module, role, qualification):
    return {'module': module, 'role': role, 'pin': pin(source), 'complete_source': source,
            'imports': re.findall(r'^import\s+([\w.]+)\s*$', source, re.M), 'qualification': qualification}


def json_changes(old, new, path=()):
    if old == new: return []
    if isinstance(old, dict) and isinstance(new, dict) and list(old) == list(new):
        return [change for key in old for change in json_changes(old[key], new[key], path+(key,))]
    return [{'path': list(path), 'before': old, 'after': new}]


def apply_json(value, changes, reverse=False):
    value = json.loads(json.dumps(value))
    for change in reversed(changes) if reverse else changes:
        before, after = (change['after'], change['before']) if reverse else (change['before'], change['after'])
        if not change['path']:
            assert value == before; value = json.loads(json.dumps(after))
        else:
            cursor = value
            for key in change['path'][:-1]: cursor = cursor[key]
            key = change['path'][-1]; assert cursor[key] == before; cursor[key] = json.loads(json.dumps(after))
    return value


def literal_apply(source, edits, reverse=False):
    for change in reversed(edits) if reverse else edits:
        old, new = (change['new'], change['old']) if reverse else (change['old'], change['new'])
        assert source.count(old) == 1; source = source.replace(old, new, 1)
    return source


def build(raw, config):
    checks = []
    def check(name, value): checks.append({'name': name, 'pass': bool(value)})
    load = lambda role: json.loads(raw[role])
    for role, expected in config['inputs'].items(): check('whole-input:'+role, pin(raw[role]) == expected)
    module = config['module']; source = raw['source']; original_source = raw['original_source']
    executed, original_executed = load('executed_closure'), load('original_closure')
    native, failed = load('attempt002/result.json'), load('attempt001/result.json')
    plan, failed_plan = load('attempt002/plan.json'), load('attempt001/plan.json')
    endpoint_names = load('endpoints'); repair, driver_history = load('source_repair'), load('driver_history')
    transport = load('object_transport')
    peer, peer_intake, peer_index = load('parent_current_peer'), load('parent_current_peer_intake'), load('parent_current_peer_index')
    current = declarations(source, module); original = declarations(original_source, module)
    current_by_name = {r['name']: r for r in current}; original_by_name = {r['name']: r for r in original}
    expected_names = ['head_eighteen_nongrowing', 'eighteen_eighteen_nongrowing_source', 'previous_columns',
                      'NineNineEarlier', 'actual_eighteen_eighteen_nongrowing_history', 'eighteen_earlier_width',
                      'IncomingWithNineNineAncestry', 'incoming_with_nongrowing_eighteen_ancestor',
                      'first_hit_k1_nongrowing_eighteen_history']
    check('all-nine-declarations', list(current_by_name) == list(original_by_name) == expected_names)
    check('one-native-import', re.findall(r'^import\s+([\w.]+)\s*$', source, re.M) == executed['candidate_imports'] == ['P196.Actual196OneGrowthFirstHitNineEighteen'])
    check('public-endpoint-order', [r['qualified_name'] for r in current if r['visibility'] == 'public' and r['kind'] == 'theorem'] == endpoint_names)
    check('exact-print-order', ['Actual196OneGrowthFirstHitEighteenNongrowing.'+n for n in re.findall(r'^#print axioms (\w+)\s*$', source, re.M)] == endpoint_names)
    check('no-proof-shortcuts', re.search(r'\b(sorry|admit|native_decide|axiom|unsafe)\b', mask_lean(source)) is None)
    for row in current:
        name = row['name']; old = original_by_name[name]
        check('full-current-span:'+name, source[row['char_start']:row['char_end']] == row['complete_span'])
        check('full-current-byte-span:'+name, source.encode()[row['byte_start']:row['byte_end']].decode() == row['complete_span'])
        check('complete-header-body-partition:'+name, row['complete_header']+row['complete_body'] == row['complete_span'])
        check('unchanged-complete-header:'+name, row['complete_header'] == old['complete_header'])
        if name != 'eighteen_eighteen_nongrowing_source': check('unchanged-whole-declaration:'+name, row['complete_span'] == old['complete_span'])
    check('complete-source-repair-bodies', repair['complete_original_source'] == original_source and repair['complete_current_source'] == source)
    check('two-source-insertions', len(repair['edits']) == 2 and len(source.encode()) - len(original_source.encode()) == 167)
    check('whole-source-forward', literal_apply(original_source, repair['edits']) == source)
    check('whole-source-reverse', literal_apply(source, repair['edits'], True) == original_source)
    check('source-repair-identities', repair['original'] == pin(original_source) and repair['current'] == pin(source))
    check('driver-forward', literal_apply(driver_history['full_prior'], driver_history['edits']) == raw['driver'] == driver_history['full_current'])
    check('driver-reverse', literal_apply(raw['driver'], driver_history['edits'], True) == driver_history['full_prior'])
    check('driver-three-substitutions', len(driver_history['edits']) == 3)
    check('driver-complete-identities', pin(driver_history['full_prior']) == driver_history['prior'] and pin(raw['driver']) == driver_history['current'])
    check('original-failed-native', failed['status'] == 'STRICT_FAILED' and failed['attempt'] == 1 and failed['source'] == pin(original_source))
    check('failed-original-plan', failed['plan'] == pin(raw['attempt001/plan.json']) and failed_plan['input_closure'] == pin(raw['original_closure']))
    check('failed-stage-log', failed['stages'][0] == load('attempt001/strict.json') and failed['stages'][0]['log_pin'] == pin(raw['attempt001/strict.log']) and failed['stages'][0]['exit_code'] != 0)
    check('failed-original-zero-object-credit', 'object' not in failed and 'sorryAx' in raw['attempt001/strict.log'])
    check('current-closed-native', native['status'] == 'PASS_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AUDIT' and native['attempt'] == 2)
    check('current-native-source', native['source'] == plan['source'] == executed['candidate_source'] == pin(source))
    check('current-whole-plan', native['plan'] == pin(raw['attempt002/plan.json']) and plan['input_closure'] == pin(raw['executed_closure']))
    check('current-driver-identity', native['driver'] == executed['driver'] == pin(raw['driver']))
    check('both-source-snapshots', raw['attempt001/Actual196OneGrowthFirstHitEighteenNongrowing.lean'] == original_source and raw['attempt002/Actual196OneGrowthFirstHitEighteenNongrowing.lean'] == source)
    check('source-object-transport-joins', transport['source'] == pin(source) and transport['raw_object'] == native['object'] and transport['native_result'] == pin(raw['attempt002/result.json']))
    check('existing-opaque-identity', transport['opaque_transport'] == pin(raw['opaque']))
    check('original-codec-boundary', transport['encoding_count'] == 1 and transport['decoding_count'] == 0 and transport['reservation'] == pin(raw['encoding_reservation']))
    check('current-same-object-and-parents', native['same_object_unchanged'] is True and native['inputs_unchanged'] is True and native['accepted_rebuilds'] == 0)
    check('current-native-endpoints', native['endpoints'] == plan['endpoints'] == executed['endpoints'] == endpoint_names)
    check('three-current-native-stages', [s['name'] for s in native['stages']] == ['strict', 'official-replay', 'imported-axioms'])
    expected_limits = {'cpu_seconds': 1200, 'wall_seconds': 1210, 'address_space_bytes': 8589934592, 'threads': 1}
    check('fixed-native-limits', plan['limits'] == executed['limits'] == expected_limits)
    check('fixed-compiler', plan['compiler'] == executed['compiler'] and plan['compiler']['sha256'] == '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023')
    check('fixed-checker', plan['checker'] == executed['checker'] and plan['checker']['sha256'] == '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9')
    for row in native['stages']:
        name = row['name']; prefix = 'attempt002/'+name
        check('whole-native-stage:'+name, row == load(prefix+'.json'))
        check('exact-native-log:'+name, row['log_pin'] == pin(raw[prefix+'.log']))
        check('native-stage-pass:'+name, row['status'] == 'PASS' and row['exit_code'] == 0 and row['wall_timeout'] is False)
        check('native-stage-limits:'+name, row['limits'] == expected_limits and len(row['cpu_affinity']) == 1)
    def axioms(log):
        output = {}; pattern = r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
        for match in re.finditer(pattern, log, re.S):
            assert match[1] not in output
            output[match[1]] = [] if match[2] is None else [x.strip() for x in match[2].split(',') if x.strip()]
        return output
    for stage, field in [('strict', 'strict_axioms'), ('imported-axioms', 'imported_axioms')]:
        values = axioms(raw['attempt002/'+stage+'.log'])
        check('complete-axiom-map:'+stage, values == native[field] and list(values) == endpoint_names)
        for name, values_at in values.items(): check('allowed-axioms:'+stage+':'+name, len(values_at) == len(set(values_at)) and set(values_at) <= {'propext', 'Classical.choice', 'Quot.sound'})
    check('same-strict-imported-axiom-map', native['strict_axioms'] == native['imported_axioms'])
    check('complete-imported-audit', raw['attempt002/ImportedAudit.lean'] == 'import '+module+'\n'+''.join('#print axioms '+n+'\n' for n in endpoint_names))
    docs = []; parent_declarations = {}
    for i, row in enumerate(executed['rows']):
        role = 'parent_source_'+str(i); body = raw[role]
        check('complete-parent-document:'+row['module'], pin(body) == row['source'])
        check('complete-parent-imports:'+row['module'], re.findall(r'^import\s+([\w.]+)\s*$', body, re.M) == row['imports'])
        docs.append(document(body, row['module'], role, 'EXACT_EXISTING_NATIVE_PARENT_FULL_TEXT_REUSED_NO_PARENT_REVIEW_OR_PROOF_REPETITION'))
        parent_declarations[row['module']] = declarations(body, row['module'])
    check('all-nine-parent-rows', len(executed['rows']) == native['input_modules'] == executed['expected_input_pairs'] == 9)
    check('all-whole-parent-rows-unchanged', original_executed['rows'] == executed['rows'])
    project = [[r['module'], dep] for r in executed['rows'] for dep in r['imports'] if dep.startswith('P196.')]
    standard = [[r['module'], dep] for r in executed['rows'] for dep in r['imports'] if not dep.startswith('P196.')]
    project += [[module, dep] for dep in executed['candidate_imports']]
    check('complete-project-edges', project == executed['project_edges'] and len(project) == 9)
    check('complete-standard-edges', standard == executed['standard_edges'] == [['P196.Foundations.LychrelDigitSums', 'Std']])
    graph = {r['module']: r['imports'] for r in executed['rows']}; seen = set()
    def walk(name):
        if name == 'Std' or name in seen: return
        assert name in graph; seen.add(name)
        for dep in graph[name]: walk(dep)
    walk('P196.Actual196OneGrowthFirstHitNineEighteen')
    check('minimal-nine-parent-closure', seen == set(graph))
    check('parent-byte-sums', sum(r['source']['bytes'] for r in executed['rows']) == executed['source_bytes'] and sum(r['object']['bytes'] for r in executed['rows']) == executed['object_bytes'])
    check('actual-parent-peer', peer['reviewer'] == '/root/cap_analysis' and peer['status'] == 'CLOSED_PASS_CURRENT_SOURCE_REPAIR_NATIVE_METADATA')
    check('current-parent-peer-joins', peer_intake['review'] == executed['current_parent_peer'] == pin(raw['parent_current_peer']) and peer_intake['complete_index'] == executed['current_parent_peer_index'] == pin(raw['parent_current_peer_index']))
    check('parent-peer-exact-pair', peer['source'] == executed['rows'][-1]['source'] and peer['object'] == executed['rows'][-1]['object'])
    check('parent-peer-no-current-findings', peer['candidate_changes'] == peer['candidate_findings'] == [])
    direct_rows = parent_declarations['P196.Actual196OneGrowthFirstHitNineEighteen']
    copied = next(row for row in direct_rows if row['name'] == 'previous_columns')
    check('whole-attributed-private-copy', copied['complete_span'] == current_by_name['previous_columns']['complete_span'])
    docs.append(document(source, module, 'source', 'CURRENT_NEW_CANDIDATE_NATIVE_PASS4_INDEPENDENT_PEER_PENDING'))
    docs.append(document(raw['known_NineNine_source'], 'P196.Actual196NineNineSixteenIncomingModes', 'known_NineNine_source', 'BOUNDED_DEDUP_ONLY_THIRD_SIXTEEN_NOT_ZERO_OR_FIVE_NOT_A_NATIVE_IMPORT'))
    docs.append(document(raw['diagnostic_source'], 'P196.CandidateForwardSetDiagnostics', 'diagnostic_source', 'CLOSED_MEMBERSHIP_DIAGNOSTIC_ONLY_NO_REACHABILITY_OR_EXCLUSION_NOT_A_NATIVE_IMPORT'))
    selected_names = {'Canonical', 'Admissible', 'orbit', 'columnSum', 'carry', 'nextColumns', 'nextWidth', 'carry_bounded', 'next_column_overflow_outer', 'folded_carry_transition', 'folded_emission_no_overflow', 'canonical_exists', 'orbit_positive', 'representation_next', 'canonical_unique', 'canonical_admissible', 'FirstHitSegment', 'GrowingLow', 'LowGrowthWord', 'IncomingPredecessor', 'NongrowingEarlier', 'GrowingEarlier', 'IncomingWithGrowingNines', 'IncomingWithGrowingNineProfiles', 'IncomingWithOrdinaryWindows', 'EighteenEarlier', 'IncomingWithEighteenHistory', 'first_hit_k1_eighteen_history'}
    selected = [dict(row, defining_source=next(d['pin'] for d in docs if d['module'] == row['module'])) for rows in parent_declarations.values() for row in rows if row['name'] in selected_names]
    for name in sorted(selected_names): check('selected-definition-present:'+name, any(r['name'] == name for r in selected))
    for row in selected:
        body = next(d['complete_source'] for d in docs if d['module'] == row['module'])
        check('selected-complete-span:'+row['qualified_name'], body[row['char_start']:row['char_end']] == row['complete_span'] and pin(row['complete_span']) == row['span_pin'])
    diagnostic_peer = load('diagnostic_peer'); diagnostic_lookup = load('diagnostic_lookup_history')
    check('diagnostic-peer-zero-actual-credit', diagnostic_peer['reviewer'] == '/root/orbit_route' and diagnostic_peer['counts']['actual196_restriction_credit'] == 0)
    check('no-triple-exclusion-from-table', [r['word'] for r in diagnostic_lookup['results']] == [[9,9,0],[9,9,5]] and all(r['lookup'] == {'some': 0} for r in diagnostic_lookup['results']))
    dedup = {'known_nine_nine_sixteen': {'source': pin(raw['known_NineNine_source']), 'scope': 'The retained exact module concerns third coefficient 16. Its statements do not exclude the current third 0/5 alternatives.'},
             'accepted_forward_lookup': {'complete_diagnostic_peer': diagnostic_peer, 'peer_index': pin(raw['diagnostic_peer_index']), 'whole_lookup_history': diagnostic_lookup, 'credit': 'BOTH_WORDS_RETURN_SOME_ZERO_NO_REACHABILITY_OR_EXCLUSION'},
             'search_boundary': 'Reuse the already recovered interfaces. No new repository search, forward-set lookup, inverse census or history110/localgrammar authority claim.'}
    api = {'schema':'p196.orbit.eighteen-nongrowing.complete-api.v1','author':'/root/orbit_route','module':module,'status':'CURRENT002_NATIVE_PASS4_COMPLETE_AUTHOR_METADATA_PEER_PENDING','source':pin(source),'object':native['object'],'native_gate':pin(raw['attempt002/result.json']),'imports':executed['candidate_imports'],'complete_current_declarations':current,'complete_defining_documents':docs,'complete_selected_inherited_interfaces':selected,'attributed_private_copy':{'current':current_by_name['previous_columns'],'donor':copied,'donor_source':executed['rows'][-1]['source'],'scope':'EXACT_COMPLETE_PRIVATE_COPY_NO_NEW_PARENT_PROOF_CREDIT'},'actual_parent_peer':{'review':pin(raw['parent_current_peer']),'intake':pin(raw['parent_current_peer_intake']),'index':pin(raw['parent_current_peer_index']),'actual_reviewer':peer['reviewer'],'total':1005},'native_parent_count':9,'document_count':len(docs),'public_endpoint_names':endpoint_names,'dedup':dedup}
    closure = {'schema':'p196.orbit.eighteen-nongrowing.complete-current-closure.v1','author':'/root/orbit_route','status':'NATIVE_PASS4_CURRENT_AUTHOR_METADATA_PEER_PENDING','module':module,'candidate_source':pin(source),'candidate_object':native['object'],'candidate_imports':executed['candidate_imports'],'native_gate':pin(raw['attempt002/result.json']),'nodes':executed['rows']+[{'module':module,'source':pin(source),'object':native['object'],'imports':executed['candidate_imports'],'native':pin(raw['attempt002/result.json'])}],'project_edges':project,'standard_edges':standard,'counts':{'native_parents':9,'nodes':10,'project_edges':len(project),'standard_edges':len(standard),'input_members':18,'parent_source_bytes':executed['source_bytes'],'parent_object_bytes':executed['object_bytes'],'current_source_bytes':len(source.encode()),'current_object_bytes':native['object']['bytes']},'complete_executed_preexecution_closure':executed,'executed_closure_identity':pin(raw['executed_closure']),'creation_status_retained':executed['status'],'actual_parent_peer':api['actual_parent_peer'],'compiler':executed['compiler'],'checker':executed['checker'],'limits':executed['limits'],'object_transport':transport,'canonical_adoption':'SEPARATE_PENDING_ROOT_AUTHORITY','independent_peer':'PENDING'}
    assessments = {
      'head_eighteen_nongrowing':'A growing output head is bounded by the carry and outer low digit. Equality to 18 contradicts the complete admissible outer coefficient bound; the only other carry is zero.',
      'eighteen_eighteen_nongrowing_source':'The nongrowing folded carry and emission equations force first two source coefficients to 9 and their low/reverse ports to zero. The two explicitly unfolded low carry recurrences make third-low carry zero; target third 1 correlates source third 0/reverse1, while target third10 correlates source third5/reverse0.',
      'previous_columns':'Exact attributed private copy from the current closed NineEighteen parent. Canonical existence, one-step representation and canonical uniqueness preserve the same predecessor digits, width and every output column.',
      'NineNineEarlier':'Complete current and previous canonical rows, zero growth carry, identical width and all column equations are fields. Both target-third/source-third/reverse-port alternatives remain correlated in one disjunction.',
      'actual_eighteen_eighteen_nongrowing_history':'Choose one actual predecessor once. Head18 forces nongrowth and hence J=K; apply the complete scalar theorem to that same source and retain all original/current rows and maps.',
      'eighteen_earlier_width':'The parent record implies J+1=K. Canonical symmetry excludes current widths2 and3 from its unequal outer coefficients; symmetry excludes previous width3 from head18 and third1/10. Thus the same previous width is at least4.',
      'IncomingWithNineNineAncestry':'The entire old IncomingWithEighteenHistory is retained as previous. Only its conditional growing/second18 arm gains a second existential predecessor, preserving the identical EighteenEarlier witness.',
      'incoming_with_nongrowing_eighteen_ancestor':'Obtain the existing same EighteenEarlier witness from the retained parent record, derive its width bound and positive time from original late guard, then apply the actual nongrowing-history theorem without altering older branches.',
      'first_hit_k1_nongrowing_eighteen_history':'Compose the accepted current first-hit endpoint with the new record extension. The exact original FirstHitSegment and all original canonical digits/widths/modes remain fields through previous.'}
    mathematics = {'schema':'p196.orbit.eighteen-nongrowing.author-mathematical-dispositions.v1','author':'/root/orbit_route','independence':'AUTHOR_ASSESSMENT_ONLY_INDEPENDENT_PEER_PENDING','declarations':[{'name':r['qualified_name'],'kind':r['kind'],'visibility':r['visibility'],'complete_header':r['complete_header'],'complete_span':r['complete_span'],'source_span':{k:r[k] for k in ['byte_start','byte_end','span_pin']},'assessment':assessments[r['name']]} for r in current]}
    scope_items = ['Exactly four new endpoints; no exclusion of [9,9,0] or [9,9,5].',
                   'The admissible scalar theorem requires 2<K and retains all first-three low/reverse carry facts.',
                   'The actual predecessor theorem requires positive time and width at least4; neither guard is omitted.',
                   'NineNineEarlier keeps the same target and source canonical witnesses, identical width and complete column map.',
                   'Both correlated third alternatives survive, with reverse port1 for source0 and reverse port0 for source5.',
                   'IncomingWithNineNineAncestry.previous is the entire old record, including nongrowing and all other growing arms.',
                   'The retained IncomingPredecessor.late bound supplies positive earlier time. FirstHitSegment itself retains its exact original fields; no subtraction is treated as signed arithmetic.',
                   'Exactly two definitional equations in one proof repair original001; all nine headers and eight other whole declarations are unchanged.',
                   'Original failed001 source/log/plan/result and rejected sorryAx output are retained with zero accepted object credit.',
                   'Current002 strict/replay/imported4 and its single object transport are reused; no proof or codec operation occurs in metadata generation.',
                   'All nine native parent rows remain exact; one private helper is an attributed exact donor copy.',
                   'Actual Cap1005 parent review is bound separately from historical original342 and author labels.',
                   'The known third16 interface is a bounded non-overlap reference, not a proof about current third0/5.',
                   'Both current triples return some0 in the closed diagnostic; this supplies neither exclusion nor actual reachability.',
                   'The actual196 global conjecture, remaining first-hit arms and any LocalGrammar gap stay open.',
                   'Independent current peer and Root canonical adoption remain pending; the four endpoints belong to CP160, outside frozen CP15940.']
    scope = {'schema':'p196.orbit.eighteen-nongrowing.scope.v1','author':'/root/orbit_route','status':'AUTHOR_COMPLETE_NATIVE4_PEER_PENDING','dispositions':scope_items,'counts':{'public_endpoints':4,'private_helpers':3,'record_definitions':2,'declarations':9,'native_parent_pairs':9,'new_native_executions_this_package':0,'codec_operations_this_package':0,'actual_global_exclusions':0},'actual196_resolved':False,'first_hit_k1_resolved':False,'canonical_adoption':'PENDING_ROOT','requested_independent_reviewer':config['requested_independent_reviewer'],'checkpoint_scope':config['checkpoint_scope']}
    changed_exec = json_changes(original_executed, executed)
    qualified_exec = json_changes(executed, closure)
    check('whole-executed-closure-forward', apply_json(original_executed, changed_exec) == executed)
    check('whole-executed-closure-reverse', apply_json(executed, changed_exec, True) == original_executed)
    check('whole-current-closure-qualification-forward', apply_json(executed, qualified_exec) == closure)
    check('whole-current-closure-qualification-reverse', apply_json(closure, qualified_exec, True) == executed)
    history = {'schema':'p196.orbit.eighteen-nongrowing.complete-history.v1','author':'/root/orbit_route','complete_original_source':original_source,'complete_current_source':source,'complete_observed_source_repair':repair,'complete_driver_derivative':driver_history,'complete_original_executed_closure':original_executed,'complete_current_executed_closure':executed,'complete_current_closure_qualification':closure,'executed_closure_changes':changed_exec,'current_closure_qualification_changes':qualified_exec,'directions_checked':8,'complete_failed_attempt001':{k:raw[k] for k in raw if k.startswith('attempt001/')},'complete_passed_attempt002':{k:raw[k] for k in raw if k.startswith('attempt002/')},'complete_parent_current_peer':peer,'complete_parent_current_peer_intake':peer_intake,'complete_parent_current_peer_index':peer_index,'dedup_qualification':dedup,'original_encoding_reservation':load('encoding_reservation'),'current_object_transport':transport,'metadata_generation_native_invocations':0,'metadata_generation_codec_invocations':0,'complete_author_metadata_preparation_history':load('metadata_preparation_history')}
    contract = {'schema':'p196.orbit.eighteen-nongrowing.complete-contract.v1','author':'/root/orbit_route','module':module,'source':pin(source),'object':native['object'],'native_gate':pin(raw['attempt002/result.json']),'api':pin(emit(api)),'closure':pin(emit(closure)),'complete_current_source':source,'complete_public_endpoints':[r for r in current if r['qualified_name'] in endpoint_names],'complete_private_helpers':[r for r in current if r['visibility']=='private'],'complete_records':[r for r in current if r['kind']=='structure'],'complete_retained_record_interfaces':[r for r in selected if r['kind'] in ['structure','def'] and r['name'] in {'FirstHitSegment','GrowingEarlier','NongrowingEarlier','IncomingPredecessor','IncomingWithGrowingNines','IncomingWithGrowingNineProfiles','IncomingWithOrdinaryWindows','EighteenEarlier','IncomingWithEighteenHistory'}],'current_native':native,'current_transport':transport,'actual_parent_peer':api['actual_parent_peer'],'full_scope_dispositions':scope_items,'mathematical_dispositions':mathematics,'same_witness_boundary':{'original_record':'IncomingWithEighteenHistory t W L K g d p','new_record':'IncomingWithNineNineAncestry t W L K g d p','retained_field':'previous','conditional_new_arm':'GrowingEarlier W K p g -> columnSum p K 1 = 18','first_previous_row':'EighteenEarlier (t - 2) K J p e','second_previous_row':'NineNineEarlier (t - 2 - 1) J I e f','second_width':'I = J','alternatives':[[18,18,1,9,9,0,1],[18,18,10,9,9,5,0]],'alternative_column_order':['target0','target1','target2','source0','source1','source2','reverse_third_port']},'independent_current_peer':'PENDING','canonical_adoption':'SEPARATE_ROOT_PENDING','candidate_metadata_findings':[]}
    for role, obj in [('api',api),('closure',closure),('contract',contract),('history',history)]: check('complete-returned-object-roundtrip:'+role, json.loads(emit(obj)) == obj)
    check('public-endpoints-have-full-headers', len(contract['complete_public_endpoints']) == 4 and all(x['header_semantics']=='FULL_STATEMENT_THROUGH_PROOF_DELIMITER' for x in contract['complete_public_endpoints']))
    check('all-three-private-helpers-and-two-records', len(contract['complete_private_helpers']) == 3 and len(contract['complete_records']) == 2)
    failed_checks = [c for c in checks if not c['pass']]
    audit = {'schema':'p196.orbit.eighteen-nongrowing.complete-author-data-audit.v1','author':'/root/orbit_route','status':'PASS' if not failed_checks else 'FAIL','checks':checks,'passed':len(checks)-len(failed_checks),'failed':len(failed_checks),'mathematical_dispositions':9,'scope_dispositions':len(scope_items),'proof_invocations':0,'codec_invocations':0,'directions':8}
    bindings = {'schema':'p196.orbit.eighteen-nongrowing.complete-author-bindings.v1','author':'/root/orbit_route','complete_input_pins':config['inputs'],'original_complete_input_capture':config['original_complete_input_capture'],'source':pin(source),'object':native['object'],'native_gate':pin(raw['attempt002/result.json']),'complete_native_stages':native['stages'],'complete_immutable_preexecution_closure':executed,'complete_current_closure':closure,'complete_endpoint_vector':endpoint_names,'complete_authority_api':api,'complete_contract':contract,'complete_scope':scope,'complete_mathematical_dispositions':mathematics,'opaque_transport_identity':pin(raw['opaque']),'full_source_repair':repair,'complete_current_parent_peer':peer,'original_failed_result':failed,'author_data_audit':pin(emit(audit))}
    return {name:emit(value) for name,value in {'api.json':api,'closure.json':closure,'contract.json':contract,'history.json':history,'mathematics.json':mathematics,'scope.json':scope,'audit.json':audit,'bindings.json':bindings}.items()}
