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


def apply_line_edits(source, edits, reverse=False):
    lines = source.splitlines(keepends=True)
    for edit in reversed(edits):
        begin, end = edit['new_range' if reverse else 'old_range']
        before = edit['new' if reverse else 'old']
        after = edit['old' if reverse else 'new']
        assert ''.join(lines[begin:end]) == before
        lines[begin:end] = after.splitlines(keepends=True)
    return ''.join(lines)


def build(raw, config):
    checks = []
    def check(name, value):
        checks.append({'name': name, 'pass': bool(value)})
    load = lambda role: json.loads(raw[role])
    for role, expected in config['inputs'].items():
        check('whole-input:'+role, pin(raw[role]) == expected)
    module = config['module']
    attempt = config['current_attempt']
    prefix = 'attempt'+str(attempt).zfill(3)+'/'
    source = raw['source']
    endpoints = load('endpoints')
    native = load(prefix+'result.json')
    plan = load(prefix+'plan.json')
    executed = load('closure'+str(attempt).zfill(3))
    transport = load('object_transport')
    current = declarations(source, module)
    current_names = {r['name']: r for r in current}
    expected_names = ['NongrowingNineNineSource','GrowingNineNineSource',
                      'nongrowing_nine_nine_source','growing_nine_nine_source',
                      'previous_columns','NineNineIncoming',
                      'actual_nine_nine_incoming_history','eighteen_earlier_width',
                      'IncomingWithNineNinePredecessors','incoming_with_nine_nine_predecessors',
                      'first_hit_k1_nine_nine_predecessors']
    check('complete-eleven-declarations', list(current_names) == expected_names)
    check('complete-five-public-endpoints', [r['qualified_name'] for r in current if r['visibility']=='public' and r['kind']=='theorem'] == endpoints and len(endpoints)==5)
    check('exact-import', re.findall(r'^import\s+([\w.]+)\s*$',source,re.M) == executed['candidate_imports'] == ['P196.Actual196OneGrowthFirstHitEighteenNongrowing'])
    check('exact-print-vector', ['Actual196OneGrowthFirstHitNineNinePredecessors.'+n for n in re.findall(r'^#print axioms (\w+)\s*$',source,re.M)] == endpoints)
    check('no-proof-shortcuts', re.search(r'\b(sorry|admit|native_decide|axiom|unsafe)\b',mask_lean(source)) is None)
    for row in current:
        name=row['name']
        check('complete-source-span:'+name, source[row['char_start']:row['char_end']]==row['complete_span'])
        check('complete-byte-span:'+name, source.encode()[row['byte_start']:row['byte_end']].decode()==row['complete_span'])
        check('complete-header-body-partition:'+name, row['complete_header']+row['complete_body']==row['complete_span'])
        check('complete-span-identity:'+name, row['span_pin']==pin(row['complete_span']))

    source_histories=[]
    repair_outputs=[]
    directions=0
    for number in config['attempts']:
        p='attempt'+str(number).zfill(3)+'/'
        body=raw[p+module.rsplit('.',1)[-1]+'.lean']
        result=load(p+'result.json')
        old_plan=load(p+'plan.json')
        old_closure=load('closure'+str(number).zfill(3))
        parsed=declarations(body,module)
        check('attempt-source-identity:'+str(number),result['source']==old_plan['source']==pin(body))
        check('attempt-whole-plan:'+str(number),result['plan']==pin(raw[p+'plan.json']))
        check('attempt-exact-closure:'+str(number),old_plan['input_closure']==pin(raw['closure'+str(number).zfill(3)]))
        check('attempt-whole-parent-rows:'+str(number),old_closure['rows']==executed['rows'])
        check('attempt-exact-driver:'+str(number),result['driver']==pin(raw['driver']))
        check('attempt-complete-declaration-order:'+str(number),[r['name'] for r in parsed]==expected_names)
        for row in parsed:
            check('attempt-unchanged-header:'+str(number)+':'+row['name'],row['complete_header']==current_names[row['name']]['complete_header'])
            if row['name'] not in ['nongrowing_nine_nine_source','growing_nine_nine_source']:
                check('attempt-unchanged-other-body:'+str(number)+':'+row['name'],row['complete_span']==current_names[row['name']]['complete_span'])
        check('attempt-retained-original-evidence:'+str(number),result['source']==pin(body) and result['stages'][0]==load(p+'strict.json') and result['stages'][0]['log_pin']==pin(raw[p+'strict.log']))
        if number!=attempt:
            check('failed-attempt-zero-credit:'+str(number),result['status']=='STRICT_FAILED' and result['stages'][0]['exit_code']!=0 and 'object' not in result)
        source_histories.append({'attempt':number,'source':pin(body),'complete_source':body,'complete_plan':old_plan,'complete_result':result,'complete_executed_closure':old_closure,'complete_text_records':{k:raw[k] for k in raw if k.startswith(p)},'credit':'CURRENT_PASS' if number==attempt else 'FAILED_NO_PROOF_CREDIT'})
    for role in config['repair_roles']:
        repair=load(role)
        old=repair['complete_original_source'];new=repair['complete_current_source']
        check('whole-repair-forward:'+role,apply_line_edits(old,repair['edits'])==new)
        check('whole-repair-reverse:'+role,apply_line_edits(new,repair['edits'],True)==old)
        check('whole-repair-identities:'+role,repair['original_source']==pin(old) and repair['current_source']==pin(new))
        check('repair-only-two-proof-regions:'+role,set(repair['changed_declarations'])<=set(['nongrowing_nine_nine_source','growing_nine_nine_source']))
        repair_outputs.append(repair);directions+=2
    for previous,next_number in zip(config['attempts'],config['attempts'][1:]):
        old=load('closure'+str(previous).zfill(3));new=load('closure'+str(next_number).zfill(3))
        delta=json_changes(old,new)
        check('whole-executed-closure-forward:'+str(next_number),apply_json(old,delta)==new)
        check('whole-executed-closure-reverse:'+str(next_number),apply_json(new,delta,True)==old)
        directions+=2
    driver_history=load('driver_history')
    check('full-driver-forward',literal_apply(driver_history['full_prior'],driver_history['edits'])==raw['driver']==driver_history['full_current'])
    check('full-driver-reverse',literal_apply(raw['driver'],driver_history['edits'],True)==driver_history['full_prior'])
    check('driver-only-three-identity-substitutions',len(driver_history['edits'])==3)
    check('driver-complete-identities',pin(driver_history['full_prior'])==driver_history['prior'] and pin(raw['driver'])==driver_history['current'])
    directions+=2

    check('native-current-pass',native['status']=='PASS_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AUDIT' and native['attempt']==attempt)
    check('current-source-binding',native['source']==plan['source']==executed['candidate_source']==pin(source))
    check('current-source-snapshot',raw[prefix+module.rsplit('.',1)[-1]+'.lean']==source)
    check('native-three-current-stages',[r['name'] for r in native['stages']]==['strict','official-replay','imported-axioms'])
    check('same-object-and-all-inputs-unchanged',native['same_object_unchanged'] is True and native['inputs_unchanged'] is True and native['accepted_rebuilds']==0)
    check('native-endpoint-order',native['endpoints']==plan['endpoints']==executed['endpoints']==endpoints)
    limits={'cpu_seconds':1200,'wall_seconds':1210,'address_space_bytes':8589934592,'threads':1}
    check('original-limits-preserved',plan['limits']==executed['limits']==limits)
    check('pinned-compiler',plan['compiler']==executed['compiler'] and plan['compiler']['sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023')
    check('pinned-checker',plan['checker']==executed['checker'] and plan['checker']['sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9')
    for row in native['stages']:
        name=row['name'];p=prefix+name
        check('whole-native-stage:'+name,row==load(p+'.json'))
        check('whole-native-log:'+name,row['log_pin']==pin(raw[p+'.log']))
        check('native-stage-pass:'+name,row['status']=='PASS' and row['exit_code']==0 and row['wall_timeout'] is False)
        check('native-stage-limits:'+name,row['limits']==limits and len(row['cpu_affinity'])==1)
    def axioms(text):
        result={}
        for match in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",text,re.S):
            assert match[1] not in result
            result[match[1]]=[] if match[2] is None else [v.strip() for v in match[2].split(',') if v.strip()]
        return result
    for stage,field in [('strict','strict_axioms'),('imported-axioms','imported_axioms')]:
        values=axioms(raw[prefix+stage+'.log'])
        check('complete-axiom-map:'+stage,values==native[field] and list(values)==endpoints)
        for name,value in values.items():
            check('allowed-axioms:'+stage+':'+name,len(value)==len(set(value)) and set(value)<={'propext','Classical.choice','Quot.sound'})
    check('same-strict-imported-maps',native['strict_axioms']==native['imported_axioms'])
    check('exact-imported-audit',raw[prefix+'ImportedAudit.lean']=='import '+module+'\n'+''.join('#print axioms '+e+'\n' for e in endpoints))
    check('raw-object-transport-binding',transport['raw_object']==native['object'] and transport['source']==pin(source) and transport['native_result']==pin(raw[prefix+'result.json']))
    check('opaque-whole-identity',transport['opaque_transport']==pin(raw['opaque']))
    check('once-only-object-encoding',transport['encoding_count']==1 and transport['decoding_count']==0 and transport['reservation']==pin(raw['encoding_reservation']))

    docs=[];parent_declarations={}
    for i,row in enumerate(executed['rows']):
        role='parent_source_'+str(i);body=raw[role]
        check('whole-parent-source:'+row['module'],pin(body)==row['source'])
        check('exact-parent-imports:'+row['module'],re.findall(r'^import\s+([\w.]+)\s*$',body,re.M)==row['imports'])
        docs.append(document(body,row['module'],role,'EXACT_EXISTING_NATIVE_PARENT_SOURCE_NO_PARENT_PROOF_REPLAY'))
        parent_declarations[row['module']]=declarations(body,row['module'])
    check('ten-whole-parent-rows',len(executed['rows'])==native['input_modules']==executed['expected_input_pairs']==10)
    check('parent-source-object-byte-sums',sum(r['source']['bytes'] for r in executed['rows'])==executed['source_bytes'] and sum(r['object']['bytes'] for r in executed['rows'])==executed['object_bytes'])
    project=[[r['module'],p] for r in executed['rows'] for p in r['imports'] if p!='Std']+[[module,p] for p in executed['candidate_imports']]
    standard=[[r['module'],p] for r in executed['rows'] for p in r['imports'] if p=='Std']
    check('complete-project-edges',project==executed['project_edges'] and len(project)==10)
    check('complete-standard-edges',standard==executed['standard_edges']==[['P196.Foundations.LychrelDigitSums','Std']])
    graph={r['module']:r['imports'] for r in executed['rows']};seen=set()
    def visit(name):
        if name=='Std' or name in seen:return
        assert name in graph;seen.add(name)
        for child in graph[name]:visit(child)
    for name in executed['candidate_imports']:visit(name)
    check('exact-minimal-import-closure',seen==set(graph))
    parent_module=executed['candidate_imports'][0]
    donor={r['name']:r for r in parent_declarations[parent_module]}
    for name in ['previous_columns','eighteen_earlier_width']:
        check('exact-attributed-private-copy:'+name,donor[name]['complete_span']==current_names[name]['complete_span'])
    parent_api=load('parent_author_api');parent_contract=load('parent_author_contract');parent_closure=load('parent_author_closure')
    parent_intake=load('parent_author_intake');parent_index=load('parent_author_index')
    check('parent-author-source-identity',parent_contract['source']==executed['rows'][-1]['source'])
    check('parent-author-object-identity',parent_contract['object']==executed['rows'][-1]['object'])
    check('parent-full-api-identity',parent_contract['api']==pin(raw['parent_author_api']))
    check('parent-full-closure-identity',parent_contract['closure']==pin(raw['parent_author_closure']))
    check('parent-native-authority-retained',parent_contract['native_gate']==executed['reused_parent_native'])
    parent_peer=None;parent_peer_complete=None
    if 'parent_current_peer' in raw:
        pr=load('parent_current_peer');pi=load('parent_current_peer_intake');px=load('parent_current_peer_index')
        parent_peer_complete={'review':pr,'review_pin':pin(raw['parent_current_peer']),'intake':pi,'intake_pin':pin(raw['parent_current_peer_intake']),'index':px,'index_pin':pin(raw['parent_current_peer_index'])}
        check('actual-parent-peer-author-separated',pr['reviewer']=='/root/cap_analysis' and pr['source_author']=='/root/orbit_route')
        check('actual-parent-current-status',pr['status']=='CLOSED_PASS_CURRENT_SOURCE_API_CLOSURE_NATIVE_METADATA' and pi['status']==px['status']=='CLOSED_PASS1215_CURRENT_SOURCE_NATIVE_METADATA')
        check('actual-parent-exact-pair',pr['source']==pi['source']==px['source']==executed['rows'][-1]['source'] and pr['object']==pi['object']==px['object']==executed['rows'][-1]['object'])
        check('actual-parent-native-identity',pr['native_gate']==pi['native_gate']==px['native_gate']==executed['reused_parent_native'])
        check('actual-parent-review-index-joins',pi['review']==px['review']==pin(raw['parent_current_peer']) and pi['complete_index']==pin(raw['parent_current_peer_index']))
        check('actual-parent-author-joins',pr['author_intake']==pi['current_author_intake']==pin(raw['parent_author_intake']) and pr['author_index']==pi['current_author_index']==pin(raw['parent_author_index']))
        check('actual-parent-whole-required-contract',pr['complete_required_current_contract']==parent_contract and pi['complete_required_current_contract']==pin(raw['parent_author_contract']))
        check('actual-parent-zero-findings-changes',pr['candidate_findings']==pr['candidate_changes']==pi['candidate_findings']==pi['candidate_changes']==[])
        check('actual-parent-separate-adoption',pr['canonical_adoption_separate'] is True and pi['canonical_adoption_separate'] is True)
        parent_peer={'review':pin(raw['parent_current_peer']),'intake':pin(raw['parent_current_peer_intake']),'index':pin(raw['parent_current_peer_index']),'actual_reviewer':pr['reviewer'],'total':pr['counts']['total'],'status':pr['status'],'complete_required_contract':pin(raw['parent_author_contract']),'canonical_adoption':'SEPARATE_ROOT_PENDING','creation_labels':'RETAINED_UNCHANGED_CURRENT_AUTHORITY_ADDITIVE'}
    docs.append(document(source,module,'source','CURRENT_NATIVE_PASS5_AUTHOR_COMPLETE_INDEPENDENT_PEER_PENDING'))
    selected_names={'Admissible','Canonical','carry','columnSum','nextColumns','nextWidth','canonical_exists','canonical_admissible','canonical_unique','representation_next','orbit_positive','carry_bounded','folded_carry_transition','folded_emission_no_overflow','next_column_overflow_outer','next_column_overflow_interior','FirstHitSegment','GrowingEarlier','NongrowingEarlier','IncomingPredecessor','IncomingWithGrowingNines','IncomingWithGrowingNineProfiles','IncomingWithOrdinaryWindows','EighteenEarlier','IncomingWithEighteenHistory','NineNineEarlier','IncomingWithNineNineAncestry','first_hit_k1_nongrowing_eighteen_history'}
    selected=[dict(r,usage_qualification='COMPLETE_INHERITED_INTERFACE_LIBRARY; SAME-NAMED NAMESPACES REMAIN EXPLICIT') for rows in parent_declarations.values() for r in rows if r['name'] in selected_names]
    for row in selected:
        body=next(d['complete_source'] for d in docs if d['module']==row['module'])
        check('inherited-complete-span:'+row['module']+':'+row['qualified_name'],body.encode()[row['byte_start']:row['byte_end']].decode()==row['complete_span'])
    dedup={'prior_actual_family':'The parent source supplies SAME [9,9,0 or5] and correlated reverse carry, but does not classify its own earlier actual predecessor.','known_third_sixteen':'The parent complete contract retains the existing NineNineSixteen boundary; no third0/5 exclusion is borrowed from it.','diagnostic_only':'The already-closed root finite-word lookup returns some0 for both triples. This package performs no lookup and assigns no reachability/exclusion credit.','private_proof_copies':[{'name':name,'donor_module':parent_module,'donor_source':executed['rows'][-1]['source'],'donor_span':donor[name]['span_pin'],'current_span':current_names[name]['span_pin'],'complete_attributed_span':donor[name]['complete_span']} for name in ['previous_columns','eighteen_earlier_width']],'new_claim':'Both incoming modes of the SAME actual predecessor row, with the original b and reverse port correlation retained.','new_exclusion':False,'global_result':False}
    api={'schema':'p196.orbit.nine-nine-predecessors.complete-api.v1','author':'/root/orbit_route','module':module,'source':pin(source),'object':native['object'],'complete_defining_documents':docs,'complete_current_declarations':current,'complete_selected_inherited_interfaces':selected,'complete_endpoint_vector':endpoints,'complete_parent_author_api':parent_api,'parent_author_api_pin':pin(raw['parent_author_api']),'parent_author_contract_pin':pin(raw['parent_author_contract']),'actual_parent_peer':parent_peer,'creation_time_parent_peer_status':executed['current_parent_independent_peer'],'deduplication':dedup,'counts':{'defining_documents':len(docs),'selected_inherited_spans':len(selected),'current_declarations':len(current),'public_endpoints':5}}
    closure={'schema':'p196.orbit.nine-nine-predecessors.complete-current-closure.v1','author':'/root/orbit_route','status':'NATIVE_PASS5_AUTHOR_COMPLETE_PEER_PENDING','module':module,'candidate_source':pin(source),'candidate_object':native['object'],'candidate_imports':executed['candidate_imports'],'nodes':executed['rows']+[{'module':module,'source':pin(source),'object':native['object'],'imports':executed['candidate_imports'],'native':pin(raw[prefix+'result.json'])}],'project_edges':project,'standard_edges':standard,'counts':{'native_parents':10,'nodes':11,'project_edges':10,'standard_edges':1,'input_members':20,'parent_source_bytes':executed['source_bytes'],'parent_object_bytes':executed['object_bytes'],'current_source_bytes':len(source.encode()),'current_object_bytes':native['object']['bytes']},'complete_executed_preexecution_closure':executed,'executed_closure_identity':pin(raw['closure'+str(attempt).zfill(3)]),'creation_status_retained':executed['status'],'complete_parent_author_closure':parent_closure,'actual_parent_peer':parent_peer,'compiler':executed['compiler'],'checker':executed['checker'],'limits':limits,'native_gate':pin(raw[prefix+'result.json']),'object_transport':transport,'independent_current_peer':'PENDING','canonical_adoption':'SEPARATE_ROOT_PENDING'}

    assessments={
      'NongrowingNineNineSource':'Exact necessary NG source alternatives and all specified lower/reverse ports use the same q,K,b. Neither alternative is asserted reachable or excluded.',
      'GrowingNineNineSource':'Exact necessary G alternatives retain q1=0 or9, the complete three third-column possibilities in q1=0, and the b=0 conditional final port in q1=9. Unconstrained ports remain unspecified.',
      'nongrowing_nine_nine_source':'The first folded9 forces q0=4 and opposite ports0/1. The second9 forces q1=9 or14 with reverse input1. The third output5b and the same carries give the two correlated alternatives after explicit bit cases.',
      'growing_nine_nine_source':'Overflow head9 fixes q0=18. The next exact emitted9 and forward/reverse carry equations force q1=0 or9. The third output5b supplies all retained branches. The proof imposes no fourth-column claim.',
      'previous_columns':'Exact attributed copy from EighteenNongrowing: canonical existence, representation_next, and canonical uniqueness return the SAME earlier row, exact width and every column map.',
      'NineNineIncoming':'Retains current/earlier canonical rows, positive-family bit, exact three target coefficients, full width/column maps, minimum width and both actual modes.',
      'actual_nine_nine_incoming_history':'Uses the exact actual predecessor adapter. Carry boundedness splits NG/G; both scalar theorems apply. In the G branch, width3 is excluded by actual source symmetry and head18 versus every allowed third coefficient.',
      'eighteen_earlier_width':'Exact attributed copy from the current parent. Symmetry excludes widths2/3 without new age or orbit assumptions.',
      'IncomingWithNineNinePredecessors':'Keeps the complete previous IncomingWithNineNineAncestry unchanged. The additional conditional field uses the SAME e,J,f,I and original bit b and reverse port1-b before adding one earlier canonical a,N.',
      'incoming_with_nine_nine_predecessors':'Uses the retained parent ancestry, correlated third0/5, exact widths and derived IncomingPredecessor.late. The original FirstHitSegment is unchanged; it is not falsely given a late field.',
      'first_hit_k1_nine_nine_predecessors':'Composes the already-closed parent first-hit interface with the new same-witness record. All original branches survive; no global or k1 impossibility is claimed.'}
    mathematics={'schema':'p196.orbit.nine-nine-predecessors.author-mathematical-dispositions.v1','author':'/root/orbit_route','independence':'AUTHOR_ONLY_CURRENT_INDEPENDENT_PEER_PENDING','declarations':[{'name':r['qualified_name'],'kind':r['kind'],'visibility':r['visibility'],'complete_span':r['complete_span'],'complete_header':r['complete_header'],'source_span':{k:r[k] for k in ['byte_start','byte_end','span_pin']},'assessment':assessments[r['name']]} for r in current]}
    scope_items=['Exactly five new public endpoints, all necessary ancestry constraints.','All first-hit branches and the original FirstHitSegment remain unchanged.','The original IncomingWithNineNineAncestry record is retained as previous.','The same e,J,f,I witnesses and the same original b are used throughout.','Both actual incoming modes of f remain present.','The final current lower-width proof retains actual symmetry.','The previously derived IncomingPredecessor.late supplies positive time; no late field is added to FirstHitSegment.','No finite-word membership result is treated as actual reachability or exclusion.','The two exact private proof copies are fully attributed.','All failed native attempts and complete source repairs are preserved without proof credit.','All original runtime limits, warning flags and one-thread settings remain.','The exact successful object is used for official replay and imported endpoint audit.','Existing parent objects are reused with zero rebuild/replay/codec operations.','The candidate object is encoded once, with no decode during author metadata generation.','Parent peer creation labels remain historical; any actual current peer is bound additively.','Current independent peer and canonical adoption remain separate pending gates.','No decimal196 or universal k1 conclusion is claimed.']
    scope={'schema':'p196.orbit.nine-nine-predecessors.scope.v1','author':'/root/orbit_route','status':'AUTHOR_COMPLETE_NATIVE5_CURRENT_PEER_PENDING','dispositions':scope_items,'counts':{'public_endpoints':5,'private_helpers':2,'record_definitions':2,'predicate_definitions':2,'declarations':11,'native_parent_pairs':10,'new_native_executions_this_package':0,'codec_operations_this_package':0,'actual_global_exclusions':0},'actual196_resolved':False,'first_hit_k1_resolved':False,'requested_independent_reviewer':config['requested_independent_reviewer'],'canonical_adoption':'SEPARATE_ROOT_PENDING','checkpoint_scope':config['checkpoint_scope']}
    qualification_changes=json_changes(executed,closure)
    check('whole-current-closure-qualification-forward',apply_json(executed,qualification_changes)==closure)
    check('whole-current-closure-qualification-reverse',apply_json(closure,qualification_changes,True)==executed)
    directions+=2
    history={'schema':'p196.orbit.nine-nine-predecessors.complete-history.v1','author':'/root/orbit_route','complete_native_attempts':source_histories,'complete_source_repairs':repair_outputs,'complete_driver_derivative':driver_history,'complete_current_closure_qualification':closure,'current_closure_qualification_changes':qualification_changes,'directions_checked':directions,'complete_parent_author_intake':parent_intake,'complete_parent_author_index':parent_index,'parent_author_reproduction':load('parent_author_reproduction'),'parent_reproduction_invocations_this_package':0,'complete_actual_parent_peer':parent_peer_complete,'deduplication':dedup,'encoding_reservation':load('encoding_reservation'),'current_object_transport':transport,'metadata_native_invocations':0,'metadata_codec_invocations':0,'complete_author_metadata_preparation_history':load('metadata_preparation_history')}
    contract={'schema':'p196.orbit.nine-nine-predecessors.complete-contract.v1','author':'/root/orbit_route','module':module,'source':pin(source),'object':native['object'],'native_gate':pin(raw[prefix+'result.json']),'api':pin(emit(api)),'closure':pin(emit(closure)),'complete_current_source':source,'complete_public_endpoints':[r for r in current if r['qualified_name'] in endpoints],'complete_private_helpers':[r for r in current if r['visibility']=='private'],'complete_records':[r for r in current if r['kind']=='structure'],'complete_predicates':[r for r in current if r['kind']=='def'],'complete_selected_inherited_interfaces':selected,'current_native':native,'current_transport':transport,'actual_parent_peer':parent_peer,'mathematical_dispositions':mathematics,'full_scope_dispositions':scope_items,'complete_parent_contract':parent_contract,'same_witness_boundary':{'original_record':'IncomingWithNineNineAncestry t W L K g d p','new_record':'IncomingWithNineNinePredecessors t W L K g d p','retained_field':'previous','condition':'GrowingEarlier W K p g -> columnSum p K 1 = 18','new_time':'t - 2 - 1 - 1 - 1','new_record_application':'NineNineIncoming (t - 2 - 1 - 1) I N b f a','current_row_prefix':['9','9','5*b'],'original_bit':'b < 2','original_reverse_port':'carry (columnSum f I) (I - 3) = 1 - b','both_actual_modes_preserved':True,'nongrowing_source_prefixes':[['4','9','10+2*b'],['4','14','9+3*b']],'growing_source_prefixes':[['18','0','5*b'],['18','0','14; b=1'],['18','9','9+5*b']],'extra_width':'4 <= N'},'independent_current_peer':'PENDING','canonical_adoption':'SEPARATE_ROOT_PENDING','candidate_metadata_findings':[]}
    check('full-public-proof-delimiter-headers',len(contract['complete_public_endpoints'])==5 and all(r['header_semantics']=='FULL_STATEMENT_THROUGH_PROOF_DELIMITER' for r in contract['complete_public_endpoints']))
    check('two-private-two-record-two-predicate',len(contract['complete_private_helpers'])==len(contract['complete_records'])==len(contract['complete_predicates'])==2)
    failures=[r for r in checks if not r['pass']]
    audit={'schema':'p196.orbit.nine-nine-predecessors.complete-author-data-audit.v1','author':'/root/orbit_route','status':'PASS' if not failures else 'FAIL','checks':checks,'passed':len(checks)-len(failures),'failed':len(failures),'mathematical_dispositions':11,'scope_dispositions':len(scope_items),'proof_invocations':0,'codec_invocations':0,'directions':directions}
    bindings={'schema':'p196.orbit.nine-nine-predecessors.complete-author-bindings.v1','author':'/root/orbit_route','complete_input_pins':config['inputs'],'source':pin(source),'object':native['object'],'native_gate':pin(raw[prefix+'result.json']),'complete_native_stages':native['stages'],'complete_immutable_preexecution_closure':executed,'complete_current_closure':closure,'complete_endpoint_vector':endpoints,'complete_authority_api':api,'complete_contract':contract,'complete_scope':scope,'complete_mathematical_dispositions':mathematics,'complete_source_repairs':repair_outputs,'opaque_transport_identity':pin(raw['opaque']),'actual_current_parent_peer':parent_peer_complete,'author_data_audit':pin(emit(audit))}
    outputs={'api':api,'closure':closure,'contract':contract,'history':history,'mathematics':mathematics,'scope':scope,'audit':audit,'bindings':bindings}
    return {name:emit(value) for name,value in outputs.items()}


