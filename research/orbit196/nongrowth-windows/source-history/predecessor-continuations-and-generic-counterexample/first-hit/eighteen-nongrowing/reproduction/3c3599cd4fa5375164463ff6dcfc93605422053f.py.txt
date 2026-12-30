import hashlib
import json
import re


def pin(value):
    data=value.encode('utf-8') if isinstance(value,str) else value
    return {'blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),'sha256':hashlib.sha256(data).hexdigest(),'bytes':len(data)}


def emit(value):
    return json.dumps(value,ensure_ascii=False,indent=2)+'\n'


def lean_code(text):
    pieces=[]; i=0; block=0; quoted=False
    while i<len(text):
        c=text[i]
        if block:
            if text[i:i+2]=='/-': pieces.append('  ');block+=1;i+=2;continue
            if text[i:i+2]=='-/': pieces.append('  ');block-=1;i+=2;continue
            pieces.append('\n' if c=='\n' else ' ');i+=1;continue
        if quoted:
            if c=='\\' and i+1<len(text): pieces.append('  ');i+=2;continue
            if c=='"': quoted=False
            pieces.append('\n' if c=='\n' else ' ');i+=1;continue
        if text[i:i+2]=='/-': pieces.append('  ');block=1;i+=2;continue
        if text[i:i+2]=='--':
            j=text.find('\n',i)
            if j<0:j=len(text)
            pieces.append(' '*(j-i));i=j;continue
        if c=='"':quoted=True;pieces.append(' ');i+=1;continue
        pieces.append(c);i+=1
    assert not block and not quoted
    return ''.join(pieces)


def replace_literals(text,changes,reverse=False):
    for row in reversed(changes) if reverse else changes:
        a,b=(row['new'],row['old']) if reverse else (row['old'],row['new'])
        assert text.count(a)==1
        text=text.replace(a,b,1)
    return text


def patch_object(value,changes,reverse=False):
    value=json.loads(json.dumps(value))
    for row in reversed(changes) if reverse else changes:
        before,after=(row['after'],row['before']) if reverse else (row['before'],row['after'])
        if not row['path']:
            assert value==before
            value=json.loads(json.dumps(after));continue
        part=value
        for k in row['path'][:-1]:part=part[k]
        last=row['path'][-1];assert part[last]==before
        part[last]=json.loads(json.dumps(after))
    return value


def axiom_map(text):
    values={}
    for match in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",text,re.S):
        assert match[1] not in values
        values[match[1]]=[] if match[2] is None else [s.strip() for s in match[2].split(',') if s.strip()]
    return values


def review(raw,cfg):
    checks=[]
    def C(name,value):checks.append({'name':name,'pass':bool(value)})
    def P(role):return json.loads(raw[role])
    def A(name):return P('author-output:'+name+'.json')
    def exact_pin(name,text,expected):
        actual=pin(text)
        for key in ['blob','sha256','bytes']:C(name+':'+key,actual[key]==expected[key])
    for role,expected in cfg['inputs'].items():exact_pin('complete-input:'+role,raw[role],expected)
    C('complete-input-role-order',list(raw)==list(cfg['inputs']))
    source=raw['source'];original=raw['original_source'];module=cfg['module'];namespace=module.removeprefix('P196.')
    api,closure,contract,history,author_math,author_scope,author_audit,author_bindings=[A(n) for n in ['api','closure','contract','history','mathematics','scope','audit','bindings']]
    helper,intake,index,author_repro=[P('author:'+n+'.json') for n in ['helpers','final-intake','final-index','reproduction']]
    current=api['complete_current_declarations'];by_name={d['name']:d for d in current}
    parent=P('parent_current_peer');parent_intake=P('parent_current_peer_intake');parent_index=P('parent_current_peer_index')
    executed,old_executed=P('executed_closure'),P('original_closure')
    native,failed=P('attempt002/result.json'),P('attempt001/result.json')
    plan,old_plan=P('attempt002/plan.json'),P('attempt001/plan.json')
    repair,driver_history=P('source_repair'),P('driver_history')
    endpoints=P('endpoints');transport=P('object_transport');reservation=P('encoding_reservation')
    expected_names=['head_eighteen_nongrowing','eighteen_eighteen_nongrowing_source','previous_columns','NineNineEarlier','actual_eighteen_eighteen_nongrowing_history','eighteen_earlier_width','IncomingWithNineNineAncestry','incoming_with_nongrowing_eighteen_ancestor','first_hit_k1_nongrowing_eighteen_history']
    code=lean_code(source);original_code=lean_code(original)
    top_pattern=r'^(?:(private|protected)\s+)?(theorem|lemma|structure|def|abbrev|inductive|class|opaque)\s+([A-Za-z_][\w.\x27!?]*)'
    top=list(re.finditer(top_pattern,code,re.M));old_top=list(re.finditer(top_pattern,original_code,re.M))
    C('independent-top-level-declaration-order',[m[3] for m in top]==expected_names)
    C('api-complete-declaration-order',[d['name'] for d in current]==expected_names)
    C('original-top-level-declaration-order',[m[3] for m in old_top]==expected_names)
    C('sole-current-native-import',re.findall(r'^import\s+(\S+)\s*$',code,re.M)==['P196.Actual196OneGrowthFirstHitNineEighteen'])
    C('imports-unchanged',re.findall(r'^import\s+(\S+)\s*$',code,re.M)==re.findall(r'^import\s+(\S+)\s*$',original_code,re.M))
    C('options-unchanged',re.findall(r'^set_option[^\n]+',code,re.M)==re.findall(r'^set_option[^\n]+',original_code,re.M))
    C('no-source-shortcuts',re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',code) is None)
    C('four-public-endpoints',[namespace+'.'+m[3] for m in top if m[2]=='theorem' and not m[1]]==endpoints and len(endpoints)==4)
    C('exact-current-print-order',[namespace+'.'+x for x in re.findall(r'^#print axioms (\w+)\s*$',code,re.M)]==endpoints)
    C('exact-original-print-order',[namespace+'.'+x for x in re.findall(r'^#print axioms (\w+)\s*$',original_code,re.M)]==endpoints)
    def span_checks(label,d,text):
        C(label+':character-range',text[d['char_start']:d['char_end']]==d['complete_span'])
        C(label+':utf8-range',text.encode()[d['byte_start']:d['byte_end']].decode()==d['complete_span'])
        C(label+':byte-offset-start',len(text[:d['char_start']].encode())==d['byte_start'])
        C(label+':byte-offset-end',len(text[:d['char_end']].encode())==d['byte_end'])
        C(label+':header-body-partition',d['complete_header']+d['complete_body']==d['complete_span'])
        exact_pin(label+':whole-span',d['complete_span'],d['span_pin'])
        exact_pin(label+':whole-header',d['complete_header'],d['header_pin'])
        exact_pin(label+':whole-body',d['complete_body'],d['body_pin'])
        m=re.match(top_pattern,lean_code(d['complete_span']))
        C(label+':decl-kind-name',m is not None and m[2]==d['kind'] and m[3]==d['name'])
        C(label+':visibility',m is not None and (m[1] or 'public')==d['visibility'])
    for pos,d in enumerate(current):
        span_checks('current-declaration:'+d['name'],d,source)
        C('independent-declaration-start:'+d['name'],top[pos].start()==d['char_start'])
        old_start=old_top[pos].start();old_end=old_top[pos+1].start() if pos+1<len(old_top) else original.index('#print axioms')
        old_piece=original[old_start:old_end]
        C('original-complete-header-identical:'+d['name'],old_piece.startswith(d['complete_header']))
        if d['name']!='eighteen_eighteen_nongrowing_source':C('unchanged-complete-declaration:'+d['name'],old_piece.startswith(d['complete_span']))
    C('two-exact-observed-insertions',len(repair['edits'])==2 and pin(source)['bytes']-pin(original)['bytes']==167)
    C('full-repair-old-text',repair['complete_original_source']==original)
    C('full-repair-new-text',repair['complete_current_source']==source)
    C('full-repair-source-identities',repair['original']==pin(original) and repair['current']==pin(source))
    C('whole-source-forward',replace_literals(original,repair['edits'])==source)
    C('whole-source-reverse',replace_literals(source,repair['edits'],True)==original)
    C('explicit-low-carry-two','have hc2calc : carry q 2 = (q 1 + carry q 1) / 10 := rfl' in source)
    C('explicit-low-carry-three','have hc3calc : carry q 3 = (q 2 + carry q 2) / 10 := rfl' in source)
    C('driver-three-literal-substitutions',len(driver_history['edits'])==3)
    C('whole-driver-forward',replace_literals(driver_history['full_prior'],driver_history['edits'])==raw['driver']==driver_history['full_current'])
    C('whole-driver-reverse',replace_literals(raw['driver'],driver_history['edits'],True)==driver_history['full_prior'])
    exact_pin('whole-prior-driver',driver_history['full_prior'],driver_history['prior'])
    exact_pin('whole-current-driver',raw['driver'],driver_history['current'])
    for name,old,new,delta in [('executed-closure',old_executed,executed,history['executed_closure_changes']),('current-qualification',executed,closure,history['current_closure_qualification_changes'])]:
        forward=patch_object(old,delta);reverse=patch_object(new,delta,True)
        C(name+':whole-forward',forward==new and emit(forward)==emit(new))
        C(name+':whole-reverse',reverse==old and emit(reverse)==emit(old))
    C('eight-complete-directions',history['directions_checked']==8)
    docs=api['complete_defining_documents'];doc_by_module={d['module']:d for d in docs}
    C('twelve-whole-defining-documents',len(docs)==len(doc_by_module)==12)
    for doc in docs:
        label='document:'+doc['module'];body=raw[doc['role']]
        C(label+':complete-text',doc['complete_source']==body)
        exact_pin(label,body,doc['pin'])
        C(label+':imports',doc['imports']==re.findall(r'^import\s+(\S+)\s*$',lean_code(body),re.M))
    selected=api['complete_selected_inherited_interfaces']
    C('twenty-nine-selected-interfaces',len(selected)==29)
    selected_names=set()
    for d in selected:
        doc=doc_by_module[d['module']];selected_names.add(d['name'])
        span_checks('inherited-interface:'+d['qualified_name'],d,doc['complete_source'])
        C('interface-defining-identity:'+d['qualified_name'],d['defining_source']==doc['pin'])
    required={'Canonical','Admissible','orbit','columnSum','carry','nextColumns','nextWidth','carry_bounded','next_column_overflow_outer','folded_carry_transition','folded_emission_no_overflow','canonical_exists','orbit_positive','representation_next','canonical_unique','canonical_admissible','FirstHitSegment','GrowingLow','LowGrowthWord','IncomingPredecessor','NongrowingEarlier','GrowingEarlier','IncomingWithGrowingNines','IncomingWithGrowingNineProfiles','IncomingWithOrdinaryWindows','EighteenEarlier','IncomingWithEighteenHistory','first_hit_k1_eighteen_history'}
    C('complete-required-interface-name-set',selected_names==required)
    copy=api['attributed_private_copy'];donor=copy['donor'];donor_text=raw['parent_source_8']
    span_checks('private-donor:previous_columns',donor,donor_text)
    C('private-copy-exact-whole-span',copy['current']==by_name['previous_columns'] and donor['complete_span']==by_name['previous_columns']['complete_span'])
    C('private-copy-exact-parent-identity',copy['donor_source']==pin(donor_text))
    rows=executed['rows'];nodes=closure['nodes']
    C('nine-whole-parent-records-preserved',rows==old_executed['rows']==nodes[:-1] and len(rows)==9)
    C('ten-current-nodes',len(nodes)==10 and len({d['module'] for d in nodes})==10)
    C('current-node-complete',nodes[-1]=={'module':module,'source':pin(source),'object':native['object'],'imports':executed['candidate_imports'],'native':pin(raw['attempt002/result.json'])})
    graph={n['module']:n['imports'] for n in nodes};project=[];standard=[]
    for i,row in enumerate(rows):
        role='parent_source_'+str(i);doc=doc_by_module[row['module']]
        C('parent-exact-source-record:'+row['module'],row['source']==pin(raw[role])==doc['pin'])
        C('parent-exact-imports:'+row['module'],row['imports']==doc['imports'])
        C('parent-source-object-identity-shapes:'+row['module'],set(row['source'])=={'blob','sha256','bytes'} and set(row['object'])=={'blob','sha256','bytes'})
    for n in nodes:
        for dep in n['imports']:
            (project if dep.startswith('P196.') else standard).append([n['module'],dep])
    C('complete-project-edge-order',project==closure['project_edges']==executed['project_edges'] and len(project)==9)
    C('complete-standard-edge-order',standard==closure['standard_edges']==executed['standard_edges']==[['P196.Foundations.LychrelDigitSums','Std']])
    visiting=set();visited=set()
    def walk(n):
        if n=='Std' or n in visited:return
        assert n not in visiting and n in graph
        visiting.add(n)
        for dep in graph[n]:walk(dep)
        visiting.remove(n);visited.add(n)
    walk(module)
    C('acyclic-minimal-complete-closure',visited==set(graph))
    counts=closure['counts']
    C('source-byte-total',sum(n['source']['bytes'] for n in rows)==executed['source_bytes']==counts['parent_source_bytes']==317132)
    C('object-byte-total',sum(n['object']['bytes'] for n in rows)==executed['object_bytes']==counts['parent_object_bytes']==22870896)
    C('exact-current-byte-counts',counts['current_source_bytes']==9999 and counts['current_object_bytes']==916544)
    C('exact-closed-parent-review',parent['reviewer']=='/root/cap_analysis' and parent['status']=='CLOSED_PASS_CURRENT_SOURCE_REPAIR_NATIVE_METADATA')
    C('parent-exact-current-pair',parent['source']==rows[-1]['source'] and parent['object']==rows[-1]['object'])
    C('actual-parent-trio-joins',parent_intake['review']==executed['current_parent_peer']==pin(raw['parent_current_peer']) and parent_intake['complete_index']==executed['current_parent_peer_index']==pin(raw['parent_current_peer_index']))
    C('parent-no-candidate-findings',parent['candidate_findings']==parent['candidate_changes']==[])
    C('actual-parent-API-closure-mirrors',api['actual_parent_peer']==closure['actual_parent_peer']==contract['actual_parent_peer']==intake['actual_parent_peer']==index['actual_parent_peer'])
    C('actual-parent-count-and-identity',api['actual_parent_peer']['total']==1005 and api['actual_parent_peer']['actual_reviewer']=='/root/cap_analysis' and api['actual_parent_peer']['review']==pin(raw['parent_current_peer']))
    C('original-failed-source-plan',failed['source']==pin(original)==old_plan['source'] and failed['plan']==pin(raw['attempt001/plan.json']) and old_plan['input_closure']==pin(raw['original_closure']))
    C('original-strict-failure-only',failed['status']=='STRICT_FAILED' and failed['attempt']==1 and len(failed['stages'])==1 and 'object' not in failed)
    C('original-failure-stage-whole',failed['stages'][0]==P('attempt001/strict.json') and failed['stages'][0]['log_pin']==pin(raw['attempt001/strict.log']))
    C('original-sorryAx-only-rejected','sorryAx' in raw['attempt001/strict.log'] and 'sorryAx' not in raw['attempt002/strict.log'] and 'sorryAx' not in raw['attempt002/imported-axioms.log'])
    C('current-native-status',native['status']=='PASS_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AUDIT' and native['attempt']==2)
    C('current-source-through-all-runtime-mirrors',native['source']==plan['source']==executed['candidate_source']==closure['candidate_source']==api['source']==contract['source']==pin(source))
    C('current-object-through-all-mirrors',native['object']==closure['candidate_object']==api['object']==contract['object']==transport['raw_object']==reservation['raw_object'])
    C('current-gate-through-all-mirrors',api['native_gate']==closure['native_gate']==contract['native_gate']==transport['native_result']==pin(raw['attempt002/result.json']))
    C('current-plan-and-closure-hashes',native['plan']==pin(raw['attempt002/plan.json']) and plan['input_closure']==pin(raw['executed_closure']))
    C('current-driver-mirror',native['driver']==executed['driver']==pin(raw['driver']))
    C('exact-endpoint-vector',native['endpoints']==plan['endpoints']==executed['endpoints']==api['public_endpoint_names']==endpoints)
    C('unchanged-current-parents-object',native['inputs_unchanged'] is True and native['same_object_unchanged'] is True and native['accepted_rebuilds']==0)
    C('three-exact-current-stage-names',[s['name'] for s in native['stages']]==['strict','official-replay','imported-axioms'])
    limits={'cpu_seconds':1200,'wall_seconds':1210,'address_space_bytes':8589934592,'threads':1}
    C('limits-through-plan-and-closure',plan['limits']==executed['limits']==closure['limits']==limits)
    C('exact-compiler-pin',plan['compiler']==executed['compiler']==closure['compiler'] and plan['compiler']['sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023')
    C('exact-checker-pin',plan['checker']==executed['checker']==closure['checker'] and plan['checker']['sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9')
    for stage in native['stages']:
        key='attempt002/'+stage['name'];C('whole-stage:'+stage['name'],stage==P(key+'.json'))
        exact_pin('whole-stage-log:'+stage['name'],raw[key+'.log'],stage['log_pin'])
        C('stage-terminal-success:'+stage['name'],stage['status']=='PASS' and stage['exit_code']==0 and stage['wall_timeout'] is False)
        C('stage-limits:'+stage['name'],stage['limits']==limits and len(stage['cpu_affinity'])==1)
    C('strict-policy-command','-DwarningAsError=true' in native['stages'][0]['command'] and '-j1' in native['stages'][0]['command'])
    C('replay-exact-module',native['stages'][1]['command']==[plan['checker']['path'],module])
    for stage,key in [('strict','strict_axioms'),('imported-axioms','imported_axioms')]:
        values=axiom_map(raw['attempt002/'+stage+'.log'])
        C('whole-axiom-map:'+stage,values==native[key] and list(values)==endpoints)
        for name,axioms in values.items():C('allowed-exact-axiom-subset:'+stage+':'+name,len(axioms)==len(set(axioms)) and set(axioms)<= {'propext','Classical.choice','Quot.sound'})
    C('strict-imported-map-identity',native['strict_axioms']==native['imported_axioms'])
    C('whole-imported-audit-source',raw['attempt002/ImportedAudit.lean']=='import '+module+'\n'+''.join('#print axioms '+n+'\n' for n in endpoints))
    C('existing-one-time-transport-only',transport['encoding_count']==1 and transport['decoding_count']==0 and transport['reservation']==pin(raw['encoding_reservation']))
    exact_pin('opaque-text-identity-only',raw['opaque'],transport['opaque_transport'])
    C('transport-current-source-object',transport['source']==pin(source) and transport['raw_object']==native['object'] and transport['native_status']==native['status'])
    C('reservation-no-parent-codecs',reservation['prior_encodings']==0 and reservation['parent_codecs']==0)
    for k,v in history['complete_failed_attempt001'].items():C('whole-failed-history:'+k,v==raw[k])
    for k,v in history['complete_passed_attempt002'].items():C('whole-current-history:'+k,v==raw[k])
    for name,expected in [('complete_original_source',original),('complete_current_source',source),('complete_observed_source_repair',repair),('complete_driver_derivative',driver_history),('complete_original_executed_closure',old_executed),('complete_current_executed_closure',executed),('complete_current_closure_qualification',closure),('complete_parent_current_peer',parent),('complete_parent_current_peer_intake',parent_intake),('complete_parent_current_peer_index',parent_index),('original_encoding_reservation',reservation),('current_object_transport',transport),('complete_author_metadata_preparation_history',P('metadata_preparation_history'))]:C('complete-history-mirror:'+name,history[name]==expected)
    mirrors={'complete_immutable_preexecution_closure':executed,'complete_current_closure':closure,'complete_endpoint_vector':endpoints,'complete_authority_api':api,'complete_contract':contract,'complete_scope':author_scope,'complete_mathematical_dispositions':author_math,'full_source_repair':repair,'complete_current_parent_peer':parent,'original_failed_result':failed,'author_data_audit':pin(raw['author-output:audit.json']),'complete_native_stages':native['stages']}
    for k,v in mirrors.items():C('complete-binding-mirror:'+k,author_bindings[k]==v)
    C('contract-whole-current-source',contract['complete_current_source']==source)
    C('contract-complete-public-declarations',contract['complete_public_endpoints']==[d for d in current if d['kind']=='theorem' and d['visibility']=='public'])
    C('contract-complete-private-declarations',contract['complete_private_helpers']==[d for d in current if d['visibility']=='private'])
    C('contract-complete-records',contract['complete_records']==[d for d in current if d['kind']=='structure'])
    C('contract-whole-current-native',contract['current_native']==native and contract['current_transport']==transport)
    C('contract-API-closure-pins',contract['api']==pin(raw['author-output:api.json']) and contract['closure']==pin(raw['author-output:closure.json']))
    C('author-whole-mathematical-disposition-coverage',[d['name'] for d in author_math['declarations']]==[d['qualified_name'] for d in current])
    for d,row in zip(current,author_math['declarations']):C('author-disposition-exact-span:'+d['name'],row['complete_span']==d['complete_span'] and row['complete_header']==d['complete_header'])
    C('author-audit-all243-pass',author_audit['passed']==243 and author_audit['failed']==0 and len(author_audit['checks'])==243 and all(c['pass'] for c in author_audit['checks']))
    C('author-current-reproduction-closed',author_repro['status']=='PASS' and author_repro['inputs']==45 and author_repro['whole_outputs']==8 and author_repro['passed']==53 and author_repro['failed']==0)
    current_author_repro=P('peer:current-author-reproduction.json')
    C('independent-current-author-reproduction-once',current_author_repro['reviewer']=='/root/cap_analysis' and current_author_repro['status']=='PASS' and current_author_repro['inputs']==45 and current_author_repro['passed']==61 and current_author_repro['failed']==0 and current_author_repro['author_DATA']==243)
    C('independent-author-reproduction-no-other-operations',current_author_repro['native_invocations']==current_author_repro['codec_invocations']==current_author_repro['parent_reproductions']==0)
    C('author-intake-index-pins',intake['complete_index']==pin(raw['author:final-index.json']) and intake['helpers']==index['helpers']==pin(raw['author:helpers.json']) and intake['reproduction']==index['reproduction']==pin(raw['author:reproduction.json']))
    for name,expected in helper['expected_whole_outputs'].items():
        exact_pin('author-whole-output:'+name,raw['author-output:'+name],expected)
        C('author-index-whole-output:'+name,index['current_artifacts'][name]['pin']==expected and index['current_artifacts'][name]['status']=='PUBLISHED_EXACT_READBACK')
    C('author-intake-exact-current-source-object-native',intake['source']==index['source']==pin(source) and intake['object']==index['object']==native['object'] and intake['native']==index['native']==pin(raw['attempt002/result.json']))
    records={x['name']:x['complete_span'] for x in selected if x['kind']=='structure'}
    C('original-first-hit-no-new-late-guard','positive_time : 1 ≤ t' in records['FirstHitSegment'] and '100 ≤ t' not in records['FirstHitSegment'])
    C('retained-derived-positive-earlier-time','late : 100 ≤ t' in records['IncomingPredecessor'] and 'h.previous.previous.previous.previous' in source and '(t - 2 - 1)' in source)
    for a,b in [('IncomingWithEighteenHistory','IncomingWithOrdinaryWindows'),('IncomingWithOrdinaryWindows','IncomingWithGrowingNineProfiles'),('IncomingWithGrowingNineProfiles','IncomingWithGrowingNines'),('IncomingWithGrowingNines','IncomingPredecessor')]:C('exact-old-record-chain:'+a,'previous : '+b in records[a])
    C('old-first-hit-record-preserved-whole','current : CompleteWordEntry t W L g d' in records['IncomingPredecessor'])
    C('new-old-record-exact-field','previous : IncomingWithEighteenHistory t W L K g d p' in by_name['IncomingWithNineNineAncestry']['complete_span'])
    C('same-both-earlier-witnesses','EighteenEarlier (t - 2) K J p e ∧\n      ∃ f I, NineNineEarlier (t - 2 - 1) J I e f' in source)
    C('same-obtained-earlier-row','obtain ⟨e,J,he⟩ := h.eighteen_history hg hs' in source and 'exact ⟨e,J,he,f,I,hf⟩' in source)
    C('complete-new-full-column-map','columns : ∀ i, i < K → nextColumns (columnSum e J) J i = columnSum p K i' in source)
    C('new-mode-width-and-canonical-fields',all(x in source for x in ['earlier : Canonical (orbit 196 (t - 1)) e J','mode : carry (columnSum e J) J = 0','width : J = K','next_width : nextWidth (columnSum e J) J = K']))
    C('exact-correlated-third-ports',contract['same_witness_boundary']['alternatives']==[[18,18,1,9,9,0,1],[18,18,10,9,9,5,0]])
    C('conditional-branch-preserves-both-old-modes','GrowingEarlier W K p g → columnSum p K 1 = 18 →' in by_name['IncomingWithNineNineAncestry']['complete_span'])
    C('original-first-hit-header-exact','(hseg : FirstHitSegment t W L g d)' in by_name['first_hit_k1_nongrowing_eighteen_history']['complete_header'])
    C('actual-width-and-age-guards-explicit','(ht : 0 < t) (hK : 4 ≤ K)' in by_name['actual_eighteen_eighteen_nongrowing_history']['complete_header'])
    C('width-four-derived-from-same-parent','(h : EighteenEarlier t K J p e) : 4 ≤ J' in by_name['eighteen_earlier_width']['complete_header'])
    diagnostic=P('diagnostic_peer');lookup=P('diagnostic_lookup_history')
    C('closed-diagnostic-zero-actual-credit',diagnostic['counts']['actual196_restriction_credit']==0)
    C('both-fset-words-survive-no-exclusion',[r['word'] for r in lookup['results']]==[[9,9,0],[9,9,5]] and all(r['lookup']=={'some':0} for r in lookup['results']))
    C('historical-third-sixteen-not-native',all(n['module']!='P196.Actual196NineNineSixteenIncomingModes' for n in nodes) and 'THIRD_SIXTEEN_NOT_ZERO_OR_FIVE' in doc_by_module['P196.Actual196NineNineSixteenIncomingModes']['qualification'])
    C('diagnostic-not-native',all(n['module']!='P196.CandidateForwardSetDiagnostics' for n in nodes))
    C('scope-no-global-resolution',author_scope['actual196_resolved'] is False and author_scope['first_hit_k1_resolved'] is False and native['actual196_resolved'] is False)
    C('historical-pending-qualification-preserved',executed['current_peer'] is None and executed['canonical_adoption'] is None and closure['independent_peer']=='PENDING' and intake['independent_peer']=='PENDING_ROOT_ASSIGNMENT')
    C('Root-canonical-adoption-stays-separate',closure['canonical_adoption']=='SEPARATE_PENDING_ROOT_AUTHORITY' and contract['canonical_adoption']=='SEPARATE_ROOT_PENDING')
    prep=P('metadata_preparation_history')
    C('scope-wording-correction-only',len(prep['events'])==1 and prep['events'][0]['kind']=='AUTHOR_SCOPE_WORDING_CORRECTION' and 'IncomingPredecessor.late' in prep['events'][0]['after'])
    C('no-native-codec-parent-repeat',cfg['native_invocations']==cfg['codec_invocations']==cfg['parent_reproductions']==0 and author_repro['native_invocations']==author_repro['codec_invocations']==author_repro['parent_reproductions']==0)
    initial_audit=P('peer-history:independent001/audit.json')
    C('reviewer-initial-schema-failure-preserved',[x['name'] for x in initial_audit['checks'] if not x['pass']]==['complete-binding-mirror:author_data_audit'])
    C('reviewer-correction-no-candidate-change',P('peer-history:reviewer-schema-correction002.json')['candidate_changes']==[])
    assessments={
      'head_eighteen_nongrowing':'The admissible total carry is 0 or 1. In the growing arm the exact outer equation is output0 + 10*carry1 = q0+1, with carry1=floor(q0/10), q0<=18. Its output cannot equal18. The surviving carry is zero; no inverse enumeration is used.',
      'eighteen_eighteen_nongrowing_source':'With total carry0, each of the first two folded transition/emission equations has reverse outgoing carry0. It yields source9 and both outgoing low/reverse ports0. The explicit calculated low carries address the observed original compiler failure. At the third column the equations reduce to output=2*source+reversebit with source+reversebit<10; output1 forces source0/reverse1, output10 forces source5/reverse0. The calculated carry3 is zero in both arms. The complete disjunction retains the source and reverse port correlation.',
      'previous_columns':'The complete private declaration is byte-identical to the current closed NineEighteen parent. The canonical predecessor is chosen once, its next representation is identified with the supplied current row by canonical uniqueness, and both direct and reflected digits give the full column map. This is attributed reuse with no new parent proof credit.',
      'NineNineEarlier':'The record retains the supplied current canonical row and one actual predecessor at t-1. Nongrowth, equal width, nextWidth, every output column, both target-third alternatives, all three low ports, two reverse ports, and the correlated third reverse port are explicit fields. No independently chosen existential replaces a retained row.',
      'actual_eighteen_eighteen_nongrowing_history':'The positive-time and width4 premises justify one canonical predecessor and all three column projections. Head18 forces nongrowth, so nextWidth yields the same width. The scalar result is applied to that same predecessor, and the complete record retains the original row and map.',
      'eighteen_earlier_width':'The supplied EighteenEarlier record already has J+1=K and positive canonical J. Reflection excludes K=2 from target9/18 and K=3 from target9/10. It then excludes J=3 from source18 versus source third1/10. Thus J>=4 follows from the existing same witnesses, without a new hypothesis.',
      'IncomingWithNineNineAncestry':'The entire IncomingWithEighteenHistory record is retained as previous. Its conditional growing/second18 arm keeps the original EighteenEarlier witness e,J and extends that same e with one more nongrowing predecessor f,I. Both original incoming modes and all unrelated arms remain in previous.',
      'incoming_with_nongrowing_eighteen_ancestor':'The proof obtains e,J from h.eighteen_history, derives J>=4 from that exact record, and obtains positive t-3 from the already retained IncomingPredecessor.late bound100. FirstHitSegment itself is not given an extra age premise. The old he and new hf are returned together on the identical e,J.',
      'first_hit_k1_nongrowing_eighteen_history':'The unchanged FirstHitSegment hypothesis passes to the closed current parent endpoint. The new refiner extends the resulting exact p,K record, retaining every earlier field through previous. This necessary actual ancestry restriction neither excludes the two new prefixes nor closes the global first-hit conjecture.'}
    math={'schema':'p196.cap.eighteen-nongrowing.independent-source-dispositions.v1','reviewer':'/root/cap_analysis','source':pin(source),'declarations':[{'name':d['qualified_name'],'kind':d['kind'],'visibility':d['visibility'],'complete_header':d['complete_header'],'complete_span':d['complete_span'],'span_pin':d['span_pin'],'assessment':assessments[d['name']],'result':'PASS'} for d in current]}
    scopes=[
      'Actual independent reviewer is /root/cap_analysis; Orbit is source and package author. Historical requested-Root and pending fields remain immutable.',
      'All nine complete current declarations are reviewed: four public theorems, three private helpers, two records.',
      'One private previous_columns is an exact attributed current-parent copy; closed parent1005 is reused without its proof or reproduction.',
      'Both actual third0/reverse1 and third5/reverse0 alternatives remain; neither prefix is excluded.',
      'The old first-hit record, both incoming modes, all prior alternatives and full canonical maps are retained in previous.',
      'The same e,J witness from EighteenEarlier is used for the new f,I ancestry; equal width and natural-number time subtraction are justified by retained bounds.',
      'The derived late100 field belongs to IncomingPredecessor; the original FirstHitSegment header is unchanged.',
      'All twelve complete defining documents and twenty-nine selected inherited interfaces are bound; the nine native parent pairs and exact graph are unchanged.',
      'Historical third16 and finite-set diagnostic documents are attribution/dedup inputs, not native imports or new actual exclusions.',
      'The closed diagnostic has both forward words some0 and zero actual196 restriction credit; no lookup or inverse enumeration is repeated.',
      'Original strict001 failed and has no object credit. Its source, diagnostics including rejected sorryAx and exact two-edit repair remain whole.',
      'Current002 strict/replay/imported4 receipts and exact axiom maps are reused; this review invokes no Lean or checker.',
      'The existing once-only opaque transport is hash-bound as text. This review performs no encoding, decoding or raw object inspection.',
      'All eight complete source/driver/closure/qualification directions and current metadata mirrors are checked independently.',
      'Current author45-input/eight-output reproduction is performed once separately. Earlier author/peer/native/codec work remains closed.',
      'No global actual196 or complete k1 exclusion, canonical adoption, source commit, ref change or fresh execution is claimed; Root adoption remains separate.'
    ]
    scope={'schema':'p196.cap.eighteen-nongrowing.independent-scope.v1','reviewer':'/root/cap_analysis','dispositions':[{'id':i+1,'assessment':s,'result':'PASS'} for i,s in enumerate(scopes)],'native_invocations':0,'codec_invocations':0,'parent_reproductions':0,'global_actual196_exclusion':False,'canonical_adoption':'SEPARATE_ROOT_PENDING'}
    audit={'schema':'p196.cap.eighteen-nongrowing.independent-data-audit.v1','reviewer':'/root/cap_analysis','status':'PASS' if all(c['pass'] for c in checks) else 'FAIL','checks':checks,'passed':sum(c['pass'] for c in checks),'failed':sum(not c['pass'] for c in checks),'source_dispositions':len(current),'scope_dispositions':len(scopes),'directions':8,'native_invocations':0,'codec_invocations':0,'parent_reproductions':0}
    bindings={'schema':'p196.cap.eighteen-nongrowing.complete-independent-bindings.v1','reviewer':'/root/cap_analysis','complete_input_pins':cfg['inputs'],'current_source':source,'complete_current_api':api,'complete_current_contract':contract,'complete_current_closure':closure,'complete_current_history':history,'complete_current_native':native,'complete_old_parent_peer':parent,'complete_original_failed_attempt':failed,'complete_object_transport':transport,'actual_parent_authority':api['actual_parent_peer'],'original_author_intake':intake,'original_author_index':pin(raw['author:final-index.json']),'independent_source_dispositions':math,'independent_scope':scope}
    outputs={'audit.json':emit(audit),'source-dispositions.json':emit(math),'scope.json':emit(scope),'bindings.json':emit(bindings)}
    result={'schema':'p196.cap.eighteen-nongrowing.complete-independent-review.v1','reviewer':'/root/cap_analysis','source_author':'/root/orbit_route','status':'CLOSED_PASS_CURRENT_SOURCE_API_CLOSURE_NATIVE_METADATA' if audit['failed']==0 else 'CURRENT_REVIEW_FAILED','module':module,'source':pin(source),'object':native['object'],'native_gate':pin(raw['attempt002/result.json']),'author_intake':pin(raw['author:final-intake.json']),'author_index':pin(raw['author:final-index.json']),'counts':{'DATA':len(checks),'data_passed':audit['passed'],'data_failed':audit['failed'],'source_dispositions':9,'scope':16,'total':len(checks)+25,'inputs':len(cfg['inputs']),'public_endpoints':4,'documents':12,'interfaces':29,'closure_nodes':10,'native_parents':9,'project_edges':9,'standard_edges':1,'directions':8},'complete_bindings':pin(outputs['bindings.json']),'independent_audit':pin(outputs['audit.json']),'source_dispositions':pin(outputs['source-dispositions.json']),'scope':pin(outputs['scope.json']),'complete_required_current_contract':contract,'actual_parent_peer':api['actual_parent_peer'],'candidate_findings':[],'candidate_changes':[],'native_invocations':0,'codec_invocations':0,'parent_reproductions':0,'canonical_adoption_separate':True,'qualification':'The source-only original and failed001 stay historical; current002 has the already closed native4 gate. Both correlated source alternatives and every old actual witness survive. No global exclusion or new native/codec claim.'}
    outputs['review.json']=emit(result)
    return {'outputs':outputs,'objects':{'api':api,'closure':closure,'contract':contract,'history':history,'native':native,'parent_peer':parent,'original_failed':failed,'transport':transport},'counts':result['counts'],'directions':8}
