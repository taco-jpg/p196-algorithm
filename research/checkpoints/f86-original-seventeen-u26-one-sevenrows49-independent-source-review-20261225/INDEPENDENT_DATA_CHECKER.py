#!/usr/bin/env python3
"""Read saved UTF-8 evidence only. No Lean, network, shell, or author-suite invocation."""
from pathlib import Path
import hashlib, json, re, sys

root = Path(sys.argv[1])
out = Path(sys.argv[2])
assert not out.exists(), 'preserve any previous report'
records = []
def ck(name, value, evidence=None):
    records.append({'id': name, 'pass': bool(value), 'evidence': evidence})
def text(name): return (root / name).read_text()
def J(name): return json.loads(text(name))
def fp(s):
    b = s.encode('utf-8') if isinstance(s, str) else s
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(), 'mode': '100644'}
def matches(s, d):
    p = fp(s)
    return all(p[k] == d[k] for k in ('bytes', 'sha256', 'git_blob_sha1')) and d.get('mode', '100644') == '100644'
def strip_outer(s):
    s = s.strip()
    while s.startswith('('):
        depth = 0
        closing = None
        for i, ch in enumerate(s):
            if ch == '(': depth += 1
            elif ch == ')':
                depth -= 1
                if depth == 0:
                    closing = i
                    break
        if closing != len(s)-1: break
        s = s[1:-1].strip()
    return s
def conj(s):
    s = strip_outer(s)
    depth = 0
    for i, ch in enumerate(s):
        if ch == '(': depth += 1
        elif ch == ')': depth -= 1
        elif ch == '∧' and depth == 0: return s[:i].strip(), s[i+1:].strip()
    raise ValueError('no top-level conjunction: '+s[:80])
def project(s, path):
    for c in path: s = conj(s)[int(c)-1]
    return strip_outer(s)
def binder_names(s):
    groups = []
    i = 0
    while i < len(s):
        if s[i].isspace(): i += 1; continue
        assert s[i] == '(', s[i:i+70]
        j, depth = i+1, 1
        while depth:
            if s[j] == '(': depth += 1
            elif s[j] == ')': depth -= 1
            j += 1
        g = s[i+1:j-1]
        groups.extend(g.split(':', 1)[0].strip().split())
        i = j
    return groups
def atoms(s):
    answer=[]; current=[]; depth=0
    for ch in s.strip():
        if ch.isspace() and depth == 0:
            if current: answer.append(''.join(current)); current=[]
        else:
            current.append(ch)
            if ch == '(': depth += 1
            elif ch == ')': depth -= 1
    if current: answer.append(''.join(current))
    assert depth == 0
    return answer

C=J('candidate/PUBLIC_COMPOSITION.json'); T=J('candidate/PUBLIC_TYPES.json')
A=J('candidate/ACTUAL_HISTORY_APPLICATIONS.json'); X=J('candidate/EXACT_COPIES.json')
PC=J('candidate/reference/ParentPublicComposition.json'); PT=J('candidate/reference/ParentPublicTypes.json')
PA=J('candidate/reference/ParentActualHistoryApplications.json')
R=J('candidate/reference/ParentIndependentSourceReview.json'); RB=J('candidate/reference/ParentIndependentSourceReadback.json')
AU=J('candidate/SOURCE_AUTHORITY.json'); SCOPE=J('candidate/SOURCE_SCOPE.json')
CL=J('candidate/EXACT_SOURCE_CLOSURE.json'); G=J('IMMUTABLE_WHOLE_COVERAGE.json')
ARB=J('author_readback/SOURCE_READBACK.json')
S=text('candidate/'+T['source']['file']); AT=text('candidate/'+T['audit']['file'])
PS=text('candidate/reference/ParentForward48Source.lean.txt'); PAT=text('candidate/reference/ParentForward48Audit.lean.txt')
SU=A['supplier']; SS=text('candidate/'+SU['source_file']); SA=text('candidate/'+SU['audit_file'])
RUN=J('candidate/'+SU['receipt_file']); SRB=J('candidate/reference/sevenrows49_SOURCE_READBACK.json')
SP=J('candidate/reference/sevenrows49_PUBLICATION_COMPLETE.json')
proof=C['proof']; endpoint=T['endpoint']; short=endpoint.split('.')[-1]

ck('current-candidate-exact',G['candidate']['commit']=='bedc261621c42c81f912a3485f1ba615e8f24df9' and G['candidate']==ARB['candidate'])
ck('raw-current-sole-parent', [x['sha'] for x in G['raw_commit']['parents']]==['920df34cd724ec6b742a17067550400b2f8c4c39'])
ck('raw-current-whole-tree',G['raw_commit']['tree']['sha']==G['candidate']['tree'])
ck('current-readback-sole-parent',[x['sha'] for x in G['raw_author_readback_commit']['parents']]==[G['candidate']['commit']])
ck('current-whole-body-count',len(G['remote_whole'])==42 and G['complete_own_whole_body_count']==42)
for path, pin in sorted(G['remote_whole'].items()):
    body=text(path)
    ck('whole-remote-body:'+path,matches(body,pin) and pin['returned_sha']==fp(body)['git_blob_sha1'])
actual={x['path']:x for x in G['actual_tree']['tree'] if x['type']=='blob'}
ck('actual-tree-complete',not G['actual_tree']['truncated'] and len(actual)==40 and G['actual_tree']['sha']==G['candidate']['packet_tree'])
ck('actual-tree-all-leaves',all(actual[p.removeprefix('candidate/')]['sha']==pin['git_blob_sha1'] and actual[p.removeprefix('candidate/')]['mode']=='100644' and actual[p.removeprefix('candidate/')]['size']==pin['bytes'] for p,pin in G['remote_whole'].items() if p.startswith('candidate/')))
ck('author-readback-complete40',ARB['whole_text_coverage']['complete_reads']==40 and ARB['whole_text_coverage']['all_exact'] and len(ARB['whole_text_coverage']['rows'])==40)
ck('author-exact-addition-scope',ARB['scope']['exact_additions']==40 and ARB['scope']['modifications']==0 and ARB['scope']['removals']==0 and ARB['scope']['outside_packet_unchanged'])
ck('author-publication-checks-retained',isinstance(ARB['publication_checks'],list) and len(ARB['publication_checks'])==48 and all(x['pass'] for x in ARB['publication_checks']))

ck('current-source-pin',matches(S,T['source']) and T['source']==AU['source'])
ck('current-literal-audit-pin',matches(AT,T['audit']) and T['audit']==AU['audit'])
ck('complete-parent-source-pin',matches(PS,PT['source']) and R['source']==PT['source'])
ck('complete-parent-literal-pin',matches(PAT,PT['audit']) and R['audit']==PT['audit'])
ck('genuine-parent-current',R['status']=='PASS_UNCOMPILED' and R['candidate']['commit']==C['parent_commit']==AU['parent']['commit']=='6dcaf25d139d9a90f0d1f106c7b9ce2f33f6dbb9')
ck('genuine-parent-receipt-pin',matches(text('candidate/'+AU['parent']['independent_copy']),AU['parent']['independent_identity']))
ck('genuine-parent-readback-pin',matches(text('candidate/'+AU['parent']['independent_readback_copy']),AU['parent']['independent_readback_identity']) and RB['candidate']['commit']==AU['parent']['independent_review'])
ck('parent-types-approved-exact',R['full_type']==PT['full_type'] and R['full_literal_type']==PT['full_literal_type'])
ck('all-original-boundary-counts',all(z['original_binders']==17 and z['original_premises']==14 and z['conclusion_implications']==5 for z in [T,PT,R,SCOPE]))
original_names=['t','ht','d','L','hcan','hL','hcU','hcT','hcR','hQ','hg','h0','h1','h2','hpal','hQone','hUthree']
ck('parsed-original17-binders',binder_names(T['public_telescope'])==original_names)
ck('parsed-14-logical-premises',[x for x in binder_names(T['public_telescope']) if x not in ['t','d','L']]==original_names[1:2]+original_names[4:])
ck('telescope-byte-exact-parent',T['public_telescope']==PT['public_telescope']==R['public_telescope'])
ck('whole-original-prefix-exact',C['original_prefix']==PC['original_prefix'] and C['original_prefix'].startswith(T['public_telescope']+' :\n'))
ck('five-returned-implications-exact',C['original_prefix'][len(T['public_telescope']):].count('→')==5 and proof.startswith(' := by\n  intro hUfour hUfive hUseven hUeight hUnine\n'))
ck('all-new-public-premises-zero',T['new_public_premises']==AU['new_public_premises']==SCOPE['additional_public_premises']==A['caller_premise_delta']==0)
for kind,key in [('source','full_type'),('literal','full_literal_type')]:
    parent_goal=C['parent_'+('source' if kind=='source' else 'literal')+'_goal']
    ck('whole-parent-'+kind+'-goal-extracted',PT[key]==C['original_prefix']+parent_goal)
    ck('whole-parent-'+kind+'-goal-retained',T[key]==C['original_prefix']+'    ('+parent_goal+') ∧\n    '+C['new_guarded_appendix'])
ck('source-and-expanded-audit-distinct',T['full_type']!=T['full_literal_type'] and len(T['full_literal_type'])>len(T['full_type']))
ck('four-type-aliases-exact',T['complete_source_type']==T['full_type'] and T['complete_literal_audit_type']==T['full_literal_type'])
start=S.index('theorem '+short)+len('theorem '+short)
stop=S.index(' := by\n',start)
ck('source-type-derived-from-whole-source',S[start:stop]==T['full_type'])
astart=AT.index('example')+len('example')
astop=AT.index(' :=\n',astart)
ck('literal-type-derived-from-whole-audit',AT[astart:astop]==T['full_literal_type'])
ck('literal-parent-aliases-expanded',not any(x in T['full_literal_type'] for x in ['NineteenSupport.NineteenSupport','NinePlateauSupport.NinePlateau','TwentiethMiddleRows']))
ck('audit-applies-original17-exact',AT[astop:].startswith(' :=\n  '+endpoint+'\n    '+' '.join(original_names)+'\n'))
ck('audit-print-exact-once',AT.count('#print axioms '+endpoint)==1)
ck('source-print-exact-once',S.count('#print axioms '+short)==1)
decls=re.findall(r'(?m)^(private )?(theorem|def) (\w+)',S)
ck('complete-declaration-list',decls==[('private ','theorem','row_bit'),('private ','theorem','seven_index'),('private ','theorem','actual_growing_data'),('','theorem',short)])
ck('no-new-private-proof',SCOPE['new_private_proofs']==0 and SCOPE['private_exact_copies']==3 and SCOPE['new_public_proofs']==1)
ck('no-proof-bypass',not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b',S))
ck('exact-two-current-imports',re.findall(r'(?m)^import (.+)$',S)==[PT['module'],SU['module']])
ck('audit-imports-current-module',re.findall(r'(?m)^import (.+)$',AT)==[T['module']])
for row in X['private_rows']:
    ck('whole-private-copy:'+row['name'],matches(row['span'],row['pin']) and S.count(row['span'])==1 and PS.count(row['span'])==1)
ck('public-proof-whole-exact',S[stop:stop+len(proof)]==proof)
ck('complete-parent-used-first',('  have hPrevious :=\n    '+C['parent_endpoint']+'\n      '+' '.join(original_names)+'\n      hUfour hUfive hUseven hUeight hUnine\n  refine ⟨hPrevious, ?_⟩') in proof)
ck('same-old-witness-body-exact',C['old_guarded_appendix']==PC['new_guarded_appendix'] and C['old_same_witness_body'] in C['new_guarded_appendix'])
old_core=C['old_guarded_appendix'].strip()[1:-1].split('∃ (a p : Nat → Nat) (V W : Nat),')
ck('same-actual-existential-prefix',len(old_core)==2 and old_core[1].strip()==C['old_same_witness_body'] and C['new_guarded_appendix'].startswith('('+old_core[0]+'∃ (a p : Nat → Nat) (V W : Nat),'))
ck('same-witness-four',C['same_witnesses']==A['shared_same_witnesses']==['a','p','V','W'])
ck('same-witness-elimination-and-reuse','obtain ⟨hNotFive, hNotNine, hNotFourteen, a, p, V, W, hForwardBody⟩ := hExisting' in proof and 'refine ⟨hNotFive, hNotNine, hNotFourteen, a, p, V, W, hForwardBody, ?_⟩' in proof)
ck('new-projection-exact','have hBody := hForwardBody.1.1.1' in proof and C['forward26_witness_projection']=='hForwardBody.1.1.1')
ck('projection-parsed-parent-conjunction',project(C['old_same_witness_body'],'111')==project(PC['old_same_witness_body'],'11'))
ck('all49-input-derivations-byte-exact',C['exact_49_derivation_span']==PC['exact_49_derivation_span'] and proof.count(C['exact_49_derivation_span'])==1)
ck('derivation-current-pin',matches(C['exact_49_derivation_span'],X['public_derivation']['pin']))
ck('five-new-conclusion-guards-only','  intro hQ23one hQ24nine hQ25nine hU26one hU27nine\n' in proof and not any(x in T['public_telescope'] for x in ['hQ23one','hQ24nine','hQ25nine','hU26one','hU27nine']))
ck('public-new-assembly-no-omega',not re.search(r'\bomega\b',proof))
ck('actual-growth-data-from-original-history','actual_growing_data t d L hcan hcU hcT hcR hg h0 h1 h2 hpal' in proof)
ck('canonical-same-a-p-derived','canonical_admissible (orbit 196 (t - 2)) a V ha' in proof and 'canonical_admissible (orbit 196 (t - 1)) p W hp' in proof)
ck('original-history-width-clock-retained','hWV, hLW, hGrowA, hGrowP, hAP, hPU' in proof and 'have hV26 := h25.1' in proof)

sshort=SU['endpoint'].split('.')[-1]
sstart=SS.index('theorem '+sshort)+len('theorem '+sshort)
sstop=SS.index(':= by',sstart)
sup_type=SS[sstart:sstop].rstrip()
sup_header,sup_result=sup_type.split(' :\n',1)
ck('supplier-whole-source-type-derived',sup_type==SU['source_type']==SU['literal_type'])
ck('supplier-whole-audit-exact-interface',SU['literal_type'] in SA and SA.count('#print axioms literal_'+sshort)==1)
formal=binder_names(sup_header)
ck('parsed-supplier50-formals',len(formal)==50 and formal==SU['argument_names'])
actual=atoms(proof.split('  exact '+SU['endpoint'],1)[1])
ck('parsed-exact50-actuals',len(actual)==50 and actual==C['supplier_argument_prefix'])
ck('common49-argument-map-exact',A['complete_common49']==PA['complete_common49'] and A['complete_arguments50'][:49]==A['complete_common49'])
for i,(f,a,row) in enumerate(zip(formal,actual,A['complete_arguments50']),1):
    ck('typed-call-slot:'+str(i),row['index']==i and row['formal']==f and row['actual']==a,{'formal':f,'actual':a})
ck('fiftieth-conclusion-argument',formal[-1]==actual[-1]=='hU27nine')
ck('complete-supplier-result-extracted',sup_result.strip()==SU['literal_result'])
result=SU['literal_result']
expanded=re.sub(r'\b(A|P|U)\b',lambda m:{'A':'(columnSum a V)','P':'(columnSum p W)','U':'(columnSum d L)'}[m.group()],result)
ck('capture-free-SAME-result-substitution',expanded==SU['expanded_result'])
expected='(Q (columnSum d L) L 23 = 1 → Q (columnSum d L) L 24 = 9 →\n          Q (columnSum d L) L 25 = 9 → columnSum d L 26 = 1 →\n          columnSum d L 27 = 9 →\n          ('+expanded+'))'
ck('entire-supplier-result-no-truncation',expected==C['new_conditional_branch'])
ck('all-supplier-guards-retained',result.count('→')==expanded.count('→') and result.count('∧')==expanded.count('∧') and result.count('∨')==expanded.count('∨'))
for guard in ['Q U L 42=15 →','Q U L 44=15 →','U 46=4 →']:
    exp=re.sub(r'\bU\b','(columnSum d L)',guard)
    ck('late-guard-retained:'+guard,result.count(guard)>0 and C['new_conditional_branch'].count(exp)==result.count(guard))
ck('seven-row49-full-final-alternative','U 49=11 ∧ T U L 49=3 ∧ R U L 49=7 ∧ Q U L 49=15 ∧ P 49=5' in result)
ck('matched-transfer-conclusion-retained','∃ base, base≤3' in result and 'A 48=base+9*carry A (V-48)' in result and 'P 49=base+10' in result)

ck('supplier-current-source-and-audit-pins',matches(SS,RUN['source']) and matches(SA,RUN['audit']) and matches(SS,SU['source']) and matches(SA,SU['audit']))
ck('saved-supplier-three-stage-success',RUN['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and [x['stage'] for x in RUN['stages']]==['compile','official_replay','imported_audit'])
for row in RUN['stages']:
    name=row['stage']; log=text('candidate/reference/sevenrows49_'+row['log'])
    ck('actual-saved-stage-success:'+name,row['returncode']==0 and row['timed_out'] is False and row['object']==RUN['object'] and row['dependency_objects_unchanged'])
    ck('actual-saved-log:'+name,hashlib.sha256(log.encode()).hexdigest()==row['log_sha256'])
    ck('actual-strict-saved-limits:'+name,row['resource_evidence']=={'affinity':[3],'cpu':[60,60],'memory':[8589934592,8589934592],'stack':[67108864,67108864]})
    ck('actual-positive-cost-retained:'+name,row['seconds']>0 and row['timing']['combined_wall_charge_seconds']==row['seconds'])
    if name=='official_replay':
        ck('official-replay-empty-payload',log=='')
        ck('official-same-module-command',row['command'][-1]=='SeventeenOneU26OneReturn40SevenRows49' and row['command'][0].endswith('/lean4checker'))
    else:
        m=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]\s*",log)
        ck('whole-single-axiom-log:'+name,bool(m) and m.group(1)==(SU['endpoint'] if name=='compile' else 'literal_'+sshort) and sorted(x.strip() for x in m.group(2).split(','))==['Classical.choice','Quot.sound','propext'])
ck('same-saved-object-source-authority',RUN['object']==SU['object']==SRB['raw_object'] and RUN['object']['bytes']==2139912 and RUN['object']['sha256']=='b493cc1500c20e64f078911ca5574ceb8cb393bb5da1270c3d22f9eb8e6c3062')
ck('supplier-publication-and-readback-bound',SU['commit']==SP['candidate']['commit']==SRB['candidate']['commit']=='7d37fc2d07c579363bff37c7b1fba9e202e318fd' and SU['readback']['commit']==SP['readback']['commit']=='e6667c9b67d88bf6e65bd80563b382de9a585d4c')
ck('supplier-failure-history-retained',SRB['retained_failed_attempts']==4 and SRB['retained_failed_seconds']==228.31021421000332 and SRB['accepted_stage_reexecutions']==0)
ck('historical-supplier-not-original-consumer-admission',RUN['full_project_endpoint_compiled'] is False and RUN['accepted_global_pool_change']==0 and SRB['full_original196_attachment_unchanged']==C['parent_commit'])
union=CL['standalone_checked_object_union']
ck('qualified-object-graph-cardinality',len(union['rows'])==union['unique_modules_including_result']==89 and union['input_paths']==89 and union['unique_input_modules']==88 and union['all_paths_including_result']==90)
ck('full-input-map-preserved',RUN['dependency_count']==len(RUN['dependency_objects_before'])==89 and sum(len(x['paths']) for x in union['rows'])==90)
ck('all-saved-object-graph-bindings',all(x['sha256']==RUN['object']['sha256'] if x['module']==SU['module'] else all(RUN['dependency_objects_before'][p]['sha256']==x['sha256'] for p in x['paths']) for x in union['rows']))
ck('one-byte-identical-alias-qualified',len(union['aliases'])==1 and len(union['aliases'][0]['paths'])==2 and union['aliases'][0]['module']=='P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineMirrorTailForcesHighCut')
ck('current-full-native-manifest-null',CL['current_full_original_native_manifest'] is None)
ck('source-only-false-null-false',AU['native_acceptance'] is False and AU['new_object'] is None and AU['control_approval'] is False and T['source_only_uncompiled'] is True)
ck('all-current-native-counters-zero',all(v==0 for v in SCOPE['execution'].values()))
ck('P196-remains-undecided',AU['P196']==SCOPE['P196']=='UNDECIDED')
ar=J('CURRENT_AUTHOR_REPRODUCTION_RECEIPT.json')
ck('one-current-author-run',ar['current_runs']==1 and ar['returncode']==0 and ar['historical_suites_rerun']==ar['Lean_processes']==ar['provider_calls']==0)
ck('all273-author-records-exact',text('CURRENT_AUTHOR_REPRODUCTION.json')==text('candidate/AUTHOR_DATA_REPORT.json') and J('CURRENT_AUTHOR_REPRODUCTION.json')['passed']==273 and J('CURRENT_AUTHOR_REPRODUCTION.json')['failed']==0)

failed=sum(not x['pass'] for x in records)
report={'schema':1,'status':'PASS_CURRENT_INDEPENDENT_SOURCE_DATA' if not failed else 'FAIL_CURRENT_INDEPENDENT_SOURCE_DATA','candidate':G['candidate'],'passed':len(records)-failed,'failed':failed,'records':records,'current_author_records_exact':273,'historical_suites_rerun':0,'Lean_processes':0,'native_processes':0,'provider_calls':0,'candidate_edits':0}
out.write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'status':report['status'],'passed':report['passed'],'failed':failed,'failures':[x for x in records if not x['pass']]}))
sys.exit(bool(failed))
