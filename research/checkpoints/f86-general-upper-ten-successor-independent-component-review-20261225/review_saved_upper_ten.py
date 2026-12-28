import ast,base64,gzip,hashlib,json,pathlib,re,stat
OUT=pathlib.Path(__file__).resolve().parent
records=[]
def fp(data):
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest(),
            'mode': '100644'}

def check(name, value, detail=None):
    row = {'check': name, 'pass': bool(value)}
    if detail is not None:
        row['detail'] = detail
    records.append(row)

def norm(s):
    return re.sub(r'\s+', '', s)

def outer(s):
    s = s.strip()
    while s.startswith('(') and s.endswith(')'):
        depth = 0
        closed = None
        for i, c in enumerate(s):
            depth += (c == '(') - (c == ')')
            if depth == 0:
                closed = i
                break
        if closed != len(s)-1:
            break
        s = s[1:-1].strip()
    return s

def theorem(text, name):
    start = text.index('theorem ' + name)
    stop = text.index(' :=', start)
    header = text[start:stop]
    depth = 0
    colon = None
    for i, c in enumerate(header):
        depth += (c in '([{') - (c in ')]}')
        if c == ':' and depth == 0:
            colon = i
            break
    assert colon is not None
    prefix = header[:colon].strip()
    goal = header[colon+1:].strip()
    return header, prefix, goal

def arguments(prefix):
    ans = []
    depth = 0
    start = None
    for i, c in enumerate(prefix):
        if c == '(':
            if depth == 0:
                start = i+1
            depth += 1
        elif c == ')':
            depth -= 1
            if depth == 0:
                chunk = prefix[start:i]
                names, ty = chunk.split(':', 1)
                ans.extend((n, ty.strip()) for n in names.split())
    return ans

def conjuncts(s):
    s = outer(s)
    depth = 0
    start = 0
    out = []
    for i,c in enumerate(s):
        depth += (c in '([{') - (c in ')]}')
        if c == '∧' and depth == 0:
            out.append(s[start:i].strip())
            start = i+1
    out.append(s[start:].strip())
    return out

def jf(p): return json.loads(pathlib.Path(p).read_text())
def eq(a,b): return norm(outer(a))==norm(outer(b))
def subst(body,values,par=True):
 return re.sub(r'\b('+'|'.join(map(re.escape,values))+r')\b',lambda m:'('+values[m[0]]+')' if par else values[m[0]],body)

root=pathlib.Path('/home/agent/uniform-upper-ten-successor-0001')
bundle=jf(root/'PUBLICATION_BUNDLE.json'); rows=bundle['rows']; M={r['path']:{k:v for k,v in r.items() if k!='path'} for r in rows}
F={n:(root/n).read_bytes() for n in M}; G=jf(OUT/'ACTUAL_GIT_INPUT_BINDINGS.json')
check('whole_packet_domain',len(M)==48 and set(M)==set(bundle['files']) and len(G['rows'])==48)
gitrows={r['path']:r for r in G['actual_tree']['tree'] if r['type']=='blob'}
for n,b in F.items():
 check('whole_body.'+n,fp(b)==M[n] and b.decode()==bundle['files'][n] and stat.S_ISREG((root/n).stat().st_mode) and not (root/n).is_symlink())
 e=gitrows[n];check('immutable_leaf.'+n,e['mode']==M[n]['mode'] and e['size']==len(b) and e['sha']==M[n]['git_blob_sha1'])
oldpath=pathlib.Path('/home/agent/audit-normal-one-fourteen-ancestor-wrap-review-0001/INDEPENDENT_COMPONENT_REVIEW.json')
old=jf(oldpath);check('reuse.prior_genuine438',fp(oldpath.read_bytes())['sha256']=='b97d7ffe4c69aa0f69c3c1312f90b44041c9bb622498844cc1243662eaff511c' and old['count']==438 and old['failures']==0)
check('reuse.prior_wrap_source',fp(F['reference/Parent.lean'])==old['components']['wrap']['source'])
check('reuse.prior_wrap_audit',fp(F['reference/ParentAudit.lean'])==old['components']['wrap']['audit'])
S=F['UpperTenSuccessor.lean'].decode();A=F['UpperTenSuccessorAudit.lean'].decode();R=json.loads(F['LEAN_VERIFICATION.json']);scope=json.loads(F['RESULT_AND_SCOPE.json']);I=json.loads(F['PUBLIC_INTERFACES.json']);X=json.loads(F['LITERAL_TYPE_EXPANSION.json']);K=json.loads(F['PARENT_CONCLUSION_PRESERVATION.json'])
names=['same_upper_ten_successor','same_u26_nine_one_fourteen_upper_ten_successor'];parent_name='same_u26_nine_one_fourteen_wrap_filters'
check('source_identity',fp(S.encode())==R['source']==scope['source'])
check('audit_identity',fp(A.encode())==R['audit']==scope['audit'])
check('source_import',re.findall(r'^import (.+)',S,re.M)==['NormalOneFourteenWrapFilter'])
check('audit_import',re.findall(r'^import (.+)',A,re.M)==['UpperTenSuccessor'])
check('public_names',re.findall(r'^theorem (\w+)',S,re.M)==names)
check('no_added_axioms_or_unchecked_tactics',not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',S+A))
check('source_serial_options','set_option autoImplicit false' in S and 'set_option Elab.async false' in S)
examples=[A[m.end():A.index(':=',m.end())].rstrip() for m in re.finditer(r'(?m)^example\b',A)]
check('four_complete_imported_audit_examples',len(examples)==4)
types={}
for i,n in enumerate(names):
 h,p,g=theorem(S,n);args=arguments(p)
 compact=examples[2*i];expanded=examples[2*i+1]
 ah,ap,ag=theorem('theorem audit_'+n+expanded+' := by\n', 'audit_'+n)
 check('public_header.'+n,h==I[n]['header'])
 check('compact_example.'+n,'theorem '+n+compact==h)
 check('literal_header.'+n,'theorem '+n+expanded==I[n]['literal_audit_header'])
 check('metadata_expansion.'+n,compact==X['theorems'][i]['compact'] and expanded==X['theorems'][i]['expanded'])
 check('argument_names.'+n,[a[0] for a in args]==I[n]['argument_names']==X['theorems'][i]['arguments'])
 aargs=arguments(ap);check('literal_argument_names.'+n,[x[0] for x in aargs]==[x[0] for x in args])
 for (arg,ty),(_,aty) in zip(args,aargs):check('literal_binder.'+n+'.'+arg,eq(ty,aty))
 check('literal_aliases_expanded.'+n,not re.search(r'\b(Matched|CarryTransfer|FourteenNextValues|FourteenAncestorRows|FourteenFilteredRows|FourteenWrapRows|HighExitBad)\b',expanded))
 check('audit_direct_application.'+n,norm(n+' '+' '.join(x[0] for x in args)) in norm(A))
 types[n]={'header':h,'full_source_type':h[len('theorem '+n):],'full_literal_type':expanded,'arguments':args,'conclusion':g,'literal_conclusion':ag}
check('generic21_actual51',len(types[names[0]]['arguments'])==21 and len(types[names[1]]['arguments'])==51)
ps=F['reference/Parent.lean'].decode();pa=F['reference/ParentAudit.lean'].decode()
ph,pp,pg=theorem(ps,parent_name);pah,pap,pag=theorem(pa,'literal_'+parent_name)
actual=types[names[1]];parts=conjuncts(actual['conclusion']);aparts=conjuncts(actual['literal_conclusion'])
check('actual_two_top_conjuncts',len(parts)==len(aparts)==2)
check('whole_parent_source_retained',eq(parts[0],pg))
check('whole_expanded_parent_retained',eq(aparts[0],pag))
check('all51_exact_parent_arguments',actual['arguments']==arguments(pp))
check('no_new_actual_premise',K['new_actual_hypotheses']==0 and K['actual_argument_count']==51)
check('parent_direct_proof_application',norm('have previous := '+parent_name+' '+' '.join(n for n,_ in actual['arguments'])) in norm(S) and 'refine ⟨previous,?_⟩' in S)
check('only_new_p30ten_implication',outer(parts[1]).startswith('P 30 = 10 →') and len(parts)==2)
generic=types[names[0]]
fixed=re.sub(r'\bi\b','30',generic['conclusion'])
fixed=fixed.replace('(30 + 1)','31').replace('(30 + 2)','32').replace('30 + 4','34').replace('30 + 6','36').replace('30 + 2','32')
check('actual_appendix_exact_generic_i30',eq(outer(parts[1]).split('→',1)[1],fixed))
gexp=generic['conclusion'].replace('Matched A V (i + 1) (A (i + 1) - 9)','(A (i + 1) = (A (i + 1) - 9) + 9 * carry A (V - (i + 1)) ∧ carry A ((i + 1) + 1) = carry A (V - (i + 1)))')
check('generic_Matched_literal_exact',eq(gexp,generic['literal_conclusion']))
aexp=parts[1].replace('Matched A V 31 (A 31 - 9)','(A 31 = (A 31 - 9) + 9 * carry A (V - 31) ∧ carry A (31 + 1) = carry A (V - 31))')
check('actual_appendix_Matched_literal_exact',eq(aexp,aparts[1]))
def decls(t):
 ms=list(re.finditer(r'(?m)^(?:private )?(?:theorem|def)\s+(\w+)',t));return {m.group(1):t[m.start():ms[i+1].start() if i+1<len(ms) else len(t)].rstrip() for i,m in enumerate(ms)}
ds=decls(S);refs=decls(F['reference/Rows.lean'].decode())
for n in ['row_bit','row_high','row_low','row_grow']:check('exact_private_copy.'+n,ds[n]==refs[n])
check('only_four_private_copies',re.findall(r'^private theorem (\w+)',S,re.M)==['row_bit','row_high','row_low','row_grow'])
boundary=F['reference/Boundary.lean'].decode();bh,bp,bg=theorem(boundary,'matched_terminal_room')
check('terminal_room_exact_sufficient_hypotheses',arguments(bp)==[('A','Nat → Nat'),('V','Nat'),('i','Nat'),('base','Nat'),('hi','i < V'),('hA0','A 0 ≤ 9'),('hGrowA','carry A V = 1'),('hMatch','Matched A V i base')] and eq(bg,'i + 1 < V'))
semantic_spans={
 'incoming_reflected_quotient':'rw [hAh] at aHigh',
 'same_A_to_P_emission':'rw [hAP (i + 1) (by omega),hAi,hAl,hAh] at he',
 'actual_P_low_carry_from_10':'rw [hPi] at he',
 'same_P_to_U_emission':'rw [hPU (i + 1) (by omega),hPi,lowP] at he',
 'exhaustive_A9_case_split':'by_cases aNine : A (i + 1) = 9',
 'initial_low_carry_normalized':'have he : carry A 1 = (A 0 + carry A 0) / 10 := row_low A 0\n      rw [aZero,Nat.add_zero] at he',
 'A9_width_boundary_indices':'have index : V - (i + 2) = 0 ∨ V - (i + 2) = 1 := by omega',
 'A9_excludes_index0':'rw [h0,aZero] at aFar',
 'A9_excludes_index1':'rw [h1,aOne] at aFar',
 'normal_modulo_bound':'Nat.mod_eq_of_lt (by omega : P (i + 1) + 1 < 10)',
 'normal_same_matched_witness':'have matched : Matched A V (i + 1) (A (i + 1) - 9)',
 'normal_terminal_room_call':'matched_terminal_room A V (i + 1) (A (i + 1) - 9) hi hA0 hGrowA matched',
 'actual_reuses_conditional_width':'have width := room pTen',
 'actual_same_ancestor_call':'same_upper_ten_successor A P U V W L 30 hA hP hWV hLW',
 'actual_normalizes_only_index_addition':'simpa only [Nat.reduceAdd] using result'}
for label,span in semantic_spans.items():check('reviewed_proof_step.'+label,span in S)
cor=json.loads(F['INITIAL_CARRY_NORMALIZATION_CORRECTION.json']);failed=json.loads(F['history/attempt1/LEAN_VERIFICATION.json']);oldS=F['history/attempt1/UpperTenSuccessor.lean'].decode()
check('single_normalization_inverse',S.count(cor['after'])==oldS.count(cor['before'])==1 and S.replace(cor['after'],cor['before'])==oldS)
check('failed_audit_unchanged',F['history/attempt1/UpperTenSuccessorAudit.lean']==F['UpperTenSuccessorAudit.lean'])
for n in names:check('failed_header_unchanged.'+n,theorem(oldS,n)[0]==theorem(S,n)[0])
check('failed_compile_only',failed['status']=='FAILED' and len(failed['stages'])==1 and failed['stages'][0]['returncode']==1 and not failed['stages'][0]['timed_out'])
check('failed_source_and_log_exact',fp(oldS.encode())==failed['source'] and fp(F['history/attempt1/compile.log'])['sha256']==failed['stages'][0]['log_sha256'])
check('failed_no_object','object' not in failed and 'object' not in failed['stages'][0])
check('historical_sorryAx_is_rejected',b'sorryAx' in F['history/attempt1/compile.log'] and b'sorryAx' not in F['compile.log']+F['imported_audit.log'])
E=json.loads(F['OBJECT_ENCODING.json']);carrier=F[E['path']];compressed=base64.b64decode(carrier.strip(),validate=True);obj=gzip.decompress(compressed)
check('carrier_whole_identity',fp(carrier)==E['text_carrier'])
check('gzip_whole_identity',fp(compressed)==E['compressed'])
check('raw_object_whole_identity',fp(obj)==E['object']==R['object']==scope['object'] and obj==(root/'UpperTenSuccessor.olean').read_bytes() and len(obj)==E['decompression_limit_bytes'])
check('actual_three_stage_order',[s['stage'] for s in R['stages']]==['compile','official_replay','imported_audit'] and R['stages']==scope['stages'])
check('configured_limits',R['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864})
runner=F['verify_three_stages.py'].decode()
for marker in ['os.sched_setaffinity(0,{cpu})','resource.setrlimit(resource.RLIMIT_AS,(limits[\'memory_bytes\'],limits[\'memory_bytes\']))','resource.setrlimit(resource.RLIMIT_CPU,(60,60))','resource.setrlimit(resource.RLIMIT_STACK,(limits[\'stack_bytes\'],limits[\'stack_bytes\']))','process.wait(timeout=60)','os.killpg(process.pid,signal.SIGKILL)','preexec_fn=setup']:
 check('runner_enforcement.'+marker,marker in runner)
check('timing_before_posthash',runner.index("'seconds':time.monotonic()-start")<runner.index("'log_sha256':binding(path)"))
tree=ast.parse(runner);deps=None
for node in tree.body:
 if isinstance(node,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='dependency_objects' for t in node.targets):deps=ast.literal_eval(node.value)
check('exact30_dependency_manifest',deps==json.loads(F['DEPENDENCY_OBJECTS.json'])==json.loads(F['INPUT_OBJECT_BINDINGS.json']) and len(deps)==30)
for path,expected in deps.items():check('current_imported_object.'+path,hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()==expected)
check('checked_parent_object_in_imports',old['components']['wrap']['object']['sha256'] in deps.values())
compiler='/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/bin/lean';checker='/workspace/scratch/p196-manager365-native-recovery/runtime36/checker/.lake/build/bin/lean4checker';flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
commands=[[compiler,*flags,'-o','UpperTenSuccessor.olean','UpperTenSuccessor.lean'],[checker,'UpperTenSuccessor'],[compiler,*flags,'UpperTenSuccessorAudit.lean']]
for stage,command in zip(R['stages'],commands):
 n=stage['stage'];check('stage_command.'+n,stage['command']==command)
 check('stage_success.'+n,stage['returncode']==0 and not stage['timed_out'] and 0<stage['seconds']<60)
 check('stage_object.'+n,stage['object']==R['object'])
 check('stage_log.'+n,fp(F[stage['log']])['sha256']==stage['log_sha256'])
 check('stage_imports_unchanged.'+n,stage['dependency_objects_unchanged'] and stage['foundation_sha256_after']==R['foundation']['sha256'])
for label,path in [('compiler',compiler),('checker',checker)]:check('runtime.'+label,fp(pathlib.Path(path).read_bytes())==R['runtime'][label])
foundation=pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/exact38/objects/P196/Foundations/LychrelDigitSums.olean');check('foundation_identity',fp(foundation.read_bytes())==R['foundation'])
check('replay_empty',F['official_replay.log']==b'')
for log in ['compile.log','imported_audit.log']:
 text=F[log].decode();groups=list(re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]\s*",text,re.S))
 check('whole_axiom_log.'+log,''.join(m[0] for m in groups)==text and [m[1] for m in groups]==['P196.Research.UpperTenSuccessor.'+n for n in names])
 check('standard_axioms.'+log,{a.strip() for m in groups for a in m[2].split(',')}==set(R['axioms'])=={'propext','Classical.choice','Quot.sound'})
author=json.loads(F['AUTHOR_DATA_CHECKS.json']);check('author109_saved_only',author['status']=='PASS' and author['count']==len(author['checks'])==109 and not author['failed'] and all(x['passed'] for x in author['checks']))
check('source_only_global_scope',R['full_project_endpoint_compiled'] is False and R['accepted_global_pool_change']==0 and R['P196']=='UNDECIDED')
manifest={n:fp(b) for n,b in F.items()};(OUT/'WHOLE_INPUT_MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
report={'schema':1,'status':'PASS_INDEPENDENT_CHECKED_UPPER_TEN_COMPONENT_REVIEW' if all(r['pass'] for r in records) else 'FAIL','reviewer':'audit_existing','author':'uniform_gluing','candidate':G['candidate'],'author_readback':G['author_readback'],'count':len(records),'failures':sum(not r['pass'] for r in records),'records':records,'source':R['source'],'audit':R['audit'],'object':R['object'],'complete_interfaces':types,'saved_stages':R['stages'],'saved_processes':{'compile_success':1,'official_replay_success':1,'literal_audit_success':1,'failed_compile':1,'total':4,'seconds_including_failed_compile':sum(z['seconds'] for z in R['stages'])+failed['stages'][0]['seconds']},'previous_genuine_review':{'commit':'d3fa5cc6f85f180008fd7477ce9a8199e22ea27b','readback':'15d5cff9a6a30343ea8dfd354c274eff09b8eb47','whole_main':fp(oldpath.read_bytes()),'438_checks_reused_not_rerun':True},'review_execution':{'Lean':0,'official_replay':0,'literal_audit':0,'finite_enumeration':0,'historical_checker':0,'author_checker':0,'independent_DATA_only':True},'qualifications':['This review authenticates saved successful component stages; it does not execute Lean again.','All fifty-one original caller arguments and the entire compact and expanded WrapFilter parent conclusion remain exact. The new P30=10 condition is a conclusion implication, not an additional caller premise.','The A-next=9 width is i+4<=V and i+6<=L; the other matched case gives i+2<V and i+4<L. Both use the same A/P witnesses and original head/growth conditions.','The prior WrapFilter timing qualification remains historical: its 60.363647004-second recorded wrapper span includes posthash work, while wait(timeout=60) returned0 without timeout. No child-only measured wall claim is inherited.','Current limit enforcement is established from the exact saved runner and stage receipts; no separate measured resource-export artifact is present.','The first failed compile and its sorryAx diagnostic are preserved but are not accepted evidence; the single carry-normalization inverse preserves every public type and audit byte.','Frozen offline publication-null/current-review-null fields are historical preparation states; current immutable publication is bound separately.','All48 complete local author bodies match immutable Git leaf identities. Four core texts plus the author readback were additionally read whole from Git; no all48 fresh-fetch claim.','Neither branch closure nor full-original196 endpoint compilation or a pool change is claimed.'],'full_original196_endpoint_compiled':False,'branch_closure':False,'accepted_global_pool_change':0,'P196':'UNDECIDED'}
(OUT/'INDEPENDENT_COMPONENT_REVIEW.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'status':report['status'],'count':report['count'],'failures':report['failures'],'failed':[r for r in records if not r['pass']]}))
raise SystemExit(bool(report['failures']))
