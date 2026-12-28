import base64, gzip, hashlib, json, pathlib, re, stat
OUT = pathlib.Path(__file__).resolve().parent
records = []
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
base=pathlib.Path('/workspace/scratch/root64-normal-one-fourteen-filtered-0001')
br=pathlib.Path('/home/agent/audit-normal-one-fourteen-filtered-review-0001')
old=jf(br/'INDEPENDENT_COMPONENT_REVIEW.json');bs=(base/'NormalOneFourteenFiltered.lean').read_text();ba=(base/'NormalOneFourteenFilteredAudit.lean').read_text()
check('reuse.genuine47_identity',fp((br/'INDEPENDENT_COMPONENT_REVIEW.json').read_bytes())['sha256']=='99cb3bf85f9fe66808417528ee499e3b21a0c71b2e7511eaa9990e91e4a0e927')
check('reuse.genuine47_result',old['count']==276 and old['failures']==0)
for label,name in [('source','NormalOneFourteenFiltered.lean'),('audit','NormalOneFourteenFilteredAudit.lean'),('object','NormalOneFourteenFiltered.olean')]:
 check('reuse.genuine47_'+label,fp((base/name).read_bytes())==old['inputs'][label])
# Only parsing helpers were copied. The historical 276-record checker is never executed.
configs=[{'tag':'next','folder':'next-ancestor','module':'NormalOneFourteenNextAncestor','names':['same_self_matched_low_zero_successor','same_u26_nine_one_fourteen_next_ancestor'],'arity':20,'deps':28,'history':'unused_private_binder01','commit':'1bd765862bff3c1351d5630cf453a1db853937d3','root':'research/checkpoints/f86-normal-one-fourteen-next-ancestor'}, {'tag':'wrap','folder':'wrap-filter','module':'NormalOneFourteenWrapFilter','names':['same_fourteen_wrap_next_rows','same_u26_nine_one_fourteen_wrap_filters'],'arity':15,'deps':29,'history':'actual_index_normalization01','commit':'1d5b1412556086062e6830687863f54a0b96b067','root':'research/checkpoints/f86-normal-one-fourteen-wrap-filters'}]
C={};timing=[]
for cfg in configs:
 tag=cfg['tag'];mod=cfg['module'];names=cfg['names'];root=pathlib.Path('/workspace/scratch/root64-normal-one-fourteen-'+cfg['folder']+'-0001');packet=root/'packet'
 M=jf(root/'PACKET_MANIFEST.json');F={p:(packet/p).read_bytes() for p in M}
 check(tag+'.packet_domain',len(M)==34 and set(M)=={str(p.relative_to(packet)) for p in packet.rglob('*') if p.is_file()})
 for p,b in F.items(): check(tag+'.whole.'+p,fp(b)==M[p] and stat.S_ISREG((packet/p).stat().st_mode) and not (packet/p).is_symlink())
 S=F[mod+'.lean'].decode();A=F[mod+'Audit.lean'].decode();R=json.loads(F['LEAN_VERIFICATION.json']);P=json.loads(F['COMPONENT_REPORT.json']);I=json.loads(F['PUBLIC_INTERFACES.json']);K=json.loads(F['PARENT_CONCLUSION_PRESERVATION.json'])
 for label,name in [('source',mod+'.lean'),('audit',mod+'Audit.lean')]:check(tag+'.'+label+'.identity',fp(F[name])==R[label]==P[label] and F[name]==(root/name).read_bytes())
 check(tag+'.source_import',re.findall(r'^import (.+)',S,re.M)==['NormalOneFourteenFiltered' if tag=='next' else 'NormalOneFourteenNextAncestor'])
 check(tag+'.audit_import',re.findall(r'^import (.+)',A,re.M)==[mod])
 check(tag+'.public_domain',re.findall(r'^theorem (\w+)',S,re.M)==names and re.findall(r'^theorem (\w+)',A,re.M)==['literal_'+n for n in names])
 check(tag+'.no_untrusted_proofs',not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',S+A))
 check(tag+'.source_options','set_option autoImplicit false' in S and 'set_option Elab.async false' in S)
 for n in names:
  h,p,g=theorem(S,n);ah,ap,ag=theorem(A,'literal_'+n);args=arguments(p);aargs=arguments(ap)
  check(tag+'.header.'+n,h==I[n]['header']==P['interfaces'][n]['header'])
  check(tag+'.literal_header.'+n,ah==I[n]['literal_audit_header']==P['interfaces'][n]['literal_audit_header'])
  check(tag+'.arguments.'+n,[x[0] for x in args]==I[n]['argument_names']==[x[0] for x in aargs])
  for (arg,ty),(_,aty) in zip(args,aargs):
   if arg not in ['hMatch','hRows']:check(tag+'.binder.'+n+'.'+arg,eq(ty,aty))
  check(tag+'.literal_application.'+n,norm(n+' '+' '.join(I[n]['argument_names'])) in norm(A))
 check(tag+'.arity',len(arguments(theorem(S,names[0])[1]))==cfg['arity'] and len(arguments(theorem(S,names[1])[1]))==51)
 ps=bs if tag=='next' else C['next']['S'];pa=ba if tag=='next' else C['next']['A'];pn='same_u26_nine_one_fourteen_filtered_successor' if tag=='next' else configs[0]['names'][1]
 con=conjuncts(theorem(S,names[1])[2]);acon=conjuncts(theorem(A,'literal_'+names[1])[2])
 check(tag+'.two_conjuncts',len(con)==len(acon)==2)
 check(tag+'.whole_parent_source',eq(con[0],theorem(ps,pn)[2]))
 check(tag+'.whole_parent_literal',eq(acon[0],theorem(pa,'literal_'+pn)[2]))
 check(tag+'.unchanged51',arguments(theorem(S,names[1])[1])==arguments(theorem(ps,pn)[1]))
 check(tag+'.parent_binding',fp(ps.encode())['sha256']==K['parent_source_sha256'])
 check(tag+'.parent_direct_value','refine ⟨previous,?_⟩' in S and norm('have previous := '+pn+' '+' '.join(K['arguments_unchanged'])) in norm(S))
 check(tag+'.no_added_actual_premise',P['new_actual_caller_premises']==0 and K.get('new_actual_premises',K.get('new_actual_hypotheses'))==0)
 check(tag+'.guarded_appendix',outer(con[1]).startswith('P 30 ≤ 7 →'))
 hist='history/'+cfg['history']+'/';failed=json.loads(F[hist+'LEAN_VERIFICATION.json'])
 check(tag+'.failed_compile_only',failed['status']=='FAILED' and len(failed['stages'])==1 and failed['stages'][0]['stage']=='compile' and failed['stages'][0]['returncode']==1 and not failed['stages'][0]['timed_out'])
 check(tag+'.failed_log',fp(F[hist+'compile.log'])==failed['stages'][0]['log_binding'])
 check(tag+'.failed_no_object','object' not in failed and 'object' not in failed['stages'][0])
 check(tag+'.failed_audit_unchanged',F[hist+mod+'Audit.lean']==F[mod+'Audit.lean'])
 for n in names:check(tag+'.failed_public_header_exact.'+n,theorem(F[hist+mod+'.lean'].decode(),n)[0]==theorem(S,n)[0])
 if tag=='next':
  before='(ha : a ≤ 18) (hAlpha : alpha ≤ 1) (hBeta : beta ≤ 1)';after='(ha : a ≤ 18) (hAlpha : alpha ≤ 1) (_hBeta : beta ≤ 1)'
  check(tag+'.one_binder_inverse',S.count(after)==1 and S.replace(after,before)==F[hist+mod+'.lean'].decode())
  check(tag+'.failed_unused_binder','unused variable `hBeta`' in F[hist+'compile.log'].decode() and b'sorryAx' not in F[hist+'compile.log'])
 else:
  additions=['have pHi : P 31 ≤ P 30 + 9 := normal.2.1','have pNext : P 31 + 1 = P 30 := lower.2.1','have uNext : U 31 = 2 * P 30 + 1 := upper.2.1','have pLo : P 30 ≤ P 31 := normal.1','have uNext : U 31 + 1 = 2 * P 30 := lower.2.2.1','have pNext : P 31 = P 30 + 10 := upper.1'];inv=S
  for line in additions:
   check(tag+'.projection.'+line,inv.count('      · '+line+'\n        omega')==1);inv=inv.replace('      · '+line+'\n        omega','      · omega')
  check(tag+'.six_projection_inverse',inv==F[hist+mod+'.lean'].decode())
  check(tag+'.failed_six_omega_errors',F[hist+'compile.log'].count(b'error: omega could not prove the goal:')==6 and b'sorryAx' in F[hist+'compile.log'])
 E=json.loads(F['OBJECT_ENCODING.json']);parts=[]
 for part in E['parts']:
  b=F[part['path']];data=base64.b64decode(b[:-1],validate=True)
  check(tag+'.carrier.'+part['path'],b.endswith(b'\n') and b.count(b'\n')==1 and fp(b)==part['text'] and fp(data)==part['decoded']);parts.append(data)
 compressed=b''.join(parts);obj=gzip.decompress(compressed)
 check(tag+'.compressed_identity',fp(compressed)==E['compressed'])
 check(tag+'.object_identity',fp(obj)==E['object']==R['object']==P['object'] and obj==(root/(mod+'.olean')).read_bytes())
 check(tag+'.stage_domain',[s['stage'] for s in R['stages']]==['compile','official_replay','imported_audit'] and R['stages']==P['actual_stages'])
 check(tag+'.configured_limits',R['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864})
 runner=F['verify_three_stages.py'].decode()
 check(tag+'.runner_wait_and_cpu','try:rc=proc.wait(timeout=60)' in runner and 'resource.setrlimit(resource.RLIMIT_CPU,(60,60))' in runner and 'timed_out=True;os.killpg(proc.pid,signal.SIGKILL)' in runner)
 check(tag+'.timer_includes_postchecks',runner.index('started=time.monotonic()')<runner.index('proc=subprocess.Popen')<runner.index('proc.wait(timeout=60)')<runner.index('after={p:binding(p) for p in deps}')<runner.index("'seconds':time.monotonic()-started"))
 for s in R['stages']:
  stage=s['stage'];measured=json.loads(F[s['resource_receipt_file']])
  check(tag+'.stage_success.'+stage,s['returncode']==0 and s['timed_out'] is False and s['seconds']>0)
  check(tag+'.stage_log.'+stage,fp(F[s['log']])==s['log_binding'])
  check(tag+'.stage_resources.'+stage,fp(F[s['resource_receipt_file']])==s['resource_receipt'] and measured['cpu']==[60,60] and measured['memory']==[8589934592]*2 and measured['stack']==[67108864]*2 and len(measured['affinity'])==1)
  check(tag+'.stage_object.'+stage,s['object']==R['object'])
  check(tag+'.stage_prepost.'+stage,all(s[k] is True for k in ['dependency_objects_unchanged','foundation_unchanged','runtime_unchanged']))
  if s['seconds']>=60:timing.append({'component':mod,'stage':stage,'saved_total_seconds':s['seconds'],'configured_wait_seconds':60,'returncode':s['returncode'],'timed_out':s['timed_out'],'child_only_elapsed_seconds':None,'meaning':'Timer includes setup and post-exit dependency/Foundation/runtime hashing. No measured child-only wall duration below60 is asserted.'})
 check(tag+'.replay_empty',F['official_replay.log']==b'')
 for log,prefix in [('compile.log','P196.Research.'+mod+'.'),('imported_audit.log','P196.Research.'+mod+'Audit.literal_')]:
  text=F[log].decode();pattern=r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]";found=re.findall(pattern,text)
  check(tag+'.axioms_names.'+log,[n for n,_ in found]==[prefix+n for n in names])
  check(tag+'.axioms_standard.'+log,all(set(x.strip() for x in ax.split(',') if x.strip())<={'propext','Classical.choice','Quot.sound'} for _,ax in found) and 'sorryAx' not in text)
  check(tag+'.complete_log.'+log,re.sub(pattern,'',text).strip()=='')
 deps=json.loads(F['INPUT_OBJECT_BINDINGS.json'])
 check(tag+'.dependency_domain',len(deps)==cfg['deps'] and set(deps)==set(R['dependency_objects_before']))
 for path,sha in deps.items():check(tag+'.dependency.'+path,fp(pathlib.Path(path).read_bytes())==R['dependency_objects_before'][path] and sha==R['dependency_objects_before'][path]['sha256'])
 runtime=pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
 for key,path in [('compiler',runtime/'lean4/bin/lean'),('checker',runtime/'checker/.lake/build/bin/lean4checker')]:check(tag+'.runtime.'+key,fp(path.read_bytes())==R['runtime'][key])
 foundation=pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/exact38/objects/P196/Foundations/LychrelDigitSums.olean')
 check(tag+'.foundation',fp(foundation.read_bytes())==R['foundation'])
 check(tag+'.saved_process_count',R['native_processes_started']==R['launch_attempts']==3 and failed['native_processes_started']==1)
 check(tag+'.no_old_runs',R['old_stage_reruns']==R['provider_calls']==R['accepted_pool_change']==0)
 check(tag+'.no_full_original',R['full_original196_endpoint_compiled'] is False and P['full_original196_endpoint_compiled'] is False and R['P196']=='UNDECIDED')
 C[tag]={'config':cfg,'S':S,'A':A,'receipt':R,'failed':failed,'report':P,'interfaces':I,'preservation':K,'manifest':M,'manifest_binding':fp((root/'PACKET_MANIFEST.json').read_bytes()),'conj':con,'aconj':acon}
n=C['next'];w=C['wrap'];ns=n['S'];na=n['A'];ws=w['S'];wa=w['A'];ngname=configs[0]['names'][0]
ng=theorem(ns,ngname)[2];nag=theorem(na,'literal_'+ngname)[2]
matched='Matched A V (i + 1) (P (i + 1) - P i)'
expanded='(A (i + 1) = P (i + 1) - P i + 9 * carry A (V - (i + 1)) ∧ carry A ((i + 1) + 1) = carry A (V - (i + 1)))'
check('next.audit_matched_conclusion',ng.count(matched)==1 and eq(ng.replace(matched,expanded),nag))
check('next.audit_matched_assumption',eq(dict(arguments(theorem(na,'literal_'+ngname)[1]))['hMatch'],'A i = P i + 9 * carry A (V - i) ∧ carry A (i + 1) = carry A (V - i)'))
check('next.audit_specialized_appendix',eq(n['aconj'][1],'P 30 ≤ 7 → '+subst(nag,{'i':'30'},False)))
check('next.source_specialized_appendix',eq(n['conj'][1],'P 30 ≤ 7 → '+subst(ng,{'i':'30'},False)))
for label,spans in {
 'same_history_transfer':['same_matched_ancestor_transfer A P V i (P i) hA hi hGrowA hAP (by omega) hMatch'],
 'growing_emission':['rw [hPU (i + 1) (by omega),hLow,Nat.add_zero] at e'],
 'normal_match_room':['matched_terminal_room A V (i + 1) (P (i + 1) - P i) hi hA0 hGrowA nextMatch'],
 'upper_room':['have notZero : V - (i + 2) ≠ 0','have notOne : V - (i + 2) ≠ 1','change (A 0 + 0) / 10 = 0','upper_room A V i hA0 delta1'],
 'current_low_derived':['have e : carry P 31 = (P 30 + carry P 30) / 10 := rfl','row_bit P W 30 hP'],
 'old_upper_excluded':['rcases ports with normal | upper\n    · exact normal.2.2.2.2.2\n    · omega']}.items():check('next.proof.'+label,all(x in ns for x in spans))
fd=bs.split('def FourteenFilteredRows (q u t r z a b c : Nat) : Prop :=\n',1)[1].split('\n\nprivate theorem',1)[0]
wd=ws.split('def FourteenWrapRows (k q u t r z a b c : Nat) : Prop :=\n',1)[1].split('\n\nprivate theorem',1)[0]
vals={'q':'Q U L i','u':'U (i + 1)','t':'T U L (i + 1)','r':'R U L (i + 1)','z':'Q U L (i + 1)','a':'carry U (L - (i + 2))','b':'carry (T U L) (L - (i + 2))','c':'carry (R U L) (L - (i + 2))'}
wga=theorem(wa,'literal_'+configs[1]['names'][0])
check('wrap.audit_full47_hypothesis',eq(dict(arguments(wga[1]))['hRows'],subst(fd,vals)))
check('wrap.audit_full18_goal',eq(wga[2],subst(wd,vals)))
av={'q':'Q U L 29','u':'U 30','t':'T U L 30','r':'R U L 30','z':'Q U L 30','a':'carry U (L - 31)','b':'carry (T U L) (L - 31)','c':'carry (R U L) (L - 31)'}
upper=subst(subst(wd,av),{'k':'7'},False);lower=subst(subst(wd,av),{'k':'9'},False)
expected='P 30 ≤ 7 → (P 31 = P 30 + 10 → '+upper+') ∧ (P 31 + 1 = P 30 → '+lower+')'
check('wrap.audit_guarded18_actual',eq(w['aconj'][1],expected))
check('wrap.audit_no_alias_shortcut',all(x not in wa for x in ['Matched A V','FourteenNextValues (','FourteenAncestorRows (','HighExitBad (','FourteenFilteredRows (','FourteenWrapRows ']))
rows=jf(base/'RECORDED_SCALAR_ROWS.json')['rows'];selected={}
pat=r'q = (\d+) ∧ u = (\d+) ∧ t = (\d+) ∧ r = (\d+) ∧ z = (\d+) ∧ a = (\d+) ∧ b = (\d+) ∧ c = (\d+)'
for k,count in [('7',10),('9',8)]:
 block=wd.split('k = '+k+' ∧',1)[1]
 if k=='7':block=block.split('k = 9 ∧',1)[0]
 parsed=[list(map(int,x)) for x in re.findall(pat,block)];expectedrows=[]
 for q,inds in w['preservation']['exact_selected_indices_in_checked47'][k].items():expectedrows.extend([[int(q)]+rows[q][i] for i in inds])
 check('wrap.saved_selection.'+k,parsed==expectedrows)
 check('wrap.selected_count_unique.'+k,len(parsed)==len(set(map(tuple,parsed)))==count)
 selected[k]=parsed
for label,spans in {
 'underflow_guard':['have ne : n = 2 * u - k := by omega','subst n','at hAffine hu ht hr ⊢'],
 'low_transport':['rw [hUl] at e','rw [hTl,Nat.add_zero] at e','[T,lowU,Nat.add_assoc]','[R,lowT,Nat.add_assoc]'],
 'back_indices':['row_high U L (i + 2) hU hi','row_high (T U L) L (i + 2) hT hi','row_high (R U L) L (i + 2) hR hi','carry U (L - (i + 3))'],
 'actual_upper_affine':['have affine : U 31 + 7 = 2 * U 30','same_fourteen_wrap_next_rows U L 29 7','ul30 tl30 rows (Or.inl rfl) affine'],
 'actual_lower_affine':['have affine : U 31 + 9 = 2 * U 30','same_fourteen_wrap_next_rows U L 29 9','ul30 tl30 rows (Or.inr rfl) affine']}.items():check('wrap.proof.'+label,all(x in ws for x in spans))
check('wrap.scalar_three_closed_groups',ws.count('subst v w <;> simp [FourteenWrapRows] at hAffine hu ht hr ⊢')==3)
check('timing.qualification_exact_domain',len(timing)==1 and timing[0]['component']=='NormalOneFourteenWrapFilter' and timing[0]['stage']=='compile')
summary={}
for t,c in C.items():
 summary[t]={'candidate':{'commit':c['config']['commit'],'root':c['config']['root']},'source':c['receipt']['source'],'audit':c['receipt']['audit'],'object':c['receipt']['object'],'complete_interfaces':c['interfaces'],'packet_manifest':c['manifest'],'manifest_binding':c['manifest_binding'],'dependencies':c['receipt']['dependency_objects_before'],'dependency_count':c['receipt']['dependency_count'],'stages':c['receipt']['stages'],'failed_attempt':{'history':c['config']['history'],'stages':c['failed']['stages']},'arity':[c['config']['arity'],51]}
qualifications=[
 'The exact four public interfaces are reviewed: generic20/generic15 and the same51 actual-history arguments. These are conditional component theorems, not a newly compiled full original196 endpoint.',
 'The genuine47-row review de1d9739/55fe1cb0 is reused by exact source, audit and object identities. Its276-record suite is not rerun.',
 'The ten upper and eight lower rows are necessary restrictions under P30<=7 and the corresponding P31 wrap equality. They are not unconditional restrictions on every47-row case, realizability, an induction invariant or branch closure.',
 'Both rejected compile attempts are retained. NextAncestor changes only an unused private binder name; WrapFilter adds six typed projections normalizing30+1 to31. Public statements and literal audits are unchanged.',
 'The rejected WrapFilter log contains sorryAx in the failed actual theorem. No accepted object was recorded for that attempt. Current source/replay/audit bind one exact object and only standard axioms.',
 'Saved stage seconds span setup, process wait and post-exit hashing. WrapFilter compile reports60.363647004000086s, return0 and timed_outfalse. The runner configures wait(timeout=60) and measured CPU60/8GiB/1CPU/64MiBstack. Child-only elapsed wall time is not separately measured or asserted below60.',
 'child_maxrss_kib_cumulative is cumulative child usage, not an isolated per-stage peak.',
 'Frozen author source_commit:null, Git_publication_pending_shared_quota:true and independent_review_pending:true are historical preparation fields; exact current Git author locators are separately bound without changing frozen author bytes.',
 'Review executed DATA identity and literal-interface checks only. No Lean, replay, literal audit, finite enumeration, native gate, original provider, compact decoder or success verifier ran in this review.'
]
result={'schema':1,'status':'PASS_SAVED_COMPONENT_EXTENSION_REVIEW_WITH_TIMING_QUALIFICATION' if all(x['pass'] for x in records) else 'FAILED_DATA_REVIEW','reviewer':'/root/audit_existing','author':'/root','count':len(records),'failures':sum(not x['pass'] for x in records),'records':records,'components':summary,'selected_rows':selected,'timing_qualification':timing,'qualifications':qualifications,'previous_genuine_review':{'commit':'de1d9739dde6908fd950e6081e3301015050a6b8','root':'research/checkpoints/f86-normal-one-fourteen-filtered-independent-component-review-20261225','readback':'55fe1cb0f522f7455dde0069dd5ea5f9ac815d33','main':fp((br/'INDEPENDENT_COMPONENT_REVIEW.json').read_bytes()),'reused_records':276,'rerun_records':0},'review_execution':{k:0 for k in ['lean','official_replay','literal_audit','finite_enumeration','native_gate','original_provider','compact_decoder','success_verifier']},'saved_process_accounting':{'successful_stages':6,'failed_compile_processes':2,'processes':8,'total_recorded_seconds':sum(sum(s['seconds'] for s in c['receipt']['stages'])+sum(s['seconds'] for s in c['failed']['stages']) for c in C.values())},'full_original196_endpoint_compiled':False,'branch_closure':False,'P196':'UNDECIDED'}
(OUT/'INDEPENDENT_COMPONENT_REVIEW.json').write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n')
(OUT/'WHOLE_INPUT_MANIFEST.json').write_text(json.dumps({t:{'candidate':summary[t]['candidate'],'files':c['manifest']} for t,c in C.items()},indent=2)+'\n')
(OUT/'REVIEW_INPUT_RECIPE.json').write_text(json.dumps({'schema':1,'entry':'python review_saved_extension.py','kind':'DATA_ONLY','components':[{'local_root':'/workspace/scratch/root64-normal-one-fourteen-'+c['folder']+'-0001','module':c['module'],'commit':c['commit'],'root':c['root'],'manifest':'PACKET_MANIFEST.json','packet':'packet'} for c in configs],'baseline_review':str(br),'baseline_component':str(base),'external_imported_objects':'Exact INPUT_OBJECT_BINDINGS.json entries, read as bytes only','no_execution_of_supplied_runners':True},indent=2)+'\n')
print(json.dumps({'status':result['status'],'count':len(records),'failures':[x for x in records if not x['pass']],'main':fp((OUT/'INDEPENDENT_COMPONENT_REVIEW.json').read_bytes())},ensure_ascii=False))
