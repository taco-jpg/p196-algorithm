import base64, gzip, hashlib, json, pathlib, re, stat

ROOT = pathlib.Path('/workspace/scratch/root64-normal-one-fourteen-filtered-0001')
PACKET = ROOT / 'packet'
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

manifest = json.loads((ROOT/'PACKET_MANIFEST.json').read_text())
files = {p: (PACKET/p).read_bytes() for p in manifest}
check('packet.exact_path_domain', set(manifest) == {str(p.relative_to(PACKET)) for p in PACKET.rglob('*') if p.is_file()})
for path, data in files.items():
    check('packet.whole.'+path, fp(data) == manifest[path])
    check('packet.regular.'+path, stat.S_ISREG((PACKET/path).stat().st_mode) and not (PACKET/path).is_symlink())
source = files['NormalOneFourteenFiltered.lean'].decode()
audit = files['NormalOneFourteenFilteredAudit.lean'].decode()
receipt = json.loads(files['LEAN_VERIFICATION.json'])
report = json.loads(files['COMPONENT_REPORT.json'])
interfaces = json.loads(files['PUBLIC_INTERFACES.json'])
pres = json.loads(files['PARENT_CONCLUSION_PRESERVATION.json'])
saved_rows = json.loads(files['RECORDED_SCALAR_ROWS.json'])
names = ['same_fourteen_filtered_next_rows', 'same_u26_nine_one_fourteen_filtered_successor']

check('source.exact', fp(source.encode()) == receipt['source'] == report['source'])
check('audit.exact', fp(audit.encode()) == receipt['audit'] == report['audit'])
check('source.import', source.splitlines()[0] == 'import FrameHighExitNext')
check('audit.import', audit.splitlines()[0] == 'import NormalOneFourteenFiltered')
check('source.public_theorem_domain', re.findall(r'^theorem (\w+)', source, re.M) == names)
check('audit.public_theorem_domain', re.findall(r'^theorem (\w+)', audit, re.M) == ['literal_'+n for n in names])
check('source.no_untrusted_proof', not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b', source))
check('audit.no_untrusted_proof', not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b', audit))
for n in names:
    h,p,g = theorem(source,n)
    ah,ap,ag = theorem(audit,'literal_'+n)
    check('interfaces.source.'+n, h == interfaces[n]['header'])
    check('interfaces.audit.'+n, ah == interfaces[n]['literal_audit_header'])
    args = arguments(p)
    aargs = arguments(ap)
    check('interfaces.arguments.'+n, [x[0] for x in args] == interfaces[n]['argument_names'] == [x[0] for x in aargs])
    for (arg, ty), (_, aty) in zip(args, aargs):
        if arg not in ('hCuts','hFilter'):
            check('audit.argument.'+n+'.'+arg, norm(ty) == norm(aty))
    expected_call = n+' '+' '.join(interfaces[n]['argument_names'])
    check('audit.direct_call.'+n, norm(expected_call) in norm(audit))
check('arguments.generic15', len(arguments(theorem(source,names[0])[1])) == 15)
check('arguments.actual51', len(arguments(theorem(source,names[1])[1])) == 51)

definition = source.split('def FourteenFilteredRows (q u t r z a b c : Nat) : Prop :=\n',1)[1].split('\n\nprivate theorem',1)[0]
row_pattern = r'u = (\d+) ∧ t = (\d+) ∧ r = (\d+) ∧ z = (\d+) ∧ a = (\d+) ∧ b = (\d+) ∧ c = (\d+)'
for q,next_q,count in [(14,15,17),(15,16,15),(16,None,15)]:
    block = definition.split('q = '+str(q)+' ∧',1)[1]
    if next_q is not None:
        block = block.split('q = '+str(next_q)+' ∧',1)[0]
    parsed = [list(map(int,m)) for m in re.findall(row_pattern,block)]
    check('rows.exact_recorded.'+str(q), parsed == saved_rows['rows'][str(q)])
    check('rows.count.'+str(q), len(parsed) == count)
    check('rows.unique.'+str(q), len(set(map(tuple,parsed))) == count)

def substituted(body, values):
    return re.sub(r'\b(q|u|t|r|z|a|b|c)\b',lambda m:'('+values[m[0]]+')',body)

generic_values = dict(zip(['q','u','t','r','z','a','b','c'],
 ['Q U L i','U (i + 1)','T U L (i + 1)','R U L (i + 1)','Q U L (i + 1)',
  'carry U (L - (i + 2))','carry (T U L) (L - (i + 2))','carry (R U L) (L - (i + 2))']))
check('audit.full_generic_rows', norm(theorem(audit,'literal_'+names[0])[2]) == norm(substituted(definition,generic_values)))
actual_values = dict(zip(['q','u','t','r','z','a','b','c'],
 ['Q U L 29','U 30','T U L 30','R U L 30','Q U L 30','carry U (L - 31)','carry (T U L) (L - 31)','carry (R U L) (L - 31)']))
actual_conj = conjuncts(theorem(source,names[1])[2])
audit_conj = conjuncts(theorem(audit,'literal_'+names[1])[2])
check('actual.three_top_conjuncts', len(actual_conj) == len(audit_conj) == 3)
check('audit.full_actual_rows', norm(audit_conj[1]) == norm(substituted(definition,actual_values)))
check('audit.width_conclusion_exact', norm(actual_conj[2]) == norm(audit_conj[2]) == norm('(P 30 = 10 → 33 ≤ V ∧ 35 ≤ L)'))

parent_dir = pathlib.Path('/workspace/scratch/root64-frame-high-exit-next-0001')
parent_source = (parent_dir/'FrameHighExitNext.lean').read_text()
parent_audit = (parent_dir/'FrameHighExitNextAudit.lean').read_text()
parent_name = 'same_u26_nine_one_fourteen_future_restrictions'
ph,pp,pg = theorem(parent_source,parent_name)
pah,pap,pag = theorem(parent_audit,'literal_'+parent_name)
check('parent.header', ph == pres['parent_source_header'])
check('parent.literal_header', pah == pres['parent_literal_header'])
check('parent.actual_arguments_exact', arguments(pp) == arguments(theorem(source,names[1])[1]))
check('parent.complete_conclusion', norm(outer(actual_conj[0])) == norm(outer(pg)))
check('parent.complete_literal_conclusion', norm(outer(audit_conj[0])) == norm(outer(pag)))
check('parent.retained_direct_value', 'refine ⟨previous,?_⟩' in source and ('have previous := '+parent_name+' '+' '.join(pres['arguments_unchanged'])) in source)
check('parent.no_new_actual_inputs', report['new_actual_inputs'] == pres['new_hypotheses'] == 0)
check('width.upper_case_proof', all(s in source for s in ['rcases ports with normal | upper','have low1 : carry A 1 = 0 := by simp only [carry,hA0]','have not32 : V ≠ 32 := by','change carry A 1 = 1 at delta']))
check('transport.bound_scalar_arguments', 'hCuts eu et er emitT emitR emitQ hFilter' in source)
check('transport.current_low_carries', all(s in source for s in ['[T,hUl,Nat.add_assoc]','[R,hTl,Nat.add_zero,Nat.add_assoc]','[Q,hRl,Nat.add_assoc]']))
check('transport.next_reflected_indices', all(s in source for s in ['row_high U L (i + 1)','row_high (T U L) L (i + 1)','row_high (R U L) L (i + 1)']))
check('transport.current_cuts_from_actual_parent', 'simpa only [hFourteen] using rowData' in source and 'unfold OneNextRows at rows' in source)

history = 'history/missing_namespace01/'
failed = json.loads(files[history+'LEAN_VERIFICATION.json'])
check('history.failed_stage_only', failed['status']=='FAILED' and len(failed['stages'])==1 and failed['stages'][0]['returncode']==1)
check('history.failed_log_binding', fp(files[history+'compile.log']) == failed['stages'][0]['log_binding'])
check('history.failed_object_absent', 'object' not in failed and 'object' not in failed['stages'][0])
check('history.sorry_is_failed_only', b'sorryAx' in files[history+'compile.log'] and b'sorryAx' not in files['compile.log']+files['imported_audit.log'])
opening = 'open P196.Research.UpperMismatchOneSuccessor\n'
for name in ['NormalOneFourteenFiltered.lean','NormalOneFourteenFilteredAudit.lean']:
    current = files[name].decode()
    check('history.exact_namespace_inverse.'+name, current.count(opening)==1 and current.replace(opening,'') == files[history+name].decode())

encoding=json.loads(files['OBJECT_ENCODING.json'])
compressed=[]
for part in encoding['parts']:
    text=files[part['path']]
    check('carrier.text.'+part['path'], fp(text)==part['text'] and text.endswith(b'\n') and text.count(b'\n')==1)
    data=base64.b64decode(text[:-1],validate=True)
    check('carrier.decoded_part.'+part['path'],fp(data)==part['decoded'])
    compressed.append(data)
compressed=b''.join(compressed)
check('carrier.whole_gzip',fp(compressed)==encoding['compressed'])
obj=gzip.decompress(compressed)
check('carrier.whole_object',fp(obj)==encoding['object']==receipt['object']==report['object'])
check('carrier.actual_local_object',obj==(ROOT/'NormalOneFourteenFiltered.olean').read_bytes())

check('stages.exact_domain',[s['stage'] for s in receipt['stages']]==['compile','official_replay','imported_audit'])
check('stages.exact_report',receipt['stages']==report['actual_stages'])
check('limits.exact',receipt['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864})
for stage in receipt['stages']:
    n=stage['stage']
    check('stage.pass.'+n,stage['returncode']==0 and not stage['timed_out'] and 0<stage['seconds']<60)
    check('stage.same_object.'+n,stage['object']==encoding['object'])
    check('stage.log.'+n,fp(files[stage['log']])==stage['log_binding'])
    check('stage.resources_hash.'+n,fp(files[stage['resource_receipt_file']])==stage['resource_receipt'])
    measured=json.loads(files[stage['resource_receipt_file']])
    check('stage.resources.'+n,measured['memory']==[8589934592]*2 and measured['cpu']==[60]*2 and measured['stack']==[67108864]*2 and len(measured['affinity'])==1)
    check('stage.prepost.'+n,stage['dependency_objects_unchanged'] and stage['foundation_unchanged'] and stage['runtime_unchanged'])
check('stages.replay_empty',files['official_replay.log']==b'')
for log,prefix in [('compile.log','P196.Research.NormalOneFourteenFiltered.'),('imported_audit.log','P196.Research.NormalOneFourteenFilteredAudit.literal_')]:
    found=re.findall(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]",files[log].decode())
    check('axioms.endpoints.'+log,[x[0] for x in found]==[prefix+n for n in names])
    check('axioms.standard_only.'+log,all(set(a.strip() for a in x[1].split(',') if a.strip())<= {'propext','Classical.choice','Quot.sound'} for x in found))
    check('axioms.complete_log.'+log,re.sub(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]",'',files[log].decode()).strip()=='')
deps=json.loads(files['INPUT_OBJECT_BINDINGS.json'])
check('dependencies.exact_domain',len(deps)==27 and set(deps)==set(receipt['dependency_objects_before']))
for p,sha in deps.items():
    check('dependency.whole.'+p,fp(pathlib.Path(p).read_bytes())==receipt['dependency_objects_before'][p] and sha==receipt['dependency_objects_before'][p]['sha256'])
runtime=pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
for key,path in [('compiler',runtime/'lean4/bin/lean'),('checker',runtime/'checker/.lake/build/bin/lean4checker')]:
    check('runtime.whole.'+key,fp(path.read_bytes())==receipt['runtime'][key])
foundation=pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/exact38/objects/P196/Foundations/LychrelDigitSums.olean')
check('foundation.whole',fp(foundation.read_bytes())==receipt['foundation'])
check('scope.no_full_original_native',receipt['full_original196_endpoint_compiled'] is False and report['full_original196_endpoint_compiled'] is False)
check('scope.no_global_result',report['global_closure'] is False and report['P196']=='UNDECIDED')
check('scope.no_realizability',report['surviving_rows_realizability_claimed'] is False)
check('scope.no_review_execution',receipt['accepted_pool_change']==receipt['old_stage_reruns']==receipt['provider_calls']==0)

result={'schema':1,'status':'PASS_LOCAL_SAVED_COMPONENT_REVIEW' if all(r['pass'] for r in records) else 'FAILED_LOCAL_DATA_REVIEW',
 'count':len(records),'failures':sum(not r['pass'] for r in records),'records':records,
 'review_execution':{'lean':0,'official_replay':0,'imported_audit':0,'finite_enumeration':0,'provider_calls':0,'github_calls':0},
 'inputs':{'packet_manifest':fp((ROOT/'PACKET_MANIFEST.json').read_bytes()),'source':receipt['source'],'audit':receipt['audit'],'object':receipt['object']},
 'saved_process_accounting':{'completed':3,'failed':1,'total_seconds':sum(s['seconds'] for s in receipt['stages'])+failed['stages'][0]['seconds']},
 'complete_interfaces':interfaces,'packet_bodies':manifest,
 'qualifications':['Local complete-body review while GitHub publication remains paused by shared quota.','The author executed compile, replay and imported literal audit; this reviewer inspected saved outputs and reconstructed the saved object without rerunning any Lean or finite computation.','The first namespace failure and its sorryAx diagnostic remain historical failed output, with no accepted object.','The 47 rows are necessary correlated alternatives, not realizability or branch-closure evidence.','The generic theorem assumes the actual carry cut and future exclusion; the 51-argument consumer derives them from the unchanged same-history parent.','The full original196 endpoint remains uncompiled by this component.'],
 'parent_source':fp(parent_source.encode()),'parent_audit':fp(parent_audit.encode()),'parent_commit':pres['parent_commit']}
OUT.mkdir(parents=True,exist_ok=True)
(OUT/'INDEPENDENT_COMPONENT_REVIEW.json').write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'status':result['status'],'count':result['count'],'failures':[r for r in records if not r['pass']],'main':fp((OUT/'INDEPENDENT_COMPONENT_REVIEW.json').read_bytes())}))
