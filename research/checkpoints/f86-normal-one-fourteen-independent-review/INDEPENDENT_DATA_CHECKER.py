import base64, hashlib, json, pathlib, re, sys, zlib

root = pathlib.Path(sys.argv[1]).resolve()
candidate = root / 'candidate'
records = []
def check(name, condition, detail=None):
    records.append({'name': name, 'pass': bool(condition), **({'detail': detail} if detail is not None else {})})
def fp(data):
    if isinstance(data, str): data = data.encode()
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(), 'mode':'100644'}
def text(name): return (candidate/name).read_text()
def obj(name): return json.loads(text(name))
def norm(s): return ' '.join(s.split())
def header(s, name):
    start = s.index('theorem '+name)
    return s[start:s.index(':=', start)].rstrip()
def binders(h):
    pos = h.index('\n') if '\n' in h else h.index('(')
    groups = []
    while pos < len(h):
        while h[pos].isspace(): pos += 1
        if h[pos] == ':': return groups, h[pos+1:].strip()
        if h[pos] != '(': raise ValueError(('binder',h[pos:pos+40]))
        end, depth = pos+1, 1
        while depth:
            depth += (h[end]=='(')-(h[end]==')'); end += 1
        groups.append(norm(h[pos+1:end-1])); pos=end
    raise ValueError('no telescope end')
def arguments(groups): return [n for group in groups for n in group.split(':',1)[0].split()]
def unwrap(s): return s[1:-1].strip() if s.startswith('(') and s.endswith(')') else s
def replace_application(s, name, arity, expansion):
    while True:
        m=re.search(r'\b'+name+r'\b',s)
        if not m: return s
        end=m.end(); args=[]
        for _ in range(arity):
            while s[end].isspace(): end+=1
            start=end
            if s[end]=='(':
                depth=1;end+=1
                while depth:
                    depth+=(s[end]=='(')-(s[end]==')');end+=1
            else:
                while end<len(s) and not s[end].isspace() and s[end] not in ')∧∨:': end+=1
            args.append(s[start:end])
        s=s[:m.start()]+expansion(*args)+s[end:]
def expanded(h):
    def matched(a,v,i,b):
        return f'({a} {i} = {unwrap(b)} + 9 * carry {a} ({v} - {i}) ∧ carry {a} ({i} + 1) = carry {a} ({v} - {i}))'
    def cuts(q,u,t,r):
        q,u,t,r=map(unwrap,(q,u,t,r))
        return '('+' ∨ '.join(f'({q} = {n} ∧ {u} = {a} ∧ {t} = {b} ∧ {r} = {c})' for n,a,b,c in [(14,0,1,0),(15,0,1,1),(16,1,0,0)])+')'
    def vals(q,u):
        q,u=unwrap(q),unwrap(u)
        return '('+' ∨ '.join(f'({q} = {n} ∧ ('+' ∨ '.join(f'{u} = {v}' for v in vs)+'))' for n,vs in [(14,[4,5,6,9]),(15,[4,6,7,8,9]),(16,[9,10,11])])+')'
    h=replace_application(h,'Matched',4,matched)
    h=replace_application(h,'FourteenCuts',4,cuts)
    return replace_application(h,'FourteenNextValues',2,vals)

git=json.loads((root/'AUTHENTICATED_GIT_INPUTS.json').read_text())
check('immutable_candidate_commit',git['candidate']['commit']=='7c3d9177dc2a6e575d5fb53530388795318b8058')
check('true_two_parent_topology',[x['sha'] for x in git['raw_commit']['parents']]==['6089f17a4e735fa93033c7ade0b70c82e442d7ca','0d6d4c5925ae31397c2b2495b869447cd1462377'])
check('complete_33_rows',len(git['rows'])==len(git['whole_reads'])==33)
actual={x['path']:x for x in git['actual_tree']['tree'] if x['type']=='blob'}
check('actual_tree_complete',not git['actual_tree']['truncated'] and len(actual)==33)
for row in git['rows']:
    name=row['path']; pin=fp((candidate/name).read_bytes())
    check('whole_candidate:'+name,all(pin[k]==row[k] for k in pin) and actual[name]['sha']==pin['git_blob_sha1'] and actual[name]['mode']==pin['mode'] and actual[name]['size']==pin['bytes'])
check('candidate_exact_additions',len(git['commit_delta']['files'])==33 and all(x['status']=='added' and x['filename'].startswith(git['candidate']['root']+'/') for x in git['commit_delta']['files']))
for name,pin in git['reference_locators'].items():
    check('whole_reference:'+name,all(fp((root/'references'/name).read_bytes())[k]==pin[k] for k in ['bytes','sha256','git_blob_sha1','mode']))

source=text('NormalOneFourteenExit.lean'); audit=text('NormalOneFourteenExitAudit.lean')
interfaces=obj('PUBLIC_INTERFACES.json'); preserved=obj('ORIGINAL49_INTERFACE_PRESERVATION.json')
names=['same_zero_matched_fourteen_exit','same_u26_nine_one_fourteen_successor']
check('exact_public_names',re.findall(r'^theorem (\w+)',source,re.M)==names and list(interfaces)==names)
check('source_exact_import',re.findall(r'^import (.+)',source,re.M)==['UniformOneBoundary'])
check('audit_exact_import',re.findall(r'^import (.+)',audit,re.M)==['NormalOneFourteenExit'])
check('no_untrusted_proof_commands',not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',source+'\n'+audit))
check('source_strict_options','set_option autoImplicit false' in source and 'set_option Elab.async false' in source)
for name,count in zip(names,[29,51]):
    h=header(source,name); ah=header(audit,'literal_'+name); groups,_=binders(h); args=arguments(groups)
    check('whole_source_type:'+name,h==interfaces[name]['header'])
    check('ordered_argument_names:'+name,args==interfaces[name]['argument_names'] and len(args)==count)
    check('whole_literal_type:'+name,ah==interfaces[name]['literal_audit_header'])
    check('independently_expanded_literal:'+name,norm(expanded(h).replace('theorem '+name,'theorem literal_'+name,1))==norm(ah))
    body=audit[audit.index(':=',audit.index('theorem literal_'+name))+2:]
    body=body[:body.index('#print')].strip()
    check('literal_application:'+name,body==name+' '+' '.join(args))
    check('literal_has_no_short_aliases:'+name,not re.search(r'\b(Matched|FourteenCuts|FourteenNextValues)\b',ah))

original=(root/'references/OriginalUniformNineEntry.lean').read_text()
oh=header(original,'same_u26_nine_enters_uniform_phase'); actual_h=header(source,names[1])
old_groups,_=binders(oh); new_groups,_=binders(actual_h)
check('original49_whole_header',oh==preserved['original_header'])
check('actual51_whole_header',actual_h==preserved['actual_header'])
check('all_original49_assumptions_exact',new_groups[:-2]==old_groups and len(arguments(old_groups))==49)
check('only_two_branch_hypotheses',new_groups[-2:]==['hOne : U 28 = 1','hFourteen : U 29 = 14'])
check('telescope_metadata_matches',old_groups==preserved['original_binders'] and new_groups==preserved['actual_binders'])
check('no_added_width_premise',preserved['new_width_premises']==0 and not any('V' in x or 'L' in x or 'W' in x for x in new_groups[-2:]))

prior=text('history/attempt1/NormalOneFourteenExit.lean'); delta=obj('EXACT_ATTEMPT2_REPAIR.json')
work=prior
check('exact_three_repair_groups',len(delta['changes'])==3 and delta['resource_change'] is False and delta['new_hypotheses']==0)
for i,(before,after) in enumerate(delta['changes']):
    check('unique_forward:'+str(i),work.count(before)==1 and source.count(after)==1)
    work=work.replace(before,after,1)
check('full_forward_inverse_source',work==source)
for before,after in reversed(delta['changes']): work=work.replace(after,before,1)
check('full_backward_source',work==prior)
check('entire_generic_and_private_prefix_unchanged',source[:source.index('theorem '+names[1])]==prior[:prior.index('theorem '+names[1])])
check('both_public_headers_unchanged',all(header(source,n)==header(prior,n) for n in names))
check('entire_literal_audit_unchanged',audit==text('history/attempt1/NormalOneFourteenExitAudit.lean'))
check('exact_stage_driver_unchanged',text('verify_three_stages.py')==text('history/attempt1/verify_three_stages.py'))
check('typed_t_carry_normalization','have e : carry (T U L) 30 = (T U L 29 + 0) / 10' in source)
check('typed_r_carry_normalization','have e : carry (R U L) 30 = (R U L 29 + 0) / 10' in source)
check('typed_p_carry_normalization','have e : carry P 30 = (4 + carry P 29) / 10' in source and 'e.trans (Nat.div_eq_of_lt (by omega))' in source)

v=obj('LEAN_VERIFICATION.json'); cr=obj('COMPONENT_REPORT.json'); deps=obj('INPUT_OBJECT_BINDINGS.json')
expected_limits={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864}
check('actual_three_stage_status',v['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT' and len(v['stages'])==3)
check('strict_unchanged_limits',v['limits']==expected_limits)
check('current_source_audit_report',v['source']==fp(source) and v['audit']==fp(audit))
check('current_process_count',v['launch_attempts']==v['native_processes_started']==3)
check('not_full_original196_acceptance',v['full_original196_endpoint_compiled'] is False and v['accepted_pool_change']==0 and v['P196']=='UNDECIDED')
check('no_provider_or_old_stage_rerun',v['provider_calls']==v['old_stage_reruns']==0)
check('report_full_types',cr['public_interfaces']==interfaces)
check('report_current_bindings',all(cr[k]==v[k] for k in ['source','audit','object','status']))
check('24_dependency_pins',len(deps)==v['dependency_count']==len(v['dependency_objects_before'])==24)
for path,sha in deps.items():
    p=fp(pathlib.Path(path).read_bytes()); check('live_dependency:'+path,p==v['dependency_objects_before'][path] and p['sha256']==sha)
runtime=pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
for key,path in [('compiler',runtime/'lean4/bin/lean'),('checker',runtime/'checker/.lake/build/bin/lean4checker')]:
    check('live_runtime:'+key,fp(path.read_bytes())==v['runtime'][key])
check('live_foundation',fp(pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/exact38/objects/P196/Foundations/LychrelDigitSums.olean').read_bytes())==v['foundation'])
allowed={'propext','Classical.choice','Quot.sound'}
for stage,expected in zip(v['stages'],['compile','official_replay','imported_audit']):
    check('stage_actual_success:'+expected,stage['stage']==expected and stage['returncode']==0 and stage['timed_out'] is False and 0<stage['seconds']<=60)
    check('stage_whole_log:'+expected,fp(text(stage['log']))==stage['log_binding'])
    check('stage_resource_receipt:'+expected,fp(text(stage['resource_receipt_file']))==stage['resource_receipt'])
    rr=obj(stage['resource_receipt_file'])
    check('measured_limits:'+expected,rr['memory']==[8589934592]*2 and rr['cpu']==[60]*2 and rr['stack']==[67108864]*2 and len(rr['affinity'])==1 and rr['schema']=='P196_ISOLATED_COMPONENT_LIMITS_V1')
    check('same_object_and_input_postchecks:'+expected,stage['object']==v['object'] and all(stage[x] is True for x in ['dependency_objects_unchanged','foundation_unchanged','runtime_unchanged']))
    cmd=stage['command']
    if expected=='official_replay':
        check('official_same_module_and_empty_log',cmd==[str(runtime/'checker/.lake/build/bin/lean4checker'),'NormalOneFourteenExit'] and text(stage['log'])=='')
    else:
        check('strict_command:'+expected,cmd[:6]==[str(runtime/'lean4/bin/lean'),'-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false'])
        prefix='P196.Research.NormalOneFourteenExit'+('Audit.literal_' if expected=='imported_audit' else '.')
        pattern=''.join("'"+re.escape(prefix+n)+r"'\s+depends on axioms:\s*\[([^\]]*)\]\s*" for n in names)
        match=re.fullmatch(pattern,text(stage['log']))
        check('whole_axiom_log:'+expected,bool(match) and all({x.strip() for x in g.split(',')}==allowed for g in match.groups()))
check('compile_exact_output',v['stages'][0]['command'][-3:]==['-o','NormalOneFourteenExit.olean','NormalOneFourteenExit.lean'])
check('literal_import_audit_target',v['stages'][2]['command'][-1]=='NormalOneFourteenExitAudit.lean')
old=obj('history/attempt1/LEAN_VERIFICATION.json')
check('failed_attempt_retained',old['status']=='FAILED' and len(old['stages'])==1 and old['native_processes_started']==1 and old['stages'][0]['returncode']==1 and old['stages'][0]['timed_out'] is False)
check('failed_source_audit_pins',old['source']==fp(prior) and old['audit']==fp(audit))
check('failed_attempt_no_object','object' not in old and 'object' not in old['stages'][0])
check('failed_original_log_exact',fp(text('history/attempt1/compile.log'))==old['stages'][0]['log_binding'] and text('history/attempt1/compile.log').count('error: omega')==3 and 'sorryAx' in text('history/attempt1/compile.log'))
check('same_limits_failed_current',old['limits']==v['limits'] and old['dependency_objects_before']==v['dependency_objects_before'])
enc=obj('OBJECT_ENCODING.json'); rawparts=[]; offset=0
check('ordered_five_parts',enc['format']=='ordered-base64-chunks-of-one-gzip-member' and len(enc['parts'])==5)
for i,part in enumerate(enc['parts']):
    encoded=(candidate/part['path']).read_bytes(); raw=base64.b64decode(encoded.strip(),validate=True)
    check('ordered_object_part:'+str(i),part['index']==i and part['offset']==offset and fp(encoded)==part['encoded'] and fp(raw)==part['decoded'])
    rawparts.append(raw);offset+=len(raw)
compressed=b''.join(rawparts);dz=zlib.decompressobj(31);binary=dz.decompress(compressed)+dz.flush()
check('complete_single_gzip_member',fp(compressed)==enc['gzip'] and dz.eof and not dz.unused_data and not dz.unconsumed_tail)
check('exact_reconstructed_object',fp(binary)==enc['object']==v['object'])
check('actual_object_same_bytes',binary==pathlib.Path('/workspace/scratch/root64-normal-one-fourteen-exit-0002/NormalOneFourteenExit.olean').read_bytes())
scope=obj('FINITE_DISCOVERY_SCOPE.json')
check('finite_table_not_global_proof',scope['raw_complete_table_claimed_as_global_proof'] is False and scope['P196']=='UNDECIDED')
report={'schema':1,'status':'PASS' if all(x['pass'] for x in records) else 'FAIL','checks':len(records),'failed':sum(not x['pass'] for x in records),'records':records,'new_Lean_processes':0,'new_provider_calls':0,'finite_enumeration_reruns':0,'historical_suite_reruns':0,'scope':'One bounded independent saved-data review; live reads only for pinned files; no Lean, driver or author-checker invocation.'}
pathlib.Path(sys.argv[2]).write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ['status','checks','failed']}))
if report['failed']: print(json.dumps([x for x in records if not x['pass']],indent=2));sys.exit(1)
