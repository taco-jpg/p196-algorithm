import base64, gzip, hashlib, json, pathlib, re, sys


def fp(b):
    if isinstance(b, str):
        b = b.encode()
    return dict(bytes=len(b), sha256=hashlib.sha256(b).hexdigest(),
                git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(), mode='100644')


def declarations(s):
    matches = list(re.finditer(r'^(?:private\s+)?(?:theorem|def)\s+(\w+)', s, re.M))
    return [(m.group(1), s[m.start():matches[i+1].start() if i+1 < len(matches) else len(s)])
            for i, m in enumerate(matches)]


def header(s):
    return s[:s.index(':=')].rstrip()


def args(s):
    out = []
    i = s.index('(')
    while i < len(s):
        if s[i] == ':':
            break
        if s[i] != '(':
            i += 1
            continue
        j, depth = i+1, 1
        while depth:
            depth += (s[j] == '(') - (s[j] == ')')
            j += 1
        out += s[i+1:j-1].split(':', 1)[0].split()
        i = j
    return out


def verify(root):
    root = pathlib.Path(root)
    checks = []
    def ck(name, result):
        checks.append(dict(check=name, pass_=bool(result)))
    def text(path):
        return (root/path).read_text()
    def data(path):
        return json.loads(text(path))
    def pin(path):
        return fp((root/path).read_bytes())

    identities = data('CURRENT_INPUT_IDENTITIES.json')['rows']
    ck('108 complete input bodies', len(identities) == 108)
    for row in identities:
        ck('complete input '+row['path'], pin(row['path']) == {k: row[k] for k in ['bytes','sha256','git_blob_sha1','mode']})
    prior = data('prior42/INDEPENDENT_SOURCE_REVIEW.json')
    prior_pub = data('prior42/PUBLICATION_COMPLETE.json')
    ck('prior221 genuine receipt unchanged', prior['static_verification']['check_count'] == 221 and prior['static_verification']['failed'] == 0 and pin('prior42/INDEPENDENT_SOURCE_REVIEW.json') == {k: prior_pub['main'][k] for k in ['bytes','sha256','git_blob_sha1','mode']})
    ck('prior42 exact operative candidate', prior['candidate']['commit'] == 'd02736be1a0f3754946a6400c9698626d143826b' and prior_pub['review']['commit'] == '3686c021571ba63cbff251cc5d700200e94ec729' and prior_pub['readback']['commit'] == '4425b1ed2f68534f3ced3fb0c1c3ddc56df52eb8')
    ck('complete private42 sidecar exact', pin('prior42/SOURCE_READBACK.json') == {k: prior_pub['readback']['whole_reads'][0][k] for k in ['bytes','sha256','git_blob_sha1','mode']})
    original = text('prior42/FULL_SOURCE_ORIGINAL.lean.txt')
    prior_full = text('prior42/FULL_SOURCE_REPAIRED.lean.txt')
    full45 = text('inputs/private45/FULL_SOURCE_REPAIRED.lean.txt')
    full46 = text('inputs/private46/FULL_SOURCE_REPAIRED.lean.txt')
    ck('private45 exact reviewed42 parent', text('inputs/private45/FULL_SOURCE_BEFORE.lean.txt') == prior_full and fp(prior_full) == {k: prior['source'][k] for k in ['bytes','sha256','git_blob_sha1','mode']})
    ck('private46 exact private45 parent', text('inputs/private46/FULL_SOURCE_BEFORE.lean.txt') == full45)
    helpers = [text('prior42/PRIVATE_BIT_HELPER.lean.txt')]
    for label, previous, current, helper_name, expected_name in [
        ('private45', prior_full, full45, 'PRIVATE_BOUND_CASES.lean.txt', 'eleven_twelve_forward_bound_scalar'),
        ('private46', full45, full46, 'PRIVATE_RANGE_HELPER.lean.txt', 'eleven_twelve_refined_scalar')]:
        p = 'inputs/'+label+'/'
        before, after, helper = text(p+'ORIGINAL_DECLARATION.lean.txt'), text(p+'REPAIRED_DECLARATION.lean.txt'), text(p+helper_name)
        helpers.append(helper)
        ck(label+' unique replacement and new helper', previous.count(before) == current.count(after) == current.count(helper) == 1 and helper not in previous)
        ck(label+' full forward image', previous.replace(before, helper+after, 1) == current)
        ck(label+' full inverse image', current.replace(helper+after, before, 1) == previous)
        ck(label+' unchanged complete private header', header(before) == header(after) and before.startswith('private theorem '+expected_name))
        scope = data(p+'REPAIR_SCOPE.json')
        ck(label+' exact new helper binding', fp(helper) == scope['new_private_helper'])
        ck(label+' exact full source binding', fp(current) == scope['full_source'])
        ck(label+' unchanged reused bit helper', text(p+'PRIVATE_BIT_HELPER_REUSED.lean.txt') == helpers[0])
        ck(label+' source-only scope', scope['full_source_compiled'] is False and scope['new_public_premises'] == 0 and scope['original_public_binders'] == 17 and scope['original_public_premises'] == 14 and scope['public_conclusion_implications'] == 5)
    stripped = full46
    for helper in helpers:
        ck('unique final helper '+header(helper).split()[2], stripped.count(helper) == 1)
        stripped = stripped.replace(helper, '', 1)
    old_decls, new_decls = declarations(original), declarations(stripped)
    ck('47 original and50 total declarations', len(old_decls) == len(new_decls) == 47 and len(declarations(full46)) == 50)
    ck('original ordered names exact', [n for n,_ in old_decls] == [n for n,_ in new_decls])
    changed = []
    change_names = ['eleven_twelve_future22_scalar','eleven_twelve_forward_bound_scalar','eleven_twelve_refined_scalar']
    for (name, old), (new_name, new) in zip(old_decls, new_decls):
        ck('original header '+name, name == new_name and header(old) == header(new))
        if old != new:
            changed.append(name)
        ck('original body '+name, (old != new) if name in change_names else old == new)
    ck('exact original42 45 46 body changes', changed == change_names and [old_decls[i-1][0] for i in [42,45,46]] == change_names)
    current_map, prior_map = dict(declarations(full46)), dict(declarations(prior_full))
    ck('prior42 complete repaired body reused unchanged', current_map[change_names[0]] == prior_map[change_names[0]])
    ck('all original imports unchanged', re.findall(r'^import .*$', original, re.M) == re.findall(r'^import .*$', full46, re.M))
    endpoint = old_decls[-1][0]
    old_public = original[original.index('theorem '+endpoint):]
    ck('entire public suffix unchanged at both steps', all(text('inputs/'+label+'/FULL_PUBLIC_SUFFIX_UNCHANGED.lean.txt') == old_public for label in ['private45','private46']) and full46[full46.index('theorem '+endpoint):] == old_public)
    full_audit = text('inputs/private46/FULL_AUDIT_UNCHANGED.lean.txt')
    ck('complete literal audit exact prior receipt', full_audit == text('inputs/private45/FULL_AUDIT_UNCHANGED.lean.txt') and fp(full_audit) == {k:prior['audit'][k] for k in ['bytes','sha256','git_blob_sha1','mode']})
    public_header = header(old_public)
    public_type = public_header[len('theorem '+endpoint):]
    ck('complete original source types exact', public_type == prior['complete_source_type'].rstrip() == prior['full_type'].rstrip())
    ck('complete expanded literal type exact', prior['complete_literal_audit_type'] == prior['full_literal_type'] and prior['complete_literal_audit_type'].strip() in full_audit)
    ck('original17 arguments exact', args(public_header) == ['t','ht','d','L','hcan','hL','hcU','hcT','hcR','hQ','hg','h0','h1','h2','hpal','hQone','hUthree'])
    ck('original14 premises five implications whole parent', prior['original_premises'] == 14 and prior['conclusion_implications'] == 5 and prior['whole_prior_conclusion_preserved'] is True)
    ck('bounded helper exact2 arguments', args(header(helpers[1])) == ['a','ha'] and helpers[1].endswith(' := by\n  omega\n\n'))
    ck('range helper exact3 arguments', args(header(helpers[2])) == ['x','hLo','hHi'] and helpers[2].endswith(' := by\n  omega\n\n'))
    ck('closed helper conclusions exact0..18 and5..15', ' ∨ '.join('a = '+str(i) for i in range(19)) in helpers[1] and ' ∨ '.join('x = '+str(i) for i in range(5,16)) in helpers[2])

    forward_review = data('parent_forward/INDEPENDENT_SOURCE_REVIEW.json')
    forward_source = text('parent_forward/FULL_SOURCE_REPAIRED.lean.txt')
    ck('exact genuine Forward supplier source', fp(forward_source) == {k:forward_review['source'][k] for k in ['bytes','sha256','git_blob_sha1','mode']} and forward_review['candidate']['commit'] == '3a5a5929db64ee3f3cbac504014bbeacda2aa9c7')
    definitions = [text('inputs/private46/'+n) for n in ['INPUT_ROWS_DEFINITION.lean.txt','OUTPUT_ROWS_DEFINITION.lean.txt']]
    ck('input ten rows exact imported supplier', forward_source.count(definitions[0]) == 1 and definitions[0].count('\n  (u = ') == 10)
    ck('output five rows exact original full source', original.count(definitions[1]) == full46.count(definitions[1]) == 1 and definitions[1].count('\n  (u = ') == 5)
    ck('actual import matches supplier module', 'import P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveForward\n' in full46 and 'namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveForward\n' in forward_source)
    evidence = []
    for label, module, theorem, old_name, count, object_sha in [
        ('private45','RefinedForwardBoundIsolated','refined_forward_bound_scalar',change_names[1],15,'73c5f348254e9b8c9e265c712debf4dbce0215cf4c4e0c0f6fddb135268c8be9'),
        ('private46','RefinedRowsScalarIsolated','refined_rows_scalar',change_names[2],26,'daef4f0bf542c778a59622edfab1f714b18e9c16cafc9f1005a4415bc280b75d')]:
        p = 'inputs/'+label+'/'
        source, audit = text(p+module+'.lean'), text(p+module+'Audit.lean')
        after = text(p+'REPAIRED_DECLARATION.lean.txt')
        ck(label+' exact isolated private proof', source.count(after.replace('private theorem '+old_name,'theorem '+theorem,1)) == 1)
        sh = header(source[source.index('theorem '+theorem):])
        ah = header(audit[audit.index('theorem literal_'+theorem):])
        face = data(p+'PUBLIC_INTERFACES.json')[theorem]
        ck(label+' complete source interface exact', face['header'] == sh and args(sh) == face['argument_names'] and len(args(sh)) == count)
        ck(label+' private header same arguments', sh[len('theorem '+theorem):] == header(after)[len('private theorem '+old_name):])
        literal = sh.replace('theorem '+theorem, 'theorem literal_'+theorem, 1)
        if label == 'private46':
            for name, actuals, definition in [('ElevenTwelveNextRows','u v w q a b c',definitions[0]),('ElevenTwelveRefinedRows','u q x',definitions[1])]:
                literal = literal.replace(name+' '+actuals, '('+definition.split(':=\n',1)[1].rstrip()+')')
                ck('isolated exact definition '+name, source.count(definition) == 1)
            ck('literal audit contains no hidden row predicates', 'ElevenTwelveNextRows' not in ah and 'ElevenTwelveRefinedRows' not in ah)
            ck('ten exact structural row branches', after.count('⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩') == 10 and after.count('rcases five_fifteen_cases x xl xh') == 10)
            ck('fixed intermediates before selected ground simplification', after.count('subst y z k <;> simp [ElevenTwelveRefinedRows] at hu ht hr hBounds hFuture ⊢') == 10)
        else:
            ck('two exact predecessor cancellations', after.count('Nat.add_right_cancel') == 2 and after.count('ha21.trans hu') == 2)
            ck('two complete fixed substitutions before kernel decide', after.count('subst a21 p21 p22 x u <;> decide') == 2 and after.count('rcases bounded_eighteen_cases a22 ha22') == 2)
        ck(label+' exact expanded literal interface', literal == ah == face['literal_audit_header'])
        ck(label+' exact literal application', theorem+' '+' '.join(args(sh)) in audit)
        ck(label+' only Foundation import', re.findall(r'^import .*$',source,re.M) == ['import P196.Foundations.LychrelDigitSums'])
        ck(label+' no broad context omega or simp_all in replacement', 'omega' not in after and 'simp_all' not in after)
        ck(label+' no unsafe or placeholder', not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide)\b',source+audit+full46))
        run, component = data(p+'LEAN_VERIFICATION.json'), data(p+'COMPONENT_REPORT.json')
        ck(label+' saved three-stage PASS', run['status'] == 'PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT' and [s['stage'] for s in run['stages']] == ['compile','official_replay','imported_audit'] and run['launch_attempts'] == run['native_processes_started'] == 3)
        ck(label+' source audit object report identity', run['source'] == component['source'] == fp(source) and run['audit'] == component['audit'] == fp(audit) and run['object'] == component['object'] and run['object']['sha256'] == object_sha)
        ck(label+' complete actual stage records exact', run['stages'] == component['actual_stages'])
        ck(label+' strict60 limits', run['limits'] == dict(memory_bytes=8589934592,cpu_seconds=60,wall_seconds=60,cpus=1,stack_bytes=67108864))
        ck(label+' no extra dependencies', data(p+'INPUT_OBJECT_BINDINGS.json') == run['dependency_objects_before'] == {} and run['dependency_count'] == component['dependency_count'] == 0)
        ck(label+' exact compiler checker Foundation', run['foundation']['sha256'] == 'a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4' and run['runtime']['compiler']['sha256'] == '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023' and run['runtime']['checker']['sha256'] == '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9')
        for stage in run['stages']:
            n = stage['stage']; receipt = data(p+stage['resource_receipt_file'])
            ck(label+' actual bounded success '+n, stage['returncode'] == 0 and stage['timed_out'] is False and 0 < stage['seconds'] < 60)
            ck(label+' complete log and measured receipt '+n, stage['log_binding'] == pin(p+stage['log']) and stage['resource_receipt'] == pin(p+stage['resource_receipt_file']))
            ck(label+' measured strict child limits '+n, receipt['cpu'] == [60,60] and receipt['memory'] == [8589934592,8589934592] and receipt['stack'] == [67108864,67108864] and len(receipt['affinity']) == 1)
            ck(label+' same checked object '+n, stage['object'] == run['object'])
            ck(label+' unchanged inputs '+n, stage['dependency_objects_unchanged'] is True and stage['foundation_unchanged'] is True and stage['runtime_unchanged'] is True)
            prefix = '/workspace/scratch/p196-manager365-native-recovery/runtime36/'
            command = [prefix+'checker/.lake/build/bin/lean4checker',module] if n == 'official_replay' else [prefix+'lean4/bin/lean','-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']+(['-o',module+'.olean',module+'.lean'] if n == 'compile' else [module+'Audit.lean'])
            ck(label+' exact stage command '+n, stage['command'] == command)
        ck(label+' empty replay payload', text(p+'official_replay.log') == '')
        for filename, fullname in [('compile.log','P196.Research.'+module+'.'+theorem),('imported_audit.log','P196.Research.'+module+'Audit.literal_'+theorem)]:
            m = re.fullmatch("'"+re.escape(fullname)+"'\\s+depends on axioms:\\s*\\[([^\\]]*)\\]\\s*",text(p+filename))
            axs = {x.strip() for x in m.group(1).split(',')} if m else set()
            ck(label+' whole axiom report '+filename, m is not None and axs == set(run['axioms']) == {'propext','Quot.sound'})
        enc = data(p+'OBJECT_ENCODING.json'); chunks = []
        for i, part in enumerate(enc['parts']):
            b = base64.b64decode(text(p+part['path']).strip(),validate=True); chunks.append(b)
            ck(label+' ordered complete carrier '+str(i), part['path'] == 'object_segments/part-'+str(i).zfill(4)+'.txt' and part['text'] == pin(p+part['path']) and part['decoded'] == fp(b))
        compressed = b''.join(chunks); raw = gzip.decompress(compressed)
        ck(label+' complete compressed identity', fp(compressed) == enc['compressed'])
        ck(label+' complete reconstructed object identity', fp(raw) == enc['object'] == run['object'])
        physical = pathlib.Path(run['stages'][0]['cwd'])/(module+'.olean')
        ck(label+' actual physical object exact', physical.read_bytes() == raw)
        driver = text(p+'verify_three_stages.py')
        ck(label+' wrapper measures limits before exec', all(x in driver for x in ['os.sched_setaffinity(0,{cpu})','resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592))','resource.setrlimit(resource.RLIMIT_CPU,(60,60))','resource.setrlimit(resource.RLIMIT_STACK,(67108864,67108864))','proc.wait(timeout=60)','os.killpg(proc.pid,signal.SIGKILL)','os.fsync(fd)']))
        ck(label+' exclusive new object and same-object gate', 'assert not obj.exists() and not report_path.exists()' in driver and "else:assert binding(obj)==report['object']" in driver and "log_path.open('xb')" in driver)
        ck(label+' input checks surround every stage', "assert binding(root/(module+'.lean'))==report['source']" in driver and "assert binding(foundation)==report['foundation']" in driver and 'assert after==initial' in driver)
        ck(label+' full endpoint remains uncompiled', run['full_original196_endpoint_compiled'] is component['full_original196_endpoint_compiled'] is False)
        ck(label+' no provider prior rerun or pool admission', run['provider_calls'] == run['old_stage_reruns'] == run['accepted_pool_change'] == component['new_provider_requests'] == 0)
        ck(label+' frozen publication phase qualified', component['source_commit'] is None and component['Git_publication_pending'] is True and component['independent_review_pending'] is True)
        evidence.append(run)

    ck('same exact isolated runtime and Foundation for both', evidence[0]['runtime'] == evidence[1]['runtime'] and evidence[0]['foundation'] == evidence[1]['foundation'])
    for label, history, seconds, returncode, timeout in [('private45','original_rich_context01',61.141286989000946,-9,True),('private45','free_u02',4.608533870999963,1,False),('private46','original_rich_context01',60.97520960199836,-9,True)]:
        p = 'inputs/'+label+'/'; h = p+'history/'+history+'/'
        run = data(h+'LEAN_VERIFICATION.json'); stage = run['stages'][0]
        module = 'RefinedForwardBoundIsolated' if label == 'private45' else 'RefinedRowsScalarIsolated'
        ck(label+' '+history+' exact failed stage', run['status'] == 'FAILED' and run['native_processes_started'] == len(run['stages']) == 1 and stage['returncode'] == returncode and stage['timed_out'] is timeout and stage['seconds'] == seconds)
        ck(label+' '+history+' complete log resource binding', stage['log_binding'] == pin(h+'compile.log') and stage['resource_receipt'] == pin(h+'compile.resource.json'))
        ck(label+' '+history+' exact source audit', run['source'] == pin(h+module+'.lean') and run['audit'] == pin(h+module+'Audit.lean') == pin(p+module+'Audit.lean'))
        ck(label+' '+history+' no accepted object or later stage', run.get('object') is None and stage.get('object') is None and not (root/h/'official_replay.log').exists() and not (root/h/'imported_audit.log').exists())
        ck(label+' '+history+' unchanged strict limits', run['limits'] == evidence[0]['limits'])
        if timeout:
            ck(label+' '+history+' empty failed log', text(h+'compile.log') == '')
            old = text(p+'ORIGINAL_DECLARATION.lean.txt')
            theorem = 'refined_forward_bound_scalar' if label == 'private45' else 'refined_rows_scalar'
            old_name = change_names[1] if label == 'private45' else change_names[2]
            ck(label+' original isolated failed body exact', old.replace('private theorem '+old_name,'theorem '+theorem,1) in text(h+module+'.lean'))
        else:
            ck('free-u exact failure diagnosed and rejected', 'expected type must not contain free variables' in text(h+'compile.log') and 'sorryAx' in text(h+'compile.log'))
            before = text(h+module+'.lean'); after = text(p+module+'.lean')
            ck('free-u only final substitution correction', before.count('subst a21 p21 p22 x <;> decide') == 2 and before.replace('subst a21 p21 p22 x <;> decide','subst a21 p21 p22 x u <;> decide') == after)
    custody = data('ACTUAL_CANDIDATE_CUSTODY.json')
    ck('exact current raw candidate and parent', custody['candidate']['commit'] == 'f2ecf5f4ab32c9ea3988bad69bec11d33c1c1b85' and custody['raw_commits']['candidate']['parents'][0]['sha'] == '1102b8bd5e661c33fac7ad90a74d0e00025ee4f2' and custody['raw_commits']['parent45']['parents'][0]['sha'] == prior['candidate']['commit'])
    ck('all99 whole-body identities authenticated', len(custody['whole_inputs']) == 99 and all(x['kind'] != 'PENDING_FRESH_WHOLE_READ' for x in custody['whole_inputs']))
    ck('both packet trees raw additions exact', custody['exact_publication_deltas_verified'] is True)
    failed = sum(not x['pass_'] for x in checks)
    records = [dict(check=x['check'], **{'pass':x['pass_']}) for x in checks]
    return dict(schema=1,status='PASS' if failed == 0 else 'FAIL',check_count=len(records),failed=failed,checks=records,
                current_DATA_executions=1,prior221_reexecutions=0,Lean_reexecutions=0,finite_enumerations=0,
                historical_suites_reexecuted=0,provider_calls=0)


if __name__ == '__main__':
    result = verify(sys.argv[1])
    with pathlib.Path(sys.argv[2]).open('x') as out:
        json.dump(result,out,indent=2);out.write('\n')
    print(json.dumps({k:result[k] for k in ['status','check_count','failed']} | {'failed_records':[r for r in result['checks'] if not r['pass']]}))
