"""Saved-data review only. Does not import or execute Lean, a driver, or a provider."""
import ast
import gzip
import hashlib
import json
import pathlib
import re
import sys

BASE = pathlib.Path(__file__).resolve().parent
SPECS = {
    'entry': ('uniform-nine-entry', 'UniformNineEntry', 14, [
        'same_run_frame_next_rows', 'same_u26_nine_enters_uniform_phase']),
    'phase': ('uniform-nine-phase-transitions', 'UniformNinePhaseTransitions', 16, [
        'general_eleven_nine_port_scalar', 'same_eleven_nine_ancestor_port',
        'same_sixteen_predecessor_preserves_run_frame']),
    'sixteen': ('sixteen-matched-ancestor', 'SixteenMatchedAncestor', 17, [
        'same_sixteen_matched_ancestor_returns_eleven'])}
EXPECTED_IMPORTS = {
    'entry': ['FutureNineSevenTransition', 'SeventeenU26NineForward27'],
    'phase': ['UniformNineEntry', 'NineMatchedAncestorPorts'],
    'sixteen': ['UniformNinePhaseTransitions']}
LIMITS = dict(memory_bytes=8589934592, cpu_seconds=60, wall_seconds=60,
              cpus=1, stack_bytes=67108864)
RUNTIME = '/workspace/scratch/p196-manager365-native-recovery/runtime36/'
LEAN = RUNTIME + 'lean4/bin/lean'
CHECKER = RUNTIME + 'checker/.lake/build/bin/lean4checker'
FOUNDATION = '/workspace/scratch/p196-manager365-native-recovery/exact38/objects/P196/Foundations/LychrelDigitSums.olean'
FLAGS = ['-j1', '-s65536', '-DElab.async=false', '-DwarningAsError=true', '-DautoImplicit=false']
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
HASH_CACHE = {}

def fp(b):
    if isinstance(b, str): b = b.encode()
    return dict(bytes=len(b), sha256=hashlib.sha256(b).hexdigest(),
                git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(), mode='100644')

def physical(path):
    if path not in HASH_CACHE:
        p = pathlib.Path(path)
        HASH_CACHE[path] = fp(p.read_bytes()) if p.is_file() and not p.is_symlink() else None
    return HASH_CACHE[path]

def norm(s): return re.sub(r'\s+', ' ', s).strip()

def headers(source):
    return {m.group(1): m.group(0).split(':=', 1)[0].strip()
            for m in re.finditer(r'^theorem\s+(\w+)[\s\S]*?(?=^theorem |^private theorem |^#print|^end\b)', source, re.M)}

def audit_examples(source):
    return [(m.group(0).split(':=',1)[0].strip(),
             re.search(r'\bexact\s+(\w+)([\s\S]*?)(?=\n\n|\Z)', m.group(0)).groups())
            for m in re.finditer(r'^example\b[\s\S]*?(?=^#print|^example\b|^end\b)', source, re.M)]

def argument_names(header):
    text = re.sub(r'^(?:theorem\s+\w+|example)\s*', '', header)
    names=[]
    while text.lstrip().startswith('('):
        text=text.lstrip(); depth=0; stop=None
        for i,ch in enumerate(text):
            if ch=='(': depth+=1
            elif ch==')':
                depth-=1
                if depth==0: stop=i; break
        if stop is None: raise ValueError('unbalanced binder')
        names.extend(text[1:stop].split(':',1)[0].split())
        text=text[stop+1:]
    if not text.lstrip().startswith(':'): raise ValueError('unexpected telescope tail')
    return names

def run_literal(i):
    return norm(f'''(U {i} = 9 ∧ T U L {i} = 9 ∧ R U L {i} = 9 ∧
      carry U {i} = 1 ∧ carry (T U L) {i} = 1 ∧ carry (R U L) {i} = 0 ∧
      carry U (L - ({i} + 1)) = 0 ∧ carry (T U L) (L - ({i} + 1)) = 0 ∧
      carry (R U L) (L - ({i} + 1)) = 1 ∧
      (Q U L {i} = 9 ∧ carry (Q U L) {i} = 0 ∧ carry (Q U L) (L - {i}) = 1 ∧
      nextColumns (Q U L) L {i} = 9 ∧ carry (nextColumns (Q U L) L) {i} = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) {i} = 0))''')

def expand_header(header, entry_source):
    s = norm(re.sub(r'^theorem\s+\w+', 'example', header))
    call = norm('''NextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2)))''')
    rows = entry_source.split('def NextRows',1)[1].split(':=',1)[1].split('private theorem',1)[0].strip()
    args = dict(u='U (i + 1)', t='T U L (i + 1)', r='R U L (i + 1)', q='Q U L (i + 1)',
                uh='carry U (L - (i + 2))', th='carry (T U L) (L - (i + 2))', rh='carry (R U L) (L - (i + 2))')
    rows = re.sub(r'\b(u|t|r|q|uh|th|rh)\b', lambda m:'('+args[m.group(0)]+')', rows)
    s=s.replace(call,'('+norm(rows)+')')
    for i in ['(i + 1)','27','i']:
        s=s.replace('RunFrame U L '+i,run_literal(i))
    s=s.replace('Matched A V (i + 1) (11 - base)',
        '(A (i + 1) = (11 - base) + 9 * carry A (V - (i + 1)) ∧ carry A ((i + 1) + 1) = carry A (V - (i + 1)))')
    s=s.replace('Matched A V i base',
        '(A i = base + 9 * carry A (V - i) ∧ carry A (i + 1) = carry A (V - i))')
    return norm(s)

def verify(key):
    dirname, module, dep_count, public_names = SPECS[key]
    r=BASE/key; p=r/'candidate'
    j=lambda f:json.loads((p/f).read_text())
    text=lambda f:(p/f).read_text()
    git=json.loads((r/'AUTHENTICATED_GIT_INPUT.json').read_text())
    rb=json.loads((r/'AUTHOR_PUBLICATION_READBACK.json').read_text())
    source=text(module+'.lean'); audit=text(module+'Audit.lean')
    receipt=j('LEAN_VERIFICATION.json'); report=j('COMPONENT_REPORT.json')
    records=[]
    def ck(name, value, evidence=None):
        row=dict(name=name,pass_=bool(value))
        if evidence is not None: row['evidence']=evidence
        records.append(row)
    ck('candidate_raw_commit_tree',git['raw']['sha']==git['commit'] and git['raw']['tree']['sha']==git['whole_tree'])
    actual={a['path']:a for a in git['rows']}
    ck('candidate_exact_additions',all(f['status']=='added' for f in git['normal']['files']) and
       {f['filename']:f['sha'] for f in git['normal']['files']}=={git['root']+'/'+k:v['sha'] for k,v in actual.items()})
    ck('author_readback_commit_and_tree',rb['publication']['commit']==git['commit'] and rb['publication']['tree']==git['whole_tree'])
    ck('author_readback_ordered_parents', [rb['publication']['parent']]+rb['publication']['additional_parents']==[v['sha'] for v in git['raw']['parents']])
    ck('author_readback_exact_blob_map',rb['publication']['blobs']=={k:v['sha'] for k,v in actual.items()})
    ck('author_readback_whole_body',fp((r/'AUTHOR_PUBLICATION_READBACK.json').read_bytes())==git['author_readback']['pin'])
    rbrows={x['path']:x for x in rb['readbacks']}
    ck('author_readback_complete_rows',set(rbrows)==set(actual))
    whole=[]
    for path,row in actual.items():
        b=(p/path).read_bytes(); pin=fp(b); whole.append(dict(path=path,**pin))
        ck('whole_candidate:'+path,pin['bytes']==row['size'] and pin['git_blob_sha1']==row['sha'] and row['mode']=='100644' and
           all(pin[k]==rbrows[path][k] for k in ['bytes','sha256','git_blob_sha1']) and rbrows[path]['whole_exact'] is True)
        if path in git['whole']: ck('fresh_whole_remote:'+path,pin==git['whole'][path])
    ck('source_receipt_pin',fp(source)==receipt['source']==report['source'])
    ck('audit_receipt_pin',fp(audit)==receipt['audit']==report['audit'])
    ck('declared_native_success',receipt['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and receipt['schema']==1)
    ck('limits_exact',receipt['limits']==LIMITS)
    ck('full_consumer_not_admitted',receipt['full_project_endpoint_compiled'] is False and receipt['accepted_global_pool_change']==0 and receipt['P196']=='UNDECIDED')
    ck('source_no_placeholder',not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',source))
    ck('exact_imports',re.findall(r'^import (\S+)$',source,re.M)==EXPECTED_IMPORTS[key])
    for option in ['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 2048','set_option maxHeartbeats 8000000']:
        ck('option:'+option,option in source)
    obj=(pathlib.Path('/workspace/scratch/root64-'+dirname)/(module+'.olean')).read_bytes()
    ck('physical_saved_object',fp(obj)==receipt['object']==report['object'])
    enc=j('OBJECT_ENCODING.json')
    if key=='phase':
        blobs=[]; offset=0
        for part in enc['parts']:
            b=(p/part['file']).read_bytes(); pin=fp(b)
            ck('ordered_part:'+part['file'],part['offset']==offset and all(pin[k]==part[k] for k in pin))
            blobs.append(b);offset+=len(b)
        compressed=b''.join(blobs)
        ck('ordered_gzip_manifest',fp(compressed)==enc['gzip'] and enc['object']==receipt['object'])
    else:
        compressed=(p/(module+'.olean.gz')).read_bytes()
        expected=enc['gzip'] if key=='entry' else enc['compressed']
        expected_obj=enc['object'] if key=='entry' else enc['uncompressed']
        ck('gzip_manifest',fp(compressed)==expected and expected_obj==receipt['object'])
    ck('saved_carrier_exact_object',gzip.decompress(compressed)==obj)
    deps=j('INPUT_OBJECT_BINDINGS.json')
    ck('dependency_count',len(deps)==dep_count)
    dep_physical=[]
    for path,expected in deps.items():
        pin=physical(path);dep_physical.append(dict(path=path,expected_sha256=expected,observed=pin))
        ck('dependency_object:'+path,pin is not None and pin['sha256']==expected)
    ck('foundation_physical',physical(FOUNDATION)==receipt['foundation'])
    ck('compiler_physical',physical(LEAN)==receipt['runtime']['compiler'])
    ck('checker_physical',physical(CHECKER)==receipt['runtime']['checker'])
    ck('stage_order',[x['stage'] for x in receipt['stages']]==['compile','official_replay','imported_audit'])
    commands=[[LEAN,*FLAGS,'-o',module+'.olean',module+'.lean'],[CHECKER,module],[LEAN,*FLAGS,module+'Audit.lean']]
    for n,row in enumerate(receipt['stages']):
        stage=row['stage']; log=text(row['log'])
        ck('stage_success:'+stage,row['returncode']==0 and row['timed_out'] is False and 0<row['seconds']<60)
        ck('stage_command:'+stage,row['command']==commands[n] and row['cwd']=='/workspace/scratch/root64-'+dirname)
        ck('stage_log:'+stage,fp(log)['sha256']==row['log_sha256'])
        ck('stage_same_object:'+stage,row['object']==receipt['object'])
        ck('stage_inputs_unchanged:'+stage,row['dependency_objects_unchanged'] is True and row['foundation_sha256_after']==receipt['foundation']['sha256'])
    ck('official_replay_empty',text('official_replay.log')=='')
    axiom_sets={}
    pattern=r"'([^']+)' depends on axioms: \[([^\]]*)\]"
    for logname in ['compile.log','imported_audit.log']:
        log=text(logname);matches=list(re.finditer(pattern,log)); leftover=re.sub(pattern,'',log).strip()
        got={m.group(1):sorted(a.strip() for a in m.group(2).split(',') if a.strip()) for m in matches}
        ck('whole_axiom_log:'+logname,len(matches)==len(public_names) and not leftover and set(got)=={'P196.Research.'+module+'.'+n for n in public_names} and all(set(a)<=AXIOMS for a in got.values()))
        axiom_sets[logname]=got
    ck('compile_audit_axioms_identical',axiom_sets['compile.log']==axiom_sets['imported_audit.log'])
    ck('union_axioms_receipt',sorted({a for s in axiom_sets['compile.log'].values() for a in s})==receipt['axioms'])
    hs=headers(source);examples=audit_examples(audit)
    ck('complete_public_endpoint_set',list(hs)==public_names and len(examples)==len(public_names))
    ck('literal_audit_import',audit.splitlines()[0]=='import '+module)
    entry_source=(BASE/'entry/candidate/UniformNineEntry.lean').read_text()
    type_pairs=[]
    for i,name in enumerate(public_names):
        h=hs[name];ah,(applied,args)=examples[i]
        an=argument_names(h);aan=argument_names(ah)
        expected=expand_header(h,entry_source)
        ck('expanded_literal_type:'+name,norm(ah)==expected)
        ck('all_arguments_once_in_order:'+name,applied==name and args.split()==an==aan)
        ck('source_print:'+name,source.count('#print axioms '+name)==1)
        ck('audit_print:'+name,audit.count('#print axioms '+name)==1)
        type_pairs.append(dict(name=name,source_header=h,literal_audit_header=ah,argument_names=an,argument_count=len(an)))
    ck('no_alias_in_audit_examples',all(not re.search(r'\b(RunFrame|Frame|Matched|NextRows)\b',h) for h,_ in examples))
    driver=text('verify_three_stages.py');tree=ast.parse(driver)
    assignments={node.targets[0].id:node.value for node in tree.body if isinstance(node,ast.Assign) and len(node.targets)==1 and isinstance(node.targets[0],ast.Name)}
    ck('driver_module',ast.literal_eval(assignments['module'])==module)
    ck('driver_limits',ast.literal_eval(assignments['limits'])==LIMITS)
    ck('driver_dependency_map',ast.literal_eval(assignments['dependency_objects'])==deps)
    ck('driver_flags',ast.literal_eval(assignments['flags'])==FLAGS)
    for phrase in ["assert not obj.exists() and not (root/'LEAN_VERIFICATION.json').exists()", "with path.open('xb') as log:",
                   'process.wait(timeout=60)', 'os.killpg(process.pid,signal.SIGKILL)',
                   "resource.setrlimit(resource.RLIMIT_CPU,(60,60))", 'os.sched_setaffinity(0,{cpu})',
                   "resource.setrlimit(resource.RLIMIT_AS,(limits['memory_bytes'],limits['memory_bytes']))",
                   "resource.setrlimit(resource.RLIMIT_STACK,(limits['stack_bytes'],limits['stack_bytes']))",
                   "assert binding(root/(module+'.lean'))==report['source'] and binding(root/(module+'Audit.lean'))==report['audit']",
                   "else: assert binding(obj)==report['object']", "assert row['dependency_objects_unchanged']"]:
        ck('driver_guard:'+phrase,phrase in driver)
    ck('driver_unchanged_core',all(ast.dump(n,include_attributes=False)==ast.dump(next(v for v in ast.parse((BASE/'entry/candidate/verify_three_stages.py').read_text()).body if isinstance(v,ast.FunctionDef) and v.name==n.name),include_attributes=False) for n in tree.body if isinstance(n,ast.FunctionDef)))
    failure=None
    if key!='entry':
        failed=j('failed_attempt1/LEAN_VERIFICATION.json');fs=text('failed_attempt1/'+module+'.lean');fl=text('failed_attempt1/compile.log')
        ck('failed_exact_source',fp(fs)==failed['source'])
        ck('failed_same_audit',text('failed_attempt1/'+module+'Audit.lean')==audit and failed['audit']==receipt['audit'])
        ck('failed_same_runtime_limits',all(failed[k]==receipt[k] for k in ['foundation','runtime','limits']))
        ck('failed_compile_only',failed['status']=='FAILED' and len(failed['stages'])==1 and failed['stages'][0]['stage']=='compile' and failed['stages'][0]['returncode']==1 and not failed['stages'][0]['timed_out'] and 'object' not in failed)
        ck('failed_whole_log',fp(fl)['sha256']==failed['stages'][0]['log_sha256'])
        ck('failed_same_dependencies_driver',text('failed_attempt1/INPUT_OBJECT_BINDINGS.json')==text('INPUT_OBJECT_BINDINGS.json') and text('failed_attempt1/verify_three_stages.py')==driver)
        ck('failed_same_public_headers',headers(fs)==hs)
        if key=='phase':
            correction=j('PROOF_BODY_CORRECTION.json');forward=fs
            for i,op in enumerate(correction['operations']):
                ck('repair_forward_occurrences:'+str(i),forward.count(op['before'])==op['count'])
                forward=forward.replace(op['before'],op['after'])
            inverse=source
            for i,op in enumerate(reversed(correction['operations'])):
                ck('repair_inverse_occurrences:'+str(i),inverse.count(op['after'])==op['count'])
                inverse=inverse.replace(op['after'],op['before'])
            ck('complete_forward_inverse',forward==source and inverse==fs)
            ck('failed_actual_diagnostic','maximum recursion depth has been reached' in fl and "tactic 'simp' failed" in fl)
            ck('correction_pins_times',correction['source_before_sha256']==fp(fs)['sha256'] and correction['source_after_sha256']==fp(source)['sha256'] and correction['failed_seconds']==failed['stages'][0]['seconds'])
            ck('public_interface_frozen',j('PUBLIC_INTERFACES.json')==hs and text('failed_attempt1/PUBLIC_INTERFACES.json')==text('PUBLIC_INTERFACES.json'))
        else:
            ck('exact_private_binder_rename',fs.count('(hA : a ≤ 18)')==1 and fs.replace('(hA : a ≤ 18)','(_hA : a ≤ 18)')==source and source.replace('(_hA : a ≤ 18)','(hA : a ≤ 18)')==fs)
            ck('failed_actual_diagnostic','error: unused variable `hA`' in fl)
            ck('public_metadata_exact',report['complete_public_type']==hs[public_names[0]] and report['argument_names']==type_pairs[0]['argument_names'] and report['argument_count']==34)
            ck('historical_public_header',text('failed_attempt1/PUBLIC_HEADER.txt')==text('PUBLIC_HEADER.txt'))
        failure=dict(receipt=failed,diagnostic_pin=fp(fl),retained=True)
    else:
        build=j('BUILD_PARTS.json')
        ck('build_headers_exact',build['headers']==hs)
        ck('seed49_exact',build['seed_argument_names']==type_pairs[1]['argument_names'] and len(build['seed_argument_names'])==49)
        ck('no_current_failed_attempt',report['failed_attempts']==0 and report['native_processes']==3)
    # Direct supplier definitions/objects, authenticated from the frozen supplier source commits.
    suppliers={}
    for depkey in ['frame','seven','matched'] if key!='entry' else ['frame','seven']:
        dep=json.loads((BASE/'dependencies'/(depkey+'.json')).read_text());suppliers[depkey]=dep
        dep_source=dep['whole'][dep['module']+'.lean']
        ck('supplier_local_source:'+depkey,physical(dep['local']+'/'+dep['module']+'.lean')==dep_source['pin'])
        rec=json.loads(dep['whole']['LEAN_VERIFICATION.json']['content'])
        ck('supplier_frozen_object:'+depkey,deps[dep['local']+'/'+dep['module']+'.olean']==rec['object']['sha256'])
    if key=='phase':
        prior=json.loads((BASE/'entry/candidate/LEAN_VERIFICATION.json').read_text())
        ck('entry_source_object_join',deps['/workspace/scratch/root64-uniform-nine-entry/UniformNineEntry.olean']==prior['object']['sha256'])
    if key=='sixteen':
        prior=json.loads((BASE/'phase/candidate/LEAN_VERIFICATION.json').read_text())
        ck('phase_source_object_join',deps['/workspace/scratch/root64-uniform-nine-phase-transitions/UniformNinePhaseTransitions.olean']==prior['object']['sha256'])
    result=dict(schema=1,component=key,status='PASS' if all(x['pass_'] for x in records) else 'FAIL',check_count=len(records),failed=sum(not x['pass_'] for x in records),records=records,
                candidate=dict(commit=git['commit'],root=git['root'],packet_tree=git['packet_tree'],whole_tree=git['whole_tree']),whole_candidate_rows=whole,
                complete_type_pairs=type_pairs,saved_object=receipt['object'],saved_stages=receipt['stages'],failure=failure,dependency_physical_bindings=dep_physical,
                execution=dict(independent_data_runs=1,lean=0,official_replay=0,imported_audit=0,provider_originals=0,prior_suites=0,arithmetic_enumerations=0))
    return result

if __name__=='__main__':
    keys=sys.argv[1:] or list(SPECS)
    for key in keys:
        output=BASE/key/'INDEPENDENT_DATA_CHECKS.json'
        assert not output.exists(), 'Do not overwrite a prior run'
        result=verify(key)
        output.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n')
        print(json.dumps({k:result[k] for k in ['component','status','check_count','failed']}))
        if result['failed']: print(json.dumps([r for r in result['records'] if not r['pass_']],ensure_ascii=False))
