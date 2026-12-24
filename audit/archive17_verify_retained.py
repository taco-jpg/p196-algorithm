#!/usr/bin/env python3
"""Independently reconcile retained archive receipts; never invokes Lean."""
import argparse, collections, hashlib, io, json, pathlib, re, stat, zipfile
p=argparse.ArgumentParser()
for n in ('root','artifact','output'):p.add_argument('--'+n,type=pathlib.Path,required=True)
a=p.parse_args();root=a.root.resolve()
def H(raw):return hashlib.sha256(raw).hexdigest()
def J(raw):return json.loads(raw)
def exact(a,b,why):
    if a!=b:raise ValueError(why)
def clean(s):
    out=[];i=0;depth=0;string=False
    while i<len(s):
        if depth:
            if s.startswith('/-',i):depth+=1;out.extend('  ');i+=2
            elif s.startswith('-/',i):depth-=1;out.extend('  ');i+=2
            else:out.append('\n' if s[i]=='\n' else ' ');i+=1
        elif string:
            if s[i]=='\\':out.extend('  ');i+=2
            elif s[i]=='"':out.append(' ');i+=1;string=False
            else:out.append('\n' if s[i]=='\n' else ' ');i+=1
        elif s.startswith('/-',i):depth=1;out.extend('  ');i+=2
        elif s.startswith('--',i):
            e=s.find('\n',i);e=len(s) if e<0 else e;out.extend(' '*(e-i));i=e
        elif s[i]=='"':string=True;out.append(' ');i+=1
        else:out.append(s[i]);i+=1
    if depth or string:raise ValueError('unterminated source lexical construct')
    return ''.join(out)
def imports(raw):
    found=[]
    for line in clean(raw.decode()).splitlines():
        if re.match(r'^\s*import\b',line):
            words=line.strip().split()[1:]
            if not words or any(not re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*',w) for w in words):raise ValueError('unsupported import syntax')
            found.extend(words)
    return found
raw=a.artifact.read_bytes()
exact(H(raw),'76dc044ef69271958634ed8baf3d8cca6322adcdcedb13ded8e0f3653fd97caf','artifact digest')
z=zipfile.ZipFile(io.BytesIO(raw));names=z.namelist();exact(len(names),len(set(names)),'duplicate artifact member')
pre='archive-continuation-selection/'
def payload(name):
    data=z.read(pre+name)
    return {'artifact_member':pre+name,'bytes':len(data),'sha256':H(data),'raw_utf8':data.decode('utf-8')}
selection=J(z.read(pre+'selection.json'))
aggregate_raw=z.read(pre+'accepted-receipt-audit.json');aggregate=J(aggregate_raw)
exact(selection['accepted_receipt_audit_sha256'],H(aggregate_raw),'aggregate digest')
expected_accepted=[f'K7C{i:03}' for i in range(19) if i not in (15,17)]
exact(selection['accepted_prior_receipts'],expected_accepted,'selected package list')
exact(selection['compiler_invoked'],False,'collector compiler boundary')
exact(selection['source_contract_commit'],'f0226331937874c910faa84d6bf48c4f426e94a3','contract pin')
archive=(root/'calculation/math_v7.zip').read_bytes()
exact(H(archive),'2518bcfca41540e9280a62b4f01328d1831fb13582f13c2e8569d2cd658aaa50','archive digest')
az=zipfile.ZipFile(io.BytesIO(archive));members={};groups=collections.defaultdict(dict)
for info in az.infolist():
    if info.is_dir() or not info.filename.endswith('.lean'):continue
    path=pathlib.PurePosixPath(info.filename)
    if path.is_absolute() or '..' in path.parts or '\\' in info.filename or stat.S_ISLNK(info.external_attr>>16):raise ValueError('unsafe archive Lean path')
    if not info.filename.startswith('math_v7/lean/P196/'):raise ValueError('unexpected Lean layout')
    rel=path.relative_to('math_v7/lean');match=re.fullmatch(r'(K[78]C[0-9]{3}).*',rel.stem)
    if len(rel.parts)!=3 or not match:raise ValueError('unexpected package shape')
    package=match[1];directory='BatchPrefix4' if package.startswith('K7') else 'BatchPrefix4K8';exact(rel.parts[1],directory,'package directory')
    module='.'.join(rel.with_suffix('').parts)
    if module in members:raise ValueError('duplicate archive module')
    members[module]=info;groups[package][module]=info
exact(len(members),34867,'archive module universe');exact(len(groups),31,'package universe')
config={n:H((root/'lean'/n).read_bytes()) for n in ('lakefile.toml','lake-manifest.json','lean-toolchain')}
tools={n:H((root/'tools'/n).read_bytes()) for n in ('verify.py','lean_source.py')}
runner=(root/'tools/verify_archive.py').read_bytes()
exact(H(runner),'194a375611e84d2c74c396a2475b3efab50c917fb889288e530cb9501e7faaa3','canonical archive runner')
original_registry=J((root/'lean/registry.json').read_bytes());allowed={'Classical.choice','Quot.sound','propext'}
exact(set(original_registry['allowed_axioms']),allowed,'axiom policy')
toolchain=(root/'lean/lean-toolchain').read_text().strip();exact(toolchain,'leanprover/lean4:v4.19.0','toolchain')
receipt_origins=J(z.read(pre+'receipt-origins.json'));receipt_selection=J(z.read(pre+'receipt-selection.json'))
exact(receipt_selection['canonical_aggregate_return_code'],1,'incomplete aggregate returncode');exact(receipt_selection['original_history_edited'],False,'history boundary')
packages=[];covered={};fingerprints={};all_deps={};total_endpoints=0;fresh=0;cached=0

for package in expected_accepted:
    archived={m:az.read(info) for m,info in groups[package].items()}
    dependencies={};direct=set();queue=list(archived);data=dict(archived)
    while queue:
        module=queue.pop()
        for dep in imports(data[module]):
            if dep.split('.')[0] not in {'P196','Init','Std','Lean','Lake'}:raise ValueError('foreign import')
            if not dep.startswith('P196.'):continue
            if dep in members:
                if dep not in archived:raise ValueError('cross-package import')
                continue
            if module in archived:direct.add(dep)
            if dep not in dependencies:
                b=(root/'lean'/pathlib.Path(*dep.split('.'))).with_suffix('.lean').read_bytes()
                dependencies[dep]=b;data[dep]=b;queue.append(dep)
    shas={m:H(b) for m,b in sorted(data.items())};dep_shas={m:H(b) for m,b in sorted(dependencies.items())}
    all_deps.update(dep_shas)
    final=next(m for m in archived if m.endswith('.'+package+'Final'));text=clean(archived[final].decode());ns='Agent124.Batch.'+package
    exact(re.findall(r'^namespace\s+(\S+)',text,re.M),[ns],'namespace')
    declarations=re.findall(r"^(?:theorem|lemma)\s+([A-Za-z_][\w']*)",text,re.M);prints=re.findall(r'^#print axioms\s+(\S+)',text,re.M)
    if len(declarations)!=2 or len(set(declarations))!=2 or not prints or not set(prints)<=set(declarations):raise ValueError('Final endpoint declarations')
    endpoints=[ns+'.'+d for d in declarations]
    projects={'ArchiveDependencies':{
        'id':'archived-math-v7-active-dependencies','title':'Exact active-source dependency closure of math_v7',
        'scope':'Dependency code only; no new result is claimed by this staging entry.',
        'roots':sorted(direct),'modules':sorted(dependencies),'endpoints':[]},
        'ArchiveMathV7'+package:{
        'id':'archive-math-v7-'+package.lower(),'title':'Archived prefix certificate '+package,
        'scope':'The prefix exclusions in this archived package only; no decimal Lychrel witness is claimed.',
        'roots':[final],'modules':sorted(archived),'endpoints':endpoints,
        'endpoint_modules':{e:final for e in endpoints},'historical_print_axioms':[ns+'.'+e for e in prints]}}
    registry={k:original_registry[k] for k in ('schema','toolchain','allowed_axioms')};registry['projects']=projects
    registry_hash=H(json.dumps(registry,sort_keys=True).encode())
    inputs={'archive_sha256':H(archive),'selected_packages':[package],
        'source_modules_sha256':shas,'registry_sha256':registry_hash,'toolchain':toolchain,
        'configuration_sha256':config,'verification_tools_sha256':tools,'archive_runner_sha256':H(runner)}
    fingerprint=H(json.dumps(inputs,sort_keys=True).encode())
    files={n:payload('accepted/'+package+'/'+n) for n in ('archive-preparation.json','receipt.json','verification.json','verification.log')}
    prep=J(files['archive-preparation.json']['raw_utf8']);receipt=J(files['receipt.json']['raw_utf8']);report=J(files['verification.json']['raw_utf8'])
    for key,val in inputs.items():exact(prep[key],val,'preparation '+package+'/'+key)
    for key,val in {'input_fingerprint':fingerprint,'archive_lean_members':len(archived),'archive_total_lean_members':34867,
                    'archive_packages':1,'archive_final_theorems':2,'active_dependency_modules':len(dependencies),
                    'direct_active_dependencies':sorted(direct),'active_dependency_sha256':dep_shas}.items():exact(prep[key],val,'preparation detail '+key)
    for key,val in {'selected_packages':[package],'archive_sha256':H(archive),'input_fingerprint':fingerprint,
                    'mode':'archive-package-verification','status':'passed','return_code':0,'validation_errors':[],
                    'completion_marker_found':True,'verification_log_sha256':files['verification.log']['sha256'],
                    'verification_report_sha256':files['verification.json']['sha256']}.items():exact(receipt[key],val,'receipt '+package+'/'+key)
    exact(type(receipt['return_code']),int,'typed returncode')
    if b'ALL CHECKS PASSED' not in files['verification.log']['raw_utf8'].encode().splitlines():raise ValueError('completion marker')
    for key,val in {'status':'passed','mode':'full','errors':[],'source_modules_sha256':shas,
                    'registry_sha256':registry_hash,'toolchain':toolchain,'allowed_axioms':sorted(allowed),
                    'requested_build_modules':sorted(data),'requested_audit_projects':sorted(projects),
                    'registered_projects':2,'registered_endpoint_entries':2,
                    'verification_script_sha256':tools['verify.py'],
                    'verification_support_sha256':{'lean_source.py':tools['lean_source.py']}}.items():exact(report[key],val,'report '+package+'/'+key)
    if not report['compiler_version'].startswith('Lean (version 4.19.0,'):raise ValueError('compiler version')
    phases=report['phases']
    for phase in ('rules','build','kernel_replay','axioms'):
        exact(phases[phase]['status'],'passed','phase '+phase);exact(phases[phase].get('errors',[]),[],'phase errors')
    exact(phases['build']['returncode'],0,'build returncode');exact(type(phases['build']['returncode']),int,'typed build code')
    exact(phases['build']['selected_module_count'],len(data),'build scope')
    replay=phases['kernel_replay'];exact(set(replay['accepted_module_keys']),set(data),'replay module keys')
    if any(not re.fullmatch(r'[0-9a-f]{64}',k) for k in replay['accepted_module_keys'].values()):raise ValueError('replay key format')
    for key in ('accepted_unchanged_count','requested_replay_count'):
        if type(replay[key]) is not int or replay[key]<0:raise ValueError('replay count')
    exact(replay['module_count'],len(data),'replay total');exact(replay['incomplete_count'],0,'replay incomplete')
    exact(replay['accepted_unchanged_count']+replay['requested_replay_count'],len(data),'replay coverage')
    exact(phases['axioms']['endpoint_entries_checked'],2,'endpoint total')
    exact(set(report['endpoint_audits']),{'ArchiveMathV7'+package},'audit group')
    audit=report['endpoint_audits']['ArchiveMathV7'+package]
    exact(audit['requested'],endpoints,'exact endpoint sequence');exact(set(audit['observed_axioms']),set(endpoints),'observed endpoint set')
    if any(not isinstance(v,list) or not set(v)<=allowed for v in audit['observed_axioms'].values()):raise ValueError('axiom list')
    matches=[v for v in receipt_origins.values() if v.get('receipt_sha256')==files['receipt.json']['sha256']]
    if not matches:raise ValueError('unbound producing origin')
    for origin in matches:
        exact(origin['status'],'passed','original outcome');exact(origin['contract_commit'],selection['source_contract_commit'],'origin contract')
        exact(origin['verification_report_sha256'],files['verification.json']['sha256'],'origin report')
    covered.update({m:H(b) for m,b in archived.items()});fingerprints[package]=fingerprint
    total_endpoints+=len(endpoints);fresh+=replay['requested_replay_count'];cached+=replay['accepted_unchanged_count']
    packages.append({'package':package,'archived_modules':len(archived),'dependency_modules':len(dependencies),
                     'endpoint_names':endpoints,'input_fingerprint':fingerprint,'fresh_replays':replay['requested_replay_count'],
                     'accepted_unchanged_keys':replay['accepted_unchanged_count'],'original_origins':matches,'files':files})

missing=sorted(set(groups)-set(expected_accepted))
expected_errors=['missing or unverified packages: '+', '.join(missing),'verified source union does not equal every Lean member of the ZIP']
for key,val in {'status':'failed','archive_sha256':H(archive),'expected_packages':sorted(groups),'verified_packages':expected_accepted,
                'expected_archive_modules':34867,'verified_archive_modules':len(covered),'expected_final_theorems':62,
                'verified_final_theorems':total_endpoints,'verified_source_modules_sha256':dict(sorted(covered.items())),
                'package_input_fingerprints':fingerprints,'active_dependency_sha256':all_deps,'errors':expected_errors}.items():
    exact(aggregate[key],val,'aggregate '+key)
exact((len(covered),total_endpoints),(5053,34),'exact accepted scope')
prior=J((root/'docs/audit/archive_receipt_collection.json').read_bytes())
if not set(prior['verified_packages'])<set(expected_accepted):raise ValueError('earlier accepted coverage not preserved')
summary={'schema':'p196-archive-collected-receipts-v2','status':'partial-verification-complete-aggregate-failed',
 'source_contract_commit':selection['source_contract_commit'],'current_repository_scope_commit':'0917dc08877b51075682104beba7dcd12ceeb643',
 'archive_path':'calculation/math_v7.zip','archive_sha256':H(archive),
 'collector':{'controller_commit':'b7199c246b63461aca829c73af1fbb9c65f76cf2','workflow_run':51596565690,
  'selection_job_id':159474650433,'selection_job_conclusion':'success','overall_workflow_status_at_observation':'in_progress',
  'separate_retry_job_id':159475472942,'separate_retry_package':'K8C004','separate_retry_status_at_observation':'in_progress',
  'selection_observed_at_utc':selection['observed_at_utc'],'canonical_aggregate_status':'failed','canonical_aggregate_exit_code':1,
  'artifact_id':17770774736,'artifact_zip_sha256':H(raw),'artifact_zip_bytes':len(raw),'compiler_invoked_by_selection':False,
  'selected_one_valid_receipt_per_package':True,'original_history_edited':False,'canonical_acceptance_unchanged':True},
 'verified_packages':expected_accepted,'verified_package_count':17,'verified_archived_modules':len(covered),
 'verified_final_endpoints':total_endpoints,'expected_package_count':31,'expected_archived_modules':34867,'expected_final_endpoints':62,
 'missing_or_unverified_packages':missing,'aggregate_errors':expected_errors,
 'preceding_collection':{'path':'docs/audit/archive_receipt_collection.json','sha256':H((root/'docs/audit/archive_receipt_collection.json').read_bytes()),
  'verified_package_count':9,'verified_archived_modules':1781,'preserved_unchanged':True},
 'newly_verified_packages':sorted(set(expected_accepted)-set(prior['verified_packages'])),
 'independent_reconciliation':{'status':'passed','method':'Independent raw ZIP source, dependency closure, registry, input fingerprint, exact retained report/log and aggregate reconciliation; no repository checker imported.',
  'archive_runner_sha256':H(runner),'configuration_sha256':config,'verification_tools_sha256':tools,'active_dependency_sha256':all_deps,
  'retained_package_receipts':17,'retained_payload_files':68,'retained_payload_bytes':sum(f['bytes'] for x in packages for f in x['files'].values()),
  'source_modules_checked':len(covered),'endpoint_entries_checked':total_endpoints,'fresh_replays_reported_in_retained_gates':fresh,
  'accepted_keys_reported_in_retained_gates':cached,'compiler_invoked':False,'collector_rerun':False},
 'canonical_aggregate':{'artifact_member':pre+'accepted-receipt-audit.json','sha256':H(aggregate_raw),'bytes':len(aggregate_raw),'raw_utf8':aggregate_raw.decode()},
 'selected_package_evidence':packages,
 'scope':'The selection job succeeded, while the complete archive aggregate remains failed for 14 missing packages. Exact retained package reports establish only the 17 listed packages. A separate K8C004 retry is not accepted by this receipt. No new compilation, new theorem, complete archive verification or P196 decision is claimed.'}
a.output.parent.mkdir(parents=True,exist_ok=True);a.output.write_text(json.dumps(summary,indent=2,sort_keys=True)+'\n')
print(json.dumps({'status':'passed','output':str(a.output),'bytes':a.output.stat().st_size,'sha256':H(a.output.read_bytes()),
 'packages':17,'archived_modules':len(covered),'endpoints':total_endpoints,'missing':len(missing),
 'fresh_replays':fresh,'accepted_keys':cached,'newly_verified_packages':summary['newly_verified_packages']},sort_keys=True))
