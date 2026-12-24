#!/usr/bin/env python3
"""Data-only intake of the one original artifact from run51674846975."""
from pathlib import Path, PurePosixPath
import hashlib, json, re, stat, zipfile
ROOT = Path('/workspace/scratch/472fcb6ef11b/rup_batch/resumed836/actual_run51674846975')
EXPECTED_HEAD = 'c663a3bc77ca72bc082c93c6e25c93373595d8e2'
MANIFEST_PIN = '38ebee2614cee868814144c86eac8d6f31d5339ff1b36b1777cd9cdc905d2702'
CONTROLLER_PIN = 'cfa24a971c7c4e949ef033060928ac1ba2abe14e8a37607d697d73a51f46e7f9'
PLAN_PIN = '3b3e67a4cb5472df3021005e833215c7534a78cf71958cd6b8f56f85bee16b79'
NS = 'P196.FoldedDFAMonitor.Native22Refutation.'
MODULES = [NS+'SavedRup20104_20167'+s for s in ['Local','GlobalBindings','Global']]
STAGES = ['compile','replay','audit']
def sha(b): return hashlib.sha256(b).hexdigest()
def git(b): return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
checks=[]
def check(ok, name, detail=None):
    checks.append({'check':name,'passed':bool(ok),'detail':detail})
    return bool(ok)
zbytes=(ROOT/'original_artifact.zip').read_bytes()
report={'schema':'r21-actual836-independent-artifact-intake','run_id':51674846975,'job_id':159735781862,
        'expected_head':EXPECTED_HEAD,'artifact':{'bytes':len(zbytes),'sha256':sha(zbytes),'git_blob':git(zbytes)},
        'native_reruns':0,'inherited_binary_downloads_by_intake':0,'checks':checks}
with zipfile.ZipFile(ROOT/'original_artifact.zip') as z:
    infos=z.infolist()
    files=[x for x in infos if not x.is_dir()]
    names=[x.filename for x in files]
    assert len(names)==len(set(names)), 'duplicate ZIP member'
    assert sum(x.file_size for x in files)<200*1024**2, 'unexpected artifact expansion'
    for x in infos:
        p=PurePosixPath(x.filename)
        assert not p.is_absolute() and '..' not in p.parts and '\\' not in x.filename
        mode=x.external_attr>>16
        assert x.is_dir() or stat.S_IFMT(mode) in (0,stat.S_IFREG)
    assert z.testzip() is None
    data={x.filename:z.read(x) for x in files}
def read(name): return json.loads(data[name])
check('artifact_manifest.json' in data,'artifact inventory present')
inventory=read('artifact_manifest.json')
entries=inventory['files']
check(len(entries)==len(set(x['path'] for x in entries)),'inventory unique paths')
check(set(x['path'] for x in entries)==set(data)-{'artifact_manifest.json'},'inventory exact member coverage')
for x in entries:
    b=data[x['path']]
    check(len(b)==x['bytes'] and sha(b)==x['sha256'],'member identity '+x['path'])
report['artifact']['member_count']=len(data)
report['artifact']['payload_records']=len(entries)
check(inventory['inherited_objects_exported']==0,'no inherited object export')
check(inventory['target_object_limit']==3,'three-target object scope')
check(inventory['proof_acceptance_inferred_by_collection'] is False,'collection does not assert acceptance')
control=read('controls/controls_manifest.json')
check(sha(data['controls/controls_manifest.json'])==MANIFEST_PIN,'exact final controls manifest')
for name,pin in control['files'].items():
    b=data['controls/'+name]
    check(len(b)==pin['bytes'] and sha(b)==pin['sha256'] and git(b)==pin['git_blob_sha1'],'frozen control '+name)
check(sha(data['controls/check_three.py'])==CONTROLLER_PIN,'exact final controller')
check(sha(data['controls/plan.json'])==PLAN_PIN,'exact plan')
plan=read('controls/plan.json')
expected_names=read('controls/endpoint_names.json')
expected_imports=read('controls/accepted_imports107.json')
context=read('workflow_context.json')
check(context['GITHUB_SHA']==EXPECTED_HEAD,'actual candidate head')
check(context['GITHUB_RUN_ID']=='51674846975' and context['GITHUB_RUN_ATTEMPT']=='1','actual original run and attempt')
check(context['GITHUB_REF']=='refs/heads/'+plan['branch'],'finite branch')
check(context['GITHUB_EVENT_NAME']=='push','original push event')
check(len(expected_imports)==107,'protected107 map')
check(sum(len(v) for v in expected_names.values())==836,'endpoint count836')
report['workflow_context']=context
report['module_results']=[]
gate=read('GATE_RESULT.json') if 'GATE_RESULT.json' in data else {}
report['actual_gate_status']=gate.get('status','NOT_ENTERED')
report['actual_gate_accepted']=gate.get('accepted',False)
report['restoration_status']=read('restoration.json').get('status')
runtime=plan['runtime']
report['runtime_provider']={k:runtime[k] for k in ['artifact_id','run_id','archive_sha256','compiler_sha256','checker_sha256','checker_source_commit','original_tool_export_status','whole_provider_run_status']}
report['failed_diagnostics']=[]
def parse_axioms(text):
    return [(m.group(1),[s.strip() for s in (m.group(2) or '').split(',') if s.strip()])
            for m in re.finditer(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",text,re.S)]
def parse_checked_names(text):
    return re.findall(r"^(Agent104(?:\.[A-Za-z0-9_']+)+)(?=\s|:)",text,re.M)
for target in plan['targets']:
    module=target['module']; suffix=module.rsplit('.',1)[-1]; names=expected_names[module]
    row={'module':module,'endpoint_count':len(names),'source_sha256':target['source_sha256'],'stages':[],'accepted':False}
    report['module_results'].append(row)
    b=data.get('sources/'+suffix+'.lean.txt')
    check(b is not None and len(b)==target['source_bytes'] and sha(b)==target['source_sha256'],'restored exact source '+module)
    obj=data.get('objects/'+suffix+'.olean')
    row['preserved_object_sha256']=sha(obj) if obj is not None else None
    row['preserved_object_bytes']=len(obj) if obj is not None else None
    prior=None
    for stage in STAGES:
        prefix='logs/'+suffix+'/'+stage
        if prefix+'.json' not in data:
            row['stages'].append({'stage':stage,'status':'NOT_EXECUTED_OR_RECEIPT_ABSENT'})
            continue
        receipt=read(prefix+'.json'); raw=data.get(prefix+'.log')
        small={k:receipt.get(k) for k in ['status','returncode','seconds','source_sha256','source_sha256_after','object_sha256_before','object_sha256_after','log_sha256','log_bytes','command','evidence_error']}
        small['stage']=stage;row['stages'].append(small)
        check(receipt['module']==module and receipt['stage']==stage,'receipt target '+prefix)
        if raw is not None:
            check(sha(raw)==receipt['log_sha256'] and len(raw)==receipt['log_bytes'],'raw log identity '+prefix)
        if receipt.get('status')!='PASSED':
            text=raw.decode(errors='replace') if raw is not None else ''
            lines=[l for l in text.splitlines() if 'error:' in l or 'Traceback' in l or 'AssertionError' in l]
            report['failed_diagnostics'].append({'module':module,'stage':stage,'status':receipt.get('status'),'returncode':receipt.get('returncode'),'evidence_error':receipt.get('evidence_error'),'first_lines':lines[:12]})
            continue
        check(receipt.get('returncode')==0,'zero stage exit '+prefix)
        check(receipt['source_sha256']==receipt['source_sha256_after']==target['source_sha256'],'source before after '+prefix)
        check(receipt['controller_sha256']==CONTROLLER_PIN and receipt['plan_sha256']==PLAN_PIN,'controller plan pins '+prefix)
        check(receipt['compiler_sha256']==receipt['compiler_sha256_after']==runtime['compiler_sha256'],'compiler before after '+prefix)
        check(receipt['checker_sha256']==receipt['checker_sha256_after']==runtime['checker_sha256'],'checker before after '+prefix)
        check(receipt['checker_source_commit']==runtime['checker_source_commit'],'official checker commit '+prefix)
        check(receipt['protected_import_count']==107 and receipt['protected_import_map_sha256']==plan['protected_import_map']['sha256'],'protected map pin '+prefix)
        check(receipt['accepted_dependencies_rebuilt']==receipt['accepted_dependencies_replayed']==0,'zero inherited proof execution '+prefix)
        check(receipt['protected_namespace_before']==receipt['protected_namespace_after']=='EXACT_ALL_107_SOURCE_OBJECT_PAIRS','protected prepost receipt '+prefix)
        check(receipt['address_space_limit_bytes']==8589934592 and receipt['process_stack_limit_bytes']==67108864,'stage memory stack caps '+prefix)
        check(receipt['timeout_seconds']==receipt['cpu_seconds_limit']==1200 and receipt['threads']==len(receipt['cpu_affinity'])==1,'stage time CPU caps '+prefix)
        check(receipt['endpoints']==names,'receipt ordered inventory '+prefix)
        check(receipt['object_sha256_after']==row['preserved_object_sha256'] and receipt['object_bytes']==row['preserved_object_bytes'] and row['preserved_object_bytes']>0,'preserved regular output identity '+prefix)
        check(receipt['object_sha256_before']==prior,'same object chain '+prefix)
        prior=receipt['object_sha256_after']
        closure=receipt['import_closure']
        wanted=set(target['accepted_imports'])|set(target['new_prerequisites'])
        check(set(closure)==wanted and len(closure)==target['complete_closure_count'],'exact closure set '+prefix)
        check(receipt['import_closure_after']==closure,'closure before after '+prefix)
        check(all(closure[m]==expected_imports[m] for m in target['accepted_imports']),'inherited closure pins '+prefix)
        text=raw.decode() if raw is not None else ''
        if stage in ('compile','audit'):
            records=parse_axioms(text)
            check([n for n,a in records]==names,'actual ordered axiom records '+prefix)
            check(all(set(a)<={'propext','Quot.sound','Classical.choice'} for n,a in records),'allowed actual axioms '+prefix)
            check(dict(records)==receipt['axioms'],'axiom receipt matches raw log '+prefix)
            small['actual_axiom_record_count']=len(records)
            small['actual_axiom_union']=sorted({a for n,aa in records for a in aa})
            command=receipt['command']
            check(command[1:4]==['-j1','-s65536','-DwarningAsError=true'],'strict Lean flags '+prefix)
            if stage=='compile':
                check(command[4]=='-o' and command[-1]==receipt['source_path'] and command[5]==receipt['object_path'],'fresh compile arguments '+prefix)
            else:
                printed=parse_checked_names(text)
                check(printed==names==receipt['checked_declarations'],'actual ordered typed declarations '+prefix)
                audit_name='audits/'+suffix+'.lean'
                check(audit_name in data and sha(data[audit_name])==target['audit_sha256']==receipt['audit_source_sha256'],'imported audit bytes '+prefix)
                small['actual_check_count']=len(printed)
                if module==MODULES[2]:
                    marker=names[-1]
                    at=text.find(marker)
                    report['aggregate_printed_type_and_axioms']=text[at:] if at>=0 else None
        else:
            check(re.search(r'(?m)^replaying '+re.escape(module)+r'\s*$',text) is not None,'actual official target replay line '+prefix)
            check(receipt['command'][1:]==['--verbose',module],'official replay arguments '+prefix)
    row['accepted']=len(row['stages'])==3 and all(x['status']=='PASSED' and x.get('returncode')==0 for x in row['stages'])
if gate.get('accepted'):
    check(gate.get('status')=='PASSED' and gate.get('new_endpoint_count')==836,'actual gate complete836')
    check(all(x['accepted'] for x in report['module_results']),'all three modules accepted')
    acceptance=read('NEW_TARGET_ACCEPTANCE.json')
    check(set(acceptance)==set(MODULES),'exact new acceptance entries')
    for row in report['module_results']:
        module=row['module'];suffix=module.rsplit('.',1)[-1];entry=acceptance[module]
        check(entry['source_sha256']==row['source_sha256'] and entry['object_sha256']==row['preserved_object_sha256'],'accepted pair '+module)
        for stage in STAGES:
            check(sha(data['logs/'+suffix+'/'+stage+'.json'])==entry['receipt_sha256'][stage],'acceptance receipt identity '+module+'/'+stage)
    g=plan['aggregate']
    text=data['sources/SavedRup20104_20167Global.lean.txt'].decode()
    check(g['declaration_header_before_assignment']+':=' in text,'aggregate exact source header bounds')
report['independent_checks_passed']=all(x['passed'] for x in checks)
report['acceptance_confirmed']=bool(gate.get('accepted')) and report['independent_checks_passed']
report['limits']=['Artifact intake does not rerun native proof checks.','Inherited object bytes are not downloaded by this intake; exact reused maps, original evidence and recorded before/after hash checks are inspected.','No full-trace refutation or P196 verdict follows.']
out=ROOT/'extracted'
out.mkdir(exist_ok=True)
for name,b in data.items():
    p=out/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
(ROOT/'artifact_audit.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'artifact':report['artifact'],'gate_status':report['actual_gate_status'],'acceptance_confirmed':report['acceptance_confirmed'],'checks':len(checks),'failed_checks':[x for x in checks if not x['passed']],'diagnostics':report['failed_diagnostics'],'modules':[{k:r[k] for k in ['module','accepted','preserved_object_sha256','preserved_object_bytes']} for r in report['module_results']]},ensure_ascii=False,indent=2))
