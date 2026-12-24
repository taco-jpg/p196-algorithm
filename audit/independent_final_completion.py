#!/usr/bin/env python3
"""Independent task-local audit; execute only after the explicit catalog freeze.

Adapts the other review agent's prepared, unexecuted audit. Reads no catalog or
checker implementation and imports no repository code. Writes only its JSON
report outside the repository. No Lean compilation or new proof is claimed.
"""
import argparse
from contextlib import redirect_stdout
from datetime import datetime, timezone
import io
import json
import os
from pathlib import Path
import time
import csv
csv.field_size_limit(128 * 1024 * 1024)


def _check_prior_active_evidence(root, paths, blobs, registry, full_report_path, ci_metadata_path, expected_head=None, identity_override=None):
    """Bind raw current inputs to completed reports without executing repository code."""
    import copy, hashlib, json, subprocess
    def need(condition, message):
        if not condition: raise AssertionError(message)
    def digest(data): return hashlib.sha256(data).hexdigest()
    def git(*args): return subprocess.check_output(['git','-C',str(root),*args])
    def tree(commit):
        found={}
        for item in git('ls-tree','-rz','--full-tree',commit).split(b'\0'):
            if not item: continue
            meta,name=item.split(b'\t',1)
            mode,kind,oid=meta.decode().split()
            need(kind=='blob','nonfile mathematical Git input')
            found[name.decode()]=oid
        return found
    def math_input(path):
        return path.startswith(('lean/P196/','lean/registry.d/')) or path in {'lean/registry.json','lean/lakefile.toml','lean/lake-manifest.json','lean/lean-toolchain'}
    ev=json.loads((root/'docs/verification_evidence.json').read_text())
    if identity_override is not None: ev['current_source_identity']=identity_override
    meta=json.loads(ci_metadata_path.read_text())
    need(git('rev-parse','HEAD').decode().strip()==(expected_head or meta['commit']),'working base changed after external CI binding')
    full_bytes=full_report_path.read_bytes();full=json.loads(full_bytes)
    current_receipt=ev['current_full_baseline_verification']
    need(digest(full_bytes)==current_receipt['report_sha256'],'full CI artifact report hash mismatch')
    need(full['source_commit']==current_receipt['commit']=='f0226331937874c910faa84d6bf48c4f426e94a3','wrong full CI baseline')
    need(full['mode']=='full' and full['status']=='passed','full baseline receipt is not full/passed')
    add_record=ev['current_added_project_verification']
    add_bytes=(root/add_record['report_path']).read_bytes();added=json.loads(add_bytes)
    need(digest(add_bytes)==add_record['report_sha256'],'added P8 report bytes changed')
    need(added['source_commit']==add_record['source_commit']==meta['source_commit'],'wrong current extension verified source')
    need(add_record['run_id']==meta['run_id'] and add_record['artifact_id']==meta['artifact_id'],'CI metadata/run mismatch')
    import zipfile
    artifact=ci_metadata_path.parent/meta['archive']
    need(digest(artifact.read_bytes())==meta['artifact_zip_sha256']==add_record['artifact_zip_sha256'],'current CI artifact ZIP digest mismatch')
    with zipfile.ZipFile(artifact) as archive:
        names=[n for n in archive.namelist() if n.endswith('.json')]
        need(len(names)==1 and archive.read(names[0])==add_bytes,'repository receipt differs from actual downloaded CI artifact')
    need(added['mode']=='changed' and added['base']==full['source_commit'] and added['status']=='passed','P8 changed receipt scope')
    all_sources={p[5:-5].replace('/','.'):digest((root/p).read_bytes()) for p in paths if p.startswith('lean/P196/') and p.endswith('.lean')}
    need(all_sources==added['source_modules_sha256'],'current active source universe differs from P8 evidence')
    old_sources=full['source_modules_sha256'];new_names=set(all_sources)-set(old_sources)
    need(new_names and set(old_sources)<=set(all_sources),'baseline sources removed or empty extension')
    need({n:all_sources[n] for n in old_sources}==old_sources,'baseline source changed after full CI')
    merged=json.loads((root/'lean/registry.json').read_text());merged['projects']=registry
    old_registry=copy.deepcopy(merged)
    new_project_names=set(merged['projects'])-set(full['requested_audit_projects'])
    new_projects={name:old_registry['projects'].pop(name) for name in sorted(new_project_names)}
    v3_path='lean/registry.d/V3FiniteReturnBridge.json'
    v3_old=json.loads(git('show',full['source_commit']+':'+v3_path))['V3FiniteReturnBridge']
    v3_current=old_registry['projects']['V3FiniteReturnBridge']
    need(dict(v3_current,scope=v3_old['scope'])==v3_old and v3_current['scope']!=v3_old['scope'],'existing V3 registry change exceeds documented scope text')
    v3_note=ev['current_source_identity']['post_full_baseline_registry_delta']
    need(v3_note['path']==v3_path and v3_note['field']=='V3FiniteReturnBridge.scope' and v3_note['old']==v3_old['scope'] and v3_note['current']==v3_current['scope'],'recorded V3 scope clarification is stale')
    old_registry['projects']['V3FiniteReturnBridge']=v3_old
    need({m for project in new_projects.values() for m in project['modules']}==new_names,'new registered module closure differs')
    need(set(added['requested_build_modules'])==new_names|{'P196.V3FiniteReturnBridge.Bridge'},'P8/V3 selected build scope differs')
    need(set(added['requested_audit_projects'])==new_project_names|{'V3FiniteReturnBridge'},'P8/V3 selected endpoint scope differs')
    need(set(full['requested_build_modules'])==set(old_sources) and set(full['requested_audit_projects'])==set(old_registry['projects']),'incomplete full baseline coverage')
    for report,reg in [(full,old_registry),(added,merged)]:
        need(not report['errors'] and all(report['phases'][p]['status']=='passed' for p in ['rules','build','kernel_replay','axioms']),'failed/incomplete verification phase')
        need(report['toolchain']==(root/'lean/lean-toolchain').read_text().strip(),'toolchain mismatch')
        need(report['verification_script_sha256']==digest((root/'tools/verify.py').read_bytes()),'verifier differs from verified run')
        need(report['verification_support_sha256']=={'lean_source.py':digest((root/'tools/lean_source.py').read_bytes())},'lexical helper differs from verified run')
        need(set(report['allowed_axioms'])=={'propext','Classical.choice','Quot.sound'},'axiom policy differs')
        need(report['registry_sha256']==digest(json.dumps(reg,sort_keys=True).encode()),'merged registry differs from report')
        need(report['registered_projects']==len(reg['projects']),'report group count differs')
        need(report['registered_endpoint_entries']==sum(len(v['endpoints']) for v in reg['projects'].values()),'report registration count differs')
        selected=report['requested_audit_projects'];nonempty={n for n in selected if reg['projects'][n]['endpoints']}
        need(set(report['endpoint_audits'])==nonempty,'selected endpoint project coverage differs')
        for name in nonempty:
            expected=reg['projects'][name]['endpoints'];observed=report['endpoint_audits'][name]
            need(observed['requested']==expected and set(observed['observed_axioms'])==set(expected),'endpoint identity differs: '+name)
            need(all(set(a)<=set(report['allowed_axioms']) for a in observed['observed_axioms'].values()),'forbidden observed endpoint axiom')
        need(report['phases']['axioms']['endpoint_entries_checked']==sum(len(reg['projects'][n]['endpoints']) for n in selected),'endpoint audit count differs')
        replay=report['phases']['kernel_replay']
        need(replay['incomplete_count']==0 and set(replay['accepted_module_keys'])==set(report['requested_build_modules']),'incomplete accepted kernel-key coverage')
        identity={'modules':report['source_modules_sha256'],'registry':report['registry_sha256'],'toolchain':report['toolchain']}
        need(digest(json.dumps(identity,sort_keys=True).encode())==report['source_tree_sha256'],'report source fingerprint is not self-consistent')
    old_tree=tree(full['source_commit']);original={p:d for p,d in old_tree.items() if math_input(p)}
    current_inputs={p:blobs[p] for p in paths if math_input(p)}
    additions=set(current_inputs)-set(original)
    need(additions=={'lean/'+m.replace('.','/')+'.lean' for m in new_names}|{'lean/registry.d/'+name+'.json' for name in new_project_names},'unexpected added mathematical input files')
    need({p for p,d in original.items() if current_inputs[p]!=d}=={v3_path},'f022 mathematical input bytes changed outside reviewed V3 scope metadata')
    manifest=json.loads((root/'docs/audit/lean_input_manifest.json').read_text())['input_git_blob_sha1']
    need(set(manifest)==set(original) and len(manifest)==6558,'historical input manifest universe differs')
    delta={p for p,d in manifest.items() if original[p]!=d}
    need(delta=={'lean/registry.json'},'unreviewed difference against historical input manifest')
    before=json.loads(git('cat-file','blob',manifest['lean/registry.json']));after=json.loads((root/'lean/registry.json').read_text())
    note=ev['current_source_identity']['historical_manifest_delta']
    need(before['projects']['SprintAgent04']['note']==note['old'] and after['projects']['SprintAgent04']['note']==note['current'],'known metadata delta differs')
    after['projects']['SprintAgent04']['note']=before['projects']['SprintAgent04']['note']
    need(before==after,'registry difference extends beyond allowed SprintAgent04.note')
    need(len(current_inputs)==len(manifest)+len(additions)==ev['current_source_identity']['current_universe']['mathematical_input_files'],'current mathematical input count differs')
    return {'mathematical_inputs':len(current_inputs),'historical_inputs':len(manifest),'historical_metadata_deltas_before_full_baseline':len(delta),'metadata_deltas_after_full_baseline':1,'later_added_inputs':len(additions),'full_baseline_modules':len(old_sources),'verified_added_modules':len(new_names),'extension_selected_build_modules':len(added['requested_build_modules']),'extension_selected_endpoint_entries':added['phases']['axioms']['endpoint_entries_checked'],'full_ci_run':51513534482,'added_ci_run':meta['run_id'],'fresh_Lean_execution':False}



def _independent_lean_imports(raw):
 import re
 """Read only the Lean header; skip nested block and line comments."""
 result=[];depth=0
 for line in raw.decode().splitlines():
  clean='';i=0
  while i<len(line):
   if depth:
    op=line.find('/-',i);cl=line.find('-/',i)
    if op<0 and cl<0:break
    if op>=0 and (cl<0 or op<cl):depth+=1;i=op+2
    else:depth-=1;i=cl+2
   else:
    if line.startswith('--',i):break
    if line.startswith('/-',i):depth=1;i+=2
    else:clean+=line[i];i+=1
  clean=clean.strip()
  if not clean or clean=='prelude':continue
  if clean=='import':raise AssertionError('Unsupported bare multiline import header')
  if not clean.startswith('import '):break
  tokens=clean.split()[1:]
  assert tokens and all(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*",t) for t in tokens),clean
  result.extend(tokens)
 return result

def _check_completed_4caf_evidence(root, paths, blobs, registry, full_report_path, ci_metadata_path, published_commit=None):
    """Reuse the completed independent CI composition only under exact inputs."""
    import hashlib,json,subprocess
    def need(value,message):
        if not value:raise AssertionError(message)
    location='docs/audit/boolean_intake_binding.json'
    raw=(root/location).read_bytes()
    need(hashlib.sha256(raw).hexdigest()=='1207672e034b5b5a384043c731b35ce601098e1f916e02440f0c9fbb596f8b74','completed active composition receipt changed')
    binding=json.loads(raw)
    cursor=binding; extra_runs=[]
    for expected_prior in ['f30c1ffbebffd52b37e794103c8f1676b92a67244564ecbf535c1fca37fa28c8','7c2adc06a77565f21ddf449b15696954ed781346d1ae47be15a0ef2e4ecae90a','a9b536e2012e3b540cbdde898e5f15c62c87d0d0511bdd3dce4f566afb7d505a','679bb3365aecf3cbfad7abe01d820721750788869c538b09a440530681b26e2a']:
        gate=cursor['completed_current_gate']
        need(hashlib.sha256((root/gate['report_path']).read_bytes()).hexdigest()==gate['report_sha256'],'retained hosted report differs')
        extra_runs.insert(0,gate['run_id'])
        prior_raw=(root/cursor['verified_baseline']['binding_path']).read_bytes()
        need(hashlib.sha256(prior_raw).hexdigest()==cursor['verified_baseline']['binding_sha256']==expected_prior,'completed prior snapshot receipt changed')
        cursor=json.loads(prior_raw)
    prior_binding=cursor
    need(binding['status']=='passed' and not binding['current_scope']['missing_modules'] and not binding['current_scope']['missing_project_contracts'],'active composition incomplete')
    def math_input(p):
        return p.startswith(('lean/P196/','lean/registry.d/')) or p in {'lean/registry.json','lean/lakefile.toml','lean/lake-manifest.json','lean/lean-toolchain'}
    inputs={p:blobs[p] for p in sorted(paths) if math_input(p)}
    identity=hashlib.sha256(json.dumps(inputs,sort_keys=True,separators=(',',':')).encode()).hexdigest()
    need(identity==binding['current_mathematical_input_fingerprint_sha256'] and len(inputs)==binding['current_mathematical_input_count'],'current mathematical inputs differ from completed independent composition')
    for p,expected in binding['verification_tools_sha256'].items():
        need(hashlib.sha256((root/p).read_bytes()).hexdigest()==expected,'current verifier/helper differs from composed CI inputs')
    sources={p[5:-5].replace('/','.'):hashlib.sha256((root/p).read_bytes()).hexdigest() for p in inputs if p.startswith('lean/P196/') and p.endswith('.lean')}
    merged=json.loads((root/'lean/registry.json').read_text())
    merged['projects']=registry
    registry_sha=hashlib.sha256(json.dumps(merged,sort_keys=True).encode()).hexdigest()
    need(registry_sha==binding['current_registry_sha256'],'current merged registry fingerprint differs')
    toolchain=(root/'lean/lean-toolchain').read_text().strip()
    fingerprint=hashlib.sha256(json.dumps({'modules':sources,'registry':registry_sha,'toolchain':toolchain},sort_keys=True).encode()).hexdigest()
    need(fingerprint==binding['current_source_tree_sha256'] and toolchain==binding['toolchain'],'current proof-source fingerprint differs')
    counts=binding['current_scope']
    need((len(sources),len(registry),sum(len(p['endpoints']) for p in registry.values()),len({e for p in registry.values() for e in p['endpoints']}))==(counts['active_lean_modules'],counts['registered_projects'],counts['endpoint_registrations'],counts['unique_endpoint_names']),'current proof counts differ')
    pin={}
    for row in subprocess.check_output(['git','-C',str(root),'ls-tree','-rz','--full-tree',binding['current_upstream_commit']]).split(b'\0'):
        if not row:continue
        meta,p=row.split(b'\t',1);mode,kind,h=meta.decode().split();p=p.decode()
        if math_input(p):pin[p]=h
    need(set(pin)==set(inputs),'pinned proof-input universe differs')
    delta={p for p in inputs if inputs[p]!=pin[p]}
    correction=binding['metadata_only_exception']
    need(delta=={correction['path']} and pin[correction['path']]==correction['upstream_blob'] and inputs[correction['path']]==correction['current_blob'],'unexpected current proof-input delta')
    if published_commit:
        head=subprocess.check_output(['git','-C',str(root),'rev-parse','HEAD']).decode().strip()
        need(head==published_commit,'immutable published checkout mismatch')
        parents=subprocess.check_output(['git','-C',str(root),'rev-list','--parents','-n','1',published_commit]).decode().split()[1:]
        need(parents==['4caf3a4c0df09ee679f38b08d32ac9ecd78cfc13','3976c6d79ffb355ce8793fdd7adb1d011eb749ef'],'published commit parents differ from the reviewed integration')
    return {'validation':'Exact-input reuse of independently validated full55 plus eleven completed hosted extension artifacts; complete dependency-compatible union.',
        'composition_receipt_sha256':hashlib.sha256(raw).hexdigest(),'mathematical_inputs':len(inputs),
        'source_tree_sha256':fingerprint,'registry_sha256':registry_sha,'full_baseline_modules':6458,
        'covered_current_modules':len(sources),'covered_current_groups':len(registry),
        'covered_endpoint_registrations':counts['endpoint_registrations'],
        'ci_runs':[r['run_id'] for r in prior_binding['completed_evidence']]+extra_runs,
        'modified_widthfour_reverse_importers':binding['dependency_review']['current_reverse_import_closure_size'],
        'no_new_compilation_claimed':True}


def _check_completed_0409_evidence(root,paths,blobs,registry,full_report_path,ci_metadata_path,published_commit=None):
    """Independently retain the frozen 4caf union and bind the two exact additions."""
    import hashlib,json,subprocess
    def need(value,message):
        if not value:raise AssertionError(message)
    def digest(raw):return hashlib.sha256(raw).hexdigest()
    def git(*args):return subprocess.check_output(['git','-C',str(root),*args])
    def math_input(p):return p.startswith(('lean/P196/','lean/registry.d/')) or p in {'lean/registry.json','lean/lakefile.toml','lean/lake-manifest.json','lean/lean-toolchain'}
    def snapshot(ref):
        result={}
        for row in git('ls-tree','-rz','--full-tree',ref).split(b'\0'):
            if row:
                meta,p=row.split(b'\t',1);mode,kind,h=meta.decode().split()
                if math_input(p.decode()):result[p.decode()]=h
        return result
    parent='63bb16e2e44e6bcbabf248af17df54ec40fcd269';upstream='0409bfc07c294fedce1efb1ea9cdbd6d319e76ce'
    old=snapshot(parent);inputs={p:blobs[p] for p in paths if math_input(p)}
    need(set(old)<=set(inputs) and all(inputs[p]==h for p,h in old.items()),'previous verified mathematical inputs changed')
    added=set(inputs)-set(old)
    new_groups={'Actual196NativeSamples','W20ScalarT240Acceptance'}
    lean_added={p for p in added if p.endswith('.lean')}
    need(len(lean_added)==109 and added-lean_added=={'lean/registry.d/'+p+'.json' for p in new_groups},'unexpected new mathematical inputs')
    previous=_check_completed_4caf_evidence(root,paths-added,blobs,{p:v for p,v in registry.items() if p not in new_groups},full_report_path,ci_metadata_path)
    location='docs/audit/native_acceptance_intake_binding.json';raw=(root/location).read_bytes();binding=json.loads(raw)
    need(binding['status']=='passed' and not binding['pending_modules'] and not binding['pending_endpoint_registrations'],'new intake binding incomplete')
    need(binding['verified_baseline']['binding_path']=='docs/audit/boolean_intake_binding.json' and binding['verified_baseline']['binding_sha256']=='1207672e034b5b5a384043c731b35ce601098e1f916e02440f0c9fbb596f8b74','previous intake binding pointer differs')
    need(binding['current_upstream_commit']==upstream and binding['organization_parent_commit']==parent,'frozen integration parents differ')
    need(binding['current_mathematical_input_fingerprint_sha256']==digest(json.dumps(inputs,sort_keys=True,separators=(',',':')).encode()) and binding['current_mathematical_input_count']==len(inputs),'new current mathematical fingerprint differs')
    for p,h in binding['verification_tools_sha256'].items():need(digest((root/p).read_bytes())==h,'verification tool bytes changed')
    sources={p[5:-5].replace('/','.'):digest((root/p).read_bytes()) for p in inputs if p.startswith('lean/P196/') and p.endswith('.lean')}
    merged=json.loads((root/'lean/registry.json').read_text());merged['projects']=registry
    registry_sha=digest(json.dumps(merged,sort_keys=True).encode());toolchain=(root/'lean/lean-toolchain').read_text().strip()
    fingerprint=digest(json.dumps({'modules':sources,'registry':registry_sha,'toolchain':toolchain},sort_keys=True).encode())
    need((registry_sha,fingerprint,toolchain)==(binding['current_registry_sha256'],binding['current_source_tree_sha256'],binding['toolchain']),'new merged proof fingerprint differs')
    counts=binding['current_scope']
    actual=(len(sources),len(registry),sum(len(p['endpoints']) for p in registry.values()),len({e for p in registry.values() for e in p['endpoints']}))
    need(actual==(6769,537,11983,11386)==tuple(counts[k] for k in ['active_lean_modules','registered_projects','endpoint_registrations','unique_endpoint_names']),'current scope counts differ')
    pinned=snapshot(upstream);correction=binding['metadata_only_exception']
    need(set(pinned)==set(inputs) and {p for p in inputs if inputs[p]!=pinned[p]}=={correction['path']} and pinned[correction['path']]==correction['upstream_blob'] and inputs[correction['path']]==correction['current_blob'],'unexpected current proof-input delta')
    expected=[('Actual196NativeSamples',51562607937,159361303246,17757299172,'1b3161747805ac4d4be7c6fa1219f85952ed36f140385508375927d2e673faed','c3d4d4cc171ff29c0b857eb2eb303be0f1646aac','cb28f79cb0723d1b607883aec09b2ed4f3b7956d',108,290,108,0),('W20ScalarT240Acceptance',51561725820,159358358832,17758336904,'ad86f1726f2b9f135f70bc633999f3c19eb49f8f5d78a279aa44d0568cdb78bb','92b132fd24e822fe66b126212211f4af77851e6e','8308aa513631bc9caea2a5fcbd7024d0d750bbc9',1,3,0,1)]
    need(len(binding['completed_current_gates'])==2,'new gate count differs')
    graph={m:_independent_lean_imports((root/('lean/'+m.replace('.','/')+'.lean')).read_bytes()) for m in sources}
    covered=set();runs=[]
    for record,wanted in zip(binding['completed_current_gates'],expected):
        project,run,job,artifact,zip_sha,source,report_blob,module_count,endpoint_count,fresh,cached=wanted
        need(tuple(record[k] for k in ['project','run_id','job_id','artifact_id','artifact_zip_sha256','source_commit','report_git_blob','modules','endpoints','fresh_replays','accepted_keys'])==wanted,'completed hosted intake identity differs')
        p='reports/research/'+project+'/verification.json'
        need(record['report_path']==p and blobs[p]==report_blob,'canonical report identity differs')
        report_raw=(root/p).read_bytes();report=json.loads(report_raw)
        need(digest(report_raw)==record['report_sha256'] and report['source_commit']==source and report['status']=='passed' and not report['errors'],'canonical report did not pass exactly')
        need(all(report['phases'][phase]['status']=='passed' and not report['phases'][phase].get('errors',[]) for phase in ['rules','build','kernel_replay','axioms']),'new report phase incomplete')
        selected=report['requested_build_modules'];entry=registry[project]
        need(set(selected)==set(entry['modules']) and len(selected)==len(set(selected))==module_count,'new source module coverage differs')
        need(report['requested_audit_projects']==[project] and report['phases']['build']['returncode']==0,'new project selection/build differs')
        replay=report['phases']['kernel_replay']
        need((replay['module_count'],replay['requested_replay_count'],replay['accepted_unchanged_count'],replay['incomplete_count'])==(module_count,fresh,cached,0) and set(replay['accepted_module_keys'])==set(selected),'new official replay coverage differs')
        observed=report['endpoint_audits'][project]
        need(observed['requested']==entry['endpoints'] and len(entry['endpoints'])==endpoint_count and set(observed['observed_axioms'])==set(entry['endpoints']),'new endpoint audit coverage differs')
        need(all(set(v)<={'Classical.choice','Quot.sound','propext'} for v in observed['observed_axioms'].values()) and report['phases']['axioms']['endpoint_entries_checked']==endpoint_count,'new endpoint axiom policy differs')
        todo=list(selected);closure=set()
        while todo:
            module=todo.pop()
            if module in closure:continue
            need(sources.get(module)==report['source_modules_sha256'].get(module) and module in sources,'new verified dependency is not exact current source')
            closure.add(module)
            todo.extend(dep for dep in graph[module] if dep.startswith('P196.'))
        need(record['dependency_closure_modules']==len(closure) and record['artifact_report_members'],'new dependency/artifact evidence incomplete')
        covered.update(selected);runs.append(run)
    need(covered=={p[5:-5].replace('/','.') for p in lean_added},'new modules omitted by completed gates')
    declared={r['path']:r for r in binding['added_sources']}
    need(set(declared)==lean_added and all(declared[p]['git_blob']==blobs[p] and declared[p]['sha256']==digest((root/p).read_bytes()) for p in lean_added),'new source identity ledger differs')
    need(binding['added_registry_contracts']=={p:registry[p] for p in sorted(new_groups)},'new registry contracts differ')
    if published_commit:
        need(git('rev-parse','HEAD').decode().strip()==published_commit,'published checkout differs')
        need(git('rev-list','--parents','-n','1',published_commit).decode().split()[1:]==[upstream,parent],'published integration parents differ')
    return {'validation':'Exact-input reuse of the passed frozen 4caf union plus two artifact-bound canonical hosted additions; selected dependency closures match current source bytes.','composition_receipt_sha256':digest(raw),'mathematical_inputs':len(inputs),'source_tree_sha256':fingerprint,'registry_sha256':registry_sha,'full_baseline_modules':6458,'covered_current_modules':len(sources),'covered_current_groups':len(registry),'covered_endpoint_registrations':actual[2],'ci_runs':previous['ci_runs']+runs,'modified_widthfour_reverse_importers':268,'no_new_compilation_claimed':True}

def _check_historical_pending_92_evidence(root,paths,blobs,registry,full_report_path,ci_metadata_path,published_commit=None):
    """Validate current inputs and retain an explicit pending proof boundary."""
    import hashlib,json,subprocess
    def need(v,m):
        if not v:raise AssertionError(m)
    def digest(raw):return hashlib.sha256(raw).hexdigest()
    def git(*args):return subprocess.check_output(['git','-C',str(root),*args])
    def mathematical(p):return p.startswith(('lean/P196/','lean/registry.d/')) or p in {'lean/registry.json','lean/lakefile.toml','lean/lake-manifest.json','lean/lean-toolchain'}
    def snapshot(ref):
        result={}
        for row in git('ls-tree','-rz','--full-tree',ref).split(b'\0'):
            if row:
                meta,p=row.split(b'\t',1);mode,kind,h=meta.decode().split()
                if mathematical(p.decode()):result[p.decode()]=h
        return result
    upstream='485abd0364fe5188b996da7f0bf326c3b5fc8a7c';parent='e3a98aeb77c8d10287966b006b1b9e89cd71cd9d'
    old=snapshot(parent);current={p:blobs[p] for p in paths if mathematical(p)}
    need(set(old)<=set(current) and all(current[p]==h for p,h in old.items()),'completed prior mathematical source changed')
    added=set(current)-set(old);lean_added={p for p in added if p.endswith('.lean')}
    groups={'Actual196TwentyOneStateLowerBound','UniformLeftRootPairTwo','W20ScalarT240OuterThird51','Actual196UniversalStateConstraint','PeriodicCapReturn'}
    need(len(lean_added)==15 and added-lean_added=={'lean/registry.d/'+p+'.json' for p in groups},'unexpected new mathematical intake')
    prior_path='docs/audit/native_acceptance_intake_binding.json';prior_raw=(root/prior_path).read_bytes()
    need(digest(prior_raw)=='bf603b2fff26edacf8637347cfa58ef22cef7b1b7f218751c6acc98533eb138e','completed 0409 receipt changed')
    previous=_check_completed_0409_evidence(root,paths-added,blobs,{p:v for p,v in registry.items() if p not in groups},full_report_path,ci_metadata_path)
    raw=(root/'docs/audit/post_review_binding.json').read_bytes();binding=json.loads(raw)
    need(binding['status']=='pending-additional-proof-verification' and binding['input_identity_status']=='passed' and binding['new_compilation_claimed'] is False,'new intake incorrectly described as fully verified')
    need(binding['current_upstream_commit']==upstream and binding['organization_parent_commit']==parent,'frozen pending intake parents differ')
    need(binding['completed_binding']=={'path':prior_path,'sha256':digest(prior_raw),'published_commit':parent},'completed scope pointer differs')
    need(binding['completed_scope']==json.loads(prior_raw)['current_scope'],'completed proof scope changed')
    historical_raw=(root/'docs/audit/pending_intake_binding.json').read_bytes()
    need(digest(historical_raw)=='add0f22de1ea9959e82b75b5f9cecb3cad4292f94a037816f381eece9cc058c8','historical eleven-module intake changed')
    need(binding['published_organization_commit']=='92af573a93dc23479019fd189ca711318fb086a1' and binding['preceding_pending_binding']=={'path':'docs/audit/pending_intake_binding.json','sha256':digest(historical_raw),'published_commit':'92af573a93dc23479019fd189ca711318fb086a1'},'preceding pending scope pointer differs')
    identity=digest(json.dumps(current,sort_keys=True,separators=(',',':')).encode())
    need(identity==binding['current_mathematical_input_fingerprint_sha256'] and len(current)==binding['current_mathematical_input_count'],'current input fingerprint differs')
    for p,h in binding['verification_tools_sha256'].items():need(digest((root/p).read_bytes())==h,'verification tools changed')
    sources={p[5:-5].replace('/','.'):digest((root/p).read_bytes()) for p in current if p.startswith('lean/P196/') and p.endswith('.lean')}
    merged=json.loads((root/'lean/registry.json').read_text());merged['projects']=registry
    regsha=digest(json.dumps(merged,sort_keys=True).encode());toolchain=(root/'lean/lean-toolchain').read_text().strip()
    fingerprint=digest(json.dumps({'modules':sources,'registry':regsha,'toolchain':toolchain},sort_keys=True).encode())
    need((regsha,fingerprint,toolchain)==(binding['current_registry_sha256'],binding['current_source_tree_sha256'],binding['toolchain']),'current pending fingerprint differs')
    actual=(len(sources),len(registry),sum(len(p['endpoints']) for p in registry.values()),len({e for p in registry.values() for e in p['endpoints']}))
    need(actual==(6784,542,12031,11434)==tuple(binding['current_scope'][k] for k in ['active_lean_modules','registered_projects','endpoint_registrations','unique_endpoint_names']),'current scope differs')
    pending={p[5:-5].replace('/','.') for p in lean_added}
    need(set(binding['pending_modules'])==pending and len(binding['pending_modules'])==15,'pending Lean modules omitted or duplicated')
    expected=[{'project':p,'endpoint':e} for p in sorted(groups) for e in registry[p]['endpoints']]
    need(binding['pending_endpoint_registrations']==expected and len(expected)==48,'pending endpoint registrations omitted')
    need(binding['new_registry_contracts']=={p:registry[p] for p in sorted(groups)},'pending registry contracts changed')
    declared={r['path']:r for r in binding['new_sources']}
    need(set(declared)==lean_added and all(declared[p]['git_blob']==blobs[p] and declared[p]['sha256']==digest((root/p).read_bytes()) for p in lean_added),'pending source identities differ')
    pin=snapshot(upstream);correction=binding['metadata_only_exception']
    need(set(pin)==set(current) and {p for p in current if current[p]!=pin[p]}=={correction['path']} and pin[correction['path']]==correction['upstream_blob'] and current[correction['path']]==correction['current_blob'],'unexpected current proof-input modification')
    if published_commit:
        need(git('rev-parse','HEAD').decode().strip()==published_commit,'published checkout differs')
        need(git('rev-list','--parents','-n','1',published_commit).decode().split()[1:]==['92af573a93dc23479019fd189ca711318fb086a1'],'published parents differ')
    return {'validation':'Every current mathematical input is identified. Completed exact-source coverage remains the immutable 6769-module 0409 union; fifteen newer upstream modules are explicitly pending independent proof-evidence binding.','proof_coverage_status':'pending-additional-proof-verification','composition_receipt_sha256':digest(raw),'mathematical_inputs':len(current),'source_tree_sha256':fingerprint,'registry_sha256':regsha,'full_baseline_modules':6458,'current_modules':6784,'current_groups':542,'covered_current_modules':6769,'covered_current_groups':537,'covered_endpoint_registrations':11983,'pending_current_modules':15,'pending_current_groups':5,'pending_endpoint_registrations':48,'ci_runs':previous['ci_runs'],'modified_widthfour_reverse_importers':268,'no_new_compilation_claimed':True}


def _check_completed_6784_evidence(root,paths,blobs,registry,full_report_path,ci_metadata_path,published_commit=None):
    """Independently bind the retained completed rounds to every current active input."""
    import hashlib,json,re,subprocess
    def need(v,m):
        if not v:raise AssertionError(m)
    def digest(raw):return hashlib.sha256(raw).hexdigest()
    def git(*args):return subprocess.check_output(['git','-C',str(root),*args])
    def mathematical(p):return p.startswith(('lean/P196/','lean/registry.d/')) or p in {'lean/registry.json','lean/lakefile.toml','lean/lake-manifest.json','lean/lean-toolchain'}
    historical=_check_historical_pending_92_evidence(root,paths,blobs,registry,full_report_path,ci_metadata_path)
    raw=(root/'docs/audit/post_review_proof_binding.json').read_bytes()
    need(digest(raw)=='8c1a87655e916cf48f3a4398dce71c7725927159bb0c48aa39414f7c27e29fd9','completed intake binding changed')
    binding=json.loads(raw)
    need(binding['status']=='passed' and binding['new_compilation_claimed'] is False,'completed binding status differs')
    need(binding['current_upstream_commit']=='485abd0364fe5188b996da7f0bf326c3b5fc8a7c' and binding['organization_parent_commit']=='dc10e2473f67a1036dd4ae8b387e51621dd0a0ff','completed binding source parents differ')
    pending_raw=(root/'docs/audit/post_review_binding.json').read_bytes();pending=json.loads(pending_raw)
    need(digest(pending_raw)=='3abc9d45e0052dfbd6f08eb39a9651a87d32131914b33da0c865991f57877013','historical pending binding changed')
    need(binding['previous_pending_binding']=={'path':'docs/audit/post_review_binding.json','sha256':digest(pending_raw),'published_commit':'dc10e2473f67a1036dd4ae8b387e51621dd0a0ff'},'pending provenance differs')
    need(binding['verified_baseline']=={'binding_path':'docs/audit/native_acceptance_intake_binding.json','binding_sha256':'bf603b2fff26edacf8637347cfa58ef22cef7b1b7f218751c6acc98533eb138e','published_commit':'e3a98aeb77c8d10287966b006b1b9e89cd71cd9d','scope':pending['completed_scope']},'completed baseline provenance differs')
    current={p:blobs[p] for p in paths if mathematical(p)}
    need(digest(json.dumps(current,sort_keys=True,separators=(',',':')).encode())==binding['current_mathematical_input_fingerprint_sha256']==pending['current_mathematical_input_fingerprint_sha256'],'completed current input identity differs')
    need(binding['current_mathematical_input_count']==len(current),'completed current input count differs')
    need(binding['verification_tools_sha256']==pending['verification_tools_sha256'] and binding['metadata_only_exception']==pending['metadata_only_exception'],'verification policy or exception changed')
    sources={p[5:-5].replace('/','.'):digest((root/p).read_bytes()) for p in current if p.startswith('lean/P196/') and p.endswith('.lean')}
    merged=json.loads((root/'lean/registry.json').read_text());merged['projects']=registry
    regsha=digest(json.dumps(merged,sort_keys=True).encode());toolchain=(root/'lean/lean-toolchain').read_text().strip()
    fingerprint=digest(json.dumps({'modules':sources,'registry':regsha,'toolchain':toolchain},sort_keys=True).encode())
    need((regsha,fingerprint,toolchain)==(binding['current_registry_sha256'],binding['current_source_tree_sha256'],binding['toolchain']),'completed current fingerprint differs')
    need(binding['current_scope']==pending['current_scope'] and len(sources)==6784 and len(registry)==542,'completed current scope differs')
    need(binding['added_sources']==pending['new_sources'] and binding['added_registry_contracts']==pending['new_registry_contracts'] and binding['added_module_count']==15 and binding['added_endpoint_registrations']==48,'completed intake membership differs')
    execution=binding['canonical_execution']
    need((execution['run_id'],execution['job_id'],execution['artifact_id'],execution['controller_commit'],execution['artifact_zip_sha256'],execution['run_conclusion'],execution['job_conclusion'])==(51560865234,159355525963,17760578561,'48a979dae930eec1b7928800d04e19d2362f6332','fe8b3b3737add4a810287ed2604d7e99da4d85a865fcb610433ac9a60d9c3785','success','success'),'canonical hosted provenance differs')
    graph={m:_independent_lean_imports((root/('lean/'+m.replace('.','/')+'.lean')).read_bytes()) for m in sources}
    cache={}
    def snapshot(ref):
        result={}
        for row in git('ls-tree','-rz','--full-tree',ref).split(b'\0'):
            if row:
                meta,p=row.split(b'\t',1);mode,kind,h=meta.decode().split();need(kind=='blob','nonblob verified source');result[p.decode()]=h
        return result
    def bytes_at(tree,p):
        h=tree[p]
        if h not in cache:
            cache[h]=(root/p).read_bytes() if blobs.get(p)==h else git('cat-file','blob',h)
            need(hashlib.sha1(b'blob '+str(len(cache[h])).encode()+b'\0'+cache[h]).hexdigest()==h,'verified Git source bytes differ')
        return cache[h]
    previous_keys={};previous_selected=set();closure=set()
    need(len(binding['completed_current_gates'])==3,'canonical round count differs')
    hashes=['f1c962436776829298b412bca5f891338d6ef1a00d658944d7fe4748ad4a90e8','7005f832729513956088544d80cc563c6bf98633751f92627b8451e896e405a1','0a3304decd35170fb42732080e9314397fb3001fcdd0333b8466403b2554c16e']

    for index,(gate,count,fresh,cached) in enumerate(zip(binding['completed_current_gates'],[24,144,145],[24,120,1],[0,24,144]),1):
        report_raw=(root/gate['report_path']).read_bytes()
        need(digest(report_raw)==gate['report_sha256']==hashes[index-1] and blobs[gate['report_path']]==gate['report_git_blob'] and len(report_raw)==gate['report_bytes'],'retained canonical report identity differs')
        report=json.loads(report_raw)
        need(report['status']=='passed' and not report['errors'] and report['mode']=='changed','canonical report not passed')
        need(report['source_commit']==gate['source_commit'] and report['toolchain']==toolchain and set(report['allowed_axioms'])=={'Classical.choice','Quot.sound','propext'},'canonical source/toolchain/policy differs')
        need(report['verification_script_sha256']==binding['verification_tools_sha256']['tools/verify.py'],'canonical verifier fingerprint differs')
        for name,h in report['verification_support_sha256'].items():need(binding['verification_tools_sha256']['tools/'+name]==h,'canonical support fingerprint differs')
        tree=snapshot(gate['source_commit'])
        for path,h in binding['verification_tools_sha256'].items():need(digest(bytes_at(tree,path))==h,'verified source tool differs')
        for path in ['lean/lean-toolchain','lean/lakefile.toml','lean/lake-manifest.json']:need(tree[path]==blobs[path],'verified configuration differs')
        src_reg=json.loads(bytes_at(tree,'lean/registry.json'))
        for path in sorted(tree):
            if path.startswith('lean/registry.d/') and path.endswith('.json'):
                part=json.loads(bytes_at(tree,path));need(not(set(part)&set(src_reg['projects'])),'verified registry duplicate');src_reg['projects'].update(part)
        srcmap={p[5:-5].replace('/','.'):digest(bytes_at(tree,p)) for p in tree if p.startswith('lean/P196/') and p.endswith('.lean')}
        src_reg_sha=digest(json.dumps(src_reg,sort_keys=True).encode())
        need(srcmap==report['source_modules_sha256'] and src_reg_sha==report['registry_sha256']==gate['registry_sha256'],'verified source universe or registry differs')
        need(report['source_tree_sha256']==gate['source_tree_sha256']==digest(json.dumps({'modules':srcmap,'registry':src_reg_sha,'toolchain':toolchain},sort_keys=True).encode()),'verified source fingerprint differs')
        need(report['registered_projects']==len(src_reg['projects']) and report['registered_endpoint_entries']==sum(len(p['endpoints']) for p in src_reg['projects'].values()),'verified global registry counts differ')
        for phase in ['rules','build','kernel_replay','axioms']:
            value=report['phases'][phase];need(value['status']=='passed' and not value.get('errors',[]),'canonical phase incomplete')
        need(report['phases']['build']['returncode']==0 and report['phases']['build']['selected_module_count']==count,'canonical build incomplete')
        selected=report['requested_build_modules'];need(len(selected)==len(set(selected))==count==gate['selected_modules'],'canonical selected modules differ')
        replay=report['phases']['kernel_replay'];keys=replay['accepted_module_keys']
        need((replay['module_count'],replay['requested_replay_count'],replay['accepted_unchanged_count'],replay['incomplete_count'])==(count,fresh,cached,0),'canonical replay coverage differs')
        need(keys==gate['accepted_module_keys'] and set(keys)==set(selected) and all(re.fullmatch('[0-9a-f]{64}',h) for h in keys.values()),'canonical accepted keys differ')
        need(set(previous_keys)<=set(keys) and all(keys[m]==h for m,h in previous_keys.items()) and cached==len(previous_keys) and len(set(selected)-previous_selected)==fresh,'canonical fresh-key lineage differs')
        need((gate['round'],gate['fresh_replays'],gate['accepted_unchanged'])==(index,fresh,cached),'recorded replay lineage differs')
        requested=report['requested_audit_projects'];audits=report['endpoint_audits'];total=0
        need(len(requested)==len(set(requested)) and set(requested)==set(audits) and requested==gate['requested_audit_projects'],'canonical project selection differs')
        for project in requested:
            entry=src_reg['projects'][project];observed=audits[project]
            need(observed['requested']==entry['endpoints'] and len(observed['requested'])==len(set(observed['requested'])),'canonical endpoint identities differ')
            need(set(observed['observed_axioms'])==set(entry['endpoints']) and all(set(v)<={'Classical.choice','Quot.sound','propext'} for v in observed['observed_axioms'].values()),'canonical observed axiom policy differs')
            total+=len(entry['endpoints'])
        need(total==report['phases']['axioms']['endpoint_entries_checked']==gate['endpoint_registrations_audited'],'canonical endpoint totals differ')
        if index==3:
            need(gate['source_commit']=='485abd0364fe5188b996da7f0bf326c3b5fc8a7c' and srcmap==sources and total==385,'final canonical source coverage differs')
            need(set(pending['pending_modules'])<=set(selected) and set(pending['new_registry_contracts'])<=set(requested),'completed intake omitted')
            need(all(registry[p]==src_reg['projects'][p] for p in requested),'current audited project contract differs')
            todo=list(selected)
            while todo:
                module=todo.pop()
                if module in closure:continue
                need(module in sources and sources[module]==srcmap.get(module),'current verified dependency differs: '+module);closure.add(module)
                todo.extend(dep for dep in graph[module] if dep.startswith('P196.'))
        previous_keys=keys;previous_selected=set(selected)
    need(binding['kernel_lineage']=={'rounds':3,'final_selected_modules':145,'fresh_replays_by_round':[24,120,1],'accepted_keys_by_round':[0,24,144],'all_final_keys_traced_to_fresh_successful_replay':True,'final_endpoint_registrations_audited':385},'canonical lineage summary differs')
    need(binding['dependency_review']=={'selected_dependency_closure_modules':len(closure),'all_selected_dependencies_match_current_source':True,'all_existing_mathematical_inputs_unchanged':True,'all_current_lean_sources_match_final_canonical_source':True},'canonical dependency summary differs')
    if published_commit:
        need(git('rev-parse','HEAD').decode().strip()==published_commit,'published checkout differs')
        need(git('rev-list','--parents','-n','1',published_commit).decode().split()[1:]==['dc10e2473f67a1036dd4ae8b387e51621dd0a0ff'],'completed publication parent differs')
    return {'validation':'The immutable completed 6769-module proof union plus fifteen exact-source additions covered by the retained successful three-round canonical gate; all 145 final accepted keys trace to fresh successful replay and every current dependency matches.','proof_coverage_status':'passed','composition_receipt_sha256':digest(raw),'mathematical_inputs':len(current),'source_tree_sha256':fingerprint,'registry_sha256':regsha,'full_baseline_modules':6458,'current_modules':6784,'current_groups':542,'covered_current_modules':6784,'covered_current_groups':542,'covered_endpoint_registrations':12031,'pending_current_modules':0,'pending_current_groups':0,'pending_endpoint_registrations':0,'ci_runs':historical['ci_runs']+[51560865234],'modified_widthfour_reverse_importers':268,'no_new_compilation_claimed':True}

def reuse_archive_crosscheck(root,paths,table,blobs,receipt_path,manifest_path):
    """Reuse all35 unchanged payloads strictly and stream the two newly added object archives."""
    import collections,csv,gzip
    additions={
      'reports/research/W20ScalarT240FifthDomains/accepted-objects.zip':'2abc2dfa6ce036d8ab5a3ff61de663464a3ebd4e',
      'reports/research/W20ScalarT240OuterSecondDomains/accepted-objects.tar.gz':'063e078707f3c0b4b52aaf2020fe5c80831d8bf8'}
    def need(v,m):
        if not v:raise AssertionError(m)
    archive_paths={p for p in paths if p.endswith(('.zip','.tar','.tar.gz','.tgz','.gz')) and table[p]['kind']!='generated-index'}
    need(set(additions)<=archive_paths and len(archive_paths)==37,'unexpected final archive universe')
    with gzip.open(root/'docs/catalog/archives.csv.gz','rt',newline='') as f:
        all_member_rows=list(csv.DictReader(f))
    need({r['archive'] for r in all_member_rows}==archive_paths,'unexpected archive rows outside the checked universe')
    need(all(blobs[p]==h for p,h in additions.items()),'new object archive is not the exact94b upstream payload')
    previous=_reuse_archive_35_crosscheck(root,paths-set(additions),table,blobs,receipt_path,manifest_path)
    fresh=check_archives(root,paths,table,restrict_archives=set(additions))
    need(fresh['archives']==2,'new object archive coverage differs')
    need(len(all_member_rows)==previous['members_including_directories']+fresh['members_including_directories'],'archive member coverage has a gap')
    types=collections.Counter(previous['entry_types']);types.update(fresh['entry_types'])
    return {'validation':'Exact identity reuse of the complete35-container passed payload audit plus independently streamed hashes for the two new object archives; all current-file associations independently recomputed. No archive compilation claimed.','archives':37,'members_including_directories':previous['members_including_directories']+fresh['members_including_directories'],'entry_types':dict(types),'duplicate_name_occurrences':previous['duplicate_name_occurrences']+fresh['duplicate_name_occurrences'],'lean_members':previous['lean_members']+fresh['lean_members'],'payload_bytes_previously_hashed':previous['payload_bytes_previously_hashed'],'payload_bytes_hashed_this_run':fresh['payload_bytes_hashed'],'container_bytes_rehashed_by_current_file_audit':sum(int(table[p]['bytes']) for p in archive_paths),'member_ledger_git_blob':blobs['docs/catalog/archives.csv.gz'],'prior_audit_sha256':previous['prior_audit_sha256'],'prior_audited_tree':previous['prior_audited_tree'],'prior_35_container_check':previous,'new_object_archive_check':fresh,'new_container_git_blobs':additions,'immutable_prior_member_fields_identical':True}


def check_archives(root, paths, table, restrict_archives=None):
    """Stream real containers independently; preserve order and duplicate names."""
    import collections,csv,gzip,hashlib,json,stat,tarfile,zipfile
    def need(condition,message):
        if not condition: raise AssertionError(message)
    def content(stream):
        h=hashlib.sha256();size=0
        while True:
            block=stream.read(1024*1024)
            if not block:break
            h.update(block);size+=len(block)
        return size,h.hexdigest()
    with gzip.open(root/'docs/catalog/archives.csv.gz','rt',newline='') as stream:
        rows=[r for r in csv.DictReader(stream) if restrict_archives is None or r['archive'] in restrict_archives]
    indexed={}
    for row in rows:
        identity=json.loads(row['member_id'])
        need(isinstance(identity,list) and len(identity)==2 and isinstance(identity[1],int),'invalid archive member ID')
        key=tuple(identity);need(key not in indexed,'duplicate archive ordinal identity')
        indexed[key]=row
    archive_paths={p for p in paths if p.endswith(('.zip','.tar','.tar.gz','.tgz','.gz')) and table[p]['kind']!='generated-index'}
    if restrict_archives is not None:archive_paths &= set(restrict_archives)
    need(archive_paths=={r['archive'] for r in rows},'archive container universe mismatch')
    seen=set();types=collections.Counter();duplicate_names=0;source_members=0;payload_bytes=0
    def compare(archive,ordinal,name,occurrence,kind,size,digest,link=''):
        nonlocal source_members,payload_bytes,duplicate_names
        key=(archive,ordinal);need(key in indexed,f'uncataloged archive member {key}')
        row=indexed[key];seen.add(key);types[kind]+=1
        need(row['archive']==archive and row['container']==archive,'unexpected nested container; cannot silently skip')
        need(row['archive_sha256']==table[archive]['sha256'],'archive container hash is stale')
        need((row['member'],int(row['occurrence']),row['entry_type'],int(row['bytes']),row['sha256'],row['link_target'])==(name,occurrence,kind,size,digest,link),f'archive member metadata/hash mismatch: {key} {name}')
        if occurrence>1:duplicate_names+=1
        expected_matches={p for p,r in table.items() if r['sha256']==digest} if kind=='file' else set()
        need(set(filter(None,row['identical_active_files'].split(';')))==expected_matches,'archive/current associations are incomplete')
        if not name.endswith('.lean'):need(not row['imports'],'non-Lean member has fabricated imports')
        if kind=='file':
            payload_bytes+=size
            if name.endswith('.lean'):source_members+=1
            for path in filter(None,row['identical_active_files'].split(';')):
                need(path in table and table[path]['sha256']==digest,'incorrect archive/current duplicate association')
    for archive in sorted(archive_paths):
        path=root/archive;occurrences=collections.Counter()
        if archive.endswith('.zip'):
            with zipfile.ZipFile(path) as handle:
                for ordinal,info in enumerate(handle.infolist(),1):
                    name=info.filename;occurrences[name]+=1
                    if info.is_dir():kind,size,digest,link='directory',0,'',''
                    elif stat.S_ISLNK(info.external_attr>>16):
                        kind,size,digest,link='symlink',0,'',handle.read(info).decode('utf-8')
                    else:
                        kind,link='file',''
                        with handle.open(info) as member:size,digest=content(member)
                        need(size==info.file_size,'ZIP declared size mismatch')
                    compare(archive,ordinal,name,occurrences[name],kind,size,digest,link)
        elif archive.endswith(('.tar','.tar.gz','.tgz')):
            with (gzip.open(path,'rb') if archive.endswith(('.tar.gz','.tgz')) else path.open('rb')) as decoded:
                with tarfile.open(fileobj=decoded,mode='r|') as handle:
                    for ordinal,info in enumerate(handle,1):
                        name=info.name;occurrences[name]+=1
                        if info.isdir():kind,size,digest,link='directory',0,'',''
                        elif info.issym() or info.islnk():kind,size,digest,link='symlink' if info.issym() else 'hardlink',0,'',info.linkname
                        else:
                            need(info.isfile(),'unsupported archive special member')
                            kind,link='file',''
                            with handle.extractfile(info) as member:size,digest=content(member)
                            need(size==info.size,'TAR declared size mismatch')
                        compare(archive,ordinal,name,occurrences[name],kind,size,digest,link)
                    while decoded.read(1024*1024):pass
        else:
            need(archive.endswith('.gz'),'unrecognized archive format')
            with gzip.open(path,'rb') as handle:size,digest=content(handle)
            compare(archive,1,path.name[:-3],1,'file',size,digest)
    need(seen==set(indexed),'catalog contains absent archive ordinals')
    if restrict_archives is None:
        need(len(archive_paths)==35 and types=={'file':41954,'directory':112},'unexpected current archive inventory')
        need(source_members==34867,'historical Lean member count differs')
    return {'archives':len(archive_paths),'members_including_directories':len(rows),'entry_types':dict(types),'duplicate_name_occurrences':duplicate_names,'lean_members':source_members,'payload_bytes_hashed':payload_bytes}


def _reuse_archive_35_crosscheck(root,paths,table,blobs,receipt_path,manifest_path):
    """Reuse the actual prior payload audit only after exact input identity checks."""
    import collections,csv,gzip,hashlib,io,json,subprocess
    def need(value,message):
        if not value:raise AssertionError(message)
    raw=receipt_path.read_bytes();receipt_sha=hashlib.sha256(raw).hexdigest()
    need(receipt_sha=='52de874bb032be171d425ccf5770e7d9b32bd4ed98a29b7290930a9e62eaf46a','prior independent archive audit is not the known passed receipt')
    receipt=json.loads(raw);manifest=json.loads(manifest_path.read_text())
    need(receipt['status']=='passed' and not receipt['errors'],'prior independent audit did not pass')
    need(manifest['expected_tree_sha']==receipt['counts']['expected_git_tree'],'prior audit/tree-manifest mismatch')
    old={}
    for row in subprocess.check_output(['git','-C',str(root),'ls-tree','-rz','--full-tree',manifest['base_commit']]).split(b'\0'):
        if not row:continue
        meta,path=row.split(b'\t',1);mode,kind,digest=meta.decode().split();need(kind=='blob','nonblob prior tree');old[path.decode()]=(mode,digest)
    for row in manifest['tree_elements']:
        need(row['type']=='blob','unexpected prior tree element')
        if row['sha'] is None:old.pop(row['path'])
        else:old[row['path']]=(row['mode'],row['sha'])
    nodes={}
    for path,value in old.items():
        node=nodes;parts=path.split('/')
        for part in parts[:-1]:node=node.setdefault(part,{})
        node[parts[-1]]=value
    def tree(node):
        body=[]
        for name,value in sorted(node.items(),key=lambda p:p[0].encode()+(b'/' if isinstance(p[1],dict) else b'')):
            mode,digest=('40000',tree(value)) if isinstance(value,dict) else value
            body.append(mode.encode()+b' '+name.encode()+b'\0'+bytes.fromhex(digest))
        data=b''.join(body);return hashlib.sha1(b'tree '+str(len(data)).encode()+b'\0'+data).hexdigest()
    need(tree(nodes)==manifest['expected_tree_sha'],'prior audited Git tree does not reconstruct')
    ledger='docs/catalog/archives.csv.gz'
    suffixes=('.zip','.tar','.tar.gz','.tgz','.gz')
    old_archives={p for p in old if p.endswith(suffixes) and p!=ledger}
    current_archives={p for p in paths if p.endswith(suffixes) and table[p]['kind']!='generated-index'}
    need(old_archives==current_archives and len(current_archives)==35,'archive universe changed; prior audit cannot be reused')
    for p in current_archives:need(blobs[p]==old[p][1],'archive bytes changed; prior audit cannot be reused: '+p)
    prior_ledger=subprocess.check_output(['git','-C',str(root),'cat-file','blob',old[ledger][1]])
    need(hashlib.sha1(b'blob '+str(len(prior_ledger)).encode()+b'\0'+prior_ledger).hexdigest()==old[ledger][1],'prior member ledger Git identity differs')
    prior_rows={}
    with gzip.open(io.BytesIO(prior_ledger),'rt',newline='') as f:
        for row in csv.DictReader(f):
            key=tuple(json.loads(row['member_id']));need(key not in prior_rows,'duplicate prior archive ordinal');prior_rows[key]=row
    by_hash=collections.defaultdict(set)
    for path,row in table.items():
        if row['sha256']:by_hash[row['sha256']].add(path)
    types=collections.Counter();seen=set();lean=0;payload=0;duplicate_names=0;changed_associations=0
    with gzip.open(root/ledger,'rt',newline='') as f:
        for row in csv.DictReader(f):
            if row['archive'] not in current_archives:continue
            key=tuple(json.loads(row['member_id']));need(key not in seen,'duplicate archive ordinal');seen.add(key)
            need(key in prior_rows,'archive member identity was added or changed')
            old_row=prior_rows.pop(key)
            need(set(row)==set(old_row),'archive member-ledger schema changed')
            need(all(row[k]==old_row[k] for k in row if k!='identical_active_files'),'immutable archive member metadata changed: '+str(key))
            expected_links=by_hash[row['sha256']] if row['entry_type']=='file' else set()
            need(set(filter(None,row['identical_active_files'].split(';')))==expected_links,'archive/current duplicate associations are incomplete or stale')
            changed_associations+=row['identical_active_files']!=old_row['identical_active_files']
            need(row['archive'] in current_archives and row['archive_sha256']==table[row['archive']]['sha256'],'archive container digest association changed')
            types[row['entry_type']]+=1
            if int(row['occurrence'])>1:duplicate_names+=1
            if row['entry_type']=='file':
                payload+=int(row['bytes']);lean+=row['member'].endswith('.lean')
                for p in filter(None,row['identical_active_files'].split(';')):need(p in table and table[p]['sha256']==row['sha256'],'reused archive/current duplicate association is stale')
    need(not prior_rows,'archive member identities were removed')
    previous=receipt['counts']['archive_crosscheck']
    need((len(seen),dict(types),lean,payload,duplicate_names)==(previous['members_including_directories'],previous['entry_types'],previous['lean_members'],previous['payload_bytes_hashed'],previous['duplicate_name_occurrences']),'reused member-ledger counts differ')
    return {'validation':'exact container and immutable member-field identity reuse of passed independent payload audit; current-file associations recomputed','prior_audit_sha256':receipt_sha,'prior_audited_tree':manifest['expected_tree_sha'],'archives':len(current_archives),'members_including_directories':len(seen),'entry_types':dict(types),'duplicate_name_occurrences':duplicate_names,'lean_members':lean,'payload_bytes_previously_hashed':payload,'payload_bytes_hashed_this_run':0,'container_bytes_rehashed_by_current_file_audit':sum(int(table[p]['bytes']) for p in current_archives),'member_ledger_git_blob':blobs[ledger],'prior_member_ledger_git_blob':old[ledger][1],'immutable_member_fields_identical':True,'changed_current_file_association_rows':changed_associations,'container_git_blobs':{p:blobs[p] for p in sorted(current_archives)}}


def expected_git_tree(root,paths,blobs):
    import hashlib,stat,subprocess
    staged={}
    for row in subprocess.check_output(['git','-C',str(root),'ls-files','--stage','-z']).split(b'\0'):
        if not row:continue
        meta,path=row.split(b'\t',1);mode,digest,stage=meta.decode().split()
        if stage!='0':raise AssertionError('unresolved index conflict')
        staged[path.decode()]=mode
    nodes={}
    for path in paths:
        info=(root/path).lstat()
        if not stat.S_ISREG(info.st_mode):raise AssertionError('unexpected nonregular Git file: '+path)
        mode='100755' if info.st_mode&0o111 else '100644'
        if path in staged and mode!=staged[path]:raise AssertionError('index/filesystem executable mode differs: '+path)
        node=nodes;parts=path.split('/')
        for part in parts[:-1]:node=node.setdefault(part,{})
        node[parts[-1]]=(mode,blobs[path])
    def tree(node):
        body=[]
        for name,value in sorted(node.items(),key=lambda pair:pair[0].encode()+ (b'/' if isinstance(pair[1],dict) else b'')):
            mode,sha=('40000',tree(value)) if isinstance(value,dict) else value
            body.append(mode.encode()+b' '+name.encode()+b'\0'+bytes.fromhex(sha))
        raw=b''.join(body)
        return hashlib.sha1(b'tree '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
    return tree(nodes)



def _check_completed_6791_evidence(root,paths,blobs,registry,full_report_path,ci_metadata_path,published_commit=None):
    """Preserve the completed 6784-source union and independently audit the seven exact additions."""
    import hashlib,json,re,subprocess
    def need(v,m):
        if not v:raise AssertionError(m)
    def digest(raw):return hashlib.sha256(raw).hexdigest()
    def git(*args):return subprocess.check_output(['git','-C',str(root),*args])
    def mathematical(p):return p.startswith(('lean/P196/','lean/registry.d/')) or p in {'lean/registry.json','lean/lakefile.toml','lean/lake-manifest.json','lean/lean-toolchain'}
    def snapshot(ref):
        result={}
        for row in git('ls-tree','-rz','--full-tree',ref).split(b'\0'):
            if row:
                meta,p=row.split(b'\t',1);mode,kind,h=meta.decode().split()
                need(kind=='blob','nonblob source snapshot');result[p.decode()]=h
        return result
    parent='f58b929398c1b373881d6bbc1c5786f645c6ff60';upstream='ebecf62e083034c8faae625e69c190530974ed38'
    old={p:h for p,h in snapshot(parent).items() if mathematical(p)}
    current={p:blobs[p] for p in paths if mathematical(p)}
    need(set(old)<=set(current) and all(current[p]==h for p,h in old.items()),'completed 6784 mathematical source changed')
    added=set(current)-set(old);lean_added={p for p in added if p.endswith('.lean')}
    groups={'Actual196PositiveSampleProvenance','W20ScalarT240OuterThird49'}
    need(len(lean_added)==7 and added-lean_added=={'lean/registry.d/'+p+'.json' for p in groups},'unexpected final mathematical intake')
    previous=_check_completed_6784_evidence(root,paths-added,blobs,{p:v for p,v in registry.items() if p not in groups},full_report_path,ci_metadata_path)
    prior_raw=(root/'docs/audit/post_review_proof_binding.json').read_bytes();prior=json.loads(prior_raw)
    need(digest(prior_raw)=='8c1a87655e916cf48f3a4398dce71c7725927159bb0c48aa39414f7c27e29fd9','completed baseline receipt changed')
    raw=(root/'docs/audit/final_intake_binding.json').read_bytes();binding=json.loads(raw)
    need(digest(raw)=='5083d1056adb5f77fe9d01fcd9708ee920b7c0825b3b4acbb2c89f5234e6d0cc','seven-source artifact binding changed')
    need(binding['status']=='passed' and not binding['pending_modules'] and not binding['pending_endpoint_registrations'] and binding['no_new_compilation_claimed'] is True,'final source binding incomplete')
    need(binding['current_upstream_commit']==upstream and binding['organization_parent_commit']==parent,'frozen final parents differ')
    need(binding['verified_baseline']=={'binding_path':'docs/audit/post_review_proof_binding.json','binding_sha256':digest(prior_raw),'published_commit':parent,'scope':prior['current_scope']},'baseline pointer differs')
    need(binding['metadata_only_exception'] is None and binding['historical_metadata_only_exception']==prior['metadata_only_exception'],'historical metadata exception changed')
    pinned={p:h for p,h in snapshot(upstream).items() if mathematical(p)}
    need(pinned==current,'current proofs/configuration/registries differ from frozen upstream')
    need(digest(json.dumps(current,sort_keys=True,separators=(',',':')).encode())==binding['current_mathematical_input_fingerprint_sha256'] and len(current)==binding['current_mathematical_input_count'],'current final input fingerprint differs')
    for p,h in binding['verification_tools_sha256'].items():need(digest((root/p).read_bytes())==h,'verification tool changed')
    sources={p[5:-5].replace('/','.'):digest((root/p).read_bytes()) for p in current if p.startswith('lean/P196/') and p.endswith('.lean')}
    merged=json.loads((root/'lean/registry.json').read_text());merged['projects']=registry
    registry_sha=digest(json.dumps(merged,sort_keys=True).encode());toolchain=(root/'lean/lean-toolchain').read_text().strip()
    fingerprint=digest(json.dumps({'modules':sources,'registry':registry_sha,'toolchain':toolchain},sort_keys=True).encode())
    need((registry_sha,fingerprint,toolchain)==(binding['current_registry_sha256'],binding['current_source_tree_sha256'],binding['toolchain']),'current final registry/source fingerprint differs')
    actual=(len(sources),len(registry),sum(len(p['endpoints']) for p in registry.values()),len({e for p in registry.values() for e in p['endpoints']}))
    need(actual==(6791,544,12084,11487)==tuple(binding['current_scope'][k] for k in ['active_lean_modules','registered_projects','endpoint_registrations','unique_endpoint_names']),'current final scope differs')
    need(binding['current_scope']['missing_modules']==binding['current_scope']['missing_project_contracts']==[],'missing scope entries')
    need((binding['added_module_count'],binding['added_endpoint_registrations'])==(7,53),'new scope counts differ')
    need(binding['added_registry_contracts']=={p:registry[p] for p in sorted(groups)},'new registry contracts differ')
    declared={r['path']:r for r in binding['added_sources']}
    need(set(declared)==lean_added and all(declared[p]['git_blob']==blobs[p] and declared[p]['sha256']==digest((root/p).read_bytes()) for p in lean_added),'new source identity ledger differs')
    graph={m:_independent_lean_imports((root/('lean/'+m.replace('.','/')+'.lean')).read_bytes()) for m in sources}
    policy={'Classical.choice','Quot.sound','propext'}
    gates=binding['completed_current_gates'];need(len(gates)==4,'final gate count differs')
    expected=[
      ('W20ScalarT240OuterThird49','fresh-replay',51571293540,159390388944,17762540865,2,2,2,0),
      ('W20ScalarT240OuterThird49','current',51573417469,159397406385,17762798346,2,2,0,2),
      ('Actual196PositiveSampleProvenance','fresh-replay',51573581722,159397961152,17762583500,5,51,5,0),
      ('Actual196PositiveSampleProvenance','current',51574691211,159401667439,17763164669,5,51,0,5)]
    replay_keys={};covered=set();runs=[]
    def at(tree,p):
        h=tree[p]
        raw=(root/p).read_bytes() if blobs.get(p)==h else git('cat-file','blob',h)
        need(hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==h,'verified Git blob identity differs')
        return raw

    for gate,wanted in zip(gates,expected):
        project,role,run,job,artifact,count,endpoints,fresh,cached=wanted
        need(tuple(gate[k] for k in ['project','role','run_id','job_id','artifact_id','modules','endpoints','fresh_replays','accepted_keys'])==wanted,'final hosted gate identity differs')
        report_path=gate['report_path']
        if gate.get('report_commit'):
            need(gate['report_commit']=='f75c1ba9e293a9b8ed593f12494201d1294e4d63' and role=='fresh-replay' and project=='Actual196PositiveSampleProvenance','unapproved historical report location')
            report_tree=snapshot(gate['report_commit']);report_raw=at(report_tree,report_path);report_blob=report_tree[report_path]
        else:report_raw=(root/report_path).read_bytes();report_blob=blobs[report_path]
        need((digest(report_raw),report_blob,len(report_raw))==(gate['report_sha256'],gate['report_git_blob'],gate['report_bytes']),'retained report identity differs')
        report=json.loads(report_raw)
        need(report['status']=='passed' and report['errors']==[] and report['mode']=='changed','final canonical report failed')
        need(report['source_commit']==gate['source_commit'] and report['toolchain']==toolchain and set(report['allowed_axioms'])==policy,'canonical report source/toolchain/axiom policy differs')
        need(report['verification_script_sha256']==binding['verification_tools_sha256']['tools/verify.py'],'canonical verifier fingerprint differs')
        for name,h in report['verification_support_sha256'].items():need(binding['verification_tools_sha256']['tools/'+name]==h,'canonical verifier support differs')
        tree=snapshot(gate['source_commit'])
        for p,h in binding['verification_tools_sha256'].items():need(digest(at(tree,p))==h,'verified source tool differs')
        for p in ['lean/lean-toolchain','lean/lakefile.toml','lean/lake-manifest.json']:need(tree[p]==blobs[p],'verified configuration differs')
        source_registry=json.loads(at(tree,'lean/registry.json'))
        for p in sorted(tree):
            if p.startswith('lean/registry.d/') and p.endswith('.json'):
                part=json.loads(at(tree,p));need(not(set(part)&set(source_registry['projects'])),'verified registry duplicate');source_registry['projects'].update(part)
        srcmap={}
        for p,h in tree.items():
            if p.startswith('lean/P196/') and p.endswith('.lean'):
                module=p[5:-5].replace('/','.')
                srcmap[module]=sources[module] if blobs.get(p)==h else digest(at(tree,p))
        source_registry_hash=digest(json.dumps(source_registry,sort_keys=True).encode())
        need(srcmap==report['source_modules_sha256'] and source_registry_hash==report['registry_sha256']==gate['registry_sha256'],'verified complete source/registry universe differs')
        need(report['source_tree_sha256']==gate['source_tree_sha256']==digest(json.dumps({'modules':srcmap,'registry':source_registry_hash,'toolchain':toolchain},sort_keys=True).encode()),'verified source fingerprint differs')
        need(report['registered_projects']==len(source_registry['projects']) and report['registered_endpoint_entries']==sum(len(v['endpoints']) for v in source_registry['projects'].values()),'verified global counts differ')
        need(source_registry['projects'][project]==registry[project],'selected current registry contract differs')
        for phase in ['rules','build','kernel_replay','axioms']:need(report['phases'][phase]['status']=='passed' and not report['phases'][phase].get('errors',[]),'canonical phase incomplete')
        selected=report['requested_build_modules'];entry=registry[project]
        need(set(selected)==set(entry['modules']) and len(selected)==len(set(selected))==count,'canonical selected modules differ')
        need(report['requested_audit_projects']==[project] and report['phases']['build']['returncode']==0 and report['phases']['build']['selected_module_count']==count,'canonical build/project coverage differs')
        replay=report['phases']['kernel_replay'];keys=replay['accepted_module_keys']
        need((replay['module_count'],replay['requested_replay_count'],replay['accepted_unchanged_count'],replay['incomplete_count'])==(count,fresh,cached,0),'canonical replay coverage differs')
        need(set(keys)==set(selected) and all(re.fullmatch('[0-9a-f]{64}',h) for h in keys.values()),'canonical accepted key set differs')
        replay_keys[(project,role)]=keys
        observed=report['endpoint_audits'][project]
        need(set(report['endpoint_audits'])=={project} and observed['requested']==entry['endpoints'] and len(entry['endpoints'])==len(set(entry['endpoints']))==endpoints,'selected endpoint identities differ')
        need(set(observed['observed_axioms'])==set(entry['endpoints']) and all(set(v)<=policy for v in observed['observed_axioms'].values()) and report['phases']['axioms']['endpoint_entries_checked']==endpoints,'endpoint axiom policy or count differs')
        closure=set();todo=list(selected)
        while todo:
            module=todo.pop()
            if module in closure:continue
            need(module in sources and sources[module]==srcmap.get(module),'current verified dependency differs: '+module)
            closure.add(module);todo.extend(dep for dep in graph[module] if dep.startswith('P196.'))
        need(len(closure)==gate['dependency_closure_modules'] and gate['artifact_report_members'] and re.fullmatch('[0-9a-f]{64}',gate['artifact_zip_sha256']),'artifact/dependency evidence incomplete')
        if run==51573581722:
            need(gate['expected_workflow_conclusion']=='failure' and gate['expected_failed_step']=='Publish verified reconciliation to main without force','fresh Positive publication failure boundary lost')
        else:need(gate['expected_workflow_conclusion']=='success','successful hosted gate boundary differs')
        if role=='current':covered.update(selected)
        runs.append(run)
    for project in groups:need(replay_keys[(project,'current')]==replay_keys[(project,'fresh-replay')],'accepted current keys not bound to original fresh replay')
    need(covered=={p[5:-5].replace('/','.') for p in lean_added},'new modules omitted by current gates')
    need(binding['dependency_review']=={'all_existing_sources_and_contracts_unchanged':True,'selected_dependency_closures_current':True,'historical_widthfour_reverse_importers':268,'new_group_accepted_keys_match_fresh_replay':True},'dependency summary differs')
    if published_commit:
        need(git('rev-parse','HEAD').decode().strip()==published_commit,'frozen checkout differs')
        need(git('rev-list','--parents','-n','1',published_commit).decode().split()[1:]==[upstream,parent],'final integration parents differ')
    return {'validation':'The immutable completed 6784-module union plus seven exact-source additions, each current accepted key matched to a retained successful fresh replay; the Positive fresh run publication-only failure remains distinct from its passed canonical verification steps.','proof_coverage_status':'passed','composition_receipt_sha256':digest(raw),'mathematical_inputs':len(current),'source_tree_sha256':fingerprint,'registry_sha256':registry_sha,'full_baseline_modules':6458,'current_modules':actual[0],'current_groups':actual[1],'covered_current_modules':actual[0],'covered_current_groups':actual[1],'covered_endpoint_registrations':actual[2],'pending_current_modules':0,'pending_current_groups':0,'pending_endpoint_registrations':0,'ci_runs':previous['ci_runs']+runs,'modified_widthfour_reverse_importers':268,'no_new_compilation_claimed':True}


def _check_completed_6793_evidence(root,paths,blobs,registry,full_report_path,ci_metadata_path,published_commit=None):
    """Independently retain the 6791-source union and bind the two Query additions."""
    import hashlib,json,re,subprocess
    def need(v,m):
        if not v:raise AssertionError(m)
    def digest(raw):return hashlib.sha256(raw).hexdigest()
    def git(*args):return subprocess.check_output(['git','-C',str(root),*args])
    def mathematical(p):return p.startswith(('lean/P196/','lean/registry.d/')) or p in {'lean/registry.json','lean/lakefile.toml','lean/lake-manifest.json','lean/lean-toolchain'}
    def snapshot(ref):
        result={}
        for row in git('ls-tree','-rz','--full-tree',ref).split(b'\0'):
            if row:
                meta,p=row.split(b'\t',1);mode,kind,h=meta.decode().split()
                need(kind=='blob','nonblob source snapshot');result[p.decode()]=h
        return result
    parent='723de060d971a5dc65649eeb9c4253952b74794a';upstream='120654292790a5aa424a0a1052594cfe6ac83430'
    old={p:h for p,h in snapshot(parent).items() if mathematical(p)}
    current={p:blobs[p] for p in paths if mathematical(p)}
    need(set(old)<=set(current) and all(current[p]==h for p,h in old.items()),'completed 6791 mathematical source changed')
    added=set(current)-set(old);lean_added={p for p in added if p.endswith('.lean')}
    project='Actual196TwentyOneQueryAssignments'
    need(len(lean_added)==2 and added-lean_added=={'lean/registry.d/'+project+'.json'},'unexpected maintenance mathematical intake')
    previous=_check_completed_6791_evidence(root,paths-added,blobs,{p:v for p,v in registry.items() if p!=project},full_report_path,ci_metadata_path)
    prior_raw=(root/'docs/audit/final_intake_binding.json').read_bytes();prior=json.loads(prior_raw)
    need(digest(prior_raw)=='5083d1056adb5f77fe9d01fcd9708ee920b7c0825b3b4acbb2c89f5234e6d0cc','completed 6791 receipt changed')
    raw=(root/'docs/audit/maintenance_intake_binding.json').read_bytes();binding=json.loads(raw)
    need(digest(raw)=='560e48322fad753340aeabd11f828a61a6c10318d39f437d745f8339176dc064','maintenance artifact binding changed')
    need(binding['status']=='passed' and not binding['pending_modules'] and not binding['pending_endpoint_registrations'] and binding['no_new_compilation_claimed'] is True,'maintenance binding incomplete')
    original=json.loads(raw);correction=original.pop('metadata_correction')
    need(correction['original_collector_binding_git_blob']=='c3c78d4a68aad63ab6bee262fbeab686a1c9492b' and correction['original_collector_binding_sha256']=='1c39cdc0dfca0b41b457f9bc9d5d098b06a78c8632853586ddecd4d72b43a1c4' and correction['collector_run_id']==51579143506 and correction['collector_job_id']==159416532969,'collector correction provenance differs')
    need(correction['published_baseline_commit']==parent and correction['published_baseline_binding_git_blob']=='ad79170f535c4b25a188d42e0a63c31bf7c2d3b5' and not correction['proof_validation_repeated'] and not correction['artifact_redownloaded'],'metadata-only correction scope differs')
    original['organization_parent_commit']=correction['original_organization_parent_commit']
    original['verified_baseline']['published_commit']=correction['original_verified_baseline_published_commit']
    need(original['verified_baseline'].pop('source_commit')=='ebecf62e083034c8faae625e69c190530974ed38','baseline source cutoff differs')
    original_raw=(json.dumps(original,indent=2,sort_keys=True)+'\n').encode()
    need(len(original_raw)==correction['original_collector_binding_bytes']==8020 and digest(original_raw)==correction['original_collector_binding_sha256'],'inverse metadata correction does not recover the exact original collector receipt')

    need(binding['current_upstream_commit']==upstream and binding['organization_parent_commit']==parent,'maintenance publication anchors differ')
    need(binding['verified_baseline']['binding_path']=='docs/audit/final_intake_binding.json' and binding['verified_baseline']['binding_sha256']==digest(prior_raw) and binding['verified_baseline']['published_commit']==parent and binding['verified_baseline']['scope']==prior['current_scope'],'maintenance completed baseline pointer differs')
    need(binding['metadata_only_exception'] is None and binding['historical_metadata_only_exception']==prior['historical_metadata_only_exception'],'historical metadata exception changed')
    need({p:h for p,h in snapshot(upstream).items() if mathematical(p)}==current,'maintenance proof inputs differ from frozen upstream')
    need(digest(json.dumps(current,sort_keys=True,separators=(',',':')).encode())==binding['current_mathematical_input_fingerprint_sha256'] and len(current)==binding['current_mathematical_input_count'],'maintenance input fingerprint differs')
    for p,h in binding['verification_tools_sha256'].items():need(digest((root/p).read_bytes())==h,'canonical active verifier changed')
    sources={p[5:-5].replace('/','.'):digest((root/p).read_bytes()) for p in current if p.startswith('lean/P196/') and p.endswith('.lean')}
    merged=json.loads((root/'lean/registry.json').read_text());merged['projects']=registry
    registry_sha=digest(json.dumps(merged,sort_keys=True).encode());toolchain=(root/'lean/lean-toolchain').read_text().strip()
    fingerprint=digest(json.dumps({'modules':sources,'registry':registry_sha,'toolchain':toolchain},sort_keys=True).encode())
    need((registry_sha,fingerprint,toolchain)==(binding['current_registry_sha256'],binding['current_source_tree_sha256'],binding['toolchain']),'maintenance source fingerprint differs')
    actual=(len(sources),len(registry),sum(len(p['endpoints']) for p in registry.values()),len({e for p in registry.values() for e in p['endpoints']}))
    need(actual==(6793,545,12092,11495)==tuple(binding['current_scope'][k] for k in ['active_lean_modules','registered_projects','endpoint_registrations','unique_endpoint_names']),'maintenance current scope differs')
    need(binding['current_scope']['missing_modules']==binding['current_scope']['missing_project_contracts']==[],'missing maintenance scope entries')
    need((binding['added_module_count'],binding['added_endpoint_registrations'])==(2,8),'maintenance addition counts differ')
    need(binding['added_registry_contracts']=={project:registry[project]},'maintenance registry contract differs')
    declared={r['path']:r for r in binding['added_sources']}
    need(set(declared)==lean_added and all(declared[p]['git_blob']==blobs[p] and declared[p]['sha256']==digest((root/p).read_bytes()) for p in lean_added),'maintenance source ledger differs')
    policy={'Classical.choice','Quot.sound','propext'}
    def at(tree,p):
        h=tree[p];value=(root/p).read_bytes() if blobs.get(p)==h else git('cat-file','blob',h)
        need(hashlib.sha1(b'blob '+str(len(value)).encode()+b'\0'+value).hexdigest()==h,'source Git identity differs')
        return value
    def validate_report(report,source,selected_count,group_names,fresh,cached):
        need(report['status']=='passed' and report['errors']==[] and report['source_commit']==source and report['toolchain']==toolchain and set(report['allowed_axioms'])==policy,'canonical source or policy differs')
        need(report['verification_script_sha256']==binding['verification_tools_sha256']['tools/verify.py'],'canonical verifier fingerprint differs')
        for name,h in report['verification_support_sha256'].items():need(binding['verification_tools_sha256']['tools/'+name]==h,'canonical verifier support differs')
        tree=snapshot(source)
        for p,h in binding['verification_tools_sha256'].items():need(digest(at(tree,p))==h,'verified source tool differs')
        for p in ['lean/lean-toolchain','lean/lakefile.toml','lean/lake-manifest.json']:need(tree[p]==blobs[p],'verified configuration differs')
        source_registry=json.loads(at(tree,'lean/registry.json'))
        for p in sorted(tree):
            if p.startswith('lean/registry.d/') and p.endswith('.json'):
                part=json.loads(at(tree,p));need(not(set(part)&set(source_registry['projects'])),'verified registry duplicate');source_registry['projects'].update(part)
        srcmap={}
        for p,h in tree.items():
            if p.startswith('lean/P196/') and p.endswith('.lean'):
                module=p[5:-5].replace('/','.');srcmap[module]=sources[module] if blobs.get(p)==h else digest(at(tree,p))
        regsha=digest(json.dumps(source_registry,sort_keys=True).encode())
        need(srcmap==report['source_modules_sha256'] and regsha==report['registry_sha256'],'verified source universe differs')
        need(report['source_tree_sha256']==digest(json.dumps({'modules':srcmap,'registry':regsha,'toolchain':toolchain},sort_keys=True).encode()),'verified source fingerprint differs')
        need(report['registered_projects']==len(source_registry['projects']) and report['registered_endpoint_entries']==sum(len(v['endpoints']) for v in source_registry['projects'].values()),'verified global counts differ')
        for phase in ['rules','build','kernel_replay','axioms']:need(report['phases'][phase]['status']=='passed' and not report['phases'][phase].get('errors',[]),'canonical phase incomplete')
        selected=report['requested_build_modules']
        need(len(selected)==len(set(selected))==selected_count,'canonical selected modules differ')
        need(report['requested_audit_projects']==group_names and set(report['endpoint_audits'])==set(group_names),'canonical selected projects differ')
        need(report['phases']['build']['returncode']==0 and report['phases']['build']['selected_module_count']==selected_count,'canonical build incomplete')
        replay=report['phases']['kernel_replay'];keys=replay['accepted_module_keys']
        need((replay['module_count'],replay['requested_replay_count'],replay['accepted_unchanged_count'],replay['incomplete_count'])==(selected_count,fresh,cached,0),'canonical replay coverage differs')
        need(set(keys)==set(selected) and all(re.fullmatch('[0-9a-f]{64}',h) for h in keys.values()),'canonical key coverage differs')
        total=0
        for name in group_names:
            entry=source_registry['projects'][name];observed=report['endpoint_audits'][name]
            need(entry==registry[name],'current selected registry contract differs')
            need(observed['requested']==entry['endpoints'] and len(entry['endpoints'])==len(set(entry['endpoints'])),'canonical endpoint names differ')
            need(set(observed['observed_axioms'])==set(entry['endpoints']) and all(set(v)<=policy for v in observed['observed_axioms'].values()),'canonical endpoint policy differs')
            total+=len(entry['endpoints'])
        need(report['phases']['axioms']['endpoint_entries_checked']==total,'canonical endpoint count differs')
        return srcmap,selected,total,source_registry

    gates=binding['completed_current_gates'];need(len(gates)==1,'maintenance gate count differs');gate=gates[0]
    wanted=(project,51575631245,159404841089,17764058311,'e16613c1b2278623b215ade89248ed70d544788cc8403cd8df2ef4ee0b09cdff','a23f5ff58fbda569e4dc5c62351070636348fee9','ecc0e6bb89a80bf7c88eedec246ceb1549b6f379',2,8,2,0)
    need(tuple(gate[k] for k in ['project','run_id','job_id','artifact_id','artifact_zip_sha256','source_commit','report_git_blob','modules','endpoints','fresh_replays','accepted_keys'])==wanted,'maintenance hosted gate identity differs')
    p='reports/research/'+project+'/verification.json';report_raw=(root/p).read_bytes();report=json.loads(report_raw)
    need(gate['report_path']==p and blobs[p]==gate['report_git_blob'] and digest(report_raw)==gate['report_sha256'] and len(report_raw)==gate['report_bytes'],'maintenance report bytes differ')
    need(report['mode']=='changed','maintenance report mode differs')
    srcmap,selected,total,source_registry=validate_report(report,gate['source_commit'],2,[project],2,0)
    need(set(selected)==set(registry[project]['modules'])=={p[5:-5].replace('/','.') for p in lean_added} and total==8,'maintenance module/endpoint coverage differs')
    need(report['registry_sha256']==gate['registry_sha256'] and report['source_tree_sha256']==gate['source_tree_sha256'],'maintenance report fingerprint differs')
    closure=set();todo=list(selected)
    while todo:
        module=todo.pop()
        if module in closure:continue
        need(module in sources and sources[module]==srcmap.get(module),'current Query dependency differs')
        closure.add(module)
        todo.extend(dep for dep in _independent_lean_imports((root/('lean/'+module.replace('.','/')+'.lean')).read_bytes()) if dep.startswith('P196.'))
    need(len(closure)==gate['dependency_closure_modules']==39 and gate['artifact_report_members']==['actual196-query-assignments-verification.json'] and gate['expected_workflow_conclusion']=='success','maintenance artifact/dependency coverage differs')
    need(binding['dependency_review']=={'all_existing_sources_and_contracts_unchanged':True,'historical_widthfour_reverse_importers':268,'new_group_all_selected_keys_from_fresh_replay':True,'selected_dependency_closures_current':True},'maintenance dependency summary differs')
    full_path='docs/audit/active_full_92af_verification.json';full_raw=(root/full_path).read_bytes();full=json.loads(full_raw)
    need(blobs[full_path]=='fe957dc781a172e73ced728f21e2f10a62d5a337' and digest(full_raw)=='8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d','corroborating full report identity differs')
    need(full['mode']=='full' and full['source_commit']=='92af573a93dc23479019fd189ca711318fb086a1','corroborating full source/mode differs')
    fullsrc,fullselected,fullendpoints,fullregistry=validate_report(full,full['source_commit'],6784,full['requested_audit_projects'],463,6321)
    need(set(full['requested_audit_projects'])==set(fullregistry['projects']) and len(fullregistry['projects'])==542 and fullendpoints==12031,'full verifier omitted registry projects/endpoints')
    need(set(fullselected)==set(fullsrc) and len(fullsrc)==6784 and all(sources.get(m)==h for m,h in fullsrc.items()),'full verifier source coverage differs from preserved current baseline')
    if published_commit:
        need(git('rev-parse','HEAD').decode().strip()==published_commit,'frozen maintenance checkout differs')
        need(git('rev-list','--parents','-n','1',published_commit).decode().split()[1:]==[upstream,parent],'final maintenance parents differ')
    return {'validation':'Exact immutable 6791-module completed union extended by the two source-bound Query modules with two fresh successful replays and eight endpoint audits; corroborating full92af report separately checks its complete6784-module scope without relabeling the failed organization job.','proof_coverage_status':'passed','composition_receipt_sha256':digest(raw),'mathematical_inputs':len(current),'source_tree_sha256':fingerprint,'registry_sha256':registry_sha,'full_baseline_modules':6458,'current_modules':actual[0],'current_groups':actual[1],'covered_current_modules':actual[0],'covered_current_groups':actual[1],'covered_endpoint_registrations':actual[2],'pending_current_modules':0,'pending_current_groups':0,'pending_endpoint_registrations':0,'ci_runs':previous['ci_runs']+[51575631245],'modified_widthfour_reverse_importers':268,'corroborating_full_verifier':{'run_id':51571338698,'job_id':159390537147,'report_path':full_path,'report_sha256':digest(full_raw),'source_commit':full['source_commit'],'modules':6784,'groups':542,'endpoint_registrations':12031,'fresh_replays':463,'accepted_keys':6321,'verifier_job_status':'passed','overall_workflow_status':'failed-separate-organization-job'},'no_new_compilation_claimed':True}


def check_active_evidence(root,paths,blobs,registry,full_report_path,ci_metadata_path,published_commit=None):
    """Preserve the completed 6784-source union and independently audit the seven exact additions."""
    import hashlib,json,re,subprocess,os,zipfile
    from pathlib import Path
    def need(v,m):
        if not v:raise AssertionError(m)
    def digest(raw):return hashlib.sha256(raw).hexdigest()
    def git(*args):return subprocess.check_output(['git','-C',str(root),*args])
    def mathematical(p):return p.startswith(('lean/P196/','lean/registry.d/')) or p in {'lean/registry.json','lean/lakefile.toml','lean/lake-manifest.json','lean/lean-toolchain'}
    def snapshot(ref):
        result={}
        for row in git('ls-tree','-rz','--full-tree',ref).split(b'\0'):
            if row:
                meta,p=row.split(b'\t',1);mode,kind,h=meta.decode().split()
                need(kind=='blob','nonblob source snapshot');result[p.decode()]=h
        return result
    parent='723de060d971a5dc65649eeb9c4253952b74794a';upstream='94b921834d08a668fdba67f352c8781d37457b70';baseline_source='120654292790a5aa424a0a1052594cfe6ac83430'
    old={p:h for p,h in snapshot(baseline_source).items() if mathematical(p)}
    current={p:blobs[p] for p in paths if mathematical(p)}
    need(set(old)<=set(current) and all(current[p]==h for p,h in old.items()),'completed 6784 mathematical source changed')
    added=set(current)-set(old);lean_added={p for p in added if p.endswith('.lean')}
    groups={'W20ScalarT240FifthDomains','W20ScalarT240OuterSecondDomains'}
    need(len(lean_added)==19 and added-lean_added=={'lean/registry.d/'+p+'.json' for p in groups},'unexpected final mathematical intake')
    previous=_check_completed_6793_evidence(root,paths-added,blobs,{p:v for p,v in registry.items() if p not in groups},full_report_path,ci_metadata_path)
    prior_raw=(root/'docs/audit/maintenance_intake_binding.json').read_bytes();prior=json.loads(prior_raw)
    need(digest(prior_raw)=='560e48322fad753340aeabd11f828a61a6c10318d39f437d745f8339176dc064','completed baseline receipt changed')
    raw=(root/'docs/audit/final_concurrent_intake_binding.json').read_bytes();binding=json.loads(raw)
    need(digest(raw)=='4fb4ba4ae59b343c57da53ac83c268434f95efc9307fbb7ef420563c551b38f9','passed concurrent source binding changed during static retry')
    need(binding['status']=='passed' and not binding['pending_modules'] and not binding['pending_endpoint_registrations'] and binding['no_new_compilation_claimed'] is True,'final source binding incomplete')
    need(binding['current_upstream_commit']==upstream and binding['organization_parent_commit']==parent,'frozen final parents differ')
    need(binding['verified_baseline']=={'binding_path':'docs/audit/maintenance_intake_binding.json','binding_sha256':digest(prior_raw),'binding_git_blob':'282b47418b2ab53e725e180ed15905886bb8d8f9','source_commit':baseline_source,'published_commit':None,'last_published_organization_commit':parent,'scope':prior['current_scope']},'baseline pointer differs')
    need(binding['metadata_only_exception'] is None and binding['historical_metadata_only_exception']==prior['historical_metadata_only_exception'],'historical metadata exception changed')
    pinned={p:h for p,h in snapshot(upstream).items() if mathematical(p)}
    need(pinned==current,'current proofs/configuration/registries differ from frozen upstream')
    need(digest(json.dumps(current,sort_keys=True,separators=(',',':')).encode())==binding['current_mathematical_input_fingerprint_sha256'] and len(current)==binding['current_mathematical_input_count'],'current final input fingerprint differs')
    for p,h in binding['verification_tools_sha256'].items():need(digest((root/p).read_bytes())==h,'verification tool changed')
    sources={p[5:-5].replace('/','.'):digest((root/p).read_bytes()) for p in current if p.startswith('lean/P196/') and p.endswith('.lean')}
    merged=json.loads((root/'lean/registry.json').read_text());merged['projects']=registry
    registry_sha=digest(json.dumps(merged,sort_keys=True).encode());toolchain=(root/'lean/lean-toolchain').read_text().strip()
    fingerprint=digest(json.dumps({'modules':sources,'registry':registry_sha,'toolchain':toolchain},sort_keys=True).encode())
    need((registry_sha,fingerprint,toolchain)==(binding['current_registry_sha256'],binding['current_source_tree_sha256'],binding['toolchain']),'current final registry/source fingerprint differs')
    actual=(len(sources),len(registry),sum(len(p['endpoints']) for p in registry.values()),len({e for p in registry.values() for e in p['endpoints']}))
    need(actual==(6812,547,12132,11535)==tuple(binding['current_scope'][k] for k in ['active_lean_modules','registered_projects','endpoint_registrations','unique_endpoint_names']),'current final scope differs')
    need(binding['current_scope']['missing_modules']==binding['current_scope']['missing_project_contracts']==[],'missing scope entries')
    need((binding['added_module_count'],binding['added_endpoint_registrations'])==(19,40),'new scope counts differ')
    need(binding['added_registry_contracts']=={p:registry[p] for p in sorted(groups)},'new registry contracts differ')
    declared={r['path']:r for r in binding['added_sources']}
    need(set(declared)==lean_added and all(declared[p]['git_blob']==blobs[p] and declared[p]['sha256']==digest((root/p).read_bytes()) for p in lean_added),'new source identity ledger differs')
    graph={m:_independent_lean_imports((root/('lean/'+m.replace('.','/')+'.lean')).read_bytes()) for m in sources}
    policy={'Classical.choice','Quot.sound','propext'}
    gates=binding['completed_current_gates'];need(len(gates)==5,'final gate count differs')
    expected=json.loads(r'''[{"project":"W20ScalarT240FifthDomains","role":"fresh-replay","report_path":"reports/research/W20ScalarT240FifthDomains/verification.json","report_git_blob":"ed302c9ecb0bf6594cbd4d7bfae2e8b2792bde75","source_commit":"234593c4c7680d431285ab55ec7b127e7001437c","controller_commit":"234593c4c7680d431285ab55ec7b127e7001437c","run_id":51559298106,"job_id":159352385530,"artifact_id":17758579004,"artifact_zip_sha256":"39eb6cef8eee59213afc80aa896b80d2853e6eae2061246af07f455002b7ce5b","modules":16,"endpoints":31,"fresh_replays":16,"accepted_keys":0,"expected_workflow_conclusion":"success"},{"project":"W20ScalarT240FifthDomains","role":"reconstructed-fresh-replay","report_path":"reports/research/W20ScalarT240FifthDomains/integration-verification.json","report_git_blob":"80368381a85125470c0b269b7e680ffb3668639e","source_commit":"f5629913ecab64b09438c3a85ce2430f408286c9","controller_commit":"f5629913ecab64b09438c3a85ce2430f408286c9","run_id":51569970356,"job_id":159385989956,"artifact_id":17762681861,"artifact_zip_sha256":"4e357e6968d51e15f4ef72e1a67bf3109f60d364c617814bf3475a82ff98c78b","modules":16,"endpoints":31,"fresh_replays":16,"accepted_keys":0,"expected_workflow_conclusion":"success"},{"project":"W20ScalarT240FifthDomains","role":"current","report_path":"reports/research/W20ScalarT240FifthDomains/publication-verification.json","report_git_blob":"5e47746e3136f7d76890860e35737145503d8868","source_commit":"631bb87d82940cb2db5496fb870db0f3d8a76182","controller_commit":"631bb87d82940cb2db5496fb870db0f3d8a76182","run_id":51579468855,"job_id":159417634576,"artifact_id":17763759766,"artifact_zip_sha256":"1aca94fe2e2dfd1c5a7afd38c85eaf6971922d2c5067ff3bba4ba5e9fddf37f9","modules":16,"endpoints":31,"fresh_replays":0,"accepted_keys":16,"expected_workflow_conclusion":"success"},{"project":"W20ScalarT240OuterSecondDomains","role":"fresh-replay","report_path":"reports/research/W20ScalarT240OuterSecondDomains/verification.json","report_git_blob":"a428e18d21b190ede4eecfe8ab7f9f95b8b6ee35","source_commit":"6a38fd47827958cdb56e84e84193ee3860acf9be","controller_commit":"6a38fd47827958cdb56e84e84193ee3860acf9be","run_id":51577645546,"job_id":159411539256,"artifact_id":17762999631,"artifact_zip_sha256":"83bfc705e1bfac6581beaaba614a976eee0e77f1957ef51836b0bc09d12e8ae6","modules":3,"endpoints":9,"fresh_replays":3,"accepted_keys":0,"expected_workflow_conclusion":"failure","expected_failed_step":"Regenerate catalogs and check local references"},{"project":"W20ScalarT240OuterSecondDomains","role":"current","report_path":"reports/research/W20ScalarT240OuterSecondDomains/integration-verification.json","report_git_blob":"aee7ca2e1208d67ef5ad2afb1b15d4559e707f4b","source_commit":"a87e5fff058f93fb39d34d93fd4f369d0d976b4b","controller_commit":"a87e5fff058f93fb39d34d93fd4f369d0d976b4b","run_id":51580846368,"job_id":159422231320,"artifact_id":17764884857,"artifact_zip_sha256":"cc4310ad4825ff4a8567eb7a048132650ea109cdd5729b5b4d668dfee5c4a3b1","modules":3,"endpoints":9,"fresh_replays":0,"accepted_keys":3,"expected_workflow_conclusion":"success"}]''')
    evidence_dir=Path(os.environ['RUNNER_TEMP'])/'proof-receipts'
    replay_keys={};covered=set();runs=[]
    def at(tree,p):
        h=tree[p]
        raw=(root/p).read_bytes() if blobs.get(p)==h else git('cat-file','blob',h)
        need(hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==h,'verified Git blob identity differs')
        return raw

    for gate,spec in zip(gates,expected):
        need(all(gate[k]==v for k,v in spec.items()),'concurrent hosted gate identity differs')
        project,role,run,count,endpoints,fresh,cached=[spec[k] for k in ['project','role','run_id','modules','endpoints','fresh_replays','accepted_keys']]
        report_path=gate['report_path']
        need(not gate.get('report_commit'),'unapproved historical report substitution')
        report_raw=(root/report_path).read_bytes();report_blob=blobs[report_path]
        need((digest(report_raw),report_blob,len(report_raw))==(gate['report_sha256'],gate['report_git_blob'],gate['report_bytes']),'retained report identity differs')
        report=json.loads(report_raw)
        need(report['status']=='passed' and report['errors']==[] and report['mode']=='changed','final canonical report failed')
        need(report['source_commit']==gate['source_commit'] and report['toolchain']==toolchain and set(report['allowed_axioms'])==policy,'canonical report source/toolchain/axiom policy differs')
        need(report['verification_script_sha256']==binding['verification_tools_sha256']['tools/verify.py'],'canonical verifier fingerprint differs')
        for name,h in report['verification_support_sha256'].items():need(binding['verification_tools_sha256']['tools/'+name]==h,'canonical verifier support differs')
        tree=snapshot(gate['source_commit'])
        for p,h in binding['verification_tools_sha256'].items():need(digest(at(tree,p))==h,'verified source tool differs')
        for p in ['lean/lean-toolchain','lean/lakefile.toml','lean/lake-manifest.json']:need(tree[p]==blobs[p],'verified configuration differs')
        source_registry=json.loads(at(tree,'lean/registry.json'))
        for p in sorted(tree):
            if p.startswith('lean/registry.d/') and p.endswith('.json'):
                part=json.loads(at(tree,p));need(not(set(part)&set(source_registry['projects'])),'verified registry duplicate');source_registry['projects'].update(part)
        srcmap={}
        for p,h in tree.items():
            if p.startswith('lean/P196/') and p.endswith('.lean'):
                module=p[5:-5].replace('/','.')
                srcmap[module]=sources[module] if blobs.get(p)==h else digest(at(tree,p))
        source_registry_hash=digest(json.dumps(source_registry,sort_keys=True).encode())
        need(srcmap==report['source_modules_sha256'] and source_registry_hash==report['registry_sha256']==gate['registry_sha256'],'verified complete source/registry universe differs')
        need(report['source_tree_sha256']==gate['source_tree_sha256']==digest(json.dumps({'modules':srcmap,'registry':source_registry_hash,'toolchain':toolchain},sort_keys=True).encode()),'verified source fingerprint differs')
        need(report['registered_projects']==len(source_registry['projects']) and report['registered_endpoint_entries']==sum(len(v['endpoints']) for v in source_registry['projects'].values()),'verified global counts differ')
        need(source_registry['projects'][project]==registry[project],'selected current registry contract differs')
        for phase in ['rules','build','kernel_replay','axioms']:need(report['phases'][phase]['status']=='passed' and not report['phases'][phase].get('errors',[]),'canonical phase incomplete')
        selected=report['requested_build_modules'];entry=registry[project]
        need(set(selected)==set(entry['modules']) and len(selected)==len(set(selected))==count,'canonical selected modules differ')
        need(report['requested_audit_projects']==[project] and report['phases']['build']['returncode']==0 and report['phases']['build']['selected_module_count']==count,'canonical build/project coverage differs')
        replay=report['phases']['kernel_replay'];keys=replay['accepted_module_keys']
        need((replay['module_count'],replay['requested_replay_count'],replay['accepted_unchanged_count'],replay['incomplete_count'])==(count,fresh,cached,0),'canonical replay coverage differs')
        need(set(keys)==set(selected) and all(re.fullmatch('[0-9a-f]{64}',h) for h in keys.values()),'canonical accepted key set differs')
        replay_keys[(project,role)]=keys
        observed=report['endpoint_audits'][project]
        need(set(report['endpoint_audits'])=={project} and observed['requested']==entry['endpoints'] and len(entry['endpoints'])==len(set(entry['endpoints']))==endpoints,'selected endpoint identities differ')
        need(set(observed['observed_axioms'])==set(entry['endpoints']) and all(set(v)<=policy for v in observed['observed_axioms'].values()) and report['phases']['axioms']['endpoint_entries_checked']==endpoints,'endpoint axiom policy or count differs')
        closure=set();todo=list(selected)
        while todo:
            module=todo.pop()
            if module in closure:continue
            need(module in sources and sources[module]==srcmap.get(module),'current verified dependency differs: '+module)
            closure.add(module);todo.extend(dep for dep in graph[module] if dep.startswith('P196.'))
        need(len(closure)==gate['dependency_closure_modules'] and gate['artifact_report_members'] and re.fullmatch('[0-9a-f]{64}',gate['artifact_zip_sha256']),'artifact/dependency evidence incomplete')
        if run==51577645546:
            need(gate['expected_workflow_conclusion']=='failure' and gate['expected_failed_step']=='Regenerate catalogs and check local references','OuterSecond source-pass/packaging-failure boundary lost')
        else:need(gate['expected_workflow_conclusion']=='success','successful hosted gate boundary differs')
        payload=(evidence_dir/(str(spec['artifact_id'])+'.zip')).read_bytes()
        need(digest(payload)==spec['artifact_zip_sha256'],'independently read artifact ZIP differs')
        metadata=json.loads((evidence_dir/(str(run)+'-metadata.json')).read_text())
        mr,mj,ma=[metadata[k] for k in ['run','job','artifact']]
        need(mr['id']==run and mr['status']=='completed' and mr['head_sha']==spec['controller_commit'] and mr['conclusion']==spec['expected_workflow_conclusion'],'artifact run provenance differs')
        need(mj['id']==spec['job_id'] and mj['run_id']==run and mj['conclusion']==spec['expected_workflow_conclusion'],'artifact job provenance differs')
        need(any(v['name']=='Run unchanged source verification gate' and v['conclusion']=='success' for v in mj['steps']),'source verification step did not pass')
        if spec['expected_workflow_conclusion']=='failure':need([v['name'] for v in mj['steps'] if v['conclusion']=='failure']==[spec['expected_failed_step']],'retained failure boundary differs')
        need(ma['id']==spec['artifact_id'] and ma['digest']=='sha256:'+digest(payload) and not ma['expired'],'artifact identity differs')
        with zipfile.ZipFile(evidence_dir/(str(spec['artifact_id'])+'.zip')) as z:
            matches=[n for n in z.namelist() if n.endswith('.json') and z.read(n)==report_raw]
        need(matches==gate['artifact_report_members'] and matches,'artifact does not contain exact declared report bytes')
        if role=='current':covered.update(selected)
        runs.append(run)
    for project in groups:need(replay_keys[(project,'current')]==replay_keys[(project,'fresh-replay')],'accepted current keys not bound to original fresh replay')
    need(replay_keys[('W20ScalarT240FifthDomains','reconstructed-fresh-replay')]==replay_keys[('W20ScalarT240FifthDomains','fresh-replay')],'reconstructed Fifth keys differ from original fresh replay')
    need(covered=={p[5:-5].replace('/','.') for p in lean_added},'new modules omitted by current gates')
    need(binding['dependency_review']=={'all_existing_sources_and_contracts_unchanged':True,'selected_dependency_closures_current':True,'historical_widthfour_reverse_importers':268,'new_group_accepted_keys_match_fresh_replay':True},'dependency summary differs')
    if published_commit:
        need(git('rev-parse','HEAD').decode().strip()==published_commit,'frozen checkout differs')
        need(git('rev-list','--parents','-n','1',published_commit).decode().split()[1:]==[upstream,parent],'final integration parents differ')
    return {'validation':'The immutable completed6793-module union plus19 exact-source additions; every current accepted key matches completed original fresh replay. The OuterSecond source-pass/catalog-failure boundary remains separate.','proof_coverage_status':'passed','composition_receipt_sha256':digest(raw),'mathematical_inputs':len(current),'source_tree_sha256':fingerprint,'registry_sha256':registry_sha,'full_baseline_modules':6458,'current_modules':actual[0],'current_groups':actual[1],'covered_current_modules':actual[0],'covered_current_groups':actual[1],'covered_endpoint_registrations':actual[2],'pending_current_modules':0,'pending_current_groups':0,'pending_endpoint_registrations':0,'ci_runs':previous['ci_runs']+runs,'corroborating_full_verifier':previous['corroborating_full_verifier'],'modified_widthfour_reverse_importers':268,'no_new_compilation_claimed':True}

def audit(root,full_report_path,ci_metadata_path,archive_receipt_path=None,archive_manifest_path=None,published_commit=None):
    from pathlib import Path
    import ast, collections, csv, hashlib, json, subprocess
    ROOT=root
    BASE='83dc1c40f76e8377d287d416f95efc83adcfbbb8'
    def git(*args): return subprocess.check_output(['git','-C',str(ROOT),*args])
    def readj(name): return json.loads((ROOT/name).read_text())
    def rows(name, delimiter=','):
     with (ROOT/name).open(newline='') as f: return list(csv.DictReader(f,delimiter=delimiter))
    def must(condition, message):
     if not condition: raise AssertionError(message)
    outputs={r['path'] for r in rows('docs/catalog/files.csv') if r['kind']=='generated-index'}
    core_outputs={'docs/catalog/projects.json', 'docs/RESEARCH_INDEX.md', 'docs/FILE_INDEX.md', 'docs/catalog/files.csv', 'docs/catalog/sources.json', 'docs/catalog/duplicates.json', 'docs/catalog/endpoints.csv', 'docs/ARCHIVE_CONTENTS.md', 'docs/catalog/summary.json', 'docs/FORMALIZATION_BACKLOG.md', 'docs/catalog/audits.json', 'docs/DRAFT_INDEX.md', 'docs/COMPUTATION_INDEX.md'}
    archive_outputs=outputs&{'docs/catalog/archives.csv','docs/catalog/archives.csv.gz'}
    must(archive_outputs=={'docs/catalog/archives.csv.gz'} and outputs==core_outputs|archive_outputs,'unexpected or duplicate generated catalog outputs')
    must(not (ROOT/'docs/catalog/archives.csv').exists(),'obsolete uncompressed archive catalog retained')
    paths={p for p in git('ls-files','--cached','--others','--exclude-standard','-z').decode().split('\0') if p}
    must(all((ROOT/p).is_file() for p in paths),'Git-listed current file is absent')
    files=rows('docs/catalog/files.csv'); table={r['path']:r for r in files}
    must(len(table)==len(files),'duplicate current-file catalog rows')
    must(paths==set(table),f'file universe mismatch: missing={sorted(paths-set(table))}, extra={sorted(set(table)-paths)}')
    summary=readj('docs/catalog/summary.json')
    must(summary['all_accounted_files']==len(paths),'summary current-file count')
    source_tree=hashlib.sha256(); source_bytes=0; blobs={}
    for p in sorted(paths):
     r=table[p]; data=(ROOT/p).read_bytes()
     blobs[p]=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
     if p in outputs:
      must(r['sha256']==r['bytes']=='',f'self-hash in generated output {p}')
     else:
      digest=hashlib.sha256(data).hexdigest()
      must(int(r['bytes'])==len(data),f'size mismatch {p}'); must(r['sha256']==digest,f'hash mismatch {p}')
      source_tree.update((p+'\0'+digest+'\0').encode()); source_bytes+=len(data)
     for context in filter(None,r['context_documents'].split(';')):
      must(context in paths,f'missing context {p}: {context}')
    must(source_tree.hexdigest()==summary['source_tree_fingerprint'],'source fingerprint mismatch')
    print(f'PASS all {len(paths)} current files: exact path coverage, content sizes/hashes, source context, aggregate fingerprint; {source_bytes:,} source bytes',flush=True)
    registry=readj('lean/registry.json')['projects']; origins={k:'lean/registry.json' for k in registry}
    for p in sorted((ROOT/'lean/registry.d').glob('*.json')):
     part=json.loads(p.read_text()); must(not(set(part)&set(registry)),f'duplicate registry project {p}')
     registry.update(part); origins.update({k:p.relative_to(ROOT).as_posix() for k in part})
    projects=readj('docs/catalog/projects.json'); catalog={p['name']:p for p in projects}
    must(len(catalog)==len(projects) and set(catalog)==set(registry),'registry group mismatch')
    owners=collections.defaultdict(set); endpoints=collections.defaultdict(set)
    def mp(m): return 'lean/'+m.replace('.','/')+'.lean'
    for name,entry in registry.items():
     p=catalog[name]
     for key in ['scope','roots','modules','endpoints']:
      must(p[key]==entry[key],f'altered registry {name}.{key}')
     for key in ['claims','endpoint_modules','origin']:
      must(p[key]==entry.get(key,[] if key=='claims' else {}),f'altered registry {name}.{key}')
     must(p['registry']==origins[name],f'registry location {name}')
     for m in entry['modules']:
      must(mp(m) in paths,f'missing module {m}'); owners[mp(m)].add(name)
     for m in entry['roots']: must(mp(m) in paths,f'missing root {m}')
     for e in entry['endpoints']: endpoints[e].add(name)
     for d in p['source_documents']: must(d in paths,f'missing source document {d}')
    active={p for p in paths if p.endswith('.lean')}
    must(active==set(owners),'active Lean ownership universe')
    for p in active: must(set(table[p]['registered_projects'].split(';'))==owners[p],f'incomplete Lean ownership {p}')
    eprows=rows('docs/catalog/endpoints.csv'); epidx={r['endpoint']:r for r in eprows}
    must(len(epidx)==len(eprows) and set(epidx)==set(endpoints),'endpoint universe')
    for e,names in endpoints.items():
     r=epidx[e]; must(set(r['registered_projects'].split(';'))==names,f'endpoint owners {e}')
     expected={m for name in names for m in registry[name]['roots']}
     must(set(filter(None,r['entry_modules'].split(';')))==expected,f'endpoint entry modules {e}')
     expected={registry[name]['endpoint_modules'][e] for name in names if e in registry[name].get('endpoint_modules',{})}
     must(set(filter(None,r['declared_definition_modules'].split(';')))==expected,f'endpoint definition modules {e}')
     must(set(r['registries'].split(';'))=={origins[name] for name in names},f'endpoint registries {e}')
    current_counts=readj('docs/audit/final_concurrent_intake_binding.json')['current_scope']
    must((len(active),len(registry),sum(len(p['endpoints']) for p in registry.values()),len(endpoints))==tuple(current_counts[k] for k in ['active_lean_modules','registered_projects','endpoint_registrations','unique_endpoint_names']),'active registry counts differ from source-bound current CI evidence')
    print(f'PASS all {len(registry)} registry groups, {len(active)} Lean files, {len(endpoints)} unique endpoints; exact roots/modules/scopes/owners preserved',flush=True)
    sources=readj('docs/catalog/sources.json'); src={r['path']:r for r in sources}
    expected={p for p in paths-outputs if Path(p).suffix.lower() in {'.md','.rst','.tex','.pdf','.txt'}}
    must(len(src)==len(sources) and set(src)==expected,'source-document accounting')
    status_paths={p for p,r in table.items() if r['evidence_status']=='source-status-in-sources-json'}
    document_redirects={r['alias'] for r in readj('docs/consolidation.json')['aliases'] if r['kind']=='document-redirect'}
    must(status_paths|document_redirects==set(src),'file/source status pointer mismatch outside explicit document redirects')
    must(not(status_paths&document_redirects),'document redirect incorrectly marked as ordinary source pointer')
    for alias in document_redirects:
     must(table[alias]['evidence_status']=='compatibility-alias-to-canonical-source',f'wrong document redirect classification: {alias}')
    must(dict(collections.Counter(r['status'] for r in sources))==summary['source_status_counts'],'source status summary mismatch')
    for p,r in src.items():
     must(r['source_sha256']==table[p]['sha256'],f'source-record raw byte hash mismatch {p}')
     must(r['status'] and r['classification_basis'],f'unexplained status {p}')
     must(set(r['candidate_projects'])<=set(registry),f'unknown candidate {p}')
     for group in r['origin_mappings']: must(p in catalog[group['project']]['origin_sources'],f'origin mapping {p}')
     if Path(p).suffix!='.pdf':
      text=(ROOT/p).read_text(errors='replace').splitlines()
      for passage in r['scope_and_open_passages']+r['failure_and_correction_passages']:
       must(0<passage['line']<=len(text),f'passage outside file {p}')
    audits=readj('docs/catalog/audits.json'); aid={r['id']:r for r in audits}
    must(len(aid)==len(audits),'duplicate audit ids')
    for r in audits:
     raw=(ROOT/r['audit']).read_text().splitlines()[r['line']-1]
     must(raw.startswith('| '),f'audit row lost {r["id"]}')
     must(r['id']==f'{r["audit"]}:{r["line"]}',f'audit id mismatch {r["id"]}')
     must('registry.d/' not in r['source_label'] and 'registry.json' not in r['source_label'],f'registry inventory misclassified as paper statement: {r["id"]}')
     for p in r['sources']: must(p in src,f'audit unknown source {p}')
    for p,r in src.items():
     for a in r['audit_rows']: must(a['id'] in aid,f'unknown audit row {p}: {a["id"]}')
    for p in ['results/AgentN10UniversalPumpLemma.md','reports/AgentN10UniversalPumpLemma.md']:
     must(src[p]['status']=='documented-formalized-subset',f'N10 overclaim {p}')
    print(f'PASS all {len(sources)} paper/report/checkpoint/guide sources and {len(audits)} statement-audit rows accounted for; N10 scope remains partial',flush=True)
    baseline=rows('docs/audit/original-tree.tsv','\t'); baseidx={r['original_path']:r for r in baseline}
    actual={}
    for item in git('ls-tree','-rz','--full-tree',BASE).split(b'\0'):
     if not item: continue
     meta,name=item.split(b'\t',1); mode,kind,oid=meta.decode().split(); must(kind=='blob','nonfile baseline entry')
     actual[name.decode()]=(mode,oid)
    must(len(baseidx)==len(baseline) and set(baseidx)==set(actual),'baseline file universe')
    for p,r in baseidx.items(): must((r['git_mode'],r['git_blob_sha1'])==actual[p],f'baseline identity {p}')
    object_ids=sorted({oid for mode,oid in actual.values()})
    object_checks=subprocess.check_output(['git','-C',str(ROOT),'cat-file','--batch-check=%(objectname) %(objecttype) %(objectsize)'],input=('\n'.join(object_ids)+'\n').encode()).decode().splitlines()
    must(len(object_checks)==len(object_ids),'original object availability count')
    for oid,line in zip(object_ids,object_checks):
     fields=line.split();must(len(fields)==3 and fields[:2]==[oid,'blob'],f'original Git blob unavailable: {oid}')
    receipt=readj('docs/audit/preservation_changes.json'); edits={r['path']:r for r in receipt['changes']}; changed=set(); moved=0
    must({m['original_prefix']:m['current_prefix'] for m in receipt['path_mappings']}=={'chain_hunt_2026-11-11/':'calculation/chain_hunt_2026-11-11/'},'unexpected explicit move map')
    mapped_targets=set()
    for p,r in baseidx.items():
     q=p
     for mapping in receipt['path_mappings']:
      if p.startswith(mapping['original_prefix']):
       q=mapping['current_prefix']+p[len(mapping['original_prefix']):]; moved+=1
       must(p not in paths,f'moved source duplicated {p}')
     must(q not in mapped_targets,f'original mapping is not one-to-one: {q}');mapped_targets.add(q)
     must(q in paths,f'original missing {q}')
     raw=(ROOT/q).read_bytes(); blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
     if blob!=r['git_blob_sha1']:
      changed.add(p); must(p in edits,f'unreviewed change {p}')
      must(edits[p]['current_sha256']==hashlib.sha256(raw).hexdigest(),f'changed source receipt mismatch {p}')
      must(edits[p]['original_git_blob']==r['git_blob_sha1'],f'changed source original mismatch {p}')
      must(edits[p]['current_path']==q and edits[p]['reason'],f'change provenance {p}')
    must(changed==set(edits),'stale change receipts')
    must(len(baseline)==13375 and moved==91,'expected 13375 original paths and 91 one-to-one moves')
    must(receipt['baseline_commit']==BASE,'unexpected preservation baseline')
    must(hashlib.sha256((ROOT/'docs/audit/original-tree.tsv').read_bytes()).hexdigest()==receipt['baseline_manifest_sha256'],'original manifest hash mismatch')
    canonicalized=receipt.get('canonicalized_duplicates',[])
    must(len(canonicalized)==25,'expected 25 canonicalized duplicate compatibility paths')
    aliases={r['alias']:r for r in readj('docs/consolidation.json')['aliases']}
    must({d['redirect'] for d in canonicalized}==set(aliases),'duplicate preservation/consolidation manifests differ')
    for d in canonicalized:
     must(table[d['canonical']]['sha256']==d['original_sha256'],'canonical duplicate payload changed')
     must(d['redirect'] in paths,'canonical duplicate redirect absent')
     a=aliases[d['redirect']]
     must(a['canonical']==d['canonical'] and a['original_sha256']==d['original_sha256'] and a['kind']==d['kind'],'canonical duplicate manifest association mismatch')
     must(table[d['redirect']]['canonical_alias']==d['canonical'],'file catalog canonical alias differs')
    preserved=receipt.get('preserved_originals',[])
    must(len({r['original_path'] for r in preserved})==len(preserved),'duplicate preserved-original records')
    for r in preserved:
     original=r['original_path']; target=r['preserved_at']; blob=r['original_git_blob']
     must(original in baseidx and blob==baseidx[original]['git_blob_sha1'],'preserved original does not match baseline Git identity')
     must(target in paths,'preserved-original bytes absent')
     raw=(ROOT/target).read_bytes()
     must(raw==git('cat-file','blob',blob),'preserved original is not byte-identical to its Git object')
     must(hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==blob,'preserved original Git hash differs')
    print(f'PASS {len(baseline)} baseline Git identities, {moved} exact rename mappings, {len(changed)} reviewed edits; no original research omitted',flush=True)
    active_evidence=check_active_evidence(ROOT,paths,blobs,registry,full_report_path,ci_metadata_path,published_commit)
    print(f'PASS exact current proof-coverage boundary: {active_evidence["covered_current_modules"]} completed modules, {active_evidence.get("pending_current_modules", 0)} modules pending; {active_evidence["mathematical_inputs"]} inputs identified',flush=True)
    archive_evidence=reuse_archive_crosscheck(ROOT,paths,table,blobs,archive_receipt_path,archive_manifest_path) if archive_receipt_path else check_archives(ROOT,paths,table)
    print(f'PASS independent archive integrity coverage: {archive_evidence["archives"]} archives, {archive_evidence["members_including_directories"]} storage entries; {archive_evidence.get("validation","freshly streamed payload hashes")}',flush=True)
    py=[p for p in sorted(paths) if p.endswith('.py')]
    for p in py: ast.parse((ROOT/p).read_bytes(),filename=p)
    print(f'PASS Python syntax for all {len(py)} current Python sources',flush=True)
    must(not(ROOT/'tools/audit_references.py').exists(),'duplicate reference CLI')
    must(not(ROOT/'docs/research').exists(),'duplicate draft catalog installed')
    print('PASS one canonical catalog and one canonical reference CLI',flush=True)
    final_paths={p for p in git('ls-files','--cached','--others','--exclude-standard','-z').decode().split('\0') if p}
    must(final_paths==paths,'file universe changed during independent audit')
    for p in sorted(paths):
     data=(ROOT/p).read_bytes()
     must(hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==blobs[p],f'file bytes changed during independent audit: {p}')
    final_tree=expected_git_tree(ROOT,paths,blobs)
    if published_commit:must(final_tree==git('rev-parse',published_commit+'^{tree}').decode().strip(),'working bytes differ from the immutable published tree')
    print(f'PASS independent Git tree reconstruction: {final_tree}',flush=True)
    return {'files':len(paths),'nongenerated_hashes_checked':len(paths-outputs),'sources':len(sources),'source_raw_hashes_checked':len(sources),'lean':len(active),'groups':len(registry),'endpoint_registrations':sum(len(p['endpoints']) for p in registry.values()),'unique_endpoints':len(endpoints),'audit_rows':len(audits),'baseline_files':len(baseline),'moves':moved,'reviewed_edits':len(changed),'python_sources':len(py),'source_bytes':source_bytes,'generated_indexes':len(outputs),'preserved_originals':len(preserved),'canonicalized_duplicates':len(canonicalized),'document_redirect_sources':len(document_redirects),'active_evidence_binding':active_evidence,'archive_crosscheck':archive_evidence,'expected_git_tree':final_tree,'source_tree_fingerprint':source_tree.hexdigest()}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root',type=Path,default=Path('/tmp/p196_integrate_7c962da3eee9'))
    parser.add_argument('--output',type=Path,default=Path('/tmp/p196_recovery_audit_7c962da3eee9/independent_final_audit.json'))
    parser.add_argument('--full-ci-report',type=Path,default=Path('/tmp/p196_f022_active_verification.json'))
    parser.add_argument('--catalog-frozen',action='store_true',required=True)
    parser.add_argument('--ci-metadata',type=Path,default=Path('/tmp/p196_recovery_audit_7c962da3eee9/latest_ci_meta.json'))
    parser.add_argument('--reuse-archive-audit',type=Path)
    parser.add_argument('--reuse-archive-manifest',type=Path)
    parser.add_argument('--published-commit',help='Exact immutable publication commit; require checkout, parent, proof-input identity and full reconstructed tree equality.')
    parser.add_argument('--frozen-local-commit',help='Exact unpushed local snapshot; validate identity without claiming remote publication.')
    args=parser.parse_args()
    if bool(args.reuse_archive_audit)!=bool(args.reuse_archive_manifest): parser.error('Both archive reuse files are required together')
    root,output=args.root.resolve(),args.output.resolve()
    if output==root or output.is_relative_to(root):
        parser.error('The report must stay outside the repository')
    started=datetime.now(timezone.utc).isoformat()
    clock=time.monotonic()
    log=io.StringIO()
    counts=None
    errors=[]
    with redirect_stdout(log):
        try:
            counts=audit(root,args.full_ci_report.resolve(),args.ci_metadata.resolve(),args.reuse_archive_audit.resolve() if args.reuse_archive_audit else None,args.reuse_archive_manifest.resolve() if args.reuse_archive_manifest else None,args.published_commit or args.frozen_local_commit)
        except Exception as error:
            errors.append({'type':type(error).__name__,'message':str(error)})
    report={'status':'failed' if errors else 'passed','root':str(root),'published_commit':args.published_commit,'frozen_local_commit':args.frozen_local_commit,'started_utc':started,
        'finished_utc':datetime.now(timezone.utc).isoformat(),'elapsed_seconds':round(time.monotonic()-clock,3),
        'independence':'Raw Git metadata, registry JSON, catalog data and working bytes; no repository implementation imported.',
        'scope':'Whole file/registry/source/preservation reconciliation, independent archive payload hashes or exact immutable-input reuse of the pinned passed payload audit, completed-CI input binding with independently reconciled exact-source additions, and Git tree reconstruction; Python syntax only; no Lean execution or new proof verification.',
        'counts':counts,'completed_phase_messages':log.getvalue().splitlines(),'errors':errors}
    output.parent.mkdir(parents=True,exist_ok=True)
    tmp=output.with_suffix(output.suffix+'.tmp')
    tmp.write_text(json.dumps(report,indent=2)+'\n')
    os.replace(tmp,output)
    print(json.dumps({'status':report['status'],'counts':counts,'errors':errors,'report':str(output)},indent=2))
    return 1 if errors else 0


if __name__=='__main__':
    raise SystemExit(main())
