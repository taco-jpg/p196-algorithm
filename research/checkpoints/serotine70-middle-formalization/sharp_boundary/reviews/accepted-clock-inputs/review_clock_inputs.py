"""Independently review accepted Clock inputs; no native proof execution."""
from pathlib import Path
import argparse
import hashlib
import io
import json
import re
import zipfile

ap=argparse.ArgumentParser()
ap.add_argument('--pins',type=Path,required=True)
ap.add_argument('--closure',type=Path,required=True)
ap.add_argument('--clock-zip',type=Path,required=True)
ap.add_argument('--output',type=Path,required=True)
a=ap.parse_args();a.output.mkdir(parents=True,exist_ok=True)
checks=[]
def chk(v,label):
    checks.append({'check':label,'passed':bool(v)})
    if not v:raise AssertionError(label)
def digest(b):return hashlib.sha256(b).hexdigest()
def ident(b):return {'bytes':len(b),'sha256':digest(b),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def put(name,value):
    b=json.dumps(value,ensure_ascii=False,indent=2,sort_keys=True).encode()+b'\n';(a.output/name).write_bytes(b);return ident(b)
def axiom_log(text):
    rows={}
    pattern=r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
    order=[]
    for m in re.finditer(pattern,text,re.S):
        name=m.group(1);chk(name not in rows,'unique original audit declaration: '+name)
        rows[name]=[x.strip() for x in (m.group(2) or '').split(',') if x.strip()];order.append(name)
    return rows,order
TARGET='P196Research70.BSharpFrontierTime'
CLOCK='P196Research70.BDeltaOneClockResidue'
TEMP='P196.Agent119EightFamilies.TemporalResidues'
STANDARD={'propext','Classical.choice','Quot.sound'}
pins_bytes=a.pins.read_bytes();pins=json.loads(pins_bytes)
closure_bytes=a.closure.read_bytes();closure=json.loads(closure_bytes)
archive_bytes=a.clock_zip.read_bytes()
review={'schema':'p196-r70-independent-clock-input-review-v1','status':'STARTING','reviewed_pins_path':str(a.pins),'reviewed_pins':ident(pins_bytes),'reviewed_closure_path':str(a.closure),'reviewed_closure':ident(closure_bytes),'native_processes_started':0,'controller_executed':False,'controller_review_in_scope':False,'new_target_acceptance_claimed':False,'canonical_acceptance_claimed':False,'ref_mutations':0,'gate_files_mutated':False}
try:
    chk(digest(archive_bytes)=='1261ce1dc188936ecfc1f32ca251da10d74dd417496c2ac4be5e72662fb495c4' and len(archive_bytes)==6962650,'exact original Clock artifact bytes')
    chk(digest(closure_bytes)=='e73f931de5e16deee8c74325b5164b09bea45882150bced84f7e67c873283609','frozen-derived original Clock closure identity')
    with zipfile.ZipFile(io.BytesIO(archive_bytes)) as z:
        rb=z.read('gate/receipt.json');r=json.loads(rb);opb=z.read('gate/pins.json');old=json.loads(opb)
        chk(digest(rb)=='ef267b5acca03d1997c262990f36c0e0a7a71fa6233ec9117859d4e28603b689','actual original Clock receipt')
        chk(r['workflow_run']=='51667924997' and r['workflow_commit']=='5c91efaa8a89c92c6259fc3d3906b508b424cdac' and r['status']=='R70_CLOCK_GATE_PASSED','original run source and accepted status')
        chk(pins['accepted_clock']['receipt_sha256']==digest(rb) and pins['accepted_clock']['pins_sha256']==digest(opb),'held input binds original raw receipt and pins')
        chk(pins['accepted_clock']['run_id']==51667924997 and pins['accepted_clock']['artifact_id']==17800857807,'held original Clock artifact identity')
        chk(pins['accepted_clock']['source_commit']==r['workflow_commit'] and pins['accepted_clock']['zip_sha256']==digest(archive_bytes),'held original Clock source and carrier binding')
        chk(pins['dependencies']==old['dependencies'],'all 78 original dependency records unchanged')
        chk(pins['accepted_R13']==old['accepted_R13'],'original two R13 acceptance inputs unchanged')
        chk(pins['runtime']==old['runtime'],'original runtime identity pins unchanged')
        chk(pins['accepted_legacy_modules']==old['legacy_modules'],'old legacy declarations retained as provenance only')
        chk(pins['accepted_clock_module']==old['modules'][0],'old Clock declaration retained as provenance only')
        nodes=closure['nodes'];chk(len(nodes)==85==closure['accepted_modules'],'85 accepted original module identities')
        expected={};native_scope_modules=[]
        for dep in old['dependencies']:
            module=dep['module'];chk(nodes[module]==dep,'exact original core tuple and acceptance key: '+module)
            for f in dep['files']:
                key=f['path'].removeprefix('lean/');chk(key not in expected,'unique core binding: '+key);expected[key]=f['sha256']
        chk(len(expected)==234,'78 original source/object/trace triples')
        products={m:n for m,n in nodes.items() if 'files' not in n}
        chk(len(products)==7,'two R13 plus four legacy plus Clock products')
        for module,node in products.items():
            chk(node['module']==module and node['new_native_stages']==0,'zero requested new native stages for original product: '+module)
            chk('accepted_kernel_key' not in node,'no minted canonical acceptance key for original scoped product: '+module)
            for kind,extension in [('source','.lean'),('object','.olean'),('trace','.trace')]:
                member=node.get(kind+'_member')
                if member is None:
                    if kind=='trace':chk(module!=TEMP,'Temporal original trace retained')
                    continue
                b=z.read(member);chk(len(b)==node[kind+'_bytes'] and digest(b)==node[kind+'_sha256'],'actual original '+kind+' bytes: '+module)
                key=module.replace('.','/')+extension;chk(key not in expected,'unique added input binding: '+key);expected[key]=digest(b)
            if module!=TEMP:chk(not any(k.startswith('trace') for k in node),'no synthetic trace for scoped product: '+module)
        chk(len(expected)==249==closure['accepted_import_bindings'],'249 source/object/trace bindings')
        prior_after=r['dependency_snapshot_after_native'];prior_before=r['dependency_snapshot_before_native']
        chk(len(prior_before)==241 and len(prior_after)==247,'original Clock before/after binding counts')
        chk(all(prior_after.get(k)==v for k,v in prior_before.items()),'all original 241 bindings remained unchanged')
        new_six=set(prior_after)-set(prior_before)
        recoveries=['P196.ExactModulo99Periods.Arithmetic','P196.Drafts.Agent1CeilhalfVerification.PairWeights','P196.ExactModulo99Periods.Main']
        chk(new_six=={m.replace('.','/')+e for m in recoveries for e in ['.lean','.olean']},'exact six original legacy-recovery additions')
        chk(all(expected.get(k)==v for k,v in prior_after.items()),'every original 247 retained binding preserved')
        chk(set(expected)-set(prior_after)=={CLOCK.replace('.','/')+'.lean',CLOCK.replace('.','/')+'.olean'},'only accepted Clock source and object added to original dependency snapshot')
        recovery_records=[]
        for module in recoveries:
            item=next(x for x in r['legacy_modules'] if x['module']==module)
            pin=next(x for x in old['legacy_modules'] if x['module']==module)
            node=nodes[module];product=pins['accepted_clock']['products'][module]
            chk(item['status']=='COMPILE_REPLAY_IMPORTED_AUDIT_PASSED' and item['same_object'],'actual legacy same-object acceptance: '+module)
            chk(item['object_sha256_before_replay']==item['object_sha256_after_replay']==item['object_sha256_after_audit']==node['object_sha256'],'legacy unchanged original object: '+module)
            chk(item['source_sha256']==node['source_sha256']==pin['source_sha256'],'legacy unchanged original source: '+module)
            stage_records=[]
            for kind,label in product['steps'].items():
                stage=next(s for s in r['steps'] if s['label']==label)
                log=z.read('gate/logs/'+label+'.log')
                chk(stage['exit']==0 and stage['status']=='PASSED','actual original legacy '+kind+' exit0: '+module)
                chk(digest(log)==stage['log_sha256'],'exact original legacy '+kind+' log: '+module)
                if kind=='replay':chk(stage['command'][-1]==module and stage['command'][0].endswith('/lean4checker'),'original official replay names the same module: '+module)
                if kind=='compile':chk(stage['command'][stage['command'].index('-o')+1].endswith(module.replace('.','/')+'.olean'),'original compile writes the bound object: '+module)
                if kind=='imported_audit':
                    ax,order=axiom_log(log.decode());chk(ax==item['axioms'],'original legacy audit axioms match raw log: '+module);chk(order==pin['audited_endpoints'],'all original legacy audit declarations in order: '+module)
                    chk(all(set(v)<=STANDARD for v in ax.values()),'original legacy audit standard axioms: '+module)
                stage_records.append({'kind':kind,'label':label,'exit':stage['exit'],'log_sha256':stage['log_sha256']})
            recovery_records.append({'module':module,'source_sha256':node['source_sha256'],'object_sha256':node['object_sha256'],'object_bytes':node['object_bytes'],'original_imported_audit_count':len(pin['audited_endpoints']),'original_steps':stage_records,'new_native_requested':0,'trace_created':False,'canonical_key_synthesized':False})
        chk(sum(x['original_imported_audit_count'] for x in recovery_records)==40,'all 40 original legacy imported audits retained')
        temp=next(x for x in r['legacy_modules'] if x['module']==TEMP)
        chk(temp['status']=='ORIGINAL_ACCEPTED_CARRIER_REUSED' and not temp['recompiled'] and not temp['replayed'] and temp['imported_audit_compilations']==0,'Temporal was reused without old native work in Clock')
        temporal_carrier=z.read('gate/frozen_packet/accepted_inputs/temporal-verified-proof-bundle.zip')
        chk(digest(temporal_carrier)=='541f4a40dc7ab97858e12c9fd04ae3204c0b6238ba26877ff4e9762a4b6e6edc' and len(temporal_carrier)==1381887,'exact original Temporal carrier')
        with zipfile.ZipFile(io.BytesIO(temporal_carrier)) as tz:
            report_bytes=tz.read('evidence/verification.json');report=json.loads(report_bytes);dep_bytes=tz.read('evidence/dependencies-after.json');deps=json.loads(dep_bytes);bind_bytes=tz.read('evidence/original-artifact-binding.json');bind=json.loads(bind_bytes)
            chk(digest(report_bytes)=='bb51283da9870f8c20e688a29f23b7bae443d4eca09a39ea70f9dc37303a490b','original Temporal containing verification report')
            chk(report['status']=='passed' and report['phases']['kernel_replay']['status']=='passed','original Temporal containing report acceptance')
            chk(report['phases']['kernel_replay']['accepted_module_keys'][TEMP]==temp['accepted_kernel_key']==deps['records'][TEMP]['key'],'Temporal original accepted key preserved exactly')
            chk(deps['records'][TEMP]['matches_original_accepted_key'] is True,'Temporal original recovery key correspondence')
            for kind,inner in [('source','lean/P196/Agent119EightFamilies/TemporalResidues.lean'),('object','lean/.lake/build/lib/lean/P196/Agent119EightFamilies/TemporalResidues.olean'),('trace','lean/.lake/build/lib/lean/P196/Agent119EightFamilies/TemporalResidues.trace')]:
                b=tz.read(inner);chk(digest(b)==nodes[TEMP][kind+'_sha256'],'Temporal original carrier '+kind+' equals Clock retained bytes')
            chk(deps['records'][TEMP]['source_sha256']==nodes[TEMP]['source_sha256'] and deps['records'][TEMP]['products']['.olean']==nodes[TEMP]['object_sha256'] and deps['records'][TEMP]['products']['.trace']==nodes[TEMP]['trace_sha256'],'Temporal original source/object/trace record')
            chk(bind['run_id']==51659333482 and bind['source_commit']==report['source_commit']=='9fae483161c43b12a13e992221dcf35ed0979f24','Temporal original workflow provenance separate from carrier publication')
            temporal_record={'module':TEMP,'original_workflow_run':51659333482,'original_workflow_source_commit':report['source_commit'],'original_artifact_id':bind['artifact_id'],'carrier_publication_commit':r['accepted_temporal_carrier']['source_commit'],'carrier_sha256':digest(temporal_carrier),'original_accepted_key':temp['accepted_kernel_key'],'source_sha256':nodes[TEMP]['source_sha256'],'object_sha256':nodes[TEMP]['object_sha256'],'trace_sha256':nodes[TEMP]['trace_sha256'],'clock_native_stages':0,'new_native_requested':0}
        for component in r['accepted_components']:
            m=component['module'];node=nodes[m]
            chk(node['source_sha256']==component['source_sha256'] and node['object_sha256']==component['object_sha256'],'original accepted R13 source/object identity: '+m)
            sub=component.get('evidence_prefix','');rr=json.loads(z.read('gate/component_provenance/accepted_R13_'+component['origin']+'/'+sub+'receipt.json'))
            chk(rr['status']=='FAILED','original containing R13 run remains FAILED: '+m)
            item=next(x for x in rr['modules'] if x['module']==m)
            chk(item['status']=='COMPILE_REPLAY_IMPORTED_AUDIT_PASSED' and item['object_sha256_after_audit']==node['object_sha256'],'original R13 component acceptance retained: '+m)
        clk=r['modules'][0];chk(clk['module']==CLOCK and clk['object_sha256_before_replay']==clk['object_sha256_after_replay']==clk['object_sha256_after_audit']==nodes[CLOCK]['object_sha256'],'original accepted Clock same object retained')
        chk(len(pins['modules'])==1 and pins['modules'][0]['module']==TARGET and pins['modules'][0]['compile_mode']=='fresh_compile','only one new native target requested')
        chk(pins['modules'][0]['imports']==[CLOCK] and pins['modules'][0]['audited_endpoints']==[TARGET+'.actual196_sharp_frontier_time'],'only Clock import and one new endpoint')
        chk(pins['scope']['native_stages_max']==3 and pins['scope']['native_stages_sequential'] is True and pins['scope']['complete_object_namespace_modules']==86,'held scope has three sequential new-target stages and 86-module namespace')
        chk(pins['preparation_hold'] is True,'reviewed preparation remains held')
        chk(pins['claims']=={'old_proof_repeated':False,'old_source_new_mathematical_credit':False,'p196_proved_or_disproved':False},'held input claims retain zero old proof work')
        chk(all(x['new_native_stages']==0 for x in pins['accepted_clock']['products'].values()),'held product inputs request zero old native stages')
        target=pins['modules'][0];source=(a.pins.parent/target['source_file']).read_bytes();audit=(a.pins.parent/target['audit_file']).read_bytes()
        chk(digest(source)=='d876b7783cfadbc86c93f9c98cb7e78911895f0c5c82c503f1e0ac9892531259'==target['source_sha256'],'exact new-target source identity')
        chk(digest(audit)=='610ca078ff0914ce2343c96424636fadd143027e6d8d3720d40290832e105af7'==target['audit_sha256'],'exact new-target imported complete-type harness')
        for name,b in [('reviewed-pins.json',pins_bytes),('reviewed-closure.json',closure_bytes),('BSharpFrontierTime.lean.txt',source),('BSharpFrontierTimeImportedAudit.lean.txt',audit)]:
            (a.output/name).write_bytes(b)
        snapshot_binding=put('expected-dependency-bindings.json',expected)
        review.update(status='PASS_ACCEPTED_CLOCK_INPUTS_HELD_SCOPE_ONLY',checks_passed=len(checks),checks=checks,original_clock_archive=ident(archive_bytes),original_clock_receipt=ident(rb),legacy_recoveries=recovery_records,temporal_provenance=temporal_record,original_core_modules=78,original_r13_modules=2,original_legacy_modules=4,original_clock_modules=1,accepted_module_count=85,accepted_file_bindings=249,total_namespace_with_new_target=86,original_241_bindings_unchanged=True,original_six_recovery_additions=sorted(new_six),expected_dependency_snapshot=snapshot_binding,new_source=ident(source),new_harness=ident(audit),scope_limit='Input identity, original acceptance evidence and held pins only. The executable controller is reviewed separately by root; no production restoration or proof process was executed.',historical_legacy_keys='Original legacy declaration metadata retains old keys as unchanged provenance. No new key or trace is assigned to the three directly recovered scoped objects; their acceptance is bound to original Clock compile/replay/audit records.')
except Exception as exc:
    review.update(status='FAILED_INPUT_REVIEW',error=str(exc),checks=checks)
    put('clock-input-review.json',review)
    raise
info=put('clock-input-review.json',review)
print(json.dumps({'status':review['status'],'checks':len(checks),'review_file':str(a.output/'clock-input-review.json'),'review_identity':info,'accepted_module_count':85,'binding_count':249,'new_native_processes':0},indent=2))
