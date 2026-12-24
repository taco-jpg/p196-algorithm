#!/usr/bin/env python3
"""Inspect published byte layouts. No extraction, proof execution, or remote mutation."""
import base64, gzip, hashlib, json, re, shutil, tarfile, zipfile
from common import *
PEER = Path('/workspace/scratch/4afafa01ec65/rup19592_19719/isolated_ci')
P196 = 'P196.FoldedDFAMonitor.Native22Refutation.'
REL = Path('P196/FoldedDFAMonitor/Native22Refutation')
PUBLICATION = 'research/checkpoints/serotine23-native22-19720-19847/'


def collect_pins():
    assert sha(COMPLETE/'run_gate.py') == WRAPPER_SHA
    assert sha(BASE/'grouped/run_gate.py') == CONTROLLER_SHA
    assert sha(COMPLETE/'driver_freeze.json') == FREEZE_SHA
    target = read_json(COMPLETE/'generation.json')
    assert target['source_sha256'] == SOURCE_SHA and target['endpoint_count'] == 3122
    pins, imports = {}, {}
    def add(pin):
        pin = {k:pin[k] for k in ('path','sha256','bytes')}
        assert pins.setdefault(pin['path'],pin) == pin
    def file(path): add(info(path))
    def pair(module,row):
        imports[module] = {k:row[k] for k in ('source','object')}
        imports[module]['status'] = 'ACCEPTED_IMPORT'
        add(row['source']); add(row['object'])
    for pin in read_json(COMPLETE/'driver_freeze.json')['pins']:
        checked(pin); add(pin)
    file(COMPLETE/'driver_freeze.json'); file(COMPLETE/target['path'])
    for name in ['review_freeze.json','source_grouping_review.json','gate_wrapper_review.json']:
        file(COMPLETE/'reviews'/name)
    trace = read_json(BASE/'trace_binding/dependencies/saved_trace_access_reuse.json')
    owner = read_json(COMPLETE/'dependencies/global_owner_reuse.json')
    rup = read_json(COMPLETE/'dependencies/rup_sequence_reuse.json')
    for module,row in trace['closure'].items(): pair(module,row)
    for module,row in owner['modules'].items(): pair(module,row)
    pair(rup['module'],rup)
    for row in read_json(BASE/'grouped/accepted_prefix.json')['records']:
        pair(row['module'],row); add(row['acceptance_receipt'])
        for pin in row['stage_receipts'].values():
            add(pin); file(Path(pin['path']).with_suffix('.log'))
    for row in read_json(BASE/'grouped/upstream_reuse.json'):
        pair(row['module'],row)
        for pin in row['receipts'].values():
            add(pin); file(Path(pin['path']).with_suffix('.log'))
    oldroot = Path('/workspace/scratch/472fcb6ef11b/rup_batch')
    for short,leanroot in [('RupComposition',BASE/'lean'),('CoreData',oldroot/'lean'),('SavedRup19528_19591CoreHints',oldroot/'lean')]:
        source,obj = leanroot/REL/(short+'.lean'),leanroot/REL/(short+'.olean')
        if short == 'CoreData':
            accepted=owner['accepted_owner_closure_pins'][P196+short]
            row={k:{'path':str(p),'sha256':accepted[k],'bytes':p.stat().st_size} for k,p in [('source',source),('object',obj)]}
        else: row={'source':info(source),'object':info(obj)}
        pair(P196+short,row)
    for suffix in ['.json','.log']: file(BASE/'dependency'/('dependency'+suffix))
    for stage in ['compile','replay','audit']:
        for suffix in ['.json','.log']: file(oldroot/'logs/SavedRup19528_19591CoreHints'/(stage+suffix))
    local=BASE/'grouped/lean'/REL/'SavedRupGroup19735_19847.lean'
    local_pin=info(local); assert local_pin['sha256']==LOCAL_SHA
    imports[LOCAL]={'source':local_pin,'object':None,'status':'MUST_PASS_HOSTED_GROUP_FIRST'};add(local_pin)
    standard=set()
    def visit(module,found):
        if not module.startswith('P196.'):
            standard.add(module);return
        if module in found:return
        assert module in imports,module
        found.add(module)
        for line in re.findall(r'^import\s+([^\n]+)$',Path(imports[module]['source']['path']).read_text(),re.M):
            for dep in line.split():visit(dep,found)
    closure=set()
    for module in target['imports']:visit(module,closure)
    assert set(imports)==closure,sorted(set(imports)^closure)
    group=set()
    for line in re.findall(r'^import\s+([^\n]+)$',local.read_text(),re.M):
        for module in line.split():visit(module,group)
    assert group=={P196+x for x in ['SavedRupDirect19720','RupComposition','SavedRupRepresentatives19636_19709']}
    assert not ({c['component_module'] for c in target['components']}&closure)
    return target,pins,imports,sorted(standard),sorted(group)


def checkpoint_index():
    archives={
      'root23_v3':{'local_path':'/tmp/p196-root23-checkpoint-v3.tar.gz','commit':'39bae9d8b40de6b98df854f8efceadf83885ab83','path':PUBLICATION+'checkpoint.tar.gz','sha256':'1a25968d8799f576c656c6c6b65a20077d9f62d7a923454d4e333b84c380ff39','bytes':3963726,'git_blob_sha':'0eb3988891f83a061fd83d229222a9c6aef0fbef'},
      'root23_v4':{'local_path':'/tmp/p196-root23-checkpoint-v4-delta/source-evidence-delta.tar.gz','commit':'8ac1e91b2038a013ab6a214f86a6d1d4dfd68d30','path':PUBLICATION+'source-evidence-delta4.tar.gz','sha256':'32bd8210df27581a482cb7306d31ca4e657db7ccd996b78680b6d407074b311a','bytes':546080,'git_blob_sha':'e4ec75b88b59f470064adc703c66f37b9899c22e'},
      'root23_global_v3':{'local_path':'/tmp/p196-root23-global-binding-v3.tar.gz','commit':'39bae9d8b40de6b98df854f8efceadf83885ab83','path':PUBLICATION+'global-binding-source.tar.gz','sha256':'56847786e18d56fe2455ff8fc72ea7f87b4c814cf827f1415d0f5b48327d170b','bytes':129715,'git_blob_sha':'03d261ed6296babe544002d44529c83b0126b78d'}}
    archives['peer22_v2']={k:v for k,v in read_json(PEER/'plan.json')['checkpoints'][0].items() if k!='name'}
    archives['peer22_v2']['local_path']='/workspace/scratch/4afafa01ec65/checkpoint_incremental/serotine22-native22-actions19592-19719-v2-compact.tar.gz'
    index={}
    def add(raw,record):index.setdefault((hashlib.sha256(raw).hexdigest(),len(raw)),record)
    for key,spec in archives.items():
        p=checked({'path':spec['local_path'],'sha256':spec['sha256'],'bytes':spec['bytes']})
        raw=p.read_bytes();blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
        assert spec.get('git_blob_sha',blob)==blob;spec['git_blob_sha']=blob
        with tarfile.open(p) as t:
            members=t.getmembers();assert len({m.name for m in members})==len(members)
            parts={}
            for member in members:
                safe_rel(member.name.rstrip('/'))
                if member.isdir():continue
                assert member.isfile();raw=t.extractfile(member).read()
                add(raw,{'kind':'tar_member','archive':key,'member':member.name})
                if member.name.endswith('.olean.gz'):
                    add(gzip.decompress(raw),{'kind':'gzip_tar_member','archive':key,'member':member.name})
                if not member.name.endswith('.json'):continue
                try:data=json.loads(raw)
                except (ValueError,UnicodeDecodeError):continue
                if not isinstance(data,dict):continue
                entries=data.get('files',[]) if isinstance(data.get('files'),list) else []
                for i,entry in enumerate(entries):
                    if isinstance(entry,dict) and isinstance(entry.get('content_utf8'),str):
                        raw_file=entry['content_utf8'].encode()
                        assert hashlib.sha256(raw_file).hexdigest()==entry['sha256'] and len(raw_file)==entry['bytes']
                        add(raw_file,{'kind':'json_utf8','archive':key,'member':member.name,'entry':i})
                if data.get('schema')=='p196-accepted-object-part-v1':parts.setdefault(data['saved_id'],[]).append((member.name,data))
            for rows in parts.values():
                rows.sort(key=lambda x:x[1]['part']);first=rows[0][1]
                assert [r[1]['part'] for r in rows]==list(range(first['parts']))
                compressed=base64.b64decode(''.join(r[1]['payload'] for r in rows),validate=True)
                assert hashlib.sha256(compressed).hexdigest()==first['compressed_sha256']
                raw=gzip.decompress(compressed)
                assert hashlib.sha256(raw).hexdigest()==first['object_sha256'] and len(raw)==first['object_bytes']
                add(raw,{'kind':'gzip_base64_json_parts','archive':key,'members':[r[0] for r in rows],'source_sha256':first['source_sha256'],'saved_id':first['saved_id']})
    return archives,index


def artifact_index(imports,index):
    artifacts={}
    for key,run,wanted in [('runtime',51633588102,17786433755),('trace23',51601125356,17775740504),('coredata',51608119836,17776743590)]:
        rows=[r for r in read_json(CONTROL/'evidence'/('artifact_run_'+str(run)+'.json'))['artifacts'] if r['id']==wanted]
        assert len(rows)==1 and not rows[0]['expired'];r=rows[0]
        artifacts[key]={'id':r['id'],'name':r['name'],'run_id':run,'bytes':r['size_in_bytes'],'sha256':r['digest'].removeprefix('sha256:'),'head_sha':r['workflow_run']['head_sha'],'expires_at':r['expires_at']}
    paths={
      'trace23':('/workspace/scratch/41adaf5a294f/restored_v13/accepted_object_archives/P196_Native22_TraceData_Kernel_PASS_51601125356.zip','accepted-native22-trace-objects','actual196-native22-trace-data-verification.json'),
      'coredata':('/workspace/scratch/41adaf5a294f/accepted_native22_inputs/P196_Native22_SharedData_Accepted_51608119836.zip','accepted-clause-binding-objects','native22-shared-data-verification.json')}
    for key,(path,prefix,report_name) in paths.items():
        spec=artifacts[key];checked({'path':path,'sha256':spec['sha256'],'bytes':spec['bytes']})
        with zipfile.ZipFile(path) as z:
            index_name=prefix+'/accepted_objects.json';ib=z.read(index_name);rb=z.read(report_name)
            accepted,report=json.loads(ib),json.loads(rb)
            assert hashlib.sha256(rb).hexdigest()==accepted['report_sha256']
            assert all(report['phases'][p]['status']=='passed' for p in ['build','kernel_replay','axioms','rules'])
            spec.update(index_member=index_name,index_sha256=hashlib.sha256(ib).hexdigest(),report_member=report_name,report_sha256=accepted['report_sha256'],source_commit=accepted['source_commit'])
            for row in accepted['modules']:
                module=row['module']
                if module not in imports:continue
                assert report['phases']['kernel_replay']['accepted_module_keys'][module]==row['accepted_key']
                for role,name in [('source','source.lean'),('object','module.olean')]:
                    pin=imports[module][role];old=row['files'][name]
                    assert pin['sha256']==old['sha256'] and pin['bytes']==old['bytes']
                    member=prefix+'/'+module.replace('.','/')+'/'+name
                    assert z.getinfo(member).file_size==pin['bytes']
                    index[(pin['sha256'],pin['bytes'])]={'kind':'zip_member','artifact':key,'member':member,'module':module,'accepted_key':row['accepted_key'],'role':role}
    return artifacts,paths['coredata'][0]


def main():
    target,pins,imports,standard,group=collect_pins()
    archives,index=checkpoint_index();artifacts,corezip=artifact_index(imports,index)
    required=[{**pin,'origin':index.get((pin['sha256'],pin['bytes'])) or {'kind':'pending_supplemental_publication'}} for pin in sorted(pins.values(),key=lambda r:r['path'])]
    required.append({'path':corezip,'sha256':artifacts['coredata']['sha256'],'bytes':artifacts['coredata']['bytes'],'origin':{'kind':'artifact_archive','artifact':'coredata'}})
    missing=[r for r in required if r['origin']['kind']=='pending_supplemental_publication']
    save(CONTROL/'input_inventory.json',{'schema':'p196-root23-hosted-input-inventory-v1','module':MODULE,'required_files':required,'imports':imports,'standard_imports':standard,'group113_imports':group,'group113_boundary':'No imported group object supplied. Execute group336 first; CompleteInterface requires its actual accepted packet.','missing_publication_files':missing,'p196_import_count_including_new_group':len(imports),'dependency_recompilations':0,'dependency_replays':0})
    for source,name,expected in [(COMPLETE/target['path'],'SavedRup19720_19847CompleteInterface.lean.txt',SOURCE_SHA),(Path(imports[LOCAL]['source']['path']),'SavedRupGroup19735_19847.lean.txt',LOCAL_SHA)]:
        dst=CONTROL/'sources'/name;dst.parent.mkdir(parents=True,exist_ok=True)
        if dst.exists():assert sha(dst)==expected
        else:shutil.copyfile(source,dst)
        assert sha(source)==sha(dst)==expected
    helper=CONTROL/'restore_runtime_portable.py'
    if helper.exists():assert sha(helper)==sha(PEER/helper.name)
    else:shutil.copyfile(PEER/helper.name,helper)
    for name in ['runtime_actual_layout_summary.json','runtime_original_export_receipt.json','runtime_original_job_outcomes.json','runtime_original_catalog_outcomes.json','runtime_original_NATIVE_RUNTIME_READY.json','checkout_action_ref.json','upload_action_ref.json']:
        dst=CONTROL/'evidence'/('peer22_'+name)
        if dst.exists():assert sha(dst)==sha(PEER/'evidence'/name)
        else:shutil.copyfile(PEER/'evidence'/name,dst)
    logs=BASE/'grouped/logs/SavedRupGroup19735_19847';failed=read_json(logs/'compile.json')
    assert failed['status']=='FAILED' and failed['returncode']==-9 and failed['source_sha256']==LOCAL_SHA
    assert not Path(imports[LOCAL]['source']['path']).with_suffix('.olean').exists() and not (logs/'ACCEPTED.json').exists()
    for name in ['compile.json','compile.log']:
        dst=CONTROL/'evidence/local012'/name;dst.parent.mkdir(parents=True,exist_ok=True)
        if dst.exists():assert sha(dst)==sha(logs/name)
        else:shutil.copyfile(logs/name,dst)
    save(CONTROL/'plan.json',{'schema':'p196-root23-complete-interface-hosted-preparation-v1','repository':REPOSITORY,'module':MODULE,'native_targets':[LOCAL,MODULE],'source_sha256':SOURCE_SHA,'source_bytes':target['source_bytes'],'endpoint_count':3122,'definition_count':492,'group_source_sha256':LOCAL_SHA,'group_endpoint_count':336,'combined_endpoint_count':3458,'limits':{'address_space_bytes':3*1024**3,'stack_bytes':64*1024**2,'stage_seconds':1200,'threads':1,'maximum_stage_total_seconds':7200},'artifacts':artifacts,'checkpoints':{k:{a:b for a,b in v.items() if a!='local_path'} for k,v in archives.items()},'input_inventory_sha256':sha(CONTROL/'input_inventory.json'),'frozen_original_wrapper_sha256':WRAPPER_SHA,'frozen_original_controller_sha256':CONTROLLER_SHA,'frozen_original_driver_freeze_sha256':FREEZE_SHA,'runtime_restore_helper_sha256':sha(helper),'runtime_qualification':'Original tool export passed; whole workflow failed unrelated catalog check. No proof acceptance inferred.','ownership':'Researcher23 sole isolated continuation. Local012 failed; no local retry. CompleteInterface executes only after actual hosted group336 acceptance.','activation':'DISABLED_PENDING_PUBLICATION_REVIEW_AND_ACTUAL_HOSTED_IDENTITY','missing_publication_file_count':len(missing),'missing_publication_bytes':sum(r['bytes'] for r in missing),'local012':{'status':'FAILED','compiler_returncode':-9,'seconds':failed['seconds'],'accepted':False,'cause_of_signal':'UNCONFIRMED','source_unchanged':True},'p196_verdict':False})
    print(json.dumps({'status':'SOURCE_AND_RESTORE_INVENTORY_PREPARED','required_files':len(required),'imports_including_new_group':len(imports),'missing_publication_files':len(missing),'missing_publication_bytes':sum(r['bytes'] for r in missing),'native_invocations':0},sort_keys=True))

if __name__=='__main__':main()
