"""Preserve the active physical migration and complete newly acquired evidence."""
from pathlib import Path
import copy,hashlib,json
BASE=Path(__file__).resolve().parent;OUT=BASE/'checkpoint77';OUT.mkdir(exist_ok=True)
def dump(x):return json.dumps(x,ensure_ascii=False,separators=(',',':'))+'\n'
def pin(x):
    if isinstance(x,str):x=x.encode()
    return {'bytes':len(x),'sha256':hashlib.sha256(x).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(x)).encode()+b'\0'+x).hexdigest()}
def read(p):return json.loads((BASE/p).read_text())
I=read('recovery77-input.json');S=read('recovery77-supplement.json')
special=read('recovery77-special-readbacks.json')
oldraw=(BASE/'checkpoint76/INDEX.json').read_bytes();old=json.loads(oldraw)
stateraw=(BASE/'checkpoint76/STATE.json').read_bytes();state=json.loads(stateraw)
assert pin(oldraw)['git_blob']=='d90624092bb01e68e52aa132a94da9d3d3406cd7'
assert pin(stateraw)['git_blob']=='e8ec4032821db992f16b210929640176dd463832'
post={};parts=[]
def add(role,p,scope=None):
    assert set(p)=={'bytes','sha256','git_blob'} and type(p['bytes']) is int and p['bytes']>=0,(role,p)
    assert len(p['sha256'])==64 and len(p['git_blob'])==40
    row={'identity':p}
    if scope is not None:row['scope']=scope
    if role in post:assert post[role]==row,role
    else:post[role]=row
for group in [I['direct'],S['direct']]:
    for role,row in group.items():add('recovery77/'+role,row['identity'],'Complete whole delivery was verified before this assembly.')
add('recovery77/assembly-input',S['assembly'])
add('recovery77/supplement',pin((BASE/'recovery77-supplement.json').read_bytes()))
add('recovery77/specific-whole-readbacks',pin((BASE/'recovery77-special-readbacks.json').read_bytes()))
packets={**I['packets'],**S['packets']}
for label,p in packets.items():
    v=p['value'];add('recovery77/packet/'+label,p['identity'])
    for field in ['whole_hosted_objects','all_objects','records','objects','published_whole_components','entries']:
        rows=v.get(field,[])
        if isinstance(rows,dict):rows=[{'role':k,**({'identity':r} if set(r)=={'bytes','sha256','git_blob'} else r)} for k,r in rows.items()]
        for n,r in enumerate(rows):
            q=r.get('identity',r.get('pin'));assert q is not None,(label,field,n)
            declared=r.get('delivery',r.get('status'))
            if declared is not None:assert declared.startswith('WHOLE') and 'UNHOSTED' not in declared and 'PARTS' not in declared,(label,r)
            else:assert field=='whole_hosted_objects' or any(x['identity']==q and x['whole_readback'] is True for x in special['records'].get(label,[])),(label,field,r)
            add('recovery77/'+label+'/'+field+'/'+str(n),q,{'roles':r.get('roles',[r.get('role',r.get('path',str(n)))]),'declared_delivery':declared or 'Whole-hosted index domain'})
    if label=='origin-insertion-independent-index':
        for role,q in v['artifacts'].items():add('recovery77/'+label+'/'+role,q)
    if label in ['factory-independent-index','source51-exact200-index']:add('recovery77/'+label+'/source',v['source'])
    if label=='combined-independent-index':
        for n,q in enumerate(v['additional_antecedent_helpers']):add('recovery77/'+label+'/helper/'+str(n),q)
    if label.startswith('history350-part-index-') or label=='corrected-factory-delivery':
        assert v['whole_hosted'] is False and v['complete_partition_inverse'] is True
        normalized=[]
        for r in v['parts']:
            add('recovery77/'+label+'/part/'+str(r['sequence']),r['identity'])
            normalized.append({k:r[k] for k in ['sequence','byte_offset','utf16_start','utf16_end','identity']})
        parts.append({'whole':v['whole'],'index':p['identity'],'parts':normalized})
        if label=='corrected-factory-delivery':
            assert v['all_parts_whole_hosted_read_back'] is True
            for key in ['plan','runner','partition_builder','source_render_receipt','invalid_after_SHA_case','source_Root','capacity_Root','Root_source_review']:add('recovery77/'+label+'/'+key,v[key])
    if label=='exact200-delivery':
        assert v['all_parts_whole_hosted_read_back'] is True
        normalized=[]
        for r in v['parts']:
            assert r['status']=='WHOLE_HOSTED_READ_BACK';add('recovery77/'+label+'/part/'+str(r['ordinal']),r['identity'])
            normalized.append({'sequence':r['ordinal'],'byte_offset':r['offset_bytes'],'identity':r['identity']})
        parts.append({'whole':v['whole'],'index':p['identity'],'parts':normalized})
        for group in ['standalone_after_files','supporting_sources']:
            for role,q in v[group].items():add('recovery77/'+label+'/'+group+'/'+role,q)
for label,value in I['additionalPackets'].items():
    rows=value.get('records',value.get('index',[]))
    if isinstance(rows,list):
        for r in rows:
            assert r['status'].startswith('WHOLE')
            add('recovery77/'+label+'/'+r['role'],r.get('pin',r.get('identity')))
delivery=S['runtime_delivery'];add('recovery77/runtime-archive-delivery',delivery['identity']);add('recovery77/runtime-archive-plan',S['runtime_plan'])
assert delivery['value']['all_parts_whole_hosted_read_back'] is True
for role,q in delivery['value']['parts_whole_objects'].items():add('recovery77/runtime-archive/'+role,q)
for arc in delivery['value']['archives']:
    if arc['parts']:
        assert not arc['whole_hosted'] and arc['delivery']=='PARTS_ONLY'
        parts.append({'whole':arc['whole'],'index':delivery['identity'],'parts':[{k:r[k] for k in ['sequence','byte_offset','identity']} for r in arc['parts']]})
index=copy.deepcopy(old);by_sha={}
for r in old['records'].values():
    if 'path' not in r:assert r.get('availability')=='PARTS_ONLY';continue
    p=r['identity'];by_sha[p['git_blob']]={'identity':p,'path':r['path']}
new={}
for role,r in sorted(post.items()):
    p=r['identity']
    if p['git_blob'] in by_sha:assert by_sha[p['git_blob']]['identity']==p
    else:
        path='recovery-77/evidence/'+p['git_blob']+'.txt';by_sha[p['git_blob']]={'identity':p,'path':path};new[path]=p
    assert role not in index['records'];index['records'][role]={**r,'path':by_sha[p['git_blob']]['path']}
def locate(p):
    v=by_sha[p['git_blob']];assert v['identity']==p;return v['path']
for p in parts:
    assert p['whole']['git_blob'] not in index['parts_only']
    cursor=0
    for r in p['parts']:assert r['byte_offset']==cursor;cursor+=r['identity']['bytes']
    assert cursor==p['whole']['bytes']
    index['parts_only'][p['whole']['git_blob']]={'whole':p['whole'],'index':p['index'],'index_path':locate(p['index']),'parts':[{**r,'path':locate(r['identity'])} for r in p['parts']]}
index.setdefault('encoded_archives',{})
for arc in delivery['value']['archives']:
    index['encoded_archives'][arc['role']]={'archive':arc['archive'],'compressed':arc['compressed'],'carrier':arc['whole'],'carrier_delivery':arc['delivery'],'carrier_path':locate(arc['whole']) if arc['whole_hosted'] else None,'parts_index':delivery['identity'],'parts_index_path':locate(delivery['identity']),'original_archive_requests':1,'signed_materialization_requests':1,'original_LOG_requests':0,'status':'CLOSED1_DO_NOT_REOPEN'}
index['encoded_inventory']={'decoded':I['current']['inventory_review']['outputs'],'carrier':S['inventory_recovery']['carrier'],'carrier_path':locate(S['inventory_recovery']['carrier']),'recovery_script':S['inventory_recovery']['script'],'recovery_script_path':locate(S['inventory_recovery']['script']),'complete_roundtrip':S['inventory_recovery']['execution']}
index.update(schema='p196.physical-reorganization.recovery-index77.v1',previous_index=pin(oldraw),previous_state=pin(stateraw),qualification='All earlier records and partition declarations remain literal. Whole Git blobs, partitioned values, compressed lossless recovery and unhosted computed renderings remain explicitly distinct. This checkpoint is not final repository or native acceptance.')
assert all(index['records'][k]==v for k,v in old['records'].items());assert all(index['parts_only'][k]==v for k,v in old['parts_only'].items())
iraw=dump(index);(OUT/'INDEX.json').write_text(iraw)
state.update(schema='p196.physical-reorganization.recovery-state77.v1',status='IN_PROGRESS_NOT_REPOSITORY_ACCEPTANCE',previous_checkpoint=I['current']['checkpoint'],previous_state=pin(stateraw),index=pin(iraw),current_CI=I['current']['CI'])
state['maintenance_source_selection']=I['current']['physical101'];state['prospective_physical102']=I['current']['prospective102']
state['prospective_physical102'].update({'actual':I['direct']['physical102-actual']['identity'],'work':I['direct']['physical102-work-hosted']['identity'],'extension':I['direct']['physical102-extension']['identity'],'source_review':I['direct']['physical102-independent']['identity'],'count_delta':{'A':0,'M':1,'D':0,'R':0},'all_other_files_literal':146903,'native_acceptance':None,'maintenance_retargeted':False})
state['current_source_factory'].update({'status':'CURRENT101_CORRECTED_FACTORY_AND_EXACT200_ROOT_RENDERED','factory':{'bytes':54192,'sha256':'402cf12f0b37931961d072818781f5dcb02cccf6ec9fe19fe895dc625deb2a31','git_blob':'710f99da0e7a0f3aceed354bf1a3a99c1b2f5e16'},'bundle':packets['corrected-factory-delivery']['value']['whole'],'bundle_delivery':packets['corrected-factory-delivery']['identity'],'independent_review':packets['factory-independent-handoff']['value']['DECISION'],'Exact200_successor':packets['source51-exact200-index']['identity'],'Exact200_Root_render':packets['exact200-delivery']['identity'],'current_multi_origin_insertion':I['direct']['native-origin-Root-selection']['identity'],'current_multi_origin_compatibility':I['direct']['native-origin-prepare-compatibility']['identity'],'CI_activation':None})
state['complete_native_inventory']={'status':'PASS_COMPLETE_ACTUAL_SOURCE101_INVENTORY','review':I['direct']['canonical-inventory2-review']['identity'],'custody':I['direct']['canonical-inventory2-handoff']['identity'],'files':146904,'directories':39798,'conditions':3983221,'lossless_recovery':index['encoded_inventory'],'failed_run_preserved':I['direct']['collector-failure']['identity']}
state['measured_historical_origins']={'status':'SELECTED_AND_ACTUAL_PREPARE_AND_CORE_INVERSE_PASSED','Root_selection':I['direct']['native-origin-Root-selection']['identity'],'Root_review':I['direct']['native-origin-Root-review']['identity'],'independent_review':I['direct']['insertion-independent']['identity'],'current_tuple_review':I['direct']['native-origin-Root-tuples']['identity'],'compatibility':I['direct']['native-origin-prepare-compatibility']['identity'],'paths':7992,'qualified_origins':9043,'commits':274,'batches':18,'whole_roles':46,'map_before_unchanged':True,'source101_fixed':True,'format_selection':None,'full39_acceptance':None,'native_acceptance':None,'archive_recovery':delivery['identity']}
state['later350'].update({'closed_edges':350,'remaining_edges':0,'resume':packets['history350-resume']['identity'],'flat_whole_index':packets['history350-whole-index']['identity'],'version_index':packets['history350-version-index']['identity'],'complete_version_rows':3932,'typed_contents':3535,'intermediate_versions':87,'intermediate_typed_candidates':58,'qualification':'Complete350 chronology and explicit registry/version coverage are closed. Actual absence/deduplication and physical placement of unique intermediate content are still being completed against the complete source101 inventory.'})
state['native11'].update({'status':'ACTIVE_EARLY_COMPILATION_PASSED_PREFIX_IN_PROGRESS','activation_actual':I['direct']['combined-actual']['identity'],'run_id':53252483967,'CI':'03e98322b4f59948a3aaa30f498e6580261dbefb','last_observed_jobs':I['current']['native11_jobs'],'native_acceptance':None})
state['fresh14']={'status':'ACTIVE_STRICT_NATIVE_EXECUTION_PENDING','CI':I['current']['CI'],'Root_binding':I['direct']['fresh14-Root']['identity'],'Root_review':I['direct']['fresh14-Root-review']['identity'],'actual':I['direct']['fresh14-ci-actual']['identity'],'independent_actual_review':packets['fresh14-final-independent-decision']['identity'],'prior_failure':I['direct']['fresh13-failure-closure']['identity'],'cases':36,'closure_modules':356,'same_object_replay_required':True,'native_acceptance':None}
state['origin36'].update({'actual_cases':'PASS_36_NATIVE_CI_CASES','run_id':53252642069,'archive_recovery':delivery['identity']})
state['origin_source100']['actual_Python_Git_cases']={'status':'PASS36_COMPLETE_NATIVE_CI','run_id':53252642069,'archive':18447925347}
state['canonical_origin_interface'].update({'operative_table_derived':True,'actual_case_execution_pending':False,'final39_source_profile_integration_pending':True,'measured_origin_driver':'Completed native derivation, complete current inventory and independently reviewed actual optional-input compatibility. Final control composition and actual190+12/final39 execution remain separate.'})
state['ownership']={'root':'Current inspection caller composition, exact source102 native delta, recoverable checkpoint and eventual normal main publication. Current101 maintenance selection remains fixed.','intake':'Complete fixed103 chronology, unique350/103 intermediate-content placement against complete101 inventory, then latest-main catch-up; no duplicate migration.','recovery':'Optional origin selector and full control amender; complete inventory and selected prepare compatibility are finished.','union':'Five-dependent current51/Exact200/optional-origin postproposal transformer and independent reviews.'}
state['remaining_acceptance']=['Finish exact350/103 intermediate unique-content placement and current-main catch-up.','Finish optional control/inspection/postproposal composition; execute actual190 plus separate12 cases and all39 maintenance commands.','Complete strict current Lean compilation, same-object official kernel replay and axiom audits, including the prospective one-token correction.','Independently review the actual final tree and all preservation/reference/reproduction/registry checks.','Publish the completed reorganization normally to main and inspect the actual published tree.']
state['acceptance'].update({'published_to_main':False,'published_main_inspected':False})
state['coordination_update_pending']=True
state['failures_retained']['checkpoint77_assembly']='The initial local assembly stopped before remote mutation because two independent-review index schemas omit per-record delivery labels. Root then obtained and hashed all16 corresponding complete Git blobs, recorded those readbacks, and required exact membership in that explicit evidence set. No mathematical, native or preservation requirement was relaxed.'
state['checkpoint_counts']={'prior_records':len(old['records']),'records':len(index['records']),'new_roles':len(post),'new_whole_files':len(new),'parts_only':len(index['parts_only']),'index_bytes':len(iraw.encode())}
(OUT/'STATE.json').write_text(dump(state));(OUT/'new_files.json').write_text(dump(new));(OUT/'post_records.json').write_text(dump(post))
summary={'index':pin(iraw),'state':pin(dump(state)),'counts':state['checkpoint_counts'],'new_whole_bytes':sum(v['bytes'] for v in new.values()),'current_CI':state['current_CI'],'maintenance_source':state['maintenance_source_selection'],'prospective_physical102':state['prospective_physical102']['commit']}
(OUT/'summary.json').write_text(dump(summary));print(dump(summary),end='')
