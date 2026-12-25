from pathlib import Path
import copy, hashlib, json, re

B=Path('/workspace/scratch/2fda1e9ac317')
R=B/'restored_after_native05/root_checkpoint24'
OLD=B/'restored_after_native05/root_checkpoint23'
H=lambda b:hashlib.sha256(b).hexdigest()
J=lambda p:json.loads(Path(p).read_bytes())
write=lambda p,x:Path(p).write_text(json.dumps(x,indent=2,sort_keys=True)+'\n')
registry=J(R/'ACCEPTED_PAIR_REGISTRY.json');assert registry['count']==283
a14=J(R/'CLOSING14_ROOT_ACCEPTANCE.json');a18=J(R/'HOSTED18_ROOT_ACCEPTANCE.json')
accepted={a14['accepted']['module']}|{x['module'] for x in a18['accepted']}
assert len(accepted)==7
catalog=J(OLD/'PENDING_SYMBOLIC_SOURCES.json')
catalog['checkpoint_version']=24;catalog['current_accepted']=a18['global_after']
catalog['historical_full_catalog']='history/checkpoint23/PENDING_SYMBOLIC_SOURCES.json'
catalog['accepted_in_checkpoint24']=sorted(accepted)
for key,inputs in [('remaining_closing',261),('remaining_symbolic',270)]:
    group=catalog[key]
    group['targets']=[t for t in group['targets'] if t['module'] not in accepted]
    group['own_inputs']=inputs
    group['endpoint_count']=sum(len(t['endpoints']) for t in group['targets'])
    group['activation']='CLOSING15_TERMINAL_FAILED_ONE_COMPLETE_AWAITING_ROOT_BINDING' if key=='remaining_closing' else 'HOSTED19_PREPARATION_NOT_ACTIVATED'
for group,module,sha,blob,review_blob,review_sha,path in [
    ('remaining_closing','P196.NeutralNineCap.EightBulkClosingFiveCorridor','302b3177ff29ca16a8be1badd81c4b69c0540690db2c2724eb67bf203e543595','e23e6fbbcc86a817cc0a2ea7f8bcca677735be95','f4120a76dc2fd0bd8805521a598023dde0e542fe','21882583868893cb721bc7b8915669c2b05c29f775105e1eae000fe2f58138d7',R/'EightBulkClosingFiveCorridor_explicit_carries.lean'),
    ('remaining_symbolic','P196.NeutralNineCap.EightBulkSeventeenRefinedPredecessors','2c5fc22b12bd19eb9175f8047c019b53b7edd3099c8851e24775b3ae81b0f999','199f0d4838aa1f5e04d8baee33e2efadc7b7cfea','28e726fb0d79d108ef00ef1669d48c78962d75f1','51889ceda5da79ebf6726cf4706a85e55191b3831bb5bdff624c644d02cef277',R/'EightBulkSeventeenRefinedPredecessors_unused_binders.lean')]:
    t=next(x for x in catalog[group]['targets'] if x['module']==module)
    previous=copy.deepcopy(t);t.setdefault('source_history',[]).append(previous)
    assert H(path.read_bytes())==sha
    t['source_sha256']=sha;t['status']='STRICT_PENDING';t['source_review']={'blob':review_blob,'sha256':review_sha,'status':'SOURCE_REVIEW_PASS_STRICT_PENDING'}
    t['provenance']={'source_blob':blob,'source_bytes':path.stat().st_size,'verification_status':'STRICT_PENDING'}
assert len(catalog['remaining_closing']['targets'])==7 and catalog['remaining_closing']['endpoint_count']==21
assert len(catalog['remaining_symbolic']['targets'])==15 and catalog['remaining_symbolic']['endpoint_count']==43
queue=J(B/'orbit_route/outside_queue24/OUTSIDE_REVIEWED_QUEUE_PROPOSAL.json')
outside=copy.deepcopy(queue['all_sources'])
def add_source(path,blob,review_path=None,review_blob=None,expected_sha=None):
    path=Path(path);raw=path.read_bytes();text=raw.decode();sha=H(raw)
    if expected_sha:assert sha==expected_sha
    git=hashlib.sha1(('blob '+str(len(raw))+'\0').encode()+raw).hexdigest();assert git==blob
    namespace=re.search(r'^namespace (NeutralNineCap\.[A-Za-z0-9_]+)\s*$',text,re.M).group(1)
    endpoints=[n if n.startswith('NeutralNineCap.') else namespace+'.'+n for n in re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',text,re.M)]
    entry={'module':'P196.'+namespace,'source_blob':blob,'source_sha256':sha,'source_path':str(path),'source_bytes':len(raw),'imports':re.findall(r'^import ([A-Za-z0-9_.]+)\s*$',text,re.M),'endpoints':endpoints,'classification':'new_mathematical_result','status':'SOURCE_ONLY_REVIEW_PENDING' if review_path is None else 'SOURCE_REVIEWED_STRICT_PENDING'}
    if review_path:
        rp=Path(review_path);rr=rp.read_bytes();assert hashlib.sha1(('blob '+str(len(rr))+'\0').encode()+rr).hexdigest()==review_blob
        entry.update(review_path=str(rp),review_blob=review_blob,review_sha256=H(rr),review_bytes=len(rr))
    assert entry['module'] not in {x['module'] for x in outside}
    outside.append(entry)
add_source(R/'EightBulkTwoNinesTwoElevenCorridor.lean','321c0a94de327cb00b8fac20d22e8209e507e2d1',B/'construction/reviews/TWO_NINES_TWO_ELEVEN_CORRIDOR_SOURCE_REVIEW.json','f16d0ee43a2934f9c8ac6b4824155f325289c438','8ed58ad325471cfd4a785fc57e4ec9232f33c80c2f785444ec4a3409892c226b')
add_source(B/'cap_analysis/source_drafts/EightBulkThirteenTenZeroThree_draft01.lean','0ccac8e752c62f6b49fd1bd081869c1fc87c2ebb',B/'construction/reviews/THIRTEEN_TEN_ZERO_THREE_SOURCE_REVIEW.json','911b5512b027a64e06c22689cb7b6e83b5d64530','501e3e52aa60fbf6e5a9b2b1915849d98da2e11aa2c58f40d4f0bf3c643dbe7a')
add_source(B/'construction/source_drafts/EightBulkActualInterfaceSplice_draft02.lean','1c2467308753e9bfb71046cf21d9cd5947cb7ddd',B/'cap_analysis/reviews/ACTUAL_INTERFACE_SPLICE_SOURCE_REVIEW.json','923e40a278dbdfaf00733cf7a0f917a690f51fd0','b21283bb09a872bf10ea07489632f291816d94504a2fa1df57354b22d14980ce')
add_source(B/'construction/source_drafts/EightBulkFixedPeriodWidth_draft02.lean','34cd3234be9830f5e6a902d82171f48dd5ff6022')
assert len(outside)==26 and len({x['module'] for x in outside})==26
assert not {x['module'] for x in outside}&{x['module'] for x in registry['pairs']}
catalog['remaining_closing']['targets'][0]['status']='THREE_STAGES_PASS_AWAITING_SEPARATE_ROOT_ACCEPTANCE'
catalog['outside_these_batches']=outside
catalog['outside_queue_basis']={'blob':'6492e86c8d02f8d3dbda52fb90f045d1beb870da','sha256':'45fc9bc0b3a8de93b4a33e55c6ec6bc28bbeb83e96ee3990751a0f6e241ea805','new_four_sources_added_separately':True,'no_gate_invocation_for_outside_sources':True}
write(R/'PENDING_SYMBOLIC_SOURCES.json',catalog)
current=J(OLD/'CURRENT_CHECKPOINT.json')
current.update(checkpoint_version=24,status='VERIFIED_SEVEN_ADDITIONAL_MODULES_CLOSING15_TERMINAL_UNRESOLVED',prior_checkpoint_commit='62ff7c8357cfc32390dac7e743a35d751884b043',prior_checkpoint_tree='afa59de5eca6a22c7a243c7e08819330b2c410d7',history='history/checkpoint23/CURRENT_CHECKPOINT.json',current_accepted=a18['global_after'])
current['accepted_pair_registry']={'path':'ACCEPTED_PAIR_REGISTRY.json','count':283,'sha256':H((R/'ACCEPTED_PAIR_REGISTRY.json').read_bytes())}
current['active_proof_processes_at_snapshot']=[]
current['new_acceptance_since_checkpoint23']={'closing14':{'root_blob':'4b642ff9d80433d89c4e4bb0b101b5b7644fed38','root_sha256':'1fe89e60c95b5b913546a0a1ab1ee3efe16cb300d1e5671ac9ba613c02fe96aa','new_modules':1,'new_endpoints':3,'original_batch_status':'failed'},'hosted18':{'root_blob':'db17d2619276b55dee210dbe9fd6a664e10efba0','root_sha256':'3e619d7bd93ca8342b3e83bdc4aed99ec8e34575dd241fdcabe4a5158cd8b8e3','new_modules':6,'new_endpoints':13,'original_batch_status':'failed','recovered_report_commit':'1f9e9952749b149b896653e2d0d5f0b1066cdb51'}}
current['next_batches']={'closing15':{'status':'TERMINAL_FAILED_ONE_COMPLETE_AWAITING_ROOT_BINDING','controls_blob':'623d8c94fb5cacba7dd6e4c1665330027993c078','review_blob':'f476e27a7f744edb4be6b4027f5f71eb32608107','inputs':261,'targets':7,'endpoints':21},'hosted19':{'status':'PREPARATION_NOT_ACTIVATED','inputs':270,'targets':15,'endpoints':43,'sole_source_repair':'2c5fc22b12bd19eb9175f8047c019b53b7edd3099c8851e24775b3ae81b0f999'},'outside':{'status':'26_SOURCE_ONLY_CANDIDATES_NO_ACTIVATION','reviewed_base_dag_blob':'6492e86c8d02f8d3dbda52fb90f045d1beb870da'}}
current['native_closing14']=a14;current['hosted18']=a18
current['native_closing15']={'status':'TERMINAL_FAILED_ONE_COMPLETE_AWAITING_ROOT_BINDING','intent_blob':'5e7339c3baf217167d3d3f80fd38bbb9404dc20c','completed_target':'P196.NeutralNineCap.EightBulkClosingFiveCorridor','complete_endpoints':3,'failed_target':'P196.NeutralNineCap.EightBulkTenClosingProfile','failed_source_sha256':'b45b3da4410f7ca84e1d4886fe5f99ff87f7c3390739578dae730d8d8c6a386a','failed_compile_exit_code':-9,'failed_log_sha256':'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855','cause':'UNKNOWN','wall_timeout':False,'blocked_targets':5,'relaunch_allowed':False}
current['next_batches']['closing16']={'status':'PREPARATION_NOT_ACTIVATED_PENDING_NEW_SOURCE_REVIEW_AND_CLOSING15_ACCEPTANCE','inputs_after_acceptance':262,'remaining_targets':6,'remaining_endpoints':18}
current['sixfive_source_revision']['latest_status']='STRICT_ACCEPTED_IN_CLOSING14'
current['library_recovery']['increment23']=J(B/'library_checkpoints/CHECKPOINT23_INCREMENT_LIBRARY_RECEIPT.json')
current['library_recovery']['hosted18_exact']=J(B/'library_checkpoints/HOSTED18_EXACT_ARTIFACT_LIBRARY_RECEIPT.json')
current['library_recovery']['increment24_status']='TO_BE_SAVED_AFTER_PUBLICATION_WITH_CLOSING14_FULL_INCREMENT'
current['library_recovery']['additional_retirements']=[x.name for x in (B/'library_checkpoints').glob('HOSTED18*RETIREMENT.json')]
write(R/'CURRENT_CHECKPOINT.json',current)
readme='''# P196 continuation — checkpoint24

P196 remains unresolved. This checkpoint adds seven accepted Lean modules 和16 audited endpoint symbols. The cumulative record has119 post-v13 modules,290 endpoint symbols, 和283 immutable source/object pairs. Module 和 endpoint counts include consumers 和 corollaries; they are not counts of independent mathematical ideas.

## New mathematical constraints

Every statement retains the original eight-cell periodic-band right-cap frames, arbitrary finite cap rows, 和 a positive304*k return.

- A returned full root cannot end in[6,5,1,4].
- If a returned full root ends in[9,0,1,1,4], its preceding coefficient is forced to17. This eliminates all other immediate predecessors under the complete original return hypothesis.
- The17 branch forces an actual phase5 suffix[D,11,11,11,6]. The coefficient 和 carry of its displayed prefix are restricted to(5,0),(7,1),(8,0),(9,1),(10,0),(14,1).
- The matched-prefix family copies(word0,n)++[a,b,9,0,1,1,4] is excluded for every n,a,b under the same original return hypothesis. This is a restriction on that specified family; it does not exclude every arbitrary cap.

The exact statements, source/object hashes, 和 axiom maps are in [CLOSING14_ROOT_ACCEPTANCE.json](root24/CLOSING14_ROOT_ACCEPTANCE.json) 和 [HOSTED18_ROOT_ACCEPTANCE.json](root24/HOSTED18_ROOT_ACCEPTANCE.json). [ACCEPTED_PAIR_REGISTRY.json](ACCEPTED_PAIR_REGISTRY.json) retains every previous276 pair 和 adds exactly seven.

## Verification 和 preserved failures

All seven accepted modules passed strict Lean4.19 compilation, official replay of their identical compiled objects, 和 imported endpoint axiom auditing. Every audited axiom set is contained in propext,Classical.choice,Quot.sound. No accepted proof was recompiled or replayed as part of the continuation.

Closing14 accepted SixFive, then failed on seven tail-expression rewrites in FiveCorridor. The repaired source explicitly exposes the same actual prefix carries. Closing15 completed that first target through all three stages, then TenClosingProfile exited with signal9 和 an empty log. Its cause remains UNKNOWN; the five later targets were blocked. That new complete prefix awaits separate terminal binding 和 is not included in this checkpoint's accepted counts. Hosted18 completed six targets, then failed on two unused private binder names in SeventeenRefinedPredecessors;14 later targets were blocked. Its exact two-name repair is reviewed 和 remains strict-pending for Hosted19. Neither failed original batch is relabeled successful.

The original Hosted18 report push failed because its full131,653,816-byte increment exceeded GitHub's file limit. The [recovered report](https://github.com/taco-jpg/p196-algorithm/tree/1f9e9952749b149b896653e2d0d5f0b1066cdb51/reports/research/TwoFdaNativeSymbolicHosted18/51694970209_1) preserves100 unchanged report files 和 the complete increment in16 lossless gzip chunks. Its restoration script checks every chunk 和 the original complete JSON hash. Recovery performed no proof execution.

## Continuing Lean sources

[PENDING_SYMBOLIC_SOURCES.json](PENDING_SYMBOLIC_SOURCES.json) records the seven current closing targets,15 remaining hosted targets, 和26 separate source candidates with exact versions 和 review status. They are not counted as accepted results.

The reviewed two-nine predecessor2/11 source carries the same physical rows through the first crop, forcing phase8[7,14,14,10] 和 phase9[12,10,6] with prefix carry0. The13,10,1,4 route has a reviewed exclusion of one high-carry predecessor 和 an extra-zero restriction. The interface-splice source retains both exterior guards, the actual crop, 和 the modular closing edge. Its fixed-period width consumer is still a draft under review; it gives no period-independent bound or P196 verdict.

## Recovery 和 scope

The original Hosted18 Actions artifact is saved in Library with SHA72b09bc7e30324ec9852bf5e05e11a01bd8726a9f38e0d56763602abefb645ec. Library restoration uses base18v18,Recovery19v3,Increment22v0,Increment23v0, the exact Hosted18 artifact, 和 Increment24 after its save receipt. Closing14's full63,294,393-byte original increment is preserved; its public20-record subset is explicitly not a replacement for the full evidence.

Only already-saved redundant caches were retired, with receipts; accepted readonly sources/objects 和 unsaved raw evidence were retained. Width7 remains CLOSED UNKNOWN with retry0; the old19,456-case census, closed M8 attempt, 和 native2315 remain unchanged. No result here establishes decimal196 entry, excludes all arbitrary caps, or resolves P196.
'''
(R/'README.md').write_text(readme)
prefix='research/checkpoints/2fda-native-symbolic/'
entries=[]
def add(path,local,known=None):
    local=Path(local);data=local.read_bytes();git=hashlib.sha1(('blob '+str(len(data))+'\0').encode()+data).hexdigest()
    if known:assert git==known,(str(local),git,known)
    entries.append({'path':path,'local_path':str(local),'bytes':len(data),'sha256':H(data),'sha':git,'existing_blob':known is not None})
oldpub=J(OLD/'CHECKPOINT23_PUBLICATION.json');oldentries={x['path']:x for x in oldpub['entries']}
for name in ('CURRENT_CHECKPOINT.json','PENDING_SYMBOLIC_SOURCES.json','ACCEPTED_PAIR_REGISTRY.json','README.md'):
    add(prefix+name,R/name)
    add(prefix+'history/checkpoint23/'+name,OLD/name,oldentries[prefix+name]['sha'])
add(prefix+'history/checkpoint23/CHECKPOINT23_PUBLICATION.json',OLD/'CHECKPOINT23_PUBLICATION.json')
for p in sorted(R.iterdir()):
    if p.is_file() and p.name not in {'PUBLISH_INPUTS.json','CHECKPOINT24_PUBLICATION.json'}:add(prefix+'root24/'+p.name,p)
for source in outside:
    add(prefix+'pending_sources/'+source['module'].replace('.','/')+'.lean',source['source_path'],source['source_blob'])
    if source.get('review_path'):add(prefix+'pending_reviews/'+source['module'].replace('.','_')+'.json',source['review_path'],source.get('review_blob'))
for name,directory in [('closing14',B/'recovered_after_checkpoint16/orbit_closing14_terminal'),('closing15',B/'recovered_after_checkpoint16/root_closing15')]:
    for p in sorted(directory.glob('*.json')):
        if p.stat().st_size<1000000:add(prefix+'evidence24/'+name+'/'+p.name,p)
for p in sorted((B/'recovered_after_checkpoint16/hosted18_terminal').glob('*.json')):
    if p.stat().st_size<1000000:add(prefix+'evidence24/hosted18/'+p.name,p)
for p in sorted((B/'library_checkpoints').glob('HOSTED18*.json')):add(prefix+'evidence24/library/'+p.name,p)
for name,blob in [('CLOSING15_CONTROLS_REVIEW.json','f476e27a7f744edb4be6b4027f5f71eb32608107'),('HOSTED18_SECONDARY_TERMINAL_BINDING.json','a8837854757dc57d402e44c499f3349cfdfe7f59'),('CLOSING14_SECONDARY_TERMINAL_BINDING.json','225b93aafd97b49f05601cb90359a2abbcc99896')]:add(prefix+'evidence24/'+name,B/'cap_analysis/reviews'/name,blob)
for name,blob in [('CLOSING_FIVE_CORRIDOR_EXPLICIT_CARRIES_SOURCE_REVIEW.json','f4120a76dc2fd0bd8805521a598023dde0e542fe'),('SEVENTEEN_REFINED_UNUSED_BINDERS_SOURCE_REVIEW.json','28e726fb0d79d108ef00ef1669d48c78962d75f1')]:add(prefix+'evidence24/'+name,B/'construction/reviews'/name,blob)
add(prefix+'evidence24/closing15_controls_packet.json',B/'recovered_after_checkpoint16/orbit_closing15/controls_packet.json','623d8c94fb5cacba7dd6e4c1665330027993c078')
add(prefix+'evidence24/outside_queue_proposal.json',B/'orbit_route/outside_queue24/OUTSIDE_REVIEWED_QUEUE_PROPOSAL.json','6492e86c8d02f8d3dbda52fb90f045d1beb870da')
for item in [a14['accepted']]+a18['accepted']:
    for kind,f in item['actual_files'].items():
        ext={'source':'source.lean','object':'object.olean','receipt':'receipt.json'}[kind]
        add(prefix+'accepted24/'+item['module'].replace('.','_')+'/'+ext,f['local_path'],f.get('git_blob',f.get('git_identity')))
assert len({x['path'] for x in entries})==len(entries)
write(R/'PUBLISH_INPUTS.json',entries)
print(json.dumps({'entries':len(entries),'unique_blobs':len({x['sha'] for x in entries}),'known_existing':sum(x['existing_blob'] for x in entries),'outside_sources':len(outside),'accepted':current['current_accepted'],'pending_closing':7,'pending_hosted':15}))
