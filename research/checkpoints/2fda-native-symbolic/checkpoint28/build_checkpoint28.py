from pathlib import Path
import hashlib,json,re
B=Path('/workspace/scratch/2fda1e9ac317');R=B/'restored_after_native05/root_checkpoint28';P=B/'restored_after_native05/root_checkpoint27'
H=lambda b:hashlib.sha256(b).hexdigest()
def j(p):return json.loads(Path(p).read_bytes())
def write(name,value):
    with (R/name).open('x') as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')
a=j(R/'CONTINUATION02_REMAINDER_ROOT_ACCEPTANCE.json');accepted=a['accepted']
assert a['inventory_after']=={'post_v13_modules':135,'endpoint_symbols':335,'pairs':299}
groups={'closing':{'targets':10,'endpoints':26},'remainder':{'targets':3,'endpoints':9},'corridor':{'targets':15,'endpoints':41},'splice':{'targets':3,'endpoints':13},'twelve_one':{'targets':2,'endpoints':5}}
three={'status':'PREPARING_UNACTIVATED','input_registry':299,'groups':groups,'outputs_in_ram':True,'accepted_inputs':'exact_readonly_copies_with_original_hashes','root_only_activation':True,'accepted_proof_reexecution':False}
two={'status':'REMAINDER_PROCESS_EXIT1_STORAGE_INTERRUPTION_PREFIX_ACCEPTED','completed_modules':9,'completed_endpoints':25,'completed_stages':27,'original_master_status':'strict_gate_running','original_final_manifest_present':False,'unknown_compile_target':'P196.NeutralNineCap.EightBulkTenTenTail','unknown_compile_object_sha256':'cd27985bf089fb5d04dfe1034bde7a3b853143ecb3d85efa15558390c742e3ae','other_groups_status':'NEVER_ACTIVATED_REPLACED_BY_RAM_CONTINUATION03','original_receipts_rewritten':False}
pending=j(P/'PENDING_SYMBOLIC_SOURCES.json');pending['checkpoint_version']=28
pending['current_accepted']={'mathematical_modules':135,'audited_symbols':335,'immutable_pairs':299}
pending['accepted_in_checkpoint28']=[v['module'] for v in accepted]
pending['continuation02']=two;pending['continuation03']=three
pending['remaining_symbolic'].update(status='NINE_MORE_ACCEPTED_THREE_REMAIN',current_remaining_modules=['P196.NeutralNineCap.EightBulkTenTenTail','P196.NeutralNineCap.EightBulkElevenTenTail','P196.NeutralNineCap.EightBulkZeroOneTenFourTail'])
for v in pending['outside_these_batches']:
    if v['module']=='P196.NeutralNineCap.EightBulkThirteenTenNineZero':v.update(status='SOURCE_REVIEWED_STRICT_PENDING',review_blob='16098b5fa5eea738c2bd02a5cf4f67fe208d16cc',review_sha256='da3c389fd648c793f68b2af51ba02518b4ae9e1edf9a7606e46d3c78f7a6e9dc')
new=j(R/'TWELVE_ONE_DRAFT01_PROVENANCE.json')
for v in new['files']:
    pending['outside_these_batches'].append({**v,'status':'SOURCE_REVIEWED_STRICT_PENDING','review_blob':'a0ac541292eb55a2365d1ec5a5424738b8ed8b19','review_sha256':'5607db00ef6f58b9665ef662f337848bf3b0c44b90a02f25967829b99a39ebf0','scheduled_group':'continuation03_twelve_one'})
pending['deduplication_scope']='ROOT_SUFFIX_SCOPE.md; inventories count modules, not independent mathematical ideas.'
pending['draft_fourteen_one']={'status':'ARITHMETIC_SOURCE_DRAFT_UNREVIEWED_PHYSICAL_ADAPTER_INCOMPLETE','path':'EightBulkFourteenOneArithmetic_draft01.lean','sha256':H((R/'EightBulkFourteenOneArithmetic_draft01.lean').read_bytes()),'native_invocations':0}
write('PENDING_SYMBOLIC_SOURCES.json',pending)
current={'schema':'p196.neutral9.checkpoint28.v1','checkpoint':28,'predecessor_checkpoint':{'commit':'4de4b26a6bdd206d6ddc522118afbd69984874cf','tree':'708ceb54b97eaf8d288cf1d908d25d3caef9c7a9'},'accepted':pending['current_accepted'],'root_acceptance':{'blob':'434fd6a6eee51192f75463a3915e1d970b3802cd','sha256':H((R/'CONTINUATION02_REMAINDER_ROOT_ACCEPTANCE.json').read_bytes())},'registry':{'blob':'9f0d7f41cc73418479b4ac1a7aed9ec85126e016','sha256':H((R/'ACCEPTED_PAIR_REGISTRY.json').read_bytes()),'pairs':299},'continuation02':two,'continuation03':three,'new_mathematical_content':'Original full/free root suffix[0,1,1,4] excluded for arbitrary widths and positive304*k whole-clock returns.','alternative_derivations':'ExistingClosingPair already excludes third1/penultimate10. Later root exclusions along TenRootAlphabet are not independent new mathematics. Local intermediate-row APIs retain their exact scope.','source_only_twelve_one':{'modules':2,'endpoints':5,'claim':'Original[x,12,1,4] impliesx16/17/18','review':'SOURCE_REVIEW_PASS_STRICT_PENDING'},'source_only_fourteen_one':pending['draft_fourteen_one'],'latest_required_library':j(B/'library_checkpoints/CHECKPOINT27_LIBRARY_RECEIPT.json'),'original_interruption_library':j(B/'library_checkpoints/CONTINUATION02_REMAINDER_RAW_LIBRARY_RECEIPT.json'),'closed_query_policy':j(P/'CURRENT_CHECKPOINT.json')['closed_query_policy'],'p196_status':'UNRESOLVED','scope':'Original eight-cell positive304*k cap returns. Decimal196 entry and arbitrary-cap exclusion remain unproved.','counts_are_inventory_not_independent_ideas':True}
write('CURRENT_CHECKPOINT.json',current)
readme='''# P196 continuation — checkpoint28

Nine original completed Lean modules are accepted after their strict compilations, official replay of the same objects, imported endpoint axiom audits, two independent evidence bindings 和 root data checks. The recovered prefix contains25 audited endpoint symbols 和27 successful original stages.

The substantive new root exclusion is the full/free suffix[0,1,1,4], at every width 和 every positive304*k whole-clock period in the original eight-cell returning-cap family. The actual phase5 seven-branch obstruction closes the final17-predecessor case. No decimal196 entry or global P196 theorem is claimed.

The scope audit also identified a stronger previously accepted theorem: ClosingPair proves6<=y for a root ending[x,y,10,4]. Root exclusions in the later third1/penultimate10 chain are therefore alternative derivations. The accepted module inventory is135 post-v13 modules,335 audited symbols 和299 immutable source/object pairs; it is not a count of independent discoveries. SeeROOT_SUFFIX_SCOPE.md.

The original remainder process exited1 when shared storage filled during the next compilation receipt write. Its running master, missing final manifest, empty temporary files 和 unaccepted TenTenTail object remain unchanged. No successful compile exit is inferred for that object. The exact raw interruption is saved in Library 和 Git.

The remaining native work is being frozen for RAM storage with exact readonly copies of accepted inputs. Five independent groups contain33 pending modules 和94 endpoint symbols. No accepted proof is scheduled for reexecution. New third12 source narrows[x,12,1,4] to x16/17/18; independent source review passed, strict verification remains pending. The third14 extension is still an unreviewed arithmetic draft with its physical adapter unfinished.

P196 remains unresolved. All prior sources, failures, accepted objects 和 continuation histories remain reachable through checkpoint27.
'''
with (R/'README.md').open('x') as f:f.write(readme)
scope=R/'ROOT_SUFFIX_SCOPE.md';scope.write_text(re.sub(r'(?<![\w-])and(?![\w-])','和',scope.read_text()))
prefix='research/checkpoints/2fda-native-symbolic/';entries=[]
def add(path,local):
    local=Path(local);raw=local.read_bytes();entries.append({'path':path,'local_path':str(local),'bytes':len(raw),'sha256':H(raw),'sha':hashlib.sha1(('blob '+str(len(raw))+'\0').encode()+raw).hexdigest()})
main=['CURRENT_CHECKPOINT.json','PENDING_SYMBOLIC_SOURCES.json','ACCEPTED_PAIR_REGISTRY.json','README.md']
for name in main:add(prefix+name,R/name);add(prefix+'history/checkpoint27/'+name,P/name)
for p in sorted(R.iterdir()):
    if p.is_file() and p.name not in main+['PUBLISH_INPUTS.json']:add(prefix+'checkpoint28/'+p.name,p)
for v in accepted:
    for kind,suffix in [('source','.lean'),('object','.olean'),('receipt','.json')]:add(prefix+'accepted28/'+v['module'].replace('.','_')+'/'+kind+suffix,v['verified_'+kind+'_path'])
extras=[B/'recovered_after_checkpoint16/construction_continuation02/controls_packet.json',B/'recovered_after_checkpoint16/construction_continuation02/REVIEWED_INTAKE.json',B/'cap_analysis/reviews/CONTINUATION02_COMPLETE_CONTROLS_REVIEW.json',B/'cap_analysis/reviews/CONTINUATION02_REMAINDER_SECONDARY_TERMINAL_BINDING.json',Path('/dev/shm/p196_continuation02_interruption/remainder_audit01/PRIMARY_STORAGE_INTERRUPTION_BINDING.json'),Path('/dev/shm/p196_continuation02_interruption/remainder_audit01/ORIGINAL_INTERRUPTION_PORTABLE.json'),Path('/dev/shm/p196_continuation02_interruption/remainder_audit01/PUBLICATION.json'),Path('/dev/shm/p196_continuation02_interruption_raw/ORIGINAL_RAW_PRESERVATION.json'),B/'library_checkpoints/CHECKPOINT27_LIBRARY_RECEIPT.json',B/'library_checkpoints/CONTINUATION02_REMAINDER_RAW_LIBRARY_RECEIPT.json',B/'library_checkpoints/HOSTED18_SAVED_INCREMENT_RAM_RELOCATION.json']
for p in extras:add(prefix+'checkpoint28/evidence/'+p.name,p)
assert len({e['path'] for e in entries})==len(entries)
write('PUBLISH_INPUTS.json',{'base_commit':current['predecessor_checkpoint']['commit'],'base_tree':current['predecessor_checkpoint']['tree'],'branch':'research/2fda-native-symbolic-checkpoint28','entries':entries})
print(json.dumps({'entries':len(entries),'unique_blobs':len({e['sha'] for e in entries}),'accepted':current['accepted']}))
