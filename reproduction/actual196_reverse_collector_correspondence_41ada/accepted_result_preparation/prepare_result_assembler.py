#!/usr/bin/env python3
"""Freeze a reversible metadata-only assembler derivative; no proof calls."""
from pathlib import Path
import ast, hashlib, json

R=Path('/workspace/scratch/41adaf5a294f')
D=R/'collector_reverse_correspondence'; P=D/'result_preparation'
def need(ok,msg):
    if not ok:raise RuntimeError(msg)
def sha(b):return hashlib.sha256(b).hexdigest()
def encoded(x):return (json.dumps(x,indent=2)+'\n').encode()
def put(name,raw):
    p=P/name;p.parent.mkdir(parents=True,exist_ok=True)
    with p.open('xb')as f:f.write(raw)

need(not P.exists(),'Preparation already frozen')
base=(R/'inactive_tail_concrete_witness/result_preparation/assembler.py').read_bytes()
need(sha(base)=='7cb56036edd5101b4f15e7b612e3adff985bf84816a4b5d8bb1f652af842fc51','Exact accepted parent assembler')
paths=sorted(p.relative_to(D).as_posix()for p in (D/'compile_history/ProfileCollectorReverse').rglob('*')if p.is_file())
paths += ['history/attempt_0001_interruption.json','history/source_obstruction_review.json','recovery/attempt2_authorization_and_session.json','recovery/attempt2_preflight_inputs.json']
need(len(paths)==11,'Complete compile and interruption history')
manifest={'schema':'p196-profile-collector-reverse-compile-histories-v1','status':'EXACT_ORIGINAL_HISTORIES_PRESERVED','attempts':[
 {'attempt':'attempt_0001','status':'UNKNOWN_EXECUTOR_DISCONNECTED','terminal_receipt_observed':False,'compiled_object_observed':False,'started_sha256':'9fbf536145c1aa8cf86ec8150850c7a6eac512d38d5d486fe6c4fac433822785','incident_git_blob':'f740df1aea5aa2459c5ac2dca69fc5bb59da96be','outcome_not_relabelled':True},
 {'attempt':'attempt_0002','status':'COMPILER_SUCCESS','source_sha256':'1b820d4a810bfbe939b41f72a18b2f6efc5713ce88b243731efc14070a0fd06c','object_sha256':'053a8804cab5cf9a8d3e3ecc11ead5ebb68b18f62778979a02f77dbc4cff3137','object_bytes':136856,'receipt_sha256':'c19a1c8000ce0080de8d78cc771b62b563b673b96f572417715d31a8cc6a9a0e'}],
 'files':[{'path':p,'sha256':sha((D/p).read_bytes()),'bytes':(D/p).stat().st_size}for p in paths],
 'compiler_calls':0,'official_replays':0,'native_queries':0}
history_raw=encoded(manifest)
t=base.decode();edits=[]
def edit(a,b):
    global t
    need(a!=b and t.count(a)==1,'Unique edit: '+a[:100])
    i=t.index(a);edits.append({'offset':i,'before':a,'after':b});t=t[:i]+b+t[i+len(a):]
def all_edits(a,b):
    global t
    positions=[];i=t.find(a)
    while i>=0:positions.append(i);i=t.find(a,i+len(a))
    need(positions,'Missing global edit')
    for i in reversed(positions):
        edits.append({'offset':i,'before':a,'after':b});t=t[:i]+b+t[i+len(a):]

edit('Preserve actual ProfileWitness acceptance and its original compile history; no proof invocation.','Preserve actual ProfileCollectorReverse acceptance and both original compile histories; no proof invocation.')
edit("D = ROOT/'inactive_tail_concrete_witness'","D = ROOT/'collector_reverse_correspondence'")
for old,new in [
 ('6bc0abd37347fb3e47ba4d080b2bcb999569619cb30881cdc7f37728f489617b','874131bb1c7a5c714cbd9810fb96f32afa987630a94cc46ae01a2289eab6939d'),
 ('fbd0c54602a3953cb35ee8b37779661937598e1615da8f466a2801b34ba89869','07517a53fae8e8e8cc2d69b5c9d7c74f5290d558fac68364d836db30dc0a2807'),
 ('3a6cd81fb9cafc13cf60edf687d01fd9cb65a267','c14a9bd56cf644725d5e1111128a1954805b9fd9'),
 ('5a9a7c60d2e2257ac2b66aeec0b4becfd3be410c3d8ea671dba67a73dd59a116','4c8c15b38e7c1b95de71e206d8efc91339a23af83ec6f447153bcffc3934ffbd'),
 ('28cd3f302bdbbfd6bcbaeea61fc446ff63a0c602c75931f44b7166e115be898f','751728ebee6d1390c2a3a3135751fa6581f0a83a83097c802c9d7f7f6c10c72c'),
 ('0506bc9247996dbee4dd1e3c843a4affb1686cd787644fe678683f6fcabf0a72','79fa3bb21e4fc4e554b96bb7211235b2fdd8e582b93eb4f5570280f57b5d5e9f'),
 ('a762122821dc455d5704ea931cdbdf3d91f6344acb55fd1df39458cde6b6536d',sha(history_raw)),
 ('PROTECTED_COUNT = 730','PROTECTED_COUNT = 816'),
 ("NAMES = ['InactiveTailProfileWitness']","NAMES = ['ProfileCollectorReverse']")]:edit(old,new)
edit("'Exact original single-compile-history manifest'","'Exact original interrupted and successful compile-history manifest'")
edit("==['attempt_0001'],'Original compile attempt'","==['attempt_0001','attempt_0002'],'Original compile attempts'")
edit("==['COMPILER_SUCCESS'],'Original compile state retained'","==['UNKNOWN_EXECUTOR_DISCONNECTED','COMPILER_SUCCESS'],'Original compile states retained'")
edit("(D/'compile_history/InactiveTailProfileWitness').iterdir() if x.is_dir())==['attempt_0001']","(D/'compile_history/ProfileCollectorReverse').iterdir() if x.is_dir())==['attempt_0001','attempt_0002']")
edit("'reproduction/actual196_inactive_profile_witness_41ada/first_compile_packet' and p['module_count']==1 and p['endpoint_count']==9","'reproduction/actual196_reverse_collector_correspondence_41ada/source_packet' and p['module_count']==1 and p['endpoint_count']==4")
edit('PASS_INACTIVE_TAIL_PROFILE_WITNESS_FIRST_REPLAY_SOURCE_REVIEW','PASS_PROFILE_COLLECTOR_REVERSE_FIRST_REPLAY_SOURCE_REVIEW')
edit("p['accepted_import_module_count']==76","p['accepted_import_module_count']==77")
edit("'ProfileWitness replay uses different frozen evidence'","'Reverse collector replay uses different frozen evidence'")
edit('len(closure_union)==77','len(closure_union)==78')
edit("'Exact76 imported module identities'","'Exact77 imported module identities'")
all_edits('accepted_native_witness_assembler.py.txt','accepted_profile_witness_assembler.py.txt')
preparation="""    preparation=Path('/tmp/P196_Profile_Witness_Actual_Compile_And_First_Replay_Source.zip')
    need(sha(preparation)=='da2df5523f2e45eb0b554d3735ee7165402aebc8c70e6ed531022a0b89225003','Original first-gate preparation archive')
    all_files.append(put('history/first_official_preparation.zip.b64',base64.b64encode(preparation.read_bytes())+b'\\n'))"""
replacement="""    for rel in ['history/attempt_0001_interruption.json','history/source_obstruction_review.json','recovery/attempt2_authorization_and_session.json','recovery/attempt2_preflight_inputs.json']:
        all_files.append(put(rel,(D/rel).read_bytes()))
    for rel in ['root_review_first_replay.py','harness/root_compile_boundary_review.json','harness/root_compile_boundary_review.py','compiled_export/independent_source_review.json']:
        all_files.append(put('reviews/'+Path(rel).name,(D/rel).read_bytes()))"""
edit(preparation,replacement)
edit("'independent_freezer_review.json','source_packet_manifest.json','publication_readback.json'","'independent_freezer_review.json','preparation_manifest.json','source_preparation_readback.json','freezer_derivation.json','scope_derivation.json','publication_readback.json'")
edit("    for leaf in ['endpoint_plan.json','import_inventory.json']:\n        all_files.append(put('source_packet/'+leaf,(D/'harness'/leaf).read_bytes()))", """    for leaf in ['endpoint_plan.json','import_inventory.json']:
        all_files.append(put('execution/harness/'+leaf,(D/'harness'/leaf).read_bytes()))
    for path in sorted((D/'source_packet').rglob('*')):
        if path.is_file(): all_files.append(put('source_packet/'+path.relative_to(D/'source_packet').as_posix(),path.read_bytes()))""")
edit("restored=D/'import_recovery/accepted_imports_restoration.json'","restored=ROOT/'inactive_tail_concrete_witness/import_recovery/accepted_imports_restoration.json'")
edit("profile_pin=D/'source_packet/accepted_api/incoming_profile_pin.json'","profile_pin=ROOT/'inactive_tail_concrete_witness/source_packet/accepted_api/incoming_profile_pin.json'")
old_report=next(line for line in t.splitlines()if line.startswith('    report={'))
new_report="""    profile=ROOT/'inactive_tail_concrete_witness/verification.json'
    need(sha(profile)=='b37586a340671fb9ee2326552162bc09349ea8f4411a0e267246d86b026a31ee','Separate accepted ProfileWitness1/9')
    all_files.append(put('inherited/profile_witness_1_9_verification.json',profile.read_bytes()))
    report={
        'schema':'p196-profile-collector-reverse-full-verification-v1','status':'PASS',
        'scope':'The sole new ProfileCollectorReverse module and four endpoints. Canonical groupFromRc and routesFromZ satisfy their two reverse disjunction clauses on allocated nonsingleton domains. The same accepted concrete_profile_witness supplies the original Rc/Z/last/raw and canonical collectors simultaneously with ReverseCollectorRows. All45 finish sources and singleton aliases are preserved. No arbitrary-collector-assignment equivalence or complete numeric-CNF equivalence is claimed.',
        'source_packet_commit':PACKET,'source_packet_subdirectory':p['source_packet_subdirectory'],
        'strict_compile_result_commit':'0ec25d25388989ee2da5048acf2c02b13d8f793a',
        'official_preparation_commit':'e0a05f2b9fdff911d455c7ba3249ffe4ae861618',
        'compile_histories':history_manifest['attempts'],'compile_history_manifest_sha256':HISTORY,'compile_history_zip_sha256':digest(history_zip),
        'module_count':1,'fresh_kernel_replays':1,'fresh_endpoint_audits':4,
        'axiom_free_endpoints':sum(not a for r in rows for a in r['ordered_axiom_audit'].values()),
        'incomplete_modules':0,'accepted_dependency_modules':77,'accepted_dependency_compiles':0,'accepted_dependency_replays':0,
        'source_recompiles_during_official_gate':0,'protected_file_count':PROTECTED_COUNT,'logical_module_count':78,
        'compiler_sha256':p['compiler_sha256'],'checker_sha256':p['checker_sha256'],'plan_sha256':PLAN,'wrapper_sha256':WRAPPER,'helper_sha256':HELPER,
        'independent_execution_review_sha256':sha(G/'independent_replay_review.json'),
        'source_endpoint_plan_sha256':p['source_endpoint_plan_sha256'],'published_endpoint_plan_sha256':p['published_endpoint_plan_sha256'],'import_inventory_sha256':p['import_inventory_sha256'],
        'address_space_limit_bytes':8*1024**3,'timeout_per_step':1200,'allowed_axioms':p['allowed_axioms'],
        'same_concrete_profile_witness_extended':True,'group_reverse_clause_correspondence_proved':True,'route_reverse_clause_correspondence_proved':True,
        'canonical_reverse_rows_proved':True,'all_45_finish_sources_preserved':True,'singleton_aliases_preserved':True,
        'same_Rc_Z_last_raw_witnesses_preserved':True,'canonical_inactive_tail_preserved':True,
        'original_native_closure_rows_preserved':True,'original_four_state_global_safety_preserved':True,
        'arbitrary_collector_assignment_equivalence_claimed':False,'concrete_dimacs_map_claimed':False,'full_native_cnf_equivalence_claimed':False,
        'invariant_existence_asserted':False,'all_time_196_claim':False,'native_queries':0,'arithmetic_trajectories':0,
        'assembly_compiler_calls':0,'assembly_checker_calls':0,'assembly_controls':0,'refs_changed':False,'main_changed':False,
        'modules':rows,'accepted_module_pins':p['accepted_module_pins'],'protected_inputs':protected,
        'inherited_proof_groups':[
            {'name':name,'module_count':mc,'endpoint_count':ec,'verification_sha256':sha(path),'replayed_here':False}
            for name,mc,ec,path in [('AnchoredReachableOrder',3,7,reachable),('AnchoredSuccessorOrder',4,16,inherited),('AnchorPrefixBridge',1,3,bridge),('InactiveTail',1,14,inactive),('InactiveTailNativeWitness',1,5,native),('InactiveTailProfileWitness',1,9,profile)]],
        'separate_uncombined_groups':['IncomingProfile9/62 remains independently bound by its own prior receipt.','All prior groups remain separately accepted imports. This1/4 report adds reverse clauses for the same canonical witnesses and does not identify a concrete DIMACS map.'],
        'saved_table_counts_receipt_sha256':'463033af3da544510209ca7895e4b2af56209543fe255a432f370ecba9fb4689',
        'saved_table_counts_recomputed_here':False,'assembler_sha256':sha(Path(__file__))}
""".rstrip('\n')
edit(old_report,new_report)
all_edits('p196-inactive-tail-profile-witness-','p196-profile-collector-reverse-')
edit("'modules':1,'endpoints':9","'modules':1,'endpoints':4")
edit('P196_InactiveTailProfileWitness_1_Module_9_Endpoints_PASS.zip','P196_ProfileCollectorReverse_1_Module_4_Endpoints_PASS.zip')
preflight="""    ancillary=[D/'root_review_first_replay.py',D/'harness/root_compile_boundary_review.json',D/'harness/root_compile_boundary_review.py',D/'compiled_export/independent_source_review.json',ROOT/'inactive_tail_concrete_witness/import_recovery/accepted_imports_restoration.json',ROOT/'inactive_tail_concrete_witness/source_packet/accepted_api/incoming_profile_pin.json',ROOT/'inactive_tail_concrete_witness/verification.json']
    ancillary += [G/leaf for leaf in ['plan.json','freeze_receipt.json','independent_replay_review.json','run_first_replay.py','replay_owned_module.py','freeze_actual_plan.py','source_scope.py.inc','wrapper_derivation.json','run_first_replay.py.template','independent_freezer_review.json','preparation_manifest.json','source_preparation_readback.json','freezer_derivation.json','scope_derivation.json','publication_readback.json']]
    need(all(path.is_file()for path in ancillary),'Complete retained preparation inputs')
    OUT.mkdir()"""
edit('    OUT.mkdir()',preflight)
ast.parse(t)
inverse=t
for e in reversed(edits):
    i=e['offset'];a=e['before'];b=e['after'];need(inverse[i:i+len(b)]==b,'Inverse boundary');inverse=inverse[:i]+a+inverse[i+len(b):]
need(inverse.encode()==base,'Exact accepted assembler inverse')
P.mkdir()
put('compile_histories_manifest.json',history_raw)
put('accepted_profile_witness_assembler.py.txt',base)
put('assembler.py',t.encode())
derivation={'schema':'p196-profile-collector-reverse-result-assembler-derivation-v1','status':'SOURCE_ONLY_EXACT_INVERSE_PASS','parent_assembler_sha256':sha(base),'assembler_sha256':sha(t.encode()),'edits':edits,'exact_inverse':True,'actual_plan_sha256':'874131bb1c7a5c714cbd9810fb96f32afa987630a94cc46ae01a2289eab6939d','actual_official_receipt_sha256':'4c8c15b38e7c1b95de71e206d8efc91339a23af83ec6f447153bcffc3934ffbd','actual_invocation_sha256':'751728ebee6d1390c2a3a3135751fa6581f0a83a83097c802c9d7f7f6c10c72c','compile_history_manifest_sha256':sha(history_raw),'proof_calls':0,'assembler_executed':False}
put('assembler_derivation.json',encoded(derivation))
print(json.dumps({'status':derivation['status'],'assembler_sha256':sha(t.encode()),'history_sha256':sha(history_raw),'edits':len(edits),'proof_calls':0}))
