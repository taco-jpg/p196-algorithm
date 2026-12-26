"""Derive a static author script from the executed predecessor's author script."""
from common import *
source=text(OLD/'preparation/build_controls.py')
mapping={
 'p196_native630_prefix_ports_remaining':'p196_native631_two_zero_following_remaining',
 'p196_native630_original629_copy294':'p196_native631_original630_copy300',
 'P196_Original629_52011750824.zip':'P196_Original630_52016707711.zip',
 'ci/ffba-prefix-ports-repair630-20261223':'ci/ffba-two-zero-following-repair631-20261223',
 '.github/workflows/ffba-prefix-ports-native630.yml':'.github/workflows/ffba-two-zero-following-native631.yml',
 'native631':'native632','native630':'native631',
 'original630':'original631','Original630':'Original631','ORIGINAL630':'ORIGINAL631',
 'original629':'original630','Original629':'Original630','ORIGINAL629':'ORIGINAL630',
 'copy630':'copy631','copy629':'copy630','core635':'core636','core629':'core635',
 'selected300':'selected301','Selected300':'Selected301','SELECTED300':'SELECTED301',
 'selected294':'selected300','Selected294':'Selected294NEW','SELECTED294':'SELECTED300',
 'accepted300':'accepted301','accepted294':'accepted300',
 'inherited63':'inherited64','inherited62':'inherited63','actual_base63':'actual_base64',
 'all300_and18':'all301_and17','all294_and24':'all300_and18','all294':'all300','all300':'all301',
 'FIXED18':'FIXED17','Fixed18':'Fixed17','fixed18':'fixed17','Exact18':'Exact17','exact18':'exact17',
 'Exact24':'Exact18','exact24':'exact18','Incomplete24':'Incomplete18','Incomplete18':'Incomplete17',
 'PASS_24':'PASS_18','PASS_18':'PASS_17','run24':'run18','run18':'run17','Run24':'Run18',
 'targets and103':'targets and88','targets and88':'targets and84',
 'two-zero-following':'two-late-zero','prefix-ports':'two-zero-following',
 'TwoZeroFollowing':'TwoLateZero','10c4':'7c7989','10C4':'7C7989','fb88':'a0aa',
 'target_01_prior_cap287':'target_01_prior_cap343',
 'target_01_repair_root':'target_01_repair_cap',
 "REPAIR_DIR/'adopted_peers/original_fb88_cap287.json'":"REPAIR_DIR/'author_packet/adopted_peers/original_a0aa_cap343.json'",
 "CANDIDATE['root_gate']":"CANDIDATE['root_static_report']",
 'list(range(630,636))':'[636]',
 "OLD_PLAN['targets'][6:]":"OLD_PLAN['targets'][1:]",
 "OLD_PLAN['targets'][7:]":"OLD_PLAN['targets'][2:]",
 'PAIRS[:-6]':'PAIRS[:-1]',
 'old8_to24':'old3_to18','old8-24':'old3-18','old630 target7':'old631 target2',
 'old630 targets8-24':'old631 targets3-18','old630 target8-24':'old631 target3-18',
 'old630 targets8-24':'old631 targets3-18','Old630 targets8-24':'Old631 targets3-18',
 'old630 target7 followed by literal old630 targets8-24':'old631 target2 followed by literal old631 targets3-18',
 'old294':'old300','prior62':'prior63','actual63':'actual64','Actual63':'Actual64',
 'tree:63':'tree:64','these63':'these64','only631':'only632',
 'No inferred628 or preexisting631':'No inferred628 or preexisting632',
 '201cafe284ae494134ee989684db698511fb2222b4bdcb1e1690255255d103f5':'b550479107d80765357218e7fa2a7727dd43a459b79376fd18673efd53361ed9',
 '4f63fe36':'0a5fcaf3',
}
source=literal_map(source,mapping)
source=integer_map(source,{635:636,629:635,294:300,300:301,24:18,18:17,103:88,88:84,600:602,601:603,588:600,2871:2847,1655:1699,63:64,64:65,62:63,189866654:202850250,17937296310:17939186893})
source=source.replace('Selected294NEW','Selected300')
# Narrative and embedded-count fields are corrected explicitly after simultaneous ID migration.
corrections={
 'complete300 accepted':'complete301 accepted',
 'Exactly300 accepted635 tuples: all old294 plus the six accepted original630 prefix results.':'Exactly301 accepted636 tuples: all old300 plus the one accepted original631 prefix result.',
 'Exactly300 accepted636 tuples: all old300 plus the six accepted original631 prefix results.':'Exactly301 accepted636 tuples: all old300 plus the one accepted original631 prefix result.',
 'Each of18 new targets once: repaired old631 target2 then literal old3-18.':'Each of17 new targets once: repaired old631 target2 then literal old3-18.',
 'Copy only600 accepted':'Copy only602 accepted',
 'Stage exact300 accepted':'Stage exact301 accepted',
 'and88 audits.':'and84 audits.',
 'Rehash300 inputs,18 sources':'Rehash301 inputs,17 sources',
 'receipt,600 files':'receipt,602 files',
 'Metadata-only18/88/300/current635/original630':'Metadata-only17/84/301/current636/original631',
 'Metadata-only18/88/300/current635/original631':'Metadata-only17/84/301/current636/original631',
 'All six newly accepted prefix objects':'The one newly accepted prefix object',
 'are restored as inputs without replay.':'is restored as an input without replay.',
 'Inactive18-target,88-audit continuation with300 exact accepted635 inputs.':'Inactive17-target,84-audit continuation with301 exact accepted636 inputs.',
 'Inactive18-target,88-audit continuation with300 exact accepted636 inputs.':'Inactive17-target,84-audit continuation with301 exact accepted636 inputs.',
 'three scoped clear insertions in the observed failed proof body':'two direct cancellation/simplification replacements in the observed failed proof body',
 'one-exact-empty':'one-exact-empty',
 "'600 accepted source/object files'":"'602 accepted source/object files'",
 "'source_byte_identity_frozen'":"'source_byte_identity_frozen'",
}
for before,after in corrections.items(): source=source.replace(before,after)
# These explicit field names were embedded in strings, not numeric Python constants.
source=source.replace('expected_total_after_one_new631_workflow','expected_total_after_one_new632_workflow')
source=source.replace('current635_tuple_identity_verified','current636_tuple_identity_verified').replace('current635_publication','current636_publication')
source=source.replace('Actual fixed base63','Actual fixed base64')
source=source.replace('plus the six accepted','plus the one accepted').replace('prefix results. Runtime ZIP','prefix result. Runtime ZIP')
source=source.replace('Only first source changes to7c7989:','Only first source changes to7c7989:')
source=source.replace('metadata-only executed630 delta','metadata-only executed631 delta')
source=source.replace('targets3-17','targets3-18').replace('old3-17','old3-18')
source=source.replace("'full_code_path_findings':18","'full_code_path_findings':24")
source=source.replace('Exactly300 accepted635 tuples','Exactly301 accepted636 tuples')
source=source.replace('Each of18 new targets','Each of17 new targets')
source=source.replace('Rehash300 inputs,17 sources','Rehash301 inputs,17 sources')
source=source.replace('plus executed630','plus executed631').replace('including executed630','including executed631')
source=source.replace('tree:65 workflows','tree:64 workflows')
source=source.replace('# Native631 TwoLateZero','# Native632 TwoLateZero')
source=source.replace('Inactive18-target,84-audit continuation with300 exact accepted635 inputs.','Inactive17-target,84-audit continuation with301 exact accepted636 inputs.')
source=source.replace('Actual base63 is bound','Actual base64 is bound')
source=source.replace("'exact294':'exact300'","'exact300':'exact301'").replace("'Run18':'Run18'","'Run18':'Run17'")
source=source.replace('Metadata-only18/84/301/current635/original631','Metadata-only17/84/301/current636/original631')
source=source.replace('root_authority/executed630_candidate_binding.json','root_authority/executed631_candidate_binding.json')
put('preparation/build_controls.py',source)
print('Static control-author script derived; no subject file executed.')
