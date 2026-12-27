"""Attach the full independent Cap148 source review without subject execution."""
from common import *
p = BASE/'phase40_sources_repairca075_cap_peer'
report = text(p/'review.json'); binding = text(p/'LOCAL_BINDING.json'); mp = text(p/'COMPLETE_PEER_MAP.json')
require(identity(report)['sha256'] == '250d79db3e408aa39499a72c4c06366aba0074a463628f2b0ce6d8fc59c20d03' and len(report.encode()) == 10313, 'Complete Cap148 report')
require(identity(binding)['sha256'] == '992083faeee634090bba51cb824cdef325e656833db886804055f54b6ee98ef0', 'Complete peer binding')
require(identity(mp)['sha256'] == '85b21749e950ab331767319fc06353beff8a8d4f1b2b978d80b42a3fc22d2537', 'Complete peer map')
r = json.loads(report)
require(r['current_source']['sha256'] == identity(REPAIR)['sha256'] and r['validation']['count'] == 148 and r['validation']['all_pass'] is True and not r['validation']['metadata_or_source_corrections_requested'], 'Complete independent repair PASS')
for row in json.loads(binding)['rows']:
    require(identity((p/row['path']).read_bytes()) == {'bytes':row['bytes'],'sha256':row['sha256'],'git_blob':row['git_blob_computed']}, 'Exact peer path: '+row['path'])
for name,value in json.loads(mp)['files'].items():
    require(text(p/name) == value, 'Full peer text: '+name)
require(text(p/'retained_inputs/adopted_peers/original_ca075_env463.json') == text(REPAIR_DIR/'author_packet/adopted_peers/original_ca075_env463.json'), 'Whole prior Env463 literal')
put('preparation/repair_peer_binding.json', {
 'schema':'p196-native633-cap148-source-peer-attachment/v1',
 'report_relative':'phase40_sources_repairca075_cap_peer/review.json',
 'binding_relative':'phase40_sources_repairca075_cap_peer/LOCAL_BINDING.json',
 'report':identity(report),'binding':identity(binding),'complete_map':identity(mp),'checks':148,
 'full_report_read':True,'full_prior_env463_adopted':True,'subject':identity(REPAIR),
 'source_native_status':'UNCOMPILED','all_current_files_exact':True})
put('preparation/adopted_source_peer/COMPLETE_PEER_MAP.json',mp)
put('preparation/adopted_source_peer/LOCAL_BINDING.json',binding)
print('Cap148 complete source peer attached; all current texts and binding exact.')
