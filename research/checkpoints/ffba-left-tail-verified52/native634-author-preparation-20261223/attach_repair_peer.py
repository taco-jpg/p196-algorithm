"""Attach the complete independent Cap89 source peer without execution."""
from common import *
p = BASE / 'phase42_preimages_repair926395_cap_peer'
report = text(p/'review.json'); binding = text(p/'LOCAL_BINDING.json'); mp = text(p/'COMPLETE_PEER_MAP.json')
require(identity(report)['sha256'] == '0920547b2059b9d1b322e442255e7c3874c3f15f0121cf6fa4bf65638365b8d2' and len(report.encode()) == 7362, 'Complete Cap89 report')
require(identity(binding)['sha256'] == 'be3d89fa6f8d87ce466aa0cbe60d0a970f708f6d1ffbf3e90e68881da4c08c9d', 'Complete peer binding')
require(identity(mp)['sha256'] == 'd8cfe568db04867c11cadffdc59721d9530879513a80d59d4ebefbc7d653e77a', 'Complete peer map')
r = json.loads(report)
require(r['subject']['sha256'] == identity(REPAIR)['sha256'] and r['validation']['independent_checks'] == 89
        and r['validation']['failed'] == 0 and not r['source_corrections'] and not r['open_source_objections'], 'Complete independent repair PASS')
for row in json.loads(binding)['files']:
    require(identity((p/row['path']).read_bytes()) == {'bytes':row['bytes'],'sha256':row['sha256'],'git_blob':row['git_blob_computed']}, 'Exact peer path: '+row['path'])
for name,value in json.loads(mp)['files'].items():
    require(text(p/name) == value, 'Full peer text: '+name)
prior = text(REPAIR_DIR/'author_packet/adopted_peers/original_pair_cap318.json')
require(identity(prior)['sha256'] == r['prior_review_adoption']['report']['sha256'], 'Whole prior Cap318 literal')
put('preparation/repair_peer_binding.json', {
 'schema':'p196-native634-cap89-source-peer-attachment/v1',
 'report_relative':'phase42_preimages_repair926395_cap_peer/review.json',
 'binding_relative':'phase42_preimages_repair926395_cap_peer/LOCAL_BINDING.json',
 'report':identity(report),'binding':identity(binding),'complete_map':identity(mp),'checks':89,
 'full_report_read':True,'full_prior_cap318_adopted':True,'subject':identity(REPAIR),
 'source_native_status':'UNCOMPILED','all_current_files_exact':True})
put('preparation/adopted_source_peer/COMPLETE_PEER_MAP.json',mp)
put('preparation/adopted_source_peer/LOCAL_BINDING.json',binding)
print('Cap89 complete source peer attached; all current texts and binding exact.')
