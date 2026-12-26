"""Attach complete independent Cap95 source review without subject execution."""
from common import *
p=BASE/'two_late_zero_repaira0aa_cap_peer'
report=text(p/'review.json');binding=text(p/'LOCAL_BINDING.json');mp=text(p/'COMPLETE_PEER_MAP.json')
require(identity(report)=={'bytes':8819,'sha256':'21ff70898c015edec123f2d56ff47af97e794a00bbbbe4ee1a26ff19d912388a','git_blob':identity(report)['git_blob']},'Full Cap95 report')
require(identity(binding)['sha256']=='facf4a07afed8eb22ab166cd9dbd254547c6316606f7f3ecfa8e046e68943247','Full binding')
require(identity(mp)['sha256']=='1f32ef7cd9d6f41fcab08c7d395de22435e13cf6f6f96ebbfd9df8472f46301b','Full peer map')
r=json.loads(report);require(r['subject']['sha256']==identity(REPAIR)['sha256'] and r['validation']['independent_checks']==95 and not r['validation']['open_objections'],'Complete repair PASS')
for row in json.loads(binding)['files']:
 require(identity((p/row['path']).read_bytes())=={'bytes':row['bytes'],'sha256':row['sha256'],'git_blob':row['git_blob_computed']},'Exact peer path:'+row['path'])
for name,value in json.loads(mp)['files'].items():
 require(text(p/name)==value,'Complete peer text:'+name)
require(text(p/'adopted_original_cap343.json')==text(REPAIR_DIR/'author_packet/adopted_peers/original_a0aa_cap343.json'),'Full prior343 literal')
put('preparation/repair_peer_binding.json',{'schema':'p196-native632-cap95-source-peer-attachment/v1','report_relative':'two_late_zero_repaira0aa_cap_peer/review.json','binding_relative':'two_late_zero_repaira0aa_cap_peer/LOCAL_BINDING.json','report':identity(report),'binding':identity(binding),'complete_map':identity(mp),'checks':95,'full_report_read':True,'full_prior_cap343_adopted':True,'full_parent_root48_and_exact636_adopted':True,'subject':identity(REPAIR),'source_native_status':'UNCOMPILED','all_current_files_exact':True})
put('preparation/adopted_source_peer/COMPLETE_PEER_MAP.json',mp)
put('preparation/adopted_source_peer/LOCAL_BINDING.json',binding)
print('Cap95 source peer attached; complete current peer paths and texts exact.')
