from common import *
p=BASE/'two_zero_following_repair_root_peer'
report=text(p/'review.json');binding=text(p/'LOCAL_BINDING.json');mp=text(p/'COMPLETE_PEER_MAP.json')
require(identity(report)['sha256']=='d3a998b4460d626bcd2f237e67cbf52f0119a2b938a42c7fcb7e40cc37dd976d','Exact full Root48 report')
require(identity(mp)['sha256']=='5ba15125866f4ec8926014ec2dbb3191ad2ebfde6d9ddf2c11940641a9de6370','Exact complete peer map')
r=json.loads(report);require(r['subject']['sha256']==identity(REPAIR)['sha256'] and r['validation']['independent_checks']==48 and not r['validation']['open_objections'],'Complete repair PASS')
for row in json.loads(binding)['files']:
 require(identity((p/row['path']).read_bytes())=={k:row[k] for k in ['bytes','sha256','git_blob']},'Exact peer path:'+row['path'])
require(text(p/'adopted_original_cap287.json')==text(REPAIR_DIR/'adopted_peers/original_fb88_cap287.json'),'Full prior Cap287 literal')
put('preparation/repair_peer_binding.json',{'schema':'p196-native631-root48-source-peer-attachment/v1','report_relative':'two_zero_following_repair_root_peer/review.json','binding_relative':'two_zero_following_repair_root_peer/LOCAL_BINDING.json','report':identity(report),'binding':identity(binding),'complete_map':identity(mp),'checks':48,'full_report_read':True,'full_prior_cap287_adopted':True,'subject':identity(REPAIR),'source_native_status':'UNCOMPILED','all_seven_current_files_exact':True})
put('preparation/adopted_source_peer/COMPLETE_PEER_MAP.json',mp)
put('preparation/adopted_source_peer/LOCAL_BINDING.json',binding)
print('Root48 source peer attached, seven exact peer files and full original Cap287 bound')
