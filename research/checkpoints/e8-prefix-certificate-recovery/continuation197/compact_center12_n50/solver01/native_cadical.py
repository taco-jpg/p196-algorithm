#!/usr/bin/env python3
"""One separately authorized CaDiCaL attempt on n50/u0, three laps, all mass classes,
with original C240=C0, all241 actual center rows and actual C25[0]=6.
Inputs bind the qualified original generation artifact. A fresh Root grant is required.
Preparation never runs this file. There is no encoder, solver retry, installer,
provider build or Lean invocation. A validated SAT result is only a candidate.
"""
from pathlib import Path
from datetime import datetime, timezone
import argparse
import hashlib
import json
import os
import re
import resource
import signal
import stat
import subprocess
import sys
import time
import traceback

FIXED = json.loads(r'''{"attempt_id":"n50-u0-three-lap-center12-head6-cadical-original01","n":50,"u":0,"laps":3,"variables":310572,"clauses":1068431,"literals":2848933,"input_pins":{"cnf":{"git_blob":"e3ec2ba6807f5b05827671a3fa8dc3ada318023c","bytes":22570292,"sha256":"fd1f17deed8363e528e17b4f24fc9b0df0d72888a2e026e118269f9995a3f0a6"},"preparation":{"git_blob":"f75af74e969fc31f94a0252323922e8a49eeaf67","bytes":1520583,"sha256":"083309ae92615fd60659bd64851582f85f2dc1c06add9535525e5c967cf2933d"},"encoder":{"git_blob":"0e653f50eb7e9c2a54a4d266c0a5d2a8d2bc9595","bytes":5541,"sha256":"efd2f039a8b6c600fb7d91664d21f202c18219357b1a0a8e88122a1e562a0c0e"},"original_map":{"git_blob":"3ee40d62abf8e3d1b5e01994ea5ea78869a9e0a8","bytes":2659,"sha256":"6bc40f61db41ec159217fa1cb78380d3ae7cafc590039c7601badeffd8fce263"},"encoder_base":{"git_blob":"142f72f5136450cf9b83c9b158374949b106e5fa","bytes":3928,"sha256":"77f6ee9917887d0b68711f5cea2e77354350b68ebe2dbbc466a4ba9e32879bfe"},"encoder_inverse":{"git_blob":"e2ea82c6d068e4710f77866941e112f4a1ee2559","bytes":6747,"sha256":"a1688131aae75aef1b4ac4f9d1ecca85b7162575efecc4214a80102b5bd29307"},"ports":{"git_blob":"f11a3e71e70cce35020e5bf55aada6f1f578d31a","bytes":642,"sha256":"e13558b33243d7a64eed2a4f145e4d471aceb2d70da85d3598e3626e1450d6b4"},"renderer":{"git_blob":"7f5ae37c9dea01d90ec4e05fcf0135bae6483a78","bytes":5085,"sha256":"8c8a1b3b2d8597fa88a9f988442c409c8903e64eb34a6e86f6df179359ba8762"},"input_readback":{"git_blob":"f90375425ab0cf59e89cfed996465f6f6132f3e7","bytes":2767,"sha256":"6dbde2057f33ba70732421f8e546d2044ed2c95320c0afa5f1d65b890f548116"},"generation_result":{"git_blob":"719d737542e230fbb31cca786ec4d525fe34f655","bytes":3360,"sha256":"f23e6d9e0882855a7cee2aff9ecca674126cd0f9ce4142926a1ab23bbd2c6cf8"},"cnf_custody":{"git_blob":"83a00af7a4be88c0b69e9d958adda5070828d106","bytes":6612,"sha256":"1ee78ce742b0aead4258697611a423be44fc09817baf64ab975e2866b7c209e2"}},"input_names":{"cnf":"instance.cnf","preparation":"PREPARATION.json","encoder":"encoder_center12_head6.js","original_map":"original_compact_map.js","encoder_base":"encoder_original.js","encoder_inverse":"ENCODER_INVERSE.json","ports":"PORTS.json","renderer":"render_candidate.js","input_readback":"INPUT_READBACK.json","generation_result":"GENERATION_RESULT.json","cnf_custody":"CNF_CUSTODY.json"},"initialHalf":[[2,3,4,5,6],[7,8,9,10,11],[12,13,14,15,16],[17,18,19,20,21],[22,23,24,25,26],[27,28,29,30,31],[32,33,34,35,36],[37,38,39,40,41],[42,43,44,45,46],[47,48,49,50,51],[52,53,54,55,56],[57,58,59,60,61],[62,63,64,65,66],[67,68,69,70,71],[72,73,74,75,76],[77,78,79,80,81],[82,83,84,85,86],[87,88,89,90,91],[92,93,94,95,96],[97,98,99,100,101],[102,103,104,105,106],[107,108,109,110,111],[112,113,114,115,116],[117,118,119,120,121],[122,123,124,125,126]],"ports":[[1,1,8],[1,1,0],[0,0,6],[1,1,0],[0,0,0],[0,0,0],[0,1,5],[1,1,0],[0,0,1],[0,0,0],[0,1,0],[1,0,0],[0,0,3],[1,0,0],[0,1,1],[0,0,0],[1,1,8],[1,1,0],[0,0,5],[0,0,0],[1,1,3],[0,0,0],[1,1,7],[1,1,0],[1,1,5],[0,0,0],[1,1,6],[0,1,0],[1,0,0],[0,1,0],[1,1,2],[1,0,0],[0,1,8],[1,1,0],[0,0,5],[1,0,0],[0,1,3],[1,1,0],[0,0,4],[1,1,0],[0,0,2],[0,0,0],[0,0,7],[0,1,0],[1,0,4],[1,0,0],[0,1,4],[1,1,0],[0,0,7],[0,1,0],[1,0,5],[1,0,0],[0,1,3],[0,1,0],[1,0,1],[0,0,0],[0,1,4],[0,0,0],[1,1,8],[0,1,0],[1,1,2],[1,0,0],[0,1,2],[0,0,0],[1,1,6],[0,0,0],[1,1,9],[1,1,0],[1,0,4],[0,1,0],[1,0,7],[1,1,0],[1,0,8],[1,1,0],[1,0,5],[0,1,0],[1,0,2],[1,0,0],[0,0,1],[0,0,0]],"ports_pin":{"git_blob":"f11a3e71e70cce35020e5bf55aada6f1f578d31a","bytes":642,"sha256":"e13558b33243d7a64eed2a4f145e4d471aceb2d70da85d3598e3626e1450d6b4"},"solver":{"artifact_id":17786433755,"original_run_id":51633588102,"manifest":{"git_blob":"fe59cc889495bd7c2e6adbab6080b03d8fcdf431","bytes":1755326,"sha256":"7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"},"manifest_row":{"path":"runtime/toolchain/bin/cadical","kind":"regular_file","mode":493,"bytes":1405384,"sha256":"3c7d860b0492309be6ebb54d60e68841a06d2cf92e833ef033d13aa666e1a80c"},"authority":"Root fully fetched and verified manifest; no binary/version call in this lane"},"limits":{"cpus":1,"as_bytes":8589934592,"cpu_seconds":4800,"wall_seconds":5100},"lean_consumer":{"git_blob":"18f617062bf4b5ad52d143fd994a8631e40e5c27","bytes":4793,"sha256":"2e7ba6175a0e4f255748428bc616de081b3c2f0a8685182057db3011d3c0ed07"},"selected_mass_filters":[],"prior_consumed_attempts":{"n24_one_lap":"3bdb0454c8531ee72317dd0102cc8b5040ea53b5","n16_three_lap_mass02":"7493e0c59a68d02ac734e5277d3e4e5fc0545271","n24_JS_memory256":"5b8bd4cd192aae98b23ef0ca156c49f442f7f240","n24_three_lap_allmass":"289ea4e436f8dddee9fe3410486cf41a27fab67c","n48_generation01_unknown":"3f70b57052cce66c71af57af6faa0ff9b6764a3f","n48_time25_head6_native":"e3880be159df3115fbf6b504295b9a0abcca8779","n48_time25head8_time45head9_native":"015dcd2c3e850d468b125ecc7494cb9d9ce07b9b","n64_six_return":"615c960339f6d8e38a780abdd88850808df0df92","n64_exact_head":"beaf9386789c91e187323219b67298970870463b"},"preparation_artifact":{"status":"QUALIFIED_ORIGINAL_N50_CENTER12_HEAD6_PREPARATION01_ARTIFACT","repository":"taco-jpg/p196-algorithm","generation_attempt_id":"n50-u0-three-lap-center12-head6-inputs-original01","run_id":52898408854,"head_sha":"511607772d3f99070edc881172868a85814dcd1e","artifact_id":18302477495,"artifact_name":"p196-root197-n50-center12-head6-preparation01-52898408854-attempt-1","archive_pin":{"bytes":46841510,"sha256":"32b29218cbb7db0371587d44bc951f0bc89cc6bd3192dc097499ea36f4355ddb"},"exact_members":{"instance.cnf":{"member":"p196-n50-center12-generated01/outputs/instance.cnf","pin":{"git_blob":"e3ec2ba6807f5b05827671a3fa8dc3ada318023c","bytes":22570292,"sha256":"fd1f17deed8363e528e17b4f24fc9b0df0d72888a2e026e118269f9995a3f0a6"}},"PREPARATION.json":{"member":"p196-n50-center12-generated01/outputs/PREPARATION.json","pin":{"git_blob":"f75af74e969fc31f94a0252323922e8a49eeaf67","bytes":1520583,"sha256":"083309ae92615fd60659bd64851582f85f2dc1c06add9535525e5c967cf2933d"}},"encoder_center12_head6.js":{"member":"p196-n50-center12-generated01/inputs/encoder_center12_head6.js","pin":{"git_blob":"0e653f50eb7e9c2a54a4d266c0a5d2a8d2bc9595","bytes":5541,"sha256":"efd2f039a8b6c600fb7d91664d21f202c18219357b1a0a8e88122a1e562a0c0e"}},"original_compact_map.js":{"member":"p196-n50-center12-generated01/inputs/original_compact_map.js","pin":{"git_blob":"3ee40d62abf8e3d1b5e01994ea5ea78869a9e0a8","bytes":2659,"sha256":"6bc40f61db41ec159217fa1cb78380d3ae7cafc590039c7601badeffd8fce263"}},"encoder_original.js":{"member":"p196-n50-center12-generated01/inputs/encoder_original.js","pin":{"git_blob":"142f72f5136450cf9b83c9b158374949b106e5fa","bytes":3928,"sha256":"77f6ee9917887d0b68711f5cea2e77354350b68ebe2dbbc466a4ba9e32879bfe"}},"ENCODER_INVERSE.json":{"member":"p196-n50-center12-generated01/inputs/ENCODER_INVERSE.json","pin":{"git_blob":"e2ea82c6d068e4710f77866941e112f4a1ee2559","bytes":6747,"sha256":"a1688131aae75aef1b4ac4f9d1ecca85b7162575efecc4214a80102b5bd29307"}},"PORTS.json":{"member":"p196-n50-center12-generated01/inputs/PORTS.json","pin":{"git_blob":"f11a3e71e70cce35020e5bf55aada6f1f578d31a","bytes":642,"sha256":"e13558b33243d7a64eed2a4f145e4d471aceb2d70da85d3598e3626e1450d6b4"}},"render_candidate.js":{"member":"p196-n50-center12-generated01/inputs/render_candidate.js","pin":{"git_blob":"7f5ae37c9dea01d90ec4e05fcf0135bae6483a78","bytes":5085,"sha256":"8c8a1b3b2d8597fa88a9f988442c409c8903e64eb34a6e86f6df179359ba8762"}},"INPUT_READBACK.json":{"member":"p196-n50-center12-generated01/outputs/INPUT_READBACK.json","pin":{"git_blob":"f90375425ab0cf59e89cfed996465f6f6132f3e7","bytes":2767,"sha256":"6dbde2057f33ba70732421f8e546d2044ed2c95320c0afa5f1d65b890f548116"}},"GENERATION_RESULT.json":{"member":"p196-n50-center12-generated01/outputs/RESULT.json","pin":{"git_blob":"719d737542e230fbb31cca786ec4d525fe34f655","bytes":3360,"sha256":"f23e6d9e0882855a7cee2aff9ecca674126cd0f9ce4142926a1ab23bbd2c6cf8"}},"CNF_CUSTODY.json":{"member":"p196-n50-center12-generated01/outputs/CNF_CUSTODY.json","pin":{"git_blob":"83a00af7a4be88c0b69e9d958adda5070828d106","bytes":6612,"sha256":"1ee78ce742b0aead4258697611a423be44fc09817baf64ab975e2866b7c209e2"}}},"maximum_archive_bytes":268435456,"maximum_extracted_bytes":268435456,"maximum_member_count":1024,"original_intake":{"git_blob":"3c56acbe087518fb067d09bb57d735fdd58803c6","bytes":37938,"sha256":"de72bd88a234cdfa006716c814ec20ff5696d0e0d3b9e0ba7335a2aad33a62b4"}},"preparation_metadata_source":{"pin":{"git_blob":"f75af74e969fc31f94a0252323922e8a49eeaf67","bytes":1520583,"sha256":"083309ae92615fd60659bd64851582f85f2dc1c06add9535525e5c967cf2933d"},"signed_lap_arrays":"generated_instance.lapHalves","signed_state_arrays":"generated_instance.stateRows","clause_histogram":"generated_instance.clause_length_histogram","original_prefix":"generated_instance.centerApplication.originalPrefix","middle_bindings":"generated_instance.middle_bindings","head_binding":"generated_instance.head_binding","application_clauses":"generated_instance.application_clauses","emitted_application_clause_counts":"generated_instance.emitted_application_clause_counts","no_regeneration":true},"positive_filters":[{"state_time":25,"coefficient_index":0,"value":6}],"selected_filters":["actual middle rows at every time0..240 follow exact12-phase center; all mass classes","actual C25[0]=6"],"original_prefix":{"variables":310572,"clauses":1066736,"nodes":310446},"application_clauses":[[-122],[-123],[124],[-125],[-126],[-122],[-123],[124],[-125],[-126],[-575],[-588],[590],[-592],[1857],[-1866],[-1868],[1870],[-3969],[-3972],[3977],[3982],[3985],[-3969],[-3972],[3977],[3982],[3985],[5292],[-5295],[5300],[-5305],[5308],[5292],[-5295],[5300],[-5305],[5308],[5749],[-5762],[5764],[-5766],[-7023],[-7032],[-7034],[-7036],[-9137],[9140],[-9145],[9150],[9153],[-9137],[9140],[-9145],[9150],[9153],[-10460],[10463],[-10468],[-10473],[10476],[-10460],[10463],[-10468],[-10473],[10476],[-10917],[10930],[-10932],[-10934],[-12191],[-12200],[12202],[-12204],[-14298],[14301],[-14306],[-14311],[14314],[-14298],[14301],[-14306],[-14311],[14314],[-15617],[-15620],[15625],[-15630],[15633],[-15617],[-15620],[15625],[-15630],[15633],[-16074],[-16087],[16089],[-16091],[17356],[-17365],[-17367],[17369],[-19469],[-19472],[19477],[19482],[19485],[-19469],[-19472],[19477],[19482],[19485],[20784],[-20787],[20792],[-20797],[20800],[20784],[-20787],[20792],[-20797],[20800],[21249],[-21262],[21264],[-21266],[-22531],[-22540],[-22542],[-22544],[-24645],[24648],[-24653],[24658],[24661],[-24645],[24648],[-24653],[24658],[24661],[-25960],[25963],[-25968],[-25973],[25976],[-25960],[25963],[-25968],[-25973],[25976],[-26425],[26438],[-26440],[-26442],[-27699],[-27708],[27710],[-27712],[-29822],[29825],[-29830],[-29835],[29838],[-29822],[29825],[-29830],[-29835],[29838],[-31145],[-31148],[31153],[-31158],[31161],[-31145],[-31148],[31153],[-31158],[31161],[-31610],[-31623],[31625],[-31627],[32884],[-32893],[-32895],[32897],[-35004],[-35007],[35012],[35017],[35020],[-35004],[-35007],[35012],[35017],[35020],[36319],[-36322],[36327],[-36332],[36335],[36319],[-36322],[36327],[-36332],[36335],[36784],[-36797],[36799],[-36801],[-38058],[-38067],[-38069],[-38071],[-40177],[40180],[-40185],[40190],[40193],[-40177],[40180],[-40185],[40190],[40193],[-41500],[41503],[-41508],[-41513],[41516],[-41500],[41503],[-41508],[-41513],[41516],[-41957],[41970],[-41972],[-41974],[-43239],[-43248],[43250],[-43252],[-45353],[45356],[-45361],[-45366],[45369],[-45353],[45356],[-45361],[-45366],[45369],[-46676],[-46679],[46684],[-46689],[46692],[-46676],[-46679],[46684],[-46689],[46692],[-47133],[-47146],[47148],[-47150],[48415],[-48424],[-48426],[48428],[-50524],[-50527],[50532],[50537],[50540],[-50524],[-50527],[50532],[50537],[50540],[51847],[-51850],[51855],[-51860],[51863],[51847],[-51850],[51855],[-51860],[51863],[52304],[-52317],[52319],[-52321],[-53578],[-53587],[-53589],[-53591],[-55693],[55696],[-55701],[55706],[55709],[-55693],[55696],[-55701],[55706],[55709],[-57008],[57011],[-57016],[-57021],[57024],[-57008],[57011],[-57016],[-57021],[57024],[-57473],[57486],[-57488],[-57490],[-58755],[-58764],[58766],[-58768],[-60864],[60867],[-60872],[-60877],[60880],[-60864],[60867],[-60872],[-60877],[60880],[-62187],[-62190],[62195],[-62200],[62203],[-62187],[-62190],[62195],[-62200],[62203],[-62644],[-62657],[62659],[-62661],[63918],[-63927],[-63929],[63931],[-66040],[-66043],[66048],[66053],[66056],[-66040],[-66043],[66048],[66053],[66056],[67363],[-67366],[67371],[-67376],[67379],[67363],[-67366],[67371],[-67376],[67379],[67820],[-67833],[67835],[-67837],[-69094],[-69103],[-69105],[-69107],[-71215],[71218],[-71223],[71228],[71231],[-71215],[71218],[-71223],[71228],[71231],[-72530],[72533],[-72538],[-72543],[72546],[-72530],[72533],[-72538],[-72543],[72546],[-72987],[73000],[-73002],[-73004],[-74261],[-74270],[74272],[-74274],[-76376],[76379],[-76384],[-76389],[76392],[-76376],[76379],[-76384],[-76389],[76392],[-77691],[-77694],[77699],[-77704],[77707],[-77691],[-77694],[77699],[-77704],[77707],[-78156],[-78169],[78171],[-78173],[79438],[-79447],[-79449],[79451],[-81549],[-81552],[81557],[81562],[81565],[-81549],[-81552],[81557],[81562],[81565],[82864],[-82867],[82872],[-82877],[82880],[82864],[-82867],[82872],[-82877],[82880],[83329],[-83342],[83344],[-83346],[-84603],[-84612],[-84614],[-84616],[-86725],[86728],[-86733],[86738],[86741],[-86725],[86728],[-86733],[86738],[86741],[-88048],[88051],[-88056],[-88061],[88064],[-88048],[88051],[-88056],[-88061],[88064],[-88513],[88526],[-88528],[-88530],[-89787],[-89796],[89798],[-89800],[-91910],[91913],[-91918],[-91923],[91926],[-91910],[91913],[-91918],[-91923],[91926],[-93233],[-93236],[93241],[-93246],[93249],[-93233],[-93236],[93241],[-93246],[93249],[-93698],[-93711],[93713],[-93715],[94980],[-94989],[-94991],[94993],[-97102],[-97105],[97110],[97115],[97118],[-97102],[-97105],[97110],[97115],[97118],[98417],[-98420],[98425],[-98430],[98433],[98417],[-98420],[98425],[-98430],[98433],[98882],[-98895],[98897],[-98899],[-100164],[-100173],[-100175],[-100177],[-102277],[102280],[-102285],[102290],[102293],[-102277],[102280],[-102285],[102290],[102293],[-103592],[103595],[-103600],[-103605],[103608],[-103592],[103595],[-103600],[-103605],[103608],[-104057],[104070],[-104072],[-104074],[-105339],[-105348],[105350],[-105352],[-107451],[107454],[-107459],[-107464],[107467],[-107451],[107454],[-107459],[-107464],[107467],[-108774],[-108777],[108782],[-108787],[108790],[-108774],[-108777],[108782],[-108787],[108790],[-109231],[-109244],[109246],[-109248],[110505],[-110514],[-110516],[110518],[-112619],[-112622],[112627],[112632],[112635],[-112619],[-112622],[112627],[112632],[112635],[113942],[-113945],[113950],[-113955],[113958],[113942],[-113945],[113950],[-113955],[113958],[114399],[-114412],[114414],[-114416],[-115673],[-115682],[-115684],[-115686],[-117780],[117783],[-117788],[117793],[117796],[-117780],[117783],[-117788],[117793],[117796],[-119099],[119102],[-119107],[-119112],[119115],[-119099],[119102],[-119107],[-119112],[119115],[-119556],[119569],[-119571],[-119573],[-120838],[-120847],[120849],[-120851],[-122951],[122954],[-122959],[-122964],[122967],[-122951],[122954],[-122959],[-122964],[122967],[-124266],[-124269],[124274],[-124279],[124282],[-124266],[-124269],[124274],[-124279],[124282],[-124731],[-124744],[124746],[-124748],[126013],[-126022],[-126024],[126026],[-128127],[-128130],[128135],[128140],[128143],[-128127],[-128130],[128135],[128140],[128143],[129442],[-129445],[129450],[-129455],[129458],[129442],[-129445],[129450],[-129455],[129458],[129907],[-129920],[129922],[-129924],[-131181],[-131190],[-131192],[-131194],[-133304],[133307],[-133312],[133317],[133320],[-133304],[133307],[-133312],[133317],[133320],[-134627],[134630],[-134635],[-134640],[134643],[-134627],[134630],[-134635],[-134640],[134643],[-135092],[135105],[-135107],[-135109],[-136366],[-136375],[136377],[-136379],[-138486],[138489],[-138494],[-138499],[138502],[-138486],[138489],[-138494],[-138499],[138502],[-139801],[-139804],[139809],[-139814],[139817],[-139801],[-139804],[139809],[-139814],[139817],[-140266],[-140279],[140281],[-140283],[141540],[-141549],[-141551],[141553],[-143659],[-143662],[143667],[143672],[143675],[-143659],[-143662],[143667],[143672],[143675],[144982],[-144985],[144990],[-144995],[144998],[144982],[-144985],[144990],[-144995],[144998],[145439],[-145452],[145454],[-145456],[-146721],[-146730],[-146732],[-146734],[-148835],[148838],[-148843],[148848],[148851],[-148835],[148838],[-148843],[148848],[148851],[-150158],[150161],[-150166],[-150171],[150174],[-150158],[150161],[-150166],[-150171],[150174],[-150615],[150628],[-150630],[-150632],[-151897],[-151906],[151908],[-151910],[-154006],[154009],[-154014],[-154019],[154022],[-154006],[154009],[-154014],[-154019],[154022],[-155329],[-155332],[155337],[-155342],[155345],[-155329],[-155332],[155337],[-155342],[155345],[-155786],[-155799],[155801],[-155803],[157060],[-157069],[-157071],[157073],[-159175],[-159178],[159183],[159188],[159191],[-159175],[-159178],[159183],[159188],[159191],[160490],[-160493],[160498],[-160503],[160506],[160490],[-160493],[160498],[-160503],[160506],[160955],[-160968],[160970],[-160972],[-162237],[-162246],[-162248],[-162250],[-164346],[164349],[-164354],[164359],[164362],[-164346],[164349],[-164354],[164359],[164362],[-165669],[165672],[-165677],[-165682],[165685],[-165669],[165672],[-165677],[-165682],[165685],[-166126],[166139],[-166141],[-166143],[-167400],[-167409],[167411],[-167413],[-169522],[169525],[-169530],[-169535],[169538],[-169522],[169525],[-169530],[-169535],[169538],[-170845],[-170848],[170853],[-170858],[170861],[-170845],[-170848],[170853],[-170858],[170861],[-171302],[-171315],[171317],[-171319],[172576],[-172585],[-172587],[172589],[-174697],[-174700],[174705],[174710],[174713],[-174697],[-174700],[174705],[174710],[174713],[176012],[-176015],[176020],[-176025],[176028],[176012],[-176015],[176020],[-176025],[176028],[176469],[-176482],[176484],[-176486],[-177743],[-177752],[-177754],[-177756],[-179858],[179861],[-179866],[179871],[179874],[-179858],[179861],[-179866],[179871],[179874],[-181173],[181176],[-181181],[-181186],[181189],[-181173],[181176],[-181181],[-181186],[181189],[-181638],[181651],[-181653],[-181655],[-182920],[-182929],[182931],[-182933],[-185031],[185034],[-185039],[-185044],[185047],[-185031],[185034],[-185039],[-185044],[185047],[-186346],[-186349],[186354],[-186359],[186362],[-186346],[-186349],[186354],[-186359],[186362],[-186811],[-186824],[186826],[-186828],[188085],[-188094],[-188096],[188098],[-190207],[-190210],[190215],[190220],[190223],[-190207],[-190210],[190215],[190220],[190223],[191530],[-191533],[191538],[-191543],[191546],[191530],[-191533],[191538],[-191543],[191546],[191995],[-192008],[192010],[-192012],[-193269],[-193278],[-193280],[-193282],[-195392],[195395],[-195400],[195405],[195408],[-195392],[195395],[-195400],[195405],[195408],[-196715],[196718],[-196723],[-196728],[196731],[-196715],[196718],[-196723],[-196728],[196731],[-197180],[197193],[-197195],[-197197],[-198462],[-198471],[198473],[-198475],[-200584],[200587],[-200592],[-200597],[200600],[-200584],[200587],[-200592],[-200597],[200600],[-201899],[-201902],[201907],[-201912],[201915],[-201899],[-201902],[201907],[-201912],[201915],[-202364],[-202377],[202379],[-202381],[203646],[-203655],[-203657],[203659],[-205759],[-205762],[205767],[205772],[205775],[-205759],[-205762],[205767],[205772],[205775],[207074],[-207077],[207082],[-207087],[207090],[207074],[-207077],[207082],[-207087],[207090],[207539],[-207552],[207554],[-207556],[-208821],[-208830],[-208832],[-208834],[-210933],[210936],[-210941],[210946],[210949],[-210933],[210936],[-210941],[210946],[210949],[-212256],[212259],[-212264],[-212269],[212272],[-212256],[212259],[-212264],[-212269],[212272],[-212713],[212726],[-212728],[-212730],[-213987],[-213996],[213998],[-214000],[-216101],[216104],[-216109],[-216114],[216117],[-216101],[216104],[-216109],[-216114],[216117],[-217424],[-217427],[217432],[-217437],[217440],[-217424],[-217427],[217432],[-217437],[217440],[-217881],[-217894],[217896],[-217898],[219155],[-219164],[-219166],[219168],[-221262],[-221265],[221270],[221275],[221278],[-221262],[-221265],[221270],[221275],[221278],[222581],[-222584],[222589],[-222594],[222597],[222581],[-222584],[222589],[-222594],[222597],[223038],[-223051],[223053],[-223055],[-224320],[-224329],[-224331],[-224333],[-226433],[226436],[-226441],[226446],[226449],[-226433],[226436],[-226441],[226446],[226449],[-227748],[227751],[-227756],[-227761],[227764],[-227748],[227751],[-227756],[-227761],[227764],[-228213],[228226],[-228228],[-228230],[-229495],[-229504],[229506],[-229508],[-231609],[231612],[-231617],[-231622],[231625],[-231609],[231612],[-231617],[-231622],[231625],[-232924],[-232927],[232932],[-232937],[232940],[-232924],[-232927],[232932],[-232937],[232940],[-233389],[-233402],[233404],[-233406],[234663],[-234672],[-234674],[234676],[-236786],[-236789],[236794],[236799],[236802],[-236786],[-236789],[236794],[236799],[236802],[238109],[-238112],[238117],[-238122],[238125],[238109],[-238112],[238117],[-238122],[238125],[238574],[-238587],[238589],[-238591],[-239848],[-239857],[-239859],[-239861],[-241968],[241971],[-241976],[241981],[241984],[-241968],[241971],[-241976],[241981],[241984],[-243283],[243286],[-243291],[-243296],[243299],[-243283],[243286],[-243291],[-243296],[243299],[-243748],[243761],[-243763],[-243765],[-245022],[-245031],[245033],[-245035],[-247141],[247144],[-247149],[-247154],[247157],[-247141],[247144],[-247149],[-247154],[247157],[-248464],[-248467],[248472],[-248477],[248480],[-248464],[-248467],[248472],[-248477],[248480],[-248921],[-248934],[248936],[-248938],[250203],[-250212],[-250214],[250216],[-252317],[-252320],[252325],[252330],[252333],[-252317],[-252320],[252325],[252330],[252333],[253640],[-253643],[253648],[-253653],[253656],[253640],[-253643],[253648],[-253653],[253656],[254097],[-254110],[254112],[-254114],[-255379],[-255388],[-255390],[-255392],[-257488],[257491],[-257496],[257501],[257504],[-257488],[257491],[-257496],[257501],[257504],[-258811],[258814],[-258819],[-258824],[258827],[-258811],[258814],[-258819],[-258824],[258827],[-259268],[259281],[-259283],[-259285],[-260542],[-260551],[260553],[-260555],[-262657],[262660],[-262665],[-262670],[262673],[-262657],[262660],[-262665],[-262670],[262673],[-263972],[-263975],[263980],[-263985],[263988],[-263972],[-263975],[263980],[-263985],[263988],[-264437],[-264450],[264452],[-264454],[265719],[-265728],[-265730],[265732],[-267828],[-267831],[267836],[267841],[267844],[-267828],[-267831],[267836],[267841],[267844],[269151],[-269154],[269159],[-269164],[269167],[269151],[-269154],[269159],[-269164],[269167],[269608],[-269621],[269623],[-269625],[-270882],[-270891],[-270893],[-270895],[-273004],[273007],[-273012],[273017],[273020],[-273004],[273007],[-273012],[273017],[273020],[-274327],[274330],[-274335],[-274340],[274343],[-274327],[274330],[-274335],[-274340],[274343],[-274784],[274797],[-274799],[-274801],[-276058],[-276067],[276069],[-276071],[-278179],[278182],[-278187],[-278192],[278195],[-278179],[278182],[-278187],[-278192],[278195],[-279494],[-279497],[279502],[-279507],[279510],[-279494],[-279497],[279502],[-279507],[279510],[-279951],[-279964],[279966],[-279968],[281225],[-281234],[-281236],[281238],[-283340],[-283343],[283348],[283353],[283356],[-283340],[-283343],[283348],[283353],[283356],[284655],[-284658],[284663],[-284668],[284671],[284655],[-284658],[284663],[-284668],[284671],[285120],[-285133],[285135],[-285137],[-286402],[-286411],[-286413],[-286415],[-288513],[288516],[-288521],[288526],[288529],[-288513],[288516],[-288521],[288526],[288529],[-289828],[289831],[-289836],[-289841],[289844],[-289828],[289831],[-289836],[-289841],[289844],[-290293],[290306],[-290308],[-290310],[-291567],[-291576],[291578],[-291580],[-293689],[293692],[-293697],[-293702],[293705],[-293689],[293692],[-293697],[-293702],[293705],[-295012],[-295015],[295020],[-295025],[295028],[-295012],[-295015],[295020],[-295025],[295028],[-295477],[-295490],[295492],[-295494],[296751],[-296760],[-296762],[296764],[-298874],[-298877],[298882],[298887],[298890],[-298874],[-298877],[298882],[298887],[298890],[300197],[-300200],[300205],[-300210],[300213],[300197],[-300200],[300205],[-300210],[300213],[300662],[-300675],[300677],[-300679],[-301944],[-301953],[-301955],[-301957],[-304066],[304069],[-304074],[304079],[304082],[-304066],[304069],[-304074],[304079],[304082],[-305381],[305384],[-305389],[-305394],[305397],[-305381],[305384],[-305389],[-305394],[305397],[-305846],[305859],[-305861],[-305863],[-307128],[-307137],[307139],[-307141],[-309241],[309244],[-309249],[-309254],[309257],[-309241],[309244],[-309249],[-309254],[309257],[-310556],[-310559],[310564],[-310569],[310572],[-310556],[-310559],[310564],[-310569],[310572],[-32060],[32063],[32068],[-32073],[32076]],"original_prefix_cnf_pin":{"git_blob":"6444f7ad8caf3df5192bd09eed83418c095eb5cb","bytes":22554708,"sha256":"b951ca58eb703506b1692184b5a53ef1cc6db94ecb845e20b722ca97139f5431"},"generation_binding":{"control":{"git_blob":"a47cd4070db70fc284dcbb2c170dae5c96d06a12","bytes":12526,"sha256":"e211497a681a80a45f28d2815e70a2cb910744985db75ababbbebe415ae80e38"},"input_contract":{"git_blob":"df9abfb1133b07badf2ab14f2cd84fd9169077fd","bytes":17196,"sha256":"6c9763bb7eed8eb23b8a836b89648eb2ba066200085541454d596fc43f1f237e"},"bound_preparer":{"git_blob":"59cb832821964c0ab00d8219a6c665f49b2edf60","bytes":20649,"sha256":"3ad59c0d95500605abbe3699b442fffa278f62fdfeb6f1fac673eb54feadb5c4"},"generator":{"git_blob":"84454bd98749a4484f1d3acc537637ce282c56af","bytes":13945,"sha256":"566b052a962eb2709af9e4a7bd8468d2feee9d0d92aa2af7e9585f1ec8d0d699"},"source_packet":{"git_blob":"8e430a3eeb5d079c162b93669ffa874e3fc5026b","bytes":114430,"sha256":"7b157b82b99639cae7664e899002da21ea7775bc3fcea5283d6bd2534012417a"},"source_peer":{"git_blob":"76fe142077173a5d89704915c3a0d9eeee44f6ea","bytes":13636,"sha256":"8bbd400dbf370afcb80145825adc8c55cff3ea8ea24287bac32d9a46bc097a5c"},"output_manifest":{"git_blob":"ab1be86eb40865770878c2a69118e144b9bd94e7","bytes":10945,"sha256":"408d9e43171af6b6e438837a1fbcf7e90a2fc3caaeec3c0324f95c31fcaa58f3"},"preparation_commit":"46ccd1eee33f2addd50b4ebb5db932722b057ce7"},"center_filter":{"time_start":0,"time_end":240,"middle_start":24,"source_widths_period4":[50,49,49,50],"period_values":[[4,4],[8],[16],[12,12],[5,5],[10],[2],[10,10],[2,2],[4],[10],[2,2]]},"requested_bit_pin_counts":{"center":1810,"head":5,"total":1815},"emitted_application_clause_counts":{"center":1690,"head":5,"total":1695},"head_binding":{"state_time":25,"row_width":49,"coefficient_index":0,"value":6,"bit_values_little_endian":[0,1,1,0,0],"signed_bits":[32060,32063,32068,32073,-32076]},"previous_application_reference":{"runner":{"git_blob":"86733c588939b8800b48de388c78b90103eb9f65","bytes":78691,"sha256":"c6d7e19fdd7f685382896407602147423f1cd580e19a2de24c2ab77c06f7314a"},"original_generation_intake":{"git_blob":"7564a18a37b87f4a72da634fdbbac517d7acb9c2","bytes":32641,"sha256":"8d119d77f9881ee3be4b564f7d07e471a939380a8496db784055dec1746d2be8"},"authority_reusable":false,"selected_inputs_reusable":false},"prerequisites":{"depth25_scope":{"git_blob":"8f3d95df98530b90503b62839d1a0ec28692f4f9","bytes":11436,"sha256":"63086daf455131c9823e91ed1b7ec3547c4d893dab3af44bd1c85dd046c16393"},"inner_native_acceptance":{"git_blob":"6d503d49a5b0d9f2d248cff10e295ec12bb1ae0e","bytes":12429,"sha256":"83492bd2087700eb3179f431cc9e1309bf132965a2dd08f899422a92dcc4a178"},"renderer_source_peer":{"git_blob":"eda2953cd6ef0919dd820576945a23bc6f90dc3d","bytes":13083,"sha256":"8c4b6ead172849ea3c876d74f47bc41d331181270561ef52bdfbcdef04563b2c"},"depth25_native_acceptance":{"git_blob":"d5fa4cc1720201f4c7c0e28d966854760fab42f5","bytes":11880,"sha256":"580b90d83d2b989098cbb60c2241421dc23911763b82f76f383aaeb3767b4d14"}}}''')
ATTEMPT = FIXED["attempt_id"]

class InvalidEvidence(Exception):
    pass

def require(condition, message):
    if not condition:
        raise InvalidEvidence(message)

def json_bytes(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode("utf-8")

def pin_bytes(raw):
    return {
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest(),
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
    }

def pin_file(path):
    path = Path(path)
    before = path.stat()
    h1 = hashlib.sha1(b"blob " + str(before.st_size).encode("ascii") + b"\0")
    h256 = hashlib.sha256()
    count = 0
    with path.open("rb") as stream:
        while True:
            block = stream.read(1048576)
            if not block:
                break
            count += len(block)
            h1.update(block)
            h256.update(block)
    after = path.stat()
    require((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns) ==
            (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns),
            "file changed while hashing: " + str(path))
    require(count == before.st_size, "short file read")
    return {"git_blob": h1.hexdigest(), "bytes": count, "sha256": h256.hexdigest()}

def exact_pin(actual, expected):
    return all(actual.get(key) == value for key, value in expected.items()
               if key in ("git_blob", "bytes", "sha256") and value is not None)

def save_json(path, value, exclusive=False):
    path = Path(path)
    raw = json_bytes(value)
    if exclusive:
        with path.open("xb") as stream:
            stream.write(raw)
            stream.flush()
            os.fsync(stream.fileno())
    else:
        temp = path.with_name(path.name + ".tmp")
        with temp.open("wb") as stream:
            stream.write(raw)
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temp, path)
    return pin_bytes(raw)

def load_json(path):
    return json.loads(Path(path).read_text(encoding="utf-8"))

def stage_exact(source, target, expected):
    source, target = Path(source), Path(target)
    require(not source.is_symlink() and stat.S_ISREG(source.lstat().st_mode),
            "input is not an ordinary regular file")
    require(exact_pin(pin_file(source), expected), "input identity mismatch: " + str(source))
    with source.open("rb") as incoming, target.open("xb") as outgoing:
        while True:
            block = incoming.read(1048576)
            if not block:
                break
            outgoing.write(block)
        outgoing.flush()
        os.fsync(outgoing.fileno())
    target.chmod(0o444)
    require(exact_pin(pin_file(target), expected), "staged identity mismatch")
    return pin_file(target)

def dimacs_summary(path, model=None, expected_clause_histogram=None):
    header = None
    clauses = literals = max_variable = empty_clauses = unsatisfied = 0
    histogram = {}
    current = []
    first_bad = []
    with Path(path).open("r", encoding="ascii", newline=None) as stream:
        for line_number, line in enumerate(stream, 1):
            parts = line.split()
            if not parts or parts[0] == "c":
                continue
            if parts[0] == "p":
                require(header is None and clauses == 0 and not current,
                        "duplicate or misplaced DIMACS header")
                require(len(parts) == 4 and parts[:2] == ["p", "cnf"],
                        "invalid DIMACS header")
                header = [int(parts[2]), int(parts[3])]
                require(header == [FIXED["variables"], FIXED["clauses"]],
                        "wrong DIMACS dimensions")
                continue
            require(header is not None, "clause before DIMACS header")
            for token in parts:
                require(re.fullmatch(r"-?\d+", token) is not None,
                        "noninteger DIMACS token")
                lit = int(token)
                if lit != 0:
                    require(1 <= abs(lit) <= header[0], "DIMACS literal out of range")
                    current.append(lit)
                    literals += 1
                    max_variable = max(max_variable, abs(lit))
                    continue
                clauses += 1
                histogram[len(current)] = histogram.get(len(current), 0) + 1
                empty_clauses += int(not current)
                if model is not None:
                    satisfied = any((model[abs(x)] == 1) == (x > 0) for x in current)
                    if not satisfied:
                        unsatisfied += 1
                        if len(first_bad) < 32:
                            first_bad.append({"clause": clauses, "literals": list(current)})
                current.clear()
    require(header is not None and not current, "missing header or unterminated final clause")
    require(clauses == FIXED["clauses"] and literals == FIXED["literals"],
            "DIMACS clause/literal count mismatch")
    require(max_variable == FIXED["variables"] and empty_clauses == 0,
            "DIMACS variable/empty-clause mismatch")
    require(isinstance(expected_clause_histogram, dict), "exact prepared histogram absent")
    expected_histogram = {int(k): v for k, v in expected_clause_histogram.items()}
    require(histogram == expected_histogram, "DIMACS clause histogram mismatch")
    return {"variables": header[0], "clauses": clauses, "literals": literals,
            "max_variable": max_variable, "empty_clauses": empty_clauses,
            "clause_length_histogram": histogram,
            "all_clauses_evaluated": model is not None,
            "unsatisfied_clauses": unsatisfied if model is not None else None,
            "first_unsatisfied_clauses": first_bad}

def parse_native_output(path, exit_code):
    statuses = []
    model = bytearray(FIXED["variables"] + 1)
    model_lines = assigned = repeated_same = 0
    ended = False
    with Path(path).open("r", encoding="utf-8", errors="strict") as stream:
        for line in stream:
            parts = line.split()
            if not parts:
                continue
            if parts[0] == "s":
                statuses.append(" ".join(parts[1:]))
            elif parts[0] == "v":
                model_lines += 1
                for token in parts[1:]:
                    require(re.fullmatch(r"-?\d+", token) is not None, "invalid model token")
                    lit = int(token)
                    if lit == 0:
                        ended = True
                        continue
                    require(not ended, "model literals after terminal zero")
                    var = abs(lit)
                    require(1 <= var <= FIXED["variables"], "model variable out of range")
                    val = 1 if lit > 0 else 2
                    if model[var] != 0:
                        require(model[var] == val, "contradictory model assignment")
                        repeated_same += 1
                    else:
                        model[var] = val
                        assigned += 1
    if exit_code == 20:
        require(statuses == ["UNSATISFIABLE"] and model_lines == 0,
                "exit20 without one unambiguous UNSAT status")
        return {"kind": "UNSAT", "statuses": statuses, "model": None}
    require(exit_code == 10 and statuses == ["SATISFIABLE"],
            "nonterminal/malformed solver result")
    require(model_lines > 0 and ended, "missing or unterminated SAT model")
    require(assigned == FIXED["variables"] and all(model[1:]),
            "incomplete SAT model; no implicit completion is permitted")
    return {"kind": "SAT", "statuses": statuses, "model": model,
            "assigned_variables": assigned, "same_assignment_repetitions": repeated_same}

def decode_half(bit_rows, model, expected_count=24):
    require(len(bit_rows) == expected_count and all(len(row) == 5 for row in bit_rows),
            "wrong encoded half shape")
    half = []
    for bits in bit_rows:
        value = 0
        for bit, lit in enumerate(bits):
            require(type(lit) is int and 1 <= abs(lit) <= FIXED["variables"],
                    "invalid checkpoint bit literal")
            truth = (model[abs(lit)] == 1) if lit > 0 else (model[abs(lit)] == 2)
            value += int(truth) << bit
        require(0 <= value <= 18, "decoded coefficient outside0..18")
        half.append(value)
    return half

def compact_map_original_semantics(initial, ports, lap_number):
    """Direct integer transcription of compactMap in pinned3ee40d62.
    Only this scalar validation is performed, after SAT and complete CNF validation.
    The fixedPointBatch search function from that source is never called.
    """
    core = list(initial)
    carry_failures = delay_failures = 0
    first_failure = 80
    trace = []
    for t in range(80):
        lo, hi, delay = ports[t]
        before = list(core)
        require(core and all(type(x) is int and 0 <= x <= 18 for x in core),
                "invalid actual compact input")
        digits = []
        carry = lo
        for coefficient in core:
            value = coefficient + carry
            digits.append(value % 10)
            carry = value // 10
        normalized = list(digits)
        carry_ok = carry == hi
        delay_ok = t % 4 != 0 or digits[0] == delay
        if not carry_ok:
            carry_failures += 1
        if not delay_ok:
            delay_failures += 1
        if (not carry_ok or not delay_ok) and first_failure == 80:
            first_failure = t
        if t % 4 == 0:
            digits = digits[1:]
        elif t % 2 == 0:
            digits.append(delay)
        core = [digits[i] + digits[len(digits) - 1 - i] for i in range(len(digits))]
        require(len(core) == [49, 49, 50, 50][t % 4], "original width schedule mismatch")
        trace.append({"lap": lap_number, "step": t, "global_step": 80 * lap_number + t,
                      "port": [lo, hi, delay], "input": before, "normalized": normalized,
                      "final_carry": carry, "carry_ok": carry_ok, "delay_ok": delay_ok,
                      "output": list(core)})
    return {"C": core, "carryFailures": carry_failures, "delayFailures": delay_failures,
            "firstFailure": first_failure,
            "ok": carry_failures == 0 and delay_failures == 0, "trace": trace}

def validate_original_candidate(preparation, model):
    z = preparation["generated_instance"]
    halves = [decode_half(bits, model, expected_count=25) for bits in z["lapHalves"]]
    boundaries = [h + list(reversed(h)) for h in halves]
    require(len(boundaries) == 4 and all(len(c) == 50 for c in boundaries),
            "wrong original four-checkpoint widths")
    widths = [50, 49, 49, 50]
    states = [decode_half(bits, model, expected_count=widths[t % 4])
              for t, bits in enumerate(z["stateRows"])]
    require(len(states) == 241 and all(c == list(reversed(c)) for c in states),
            "invalid complete decoded state table")
    for k, row in enumerate(boundaries):
        require(states[80 * k] == row, "decoded checkpoint/state join differs")
    ports = preparation["original_donor_binding"]["selected_ports"]
    current = boundaries[0]
    laps = []
    actual_states = [list(current)]
    original_flags = []
    for lap in range(3):
        result = compact_map_original_semantics(current, ports, lap)
        require(result["ok"] and result["carryFailures"] == 0 and
                result["delayFailures"] == 0 and result["firstFailure"] == 80,
                "original compatibility failed at lap " + str(lap))
        require(result["C"] == boundaries[lap + 1],
                "model/original-map checkpoint mismatch at lap " + str(lap + 1))
        require(len(result["trace"]) == 80, "incomplete original lap trace")
        for t, record in enumerate(result["trace"]):
            global_step = 80 * lap + t
            require(record["global_step"] == global_step and
                    record["input"] == states[global_step] and
                    record["output"] == states[global_step + 1],
                    "original/model full state trace mismatch")
            require(record["carry_ok"] is True and record["delay_ok"] is True,
                    "an original compatibility flag failed")
            original_flags.append(record["carry_ok"] and record["delay_ok"])
            actual_states.append(list(record["output"]))
        laps.append(result)
        current = result["C"]
    require(len(actual_states) == 241 and actual_states == states and
            len(original_flags) == 240 and all(original_flags),
            "incomplete actual original240-step validation")
    center_period = FIXED["center_filter"]["period_values"]
    middle_trace = []
    for t, row in enumerate(actual_states):
        expected = center_period[t % 12]
        middle = row[24:24 + len(expected)]
        require(len(row) - len(expected) == 48 and middle == expected,
                "actual middle filter failed at state " + str(t))
        middle_trace.append({"state_time": t, "middle_start": 24,
                             "row_width": len(row), "values": list(middle)})
    head = z["head_binding"]
    require(head["signed_bits"] == z["stateRows"][25][0],
            "head bits do not join exact state25/index0")
    head_truths = [int(model[abs(lit)] == (1 if lit > 0 else 2))
                   for lit in head["signed_bits"]]
    require(head_truths == [0, 1, 1, 0, 0] and states[25][0] == 6 and
            actual_states[25][0] == 6 and
            laps[0]["trace"][24]["output"] == actual_states[25] and
            laps[0]["trace"][25]["input"] == actual_states[25],
            "actual C25[0]=6 or five-bit trace join failed")
    require(boundaries[3] == boundaries[0], "actual C240 differs from C0")
    require(boundaries[1] != boundaries[0] and boundaries[2] != boundaries[0] and
            boundaries[1] != boundaries[2], "three actual lap rows are not pairwise distinct")
    residues = [sum(h) % 9 for h in halves]
    return {"status": "VALIDATED_COMPUTATIONAL_CANDIDATE_NOT_LEAN_PROOF",
            "u": 0, "n": 50, "halves": halves, "rows": boundaries,
            "half_mass_mod9": residues, "selected_mass_filters": [], "laps": laps,
            "all_three_flags": [r["ok"] for r in laps],
            "original_flags": original_flags, "original_validated_steps": 240,
            "state_rows": states, "actual_middle_trace": middle_trace,
            "head_binding": head, "head_bit_truths": head_truths,
            "actual_head25": actual_states[25][0],
            "candidate_period": 3, "candidate_rows": boundaries,
            "selected_exact_closure": True, "first_lap_distinct": True,
            "second_lap_distinct": True, "three_cores_distinct": True,
            "least_period_claim": False, "positive_filters": FIXED["positive_filters"],
            "center_filter": FIXED["center_filter"], "all_middle_states_validated": 241,
            "hard_final_equality_required": True, "inner_port_binding_claim": False,
            "Lean_status": "NOT_EXECUTED", "literal196_entry_claim": False}


def lean_candidate(candidate):
    require(isinstance(candidate, dict) and isinstance(candidate.get("rows"), list) and
            len(candidate["rows"]) == 4, "expected four actual lap rows")
    rows = candidate["rows"]
    require(all(isinstance(row, list) and len(row) == 50 and row == list(reversed(row)) and
                all(type(x) is int and 0 <= x <= 18 for x in row) for row in rows),
            "invalid literal width50 coefficient row")
    require(rows[0] == rows[3] and rows[0] != rows[1] and
            rows[0] != rows[2] and rows[1] != rows[2],
            "requires C240=C0 and three pairwise distinct lap rows")
    require(rows[0][24] == 4 and rows[1][24] == 2 and rows[2][24] == 5,
            "exact selected center checkpoint phases are required")
    def literal(row):
        return "[" + ", ".join(str(x) for x in row) + "]"
    lines = [
        "import CompactArbitraryCycle",
        "namespace Root197Center12N50",
        "open Agent120.Neutral LatticeBand P8UniversalPump Rec0Rotation",
        "open Rec0Rotation.CompactArbitraryCycle",
        "set_option autoImplicit false",
        "set_option Elab.async false",
        "set_option maxRecDepth 100000",
        "set_option maxHeartbeats 0",
        "def firstCore : List Nat := " + literal(rows[0]),
        "def secondCore : List Nat := " + literal(rows[1]),
        "def thirdCore : List Nat := " + literal(rows[2]),
        "def cycleRows (j : Nat) : List Nat :=",
        "  if j=1 then secondCore else if j=2 then thirdCore else firstCore",
        "def expectedCenter (t : Nat) : List Nat :=",
        "  match t%12 with",
        "  | 0 => [4,4] | 1 => [8] | 2 => [16] | 3 => [12,12]",
        "  | 4 => [5,5] | 5 => [10] | 6 => [2] | 7 => [10,10]",
        "  | 8 => [2,2] | 9 => [4] | 10 => [10] | _ => [2,2]",
        "def actualCenter (t : Nat) : List Nat :=",
        "  let C := (compactRun 0 firstCore t).1",
        "  let w := (expectedCenter t).length",
        "  (C.drop ((C.length-w)/2)).take w",
        "theorem witness : compactCycleCheck 0 3 cycleRows=true := by decide +kernel",
        "theorem core_data :",
        "    firstCore.length=50 ∧ firstCore.reverse=firstCore ∧",
        "    secondCore.length=50 ∧ secondCore.reverse=secondCore ∧",
        "    thirdCore.length=50 ∧ thirdCore.reverse=thirdCore := by decide +kernel",
        "theorem three_cores_distinct :",
        "    firstCore≠secondCore ∧ firstCore≠thirdCore ∧ secondCore≠thirdCore := by",
        "  decide +kernel",
        "theorem head25_six :",
        "    (compactRun 0 firstCore 25).1.head?=some 6 := by decide +kernel",
        "theorem complete_center_trace :",
        "    ∀ t : Fin 241, actualCenter t.val=expectedCenter t.val := by decide +kernel",
        "theorem seed (q : Nat) (hq : 240≤q) :",
        "    0 < val 10 (template 0 q (replaceCore 0 periodicDonor firstCore)) ∧",
        "      Lychrel 10 (val 10 (template 0 q (replaceCore 0 periodicDonor firstCore))) ∧",
        "      wordIter 240 (template 0 q (replaceCore 0 periodicDonor firstCore)) =",
        "        template 0 (q+3) (replaceCore 0 periodicDonor firstCore) := by",
        "  have hs := compactCycleCheck_seed (u:=0) (k:=3) (F:=cycleRows)",
        "    (by omega) witness q (by omega)",
        "  simpa [cycleRows] using hs",
        "#print axioms witness",
        "#print axioms core_data",
        "#print axioms three_cores_distinct",
        "#print axioms head25_six",
        "#print axioms complete_center_trace",
        "#print axioms seed",
        "end Root197Center12N50",
        "",
    ]
    return "\n".join(lines)


def lean_candidate_audit():
    lines = [
        "import Candidate",
        "open Agent120.Neutral LatticeBand P8UniversalPump Rec0Rotation",
        "open Rec0Rotation.CompactArbitraryCycle Root197Center12N50",
        "set_option autoImplicit false",
        "set_option Elab.async false",
        "example : compactCycleCheck 0 3 cycleRows=true := witness",
        "example :",
        "    firstCore.length=50 ∧ firstCore.reverse=firstCore ∧",
        "    secondCore.length=50 ∧ secondCore.reverse=secondCore ∧",
        "    thirdCore.length=50 ∧ thirdCore.reverse=thirdCore := core_data",
        "example : firstCore≠secondCore ∧ firstCore≠thirdCore ∧ secondCore≠thirdCore :=",
        "  three_cores_distinct",
        "example : (compactRun 0 firstCore 25).1.head?=some 6 := head25_six",
        "example : ∀ t : Fin 241, actualCenter t.val=expectedCenter t.val :=",
        "  complete_center_trace",
        "example (q : Nat) (hq : 240≤q) :",
        "    0 < val 10 (template 0 q (replaceCore 0 periodicDonor firstCore)) ∧",
        "      Lychrel 10 (val 10 (template 0 q (replaceCore 0 periodicDonor firstCore))) ∧",
        "      wordIter 240 (template 0 q (replaceCore 0 periodicDonor firstCore)) =",
        "        template 0 (q+3) (replaceCore 0 periodicDonor firstCore) :=",
        "  Root197Center12N50.seed q hq",
        "#print axioms Root197Center12N50.witness",
        "#print axioms Root197Center12N50.core_data",
        "#print axioms Root197Center12N50.three_cores_distinct",
        "#print axioms Root197Center12N50.head25_six",
        "#print axioms Root197Center12N50.complete_center_trace",
        "#print axioms Root197Center12N50.seed",
        "",
    ]
    return "\n".join(lines)


def validate_preparation(p):
    require(p["schema"] == "p196.n50-center12-head6.preparation01.v1" and
            p["status"] == "GENERATED_AWAITING_INDEPENDENT_FILE_READBACK" and
            p["generation_attempt_id"] == FIXED["preparation_artifact"]["generation_attempt_id"] and
            p["solver_attempt_id"] == ATTEMPT, "wrong original n50 preparation")
    require(p["selected_call"] == {"n": 50, "u": 0, "laps": 3,
                                   "selectMassThreeCycle": False}, "wrong prepared case")
    for field, key in (("encoder", "encoder"), ("encoder_base", "encoder_base"),
                       ("encoder_inverse", "encoder_inverse"), ("original_map", "original_map"),
                       ("renderer", "renderer")):
        require(p[field] == FIXED["input_pins"][key], "original source binding changed: " + field)
    require(p["whole_source_inverse_verified"] is True and
            p["source_inverse_document"]["base"] == FIXED["input_pins"]["encoder_base"] and
            p["source_inverse_document"]["selected"] == FIXED["input_pins"]["encoder"],
            "prepared source inverse differs")
    z = p["generated_instance"]
    application = z["centerApplication"]
    prefix = application["originalPrefix"]
    center_period = [[4,4],[8],[16],[12,12],[5,5],[10],[2],[10,10],[2,2],[4],[10],[2,2]]
    source_widths = [50, 49, 49, 50]
    output_widths = [49, 49, 50, 50]
    center_filter = {"time_start": 0, "time_end": 240, "middle_start": 24,
                     "source_widths_period4": source_widths, "period_values": center_period}
    positive_filters = [{"state_time": 25, "coefficient_index": 0, "value": 6}]
    require(prefix == FIXED["original_prefix"] and
            set(prefix) == {"variables", "clauses", "nodes"} and
            all(type(prefix[k]) is int and prefix[k] >= 0 for k in prefix) and
            prefix["variables"] == FIXED["variables"] and prefix["variables"] >= 126 and
            prefix["nodes"] == prefix["variables"] - 126 and
            z["original_node_count"] == prefix["nodes"],
            "original prefix or zero-allocation metadata changed")
    require(z["initialHalf"] == FIXED["initialHalf"] ==
            [[2 + 5*i + bit for bit in range(5)] for i in range(25)],
            "initial half allocation changed")
    require(isinstance(z["lapHalves"], list) and len(z["lapHalves"]) == 4 and
            z["lapHalves"][0] == z["initialHalf"] and
            all(isinstance(h, list) and len(h) == 25 and
                all(isinstance(bits, list) and len(bits) == 5 and
                    all(type(lit) is int and 1 <= abs(lit) <= prefix["variables"]
                        for lit in bits) for bits in h) for h in z["lapHalves"]),
            "invalid original four signed lap arrays")
    require(isinstance(z["stateRows"], list) and len(z["stateRows"]) == 241,
            "missing complete signed state table")
    for t, row in enumerate(z["stateRows"]):
        require(isinstance(row, list) and len(row) == source_widths[t % 4] and
                row == list(reversed(row)) and
                all(isinstance(bits, list) and len(bits) == 5 and
                    all(type(lit) is int and 1 <= abs(lit) <= prefix["variables"]
                        for lit in bits) for bits in row),
                "invalid original signed state row")
    for k, h in enumerate(z["lapHalves"]):
        require(z["stateRows"][80*k] == h + list(reversed(h)),
                "signed state/checkpoint identity differs")
    require(p["original_donor_binding"]["selected_ports"] == FIXED["ports"] and
            p["original_donor_binding"]["ports_pin"] == FIXED["ports_pin"], "ports changed")
    row_bytes = (json.dumps(FIXED["ports"], separators=(",", ":")) + "\n").encode("utf-8")
    require(exact_pin(pin_bytes(row_bytes), FIXED["ports_pin"]), "port-row identity")
    require(len(FIXED["ports"]) == 80 and
            all(len(port) == 3 and port[0] in (0, 1) and port[1] in (0, 1) and
                type(port[2]) is int and 0 <= port[2] <= 9 for port in FIXED["ports"]),
            "invalid fixed ports")
    require(z["variables"] == FIXED["variables"] and z["clauses"] == FIXED["clauses"] and
            z["literal_count"] == FIXED["literals"] and
            z["maximum_variable"] == FIXED["variables"] and
            z["cnf_pin"] == FIXED["input_pins"]["cnf"] and
            isinstance(z["clause_length_histogram"], dict), "prepared dimensions changed")
    require(z["selectedFilters"] == FIXED["selected_filters"] ==
            ["actual middle rows at every time0..240 follow exact12-phase center; all mass classes",
             "actual C25[0]=6"] and FIXED["selected_mass_filters"] == [] and
            z["positive_filters"] == FIXED["positive_filters"] == positive_filters and
            z["center_filter"] == FIXED["center_filter"] == center_filter,
            "selected center/head/all-mass scope changed")
    stages = z["stageMeta"]
    require(z["checkpoints"] == [0, 80, 160, 240] and isinstance(stages, list) and
            len(stages) == 240 and z["original_step_widths_period4"] == output_widths and
            z["source_state_widths_period4"] == source_widths,
            "original step/checkpoint schedule changed")
    previous_variables, previous_clauses = 126, 76
    for i, stage in enumerate(stages):
        require(set(stage) == {"t", "width", "variables", "clauses"} and
                all(type(stage[k]) is int for k in stage) and
                stage["t"] == i and stage["width"] == output_widths[i % 4] and
                previous_variables <= stage["variables"] <= prefix["variables"] and
                previous_clauses <= stage["clauses"] <= prefix["clauses"],
                "original stage metadata differs")
        previous_variables, previous_clauses = stage["variables"], stage["clauses"]
    require(stages[-1]["variables"] == prefix["variables"], "application allocated variables")
    require({k: v for k, v in application.items() if k not in ("originalPrefix", "head_filter")} ==
            {"schema": "p196.compact-center12-head6-cap-parametric.original01",
             "n": 50, "u": 0, "laps": 3, "all_mass": True, "middle_start": 24,
             "time_start": 0, "time_end": 240, "source_widths_period4": source_widths,
             "center_period": center_period, "hard_final_return": True} and
            application["all_mass"] is True and application["hard_final_return"] is True and
            z["hard_final_equality"] is True, "center/head application contract changed")
    def append(target, raw):
        unique = list(dict.fromkeys(raw))
        if 1 in unique or any(-lit in unique for lit in unique):
            return
        target.append([lit for lit in unique if lit != -1])
    closure = []
    for initial_bits, final_bits in zip(z["initialHalf"], z["lapHalves"][3]):
        for initial, final in zip(initial_bits, final_bits):
            append(closure, [-initial, final])
            append(closure, [initial, -final])
    require(z["original_return_clauses"] == closure and
            prefix["clauses"] == stages[-1]["clauses"] + len(closure),
            "original C240 hard-return clauses changed")
    initial_clauses = [[1]]
    for bits in z["initialHalf"]:
        initial_clauses.extend([[-bits[4], -bits[3]], [-bits[4], -bits[2]],
                                [-bits[4], -bits[1], -bits[0]]])
    require(z["original_initial_clauses"] == initial_clauses,
            "original constant/domain prefix changed")
    suffix, middle_bindings = [], []
    requested_center = 0
    for t, row in enumerate(z["stateRows"]):
        values = center_period[t % 12]
        bit_rows = row[24:24 + len(values)]
        require(len(row) - len(values) == 48, "physical middle offset changed")
        middle_bindings.append({"state_time": t, "row_width": len(row),
                                "middle_start": 24, "values": values, "bit_rows": bit_rows})
        for i, value in enumerate(values):
            for bit in range(5):
                lit = bit_rows[i][bit]
                append(suffix, [lit if value & (1 << bit) else -lit])
                requested_center += 1
    center_count = len(suffix)
    head = {"state_time": 25, "row_width": 49, "coefficient_index": 0, "value": 6,
            "bit_values_little_endian": [0, 1, 1, 0, 0],
            "signed_bits": z["stateRows"][25][0]}
    require(z["middle_bindings"] == middle_bindings and requested_center == 1810 and
            z["head_binding"] == FIXED["head_binding"] == head and
            application["head_filter"] == {"state_time": 25, "coefficient_index": 0,
                                           "value": 6, "signed_bits": head["signed_bits"]},
            "complete original middle/head signed-bit joins differ")
    for bit, wanted in enumerate(head["bit_values_little_endian"]):
        lit = head["signed_bits"][bit]
        append(suffix, [lit if wanted else -lit])
    emitted = {"center": center_count, "head": len(suffix) - center_count, "total": len(suffix)}
    require(z["requested_bit_pin_counts"] == FIXED["requested_bit_pin_counts"] ==
            {"center": 1810, "head": 5, "total": 1815} and
            z["emitted_application_clause_counts"] == FIXED["emitted_application_clause_counts"] == emitted,
            "requested/retained unit accounting changed")
    require(z["application_clauses"] == FIXED["application_clauses"] == suffix and
            z["clauses"] == prefix["clauses"] + len(suffix) and
            z["original_prefix_cnf_pin"] == FIXED["original_prefix_cnf_pin"],
            "complete center/head suffix or original prefix changed")
    require(p["encoder_calls"] == 1 and p["solver_calls"] == p["native_proof_calls"] == 0,
            "original preparation entry accounting changed")


def verify_source_inverse(inputs, preparation):
    inverse = load_json(inputs / FIXED["input_names"]["encoder_inverse"])
    selected = (inputs / FIXED["input_names"]["encoder"]).read_text(encoding="utf-8")
    original = (inputs / FIXED["input_names"]["encoder_base"]).read_text(encoding="utf-8")
    require(inverse == preparation["source_inverse_document"] and
            inverse["base"] == FIXED["input_pins"]["encoder_base"] and
            inverse["selected"] == FIXED["input_pins"]["encoder"],
            "staged exact source-inverse document differs")
    reverted = selected
    for edit in reversed(inverse["patches"]):
        require(type(edit["before"]) is str and type(edit["after"]) is str and
                reverted.count(edit["after"]) == 1, "nonunique source inverse region")
        reverted = reverted.replace(edit["after"], edit["before"])
    require(reverted == original, "complete original encoder inverse differs")
    return {"status": "PASSED", "encoder": FIXED["input_pins"]["encoder"],
            "original_encoder": FIXED["input_pins"]["encoder_base"],
            "inverse": FIXED["input_pins"]["encoder_inverse"],
            "whole_source_inverse_verified": True, "encoder_calls": 0}


def verify_application_clause_file(path, preparation):
    z = preparation["generated_instance"]
    prefix = FIXED["original_prefix"]
    expected = FIXED["original_prefix_cnf_pin"]
    header = ("p cnf " + str(prefix["variables"]) + " " +
              str(prefix["clauses"]) + "\n").encode("ascii")
    sha = hashlib.sha256(header)
    git = hashlib.sha1(b"blob " + str(expected["bytes"]).encode("ascii") + b"\0")
    git.update(header)
    size = len(header)
    seen = 0
    transition_count = z["stageMeta"][-1]["clauses"]
    initial = z["original_initial_clauses"]
    closure = z["original_return_clauses"]
    suffix = FIXED["application_clauses"]
    initial_seen = return_seen = suffix_seen = 0
    with Path(path).open("rb") as stream:
        actual_header = stream.readline()
        require(actual_header == ("p cnf " + str(FIXED["variables"]) + " " +
                str(FIXED["clauses"]) + "\n").encode("ascii"),
                "original generated DIMACS header differs")
        for index, raw in enumerate(stream):
            seen += 1
            if index < prefix["clauses"]:
                sha.update(raw)
                git.update(raw)
                size += len(raw)
                if index < len(initial):
                    require(raw == (" ".join(map(str, initial[index])) + " 0\n").encode("ascii"),
                            "literal original constant/domain clause differs")
                    initial_seen += 1
                if index >= transition_count:
                    offset = index - transition_count
                    require(offset < len(closure), "extra original hard-return clause")
                    require(raw == (" ".join(map(str, closure[offset])) + " 0\n").encode("ascii"),
                            "literal original C240 hard-return clause differs")
                    return_seen += 1
            else:
                offset = index - prefix["clauses"]
                require(offset < len(suffix), "extra center/head application clause")
                require(raw == (" ".join(map(str, suffix[offset])) + " 0\n").encode("ascii"),
                        "literal all-state middle/head suffix differs")
                suffix_seen += 1
    actual = {"git_blob": git.hexdigest(), "bytes": size, "sha256": sha.hexdigest()}
    require(seen == FIXED["clauses"] and actual == expected and
            initial_seen == len(initial) and return_seen == len(closure) and
            suffix_seen == len(suffix),
            "complete original prefix/domain/return or application readback differs")
    return {"status": "PASSED", "original_prefix_cnf_pin": actual,
            "original_initial_clause_count": len(initial),
            "original_initial_domain_clauses_verified": True,
            "original_return_clause_count": len(closure),
            "original_hard_return_verified": True,
            "application_clause_count": len(suffix),
            "emitted_application_clause_counts": FIXED["emitted_application_clause_counts"],
            "requested_bit_pin_counts": FIXED["requested_bit_pin_counts"],
            "all_state_count": len(z["stateRows"]),
            "middle_binding_count": len(z["middle_bindings"]),
            "head_binding": FIXED["head_binding"],
            "whole_original_prefix_verified": True,
            "application_suffix_matches": True,
            "added_variables": 0, "added_nodes": 0, "encoder_calls": 0}

def require_qualified_input_binding():
    binding = FIXED["preparation_artifact"]
    require(FIXED["attempt_id"] == "n50-u0-three-lap-center12-head6-cadical-original01" and
            (FIXED["n"], FIXED["u"], FIXED["laps"]) == (50, 0, 3) and
            binding["status"] == "QUALIFIED_ORIGINAL_N50_CENTER12_HEAD6_PREPARATION01_ARTIFACT",
            "HELD: original n50 center12/head6 preparation01 artifact has not been fully pinned")
    require(binding["repository"] == "taco-jpg/p196-algorithm" and
            binding["generation_attempt_id"] == "n50-u0-three-lap-center12-head6-inputs-original01",
            "wrong artifact authority")
    require(type(binding["run_id"]) is int and binding["run_id"] > 0 and
            type(binding["artifact_id"]) is int and binding["artifact_id"] > 0 and
            re.fullmatch(r"[0-9a-f]{40}", binding["head_sha"] or "") is not None and
            binding["artifact_name"] ==
                "p196-root197-n50-center12-head6-preparation01-" + str(binding["run_id"]) + "-attempt-1",
            "unbound original run/artifact identity")
    def bound_pin(pin):
        return (isinstance(pin, dict) and set(pin) == {"git_blob", "bytes", "sha256"} and
                type(pin["bytes"]) is int and pin["bytes"] > 0 and
                isinstance(pin["git_blob"], str) and isinstance(pin["sha256"], str) and
                re.fullmatch(r"[0-9a-f]{40}", pin["git_blob"]) is not None and
                re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]) is not None)
    require(all(bound_pin(pin) for pin in FIXED["input_pins"].values()),
            "unbound exact input pin")
    archive = binding["archive_pin"]
    require(isinstance(archive, dict) and set(archive) == {"bytes", "sha256"} and
            type(archive["bytes"]) is int and 0 < archive["bytes"] <= binding["maximum_archive_bytes"] and
            re.fullmatch(r"[0-9a-f]{64}", archive["sha256"]) is not None,
            "unbound original archive identity")
    prefix = FIXED["original_prefix"]
    clauses = FIXED["application_clauses"]
    emitted = FIXED["emitted_application_clause_counts"]
    require(type(FIXED["variables"]) is int and FIXED["variables"] >= 126 and
            type(FIXED["clauses"]) is int and FIXED["clauses"] > 0 and
            type(FIXED["literals"]) is int and FIXED["literals"] >= FIXED["clauses"] and
            isinstance(prefix, dict) and set(prefix) == {"variables", "clauses", "nodes"} and
            all(type(prefix[k]) is int and prefix[k] >= 0 for k in prefix) and
            prefix["variables"] == FIXED["variables"] and
            prefix["nodes"] == prefix["variables"] - 126 and
            0 < prefix["clauses"] <= FIXED["clauses"] and
            isinstance(clauses, list) and all(isinstance(clause, list) and len(clause) <= 1 and
                all(type(lit) is int and 2 <= abs(lit) <= prefix["variables"] for lit in clause)
                for clause in clauses) and
            FIXED["clauses"] == prefix["clauses"] + len(clauses) and
            isinstance(emitted, dict) and set(emitted) == {"center", "head", "total"} and
            all(type(emitted[k]) is int for k in emitted) and
            0 <= emitted["center"] <= 1810 and 0 <= emitted["head"] <= 5 and
            emitted["total"] == emitted["center"] + emitted["head"] == len(clauses) and
            FIXED["requested_bit_pin_counts"] == {"center": 1810, "head": 5, "total": 1815},
            "unbound generated dimensions or exact center/head suffix")
    old_pin = FIXED["original_prefix_cnf_pin"]
    require(bound_pin(old_pin) and old_pin["bytes"] <= FIXED["input_pins"]["cnf"]["bytes"],
            "unbound complete original clause prefix")
    require(FIXED["preparation_metadata_source"] == {
                "pin": FIXED["input_pins"]["preparation"],
                "signed_lap_arrays": "generated_instance.lapHalves",
                "signed_state_arrays": "generated_instance.stateRows",
                "clause_histogram": "generated_instance.clause_length_histogram",
                "original_prefix": "generated_instance.centerApplication.originalPrefix",
                "middle_bindings": "generated_instance.middle_bindings",
                "head_binding": "generated_instance.head_binding",
                "application_clauses": "generated_instance.application_clauses",
                "emitted_application_clause_counts": "generated_instance.emitted_application_clause_counts",
                "no_regeneration": True},
            "signed arrays/histogram do not bind exact preparation")
    role_paths = {
        "cnf": ("instance.cnf", "outputs/instance.cnf"),
        "preparation": ("PREPARATION.json", "outputs/PREPARATION.json"),
        "encoder": ("encoder_center12_head6.js", "inputs/encoder_center12_head6.js"),
        "original_map": ("original_compact_map.js", "inputs/original_compact_map.js"),
        "encoder_base": ("encoder_original.js", "inputs/encoder_original.js"),
        "encoder_inverse": ("ENCODER_INVERSE.json", "inputs/ENCODER_INVERSE.json"),
        "ports": ("PORTS.json", "inputs/PORTS.json"),
        "renderer": ("render_candidate.js", "inputs/render_candidate.js"),
        "input_readback": ("INPUT_READBACK.json", "outputs/INPUT_READBACK.json"),
        "generation_result": ("GENERATION_RESULT.json", "outputs/RESULT.json"),
        "cnf_custody": ("CNF_CUSTODY.json", "outputs/CNF_CUSTODY.json"),
    }
    require(set(FIXED["input_names"]) == set(FIXED["input_pins"]) == set(role_paths) and
            FIXED["input_names"] == {role: pair[0] for role, pair in role_paths.items()} and
            binding["exact_members"] ==
                {name: {"member": "p196-n50-center12-generated01/" + path,
                        "pin": FIXED["input_pins"][role]}
                 for role, (name, path) in role_paths.items()},
            "exact eleven original artifact member/input bindings differ")
    require(bound_pin(binding["original_intake"]) and
            all(bound_pin(FIXED["generation_binding"][key]) for key in
                ("control", "input_contract", "bound_preparer", "generator",
                 "source_packet", "source_peer", "output_manifest")) and
            re.fullmatch(r"[0-9a-f]{40}", FIXED["generation_binding"]["preparation_commit"]) is not None and
            all(bound_pin(FIXED["prerequisites"][key]) for key in
                ("depth25_scope", "depth25_native_acceptance", "inner_native_acceptance", "renderer_source_peer")) and
            FIXED["previous_application_reference"]["authority_reusable"] is False and
            FIXED["previous_application_reference"]["selected_inputs_reusable"] is False,
            "unbound fresh generation/prerequisite source identity")

def verify_preparation_artifact(evidence):
    evidence = Path(evidence).resolve()
    binding = FIXED["preparation_artifact"]
    receipt_path = evidence / "INPUT_TRANSPORT.json"
    metadata_path = evidence / "ARTIFACT_METADATA.json"
    require(receipt_path.stat().st_size <= 2097152 and metadata_path.stat().st_size <= 2097152,
            "oversized artifact receipt/metadata")
    receipt, metadata = load_json(receipt_path), load_json(metadata_path)
    require(receipt["status"] == "VERIFIED_EXACT_PREPARATION_ARTIFACT" and
            receipt["binding"] == binding and
            exact_pin(receipt["archive_pin"], binding["archive_pin"]) and
            receipt["solver_calls"] == receipt["encoder_calls"] == 0,
            "artifact transport was not qualified")
    require(exact_pin(pin_file(evidence / "input-artifact.zip"), binding["archive_pin"]),
            "downloaded original archive changed")
    require(metadata["id"] == binding["artifact_id"] and
            metadata["name"] == binding["artifact_name"] and metadata["expired"] is False and
            metadata["size_in_bytes"] == binding["archive_pin"]["bytes"] and
            metadata["digest"] == "sha256:" + binding["archive_pin"]["sha256"] and
            metadata["workflow_run"]["id"] == binding["run_id"] and
            metadata["workflow_run"]["head_sha"] == binding["head_sha"],
            "original artifact metadata identity differs")
    require(receipt["metadata_pin"] == pin_file(metadata_path) and
            receipt["extracted_files"] ==
                {name: row["pin"] for name, row in binding["exact_members"].items()},
            "artifact file readback manifest differs")
    return receipt_path, metadata_path

def verify_preparation_readback(inputs):
    readback = load_json(inputs / FIXED["input_names"]["input_readback"])
    terminal = load_json(inputs / FIXED["input_names"]["generation_result"])
    custody = load_json(inputs / FIXED["input_names"]["cnf_custody"])
    require(readback["status"] == terminal["status"] == "PREPARED_EXACT_INPUTS_NO_SOLVER" and
            terminal["schema"] == "p196.n50-center12-head6.preparation-result.v1" and
            terminal["returncode"] == 0 and terminal["process_calls"] == 1 and
            terminal["encoder_entry_observed"] is True and terminal["verified"] == readback and
            terminal["solver_calls"] == terminal["native_proof_calls"] == 0,
            "original n50 center12/head6 preparation01 did not qualify")
    require(readback["preparation_pin"] == FIXED["input_pins"]["preparation"] and
            readback["cnf_pin"] == FIXED["input_pins"]["cnf"] and
            readback["variables"] == FIXED["variables"] and
            readback["clauses"] == FIXED["clauses"] and
            readback["literals"] == FIXED["literals"] and
            readback["original_prefix"] == FIXED["original_prefix"] and
            readback["application_clause_count"] == len(FIXED["application_clauses"]) and
            readback["emitted_application_clause_counts"] == FIXED["emitted_application_clause_counts"] and
            readback["requested_bit_pin_counts"] == FIXED["requested_bit_pin_counts"] and
            readback["original_prefix_cnf_pin"] == FIXED["original_prefix_cnf_pin"] and
            readback["application_suffix_matches"] is True and
            readback["whole_original_prefix_verified"] is True and
            readback["original_initial_domain_clauses_verified"] is True and
            readback["original_hard_return_verified"] is True and
            readback["whole_source_inverse_verified"] is True and
            readback["source_inverse_pin"] == FIXED["input_pins"]["encoder_inverse"] and
            readback["all_state_count"] == readback["middle_binding_count"] == 241 and
            readback["middle_bindings_verified"] is True and
            readback["head_binding"] == FIXED["head_binding"] and
            readback["head_binding_verified"] is True and
            readback["added_variables"] == readback["added_nodes"] == 0 and
            readback["all_mass"] is True and
            readback["center_filter"] == FIXED["center_filter"] and
            readback["positive_filters"] == FIXED["positive_filters"] and
            readback["hard_final_equality"] is True and
            readback["intermediate_distinct"] is True and
            readback["checkpoint_count"] == 4 and readback["original_flag_count"] == 240 and
            readback["encoder_calls"] == 1 and readback["solver_calls"] == 0,
            "original input readback binding differs")
    require(custody["cnf"] == FIXED["input_pins"]["cnf"] and
            custody["whole_cnf_readback"] is True and custody["concatenation_verified"] is True and
            custody["ordinary_git_creation"] is False,
            "original artifact-file custody differs")

def child_limits(cpu):
    os.setsid()
    os.sched_setaffinity(0, {cpu})
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_AS, (FIXED["limits"]["as_bytes"],) * 2)
    resource.setrlimit(resource.RLIMIT_CPU, (FIXED["limits"]["cpu_seconds"],) * 2)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--descriptor", required=True)
    parser.add_argument("--authorization", required=True)
    parser.add_argument("--inputs-dir", required=True)
    parser.add_argument("--input-artifact-evidence", required=True)
    parser.add_argument("--tools-root", required=True)
    parser.add_argument("--runtime-evidence", required=True)
    parser.add_argument("--work-base", required=True)
    args = parser.parse_args()
    base = Path(args.work_base).resolve()
    base.mkdir(parents=True, exist_ok=True)
    work = base / ATTEMPT
    work.mkdir(exist_ok=False)
    result = {
        "schema": "p196.n50-center12-head6-native-cadical-result.v1",
        "attempt_id": ATTEMPT,
        "status": "PRECHECK_STARTED_NO_SOLVER_ENTRY",
        "solver_calls": 0,
        "formal_Lean_acceptance": False,
        "formal_witness_available": False,
        "candidate_status": "ABSENT",
        "candidate_lean_pin": None,
        "candidate_imported_audit_pin": None,
        "literal196_entry_claim": False,
        "previous_consumed_attempts": FIXED["prior_consumed_attempts"],
        "limits": FIXED["limits"],
        "started_utc": datetime.now(timezone.utc).isoformat(),
    }
    save_json(work / "RESULT.json", result)
    proc = None
    try:
        def handle_sigterm(signum, _frame):
            raise InterruptedError("received SIGTERM; outcome remains UNKNOWN")
        signal.signal(signal.SIGTERM, handle_sigterm)
        descriptor_path = Path(args.descriptor).resolve()
        authorization_path = Path(args.authorization).resolve()
        descriptor_raw = descriptor_path.read_bytes()
        authorization_raw = authorization_path.read_bytes()
        cfg = json.loads(descriptor_raw)
        authorization = json.loads(authorization_raw)
        descriptor_pin = pin_bytes(descriptor_raw)
        authorization_pin = pin_bytes(authorization_raw)
        runner_pin = pin_file(Path(__file__).resolve())
        require(cfg["attempt_id"] == ATTEMPT and cfg["maximum_solver_calls"] == 1,
                "wrong attempt descriptor")
        require(cfg["fixed"] == FIXED, "descriptor/frozen inputs differ")
        require_qualified_input_binding()
        require(exact_pin(runner_pin, cfg["runner"]["pin"]), "runner identity mismatch")
        require(authorization["schema"] == "p196.exact-native-sat-entry-authorization.v1" and
                authorization["status"] == "AUTHORIZED_SINGLE_NATIVE_ATTEMPT" and
                authorization["owner"] == "/root" and
                authorization["attempt_id"] == ATTEMPT and
                authorization["maximum_solver_calls"] == 1 and
                isinstance(authorization["grant_ref"], str) and
                bool(authorization["grant_ref"].strip()),
                "new exact Root entry grant is absent")
        require(exact_pin(descriptor_pin, authorization["descriptor_pin"]),
                "grant does not bind this descriptor")
        require(authorization["cnf_pin"] == FIXED["input_pins"]["cnf"] and
                authorization["solver_sha256"] == FIXED["solver"]["manifest_row"]["sha256"] and
                authorization["preparation_artifact"] == FIXED["preparation_artifact"],
                "grant input/solver/original-artifact mismatch")
        stage_exact(descriptor_path, work / "DESCRIPTOR.json", descriptor_pin)
        stage_exact(authorization_path, work / "AUTHORIZATION.json", authorization_pin)
        receipt_path, metadata_path = verify_preparation_artifact(args.input_artifact_evidence)
        stage_exact(receipt_path, work / "INPUT_TRANSPORT.json", pin_file(receipt_path))
        stage_exact(metadata_path, work / "ARTIFACT_METADATA.json", pin_file(metadata_path))
        inputs = work / "inputs"
        inputs.mkdir()
        staged = {}
        for name, filename in FIXED["input_names"].items():
            target = inputs / filename
            staged[name] = stage_exact(Path(args.inputs_dir).resolve() / filename,
                                      target, FIXED["input_pins"][name])
        prep = load_json(inputs / FIXED["input_names"]["preparation"])
        validate_preparation(prep)
        source_inverse_readback = verify_source_inverse(inputs, prep)
        verify_preparation_readback(inputs)
        prepared_histogram = prep["generated_instance"]["clause_length_histogram"]
        cnf = inputs / FIXED["input_names"]["cnf"]
        application_readback = verify_application_clause_file(cnf, prep)
        save_json(work / "APPLICATION_PREFIX_VALIDATION.json", application_readback)
        initial_cnf = dimacs_summary(cnf, expected_clause_histogram=prepared_histogram)
        save_json(work / "INPUT_VALIDATION.json", {
            "status": "PASSED",
            "input_pins": staged,
            "dimacs": initial_cnf,
            "port_row": FIXED["ports_pin"],
            "signed_lap_checkpoints": prep["generated_instance"]["lapHalves"],
            "signed_state_metadata_source": FIXED["preparation_metadata_source"],
            "all_state_count": len(prep["generated_instance"]["stateRows"]),
            "middle_binding_count": len(prep["generated_instance"]["middle_bindings"]),
            "head_binding": FIXED["head_binding"],
            "original_prefix_cnf_pin": FIXED["original_prefix_cnf_pin"],
            "source_inverse_readback": source_inverse_readback,
            "application_readback": application_readback,
            "center_filter": FIXED["center_filter"],
            "positive_filters": FIXED["positive_filters"],
            "selected_mass_filters": [],
            "hard_final_equality_required": True,
            "intermediate_distinct_required": True,
            "original_preparation_artifact": FIXED["preparation_artifact"],
            "encoder_invocations": 0,
            "original_map_invocations_before_SAT": 0,
        })

        evidence = Path(args.runtime_evidence).resolve()
        runtime_path = evidence / "runtime.json"
        runtime = load_json(runtime_path)
        require(runtime["status"] == "PASSED" and
                runtime["artifact"]["id"] == FIXED["solver"]["artifact_id"] and
                runtime["artifact"]["run_id"] == FIXED["solver"]["original_run_id"] and
                runtime["toolchain"] == "leanprover/lean4:v4.19.0" and
                runtime["tool_builds"] == runtime["provider_compilations"] ==
                runtime["provider_replays"] == 0 and
                runtime["host_library_substitution"] is False,
                "exact tools-only restoration has not passed")
        manifest_path = evidence / "runtime-originals" / "runtime_manifest.json"
        manifest_pin = pin_file(manifest_path)
        require(exact_pin(manifest_pin, FIXED["solver"]["manifest"]),
                "original full runtime manifest identity mismatch")
        manifest = load_json(manifest_path)
        selected = [row for row in manifest["files"]
                    if row["path"] == FIXED["solver"]["manifest_row"]["path"]]
        require(len(selected) == 1, "nonunique/missing original solver manifest row")
        row = selected[0]
        expected = FIXED["solver"]["manifest_row"]
        require(row["type"] == "file" and all(row[key] == expected[key]
                for key in ("path", "mode", "bytes", "sha256")),
                "original solver row mismatch")
        tools_root = Path(args.tools_root).resolve()
        tool_path = tools_root / row["path"]
        require(not tool_path.is_symlink() and stat.S_ISREG(tool_path.lstat().st_mode),
                "solver is not an original regular file")
        solver = tool_path.resolve(strict=True)
        require(solver.is_relative_to(tools_root), "solver escapes restored tools root")
        require(stat.S_IMODE(solver.stat().st_mode) == row["mode"],
                "solver mode mismatch")
        solver_pin = pin_file(solver)
        require(solver_pin["bytes"] == row["bytes"] and
                solver_pin["sha256"] == row["sha256"], "solver bytes changed")
        stage_exact(runtime_path, work / "RUNTIME_RECEIPT.json", pin_file(runtime_path))
        save_json(work / "TOOL_CUSTODY.json", {
            "status": "PASSED",
            "original_manifest": manifest_pin,
            "original_manifest_row": row,
            "solver_path": str(solver),
            "actual_solver_pin": solver_pin,
            "runtime_receipt_pin": pin_file(runtime_path),
            "runtime_artifact_id": FIXED["solver"]["artifact_id"],
            "solver_version_probes": 0,
            "provider_builds": 0,
            "provider_replays": 0,
        })

        allowed_cpus = sorted(os.sched_getaffinity(0))
        require(bool(allowed_cpus), "no available CPU")
        cpu = allowed_cpus[0]
        argv = [str(solver), str(cnf)]
        env = {"LANG": "C", "LC_ALL": "C", "PATH": "/usr/bin:/bin"}
        entry = {
            "schema": "p196.exact-native-sat-start.v1",
            "attempt_id": ATTEMPT,
            "status": "ENTRY_REQUESTED_OUTCOME_UNKNOWN",
            "entry_time_utc": datetime.now(timezone.utc).isoformat(),
            "descriptor_pin": descriptor_pin,
            "authorization_pin": authorization_pin,
            "grant_ref": authorization["grant_ref"],
            "runner_pin": runner_pin,
            "input_pins": staged,
            "solver_pin": solver_pin,
            "argv": argv,
            "cwd": str(work),
            "environment": env,
            "limits": FIXED["limits"],
            "cpu_affinity": [cpu],
            "maximum_solver_calls": 1,
            "retry_policy": "NONE",
        }
        save_json(work / "ENTRY_LATCH.json", entry, exclusive=True)
        save_json(work / "START.json", entry, exclusive=True)
        result.update(status="SOLVER_ENTRY_REQUESTED_UNKNOWN", solver_calls=1)
        save_json(work / "RESULT.json", result)
        stdout_path = work / "solver.stdout"
        stderr_path = work / "solver.stderr"
        timed_out = False
        before_usage = resource.getrusage(resource.RUSAGE_CHILDREN)
        begun = time.monotonic()
        with stdout_path.open("xb") as stdout, stderr_path.open("xb") as stderr:
            proc = subprocess.Popen(argv, cwd=str(work), env=env,
                                    stdin=subprocess.DEVNULL, stdout=stdout, stderr=stderr,
                                    preexec_fn=lambda: child_limits(cpu))
            try:
                remaining = max(0.0, FIXED["limits"]["wall_seconds"] -
                                (time.monotonic() - begun))
                exit_code = proc.wait(timeout=remaining)
            except subprocess.TimeoutExpired:
                timed_out = True
                os.killpg(proc.pid, signal.SIGKILL)
                exit_code = proc.wait(timeout=10)
        after_usage = resource.getrusage(resource.RUSAGE_CHILDREN)
        terminal = {
            "status": "TIMEOUT_UNKNOWN" if timed_out else "PROCESS_TERMINATED",
            "exit_code": exit_code,
            "wall_seconds": time.monotonic() - begun,
            "cpu_user_seconds": after_usage.ru_utime - before_usage.ru_utime,
            "cpu_system_seconds": after_usage.ru_stime - before_usage.ru_stime,
            "maxrss_kib_cumulative_children": after_usage.ru_maxrss,
            "stdout": pin_file(stdout_path),
            "stderr": pin_file(stderr_path),
            "original_argv": argv,
            "original_cwd": str(work),
        }
        save_json(work / "SOLVER_TERMINAL.json", terminal)
        result["terminal"] = terminal
        require(exact_pin(pin_file(cnf), staged["cnf"]), "CNF changed during solve")
        require(pin_file(solver) == solver_pin, "solver changed during solve")
        if timed_out or exit_code not in (10, 20):
            result.update(status="UNKNOWN_NO_EXCLUSION", reason="timeout_or_nonterminal_exit")
            return 2

        parsed = parse_native_output(stdout_path, exit_code)
        if parsed["kind"] == "UNSAT":
            result.update(
                status="COMPUTATIONAL_RESTRICTED_UNSAT_UNCERTIFIED",
                solver_status="UNSAT",
                proof_certificate=None,
                formal_exclusion=False,
                restriction_scope={
                    "n": 50, "u": 0, "laps": 3,
                    "hard_final_equality_required": True,
                    "intermediate_distinct_required": True,
                    "actual_center_filter": FIXED["center_filter"],
                    "selected_mass_filters": [],
                    "positive_filters": FIXED["positive_filters"],
                },
            )
            return 0
        model = parsed["model"]
        model_literals = [i if model[i] == 1 else -i
                          for i in range(1, FIXED["variables"] + 1)]
        save_json(work / "MODEL.json", {
            "status": "COMPLETE_PARSED_SAT_ASSIGNMENT",
            "variables": FIXED["variables"],
            "literals": model_literals,
            "same_assignment_repetitions": parsed["same_assignment_repetitions"],
        })
        checked = dimacs_summary(cnf, model, expected_clause_histogram=prepared_histogram)
        save_json(work / "CLAUSE_VALIDATION.json", checked)
        require(checked["unsatisfied_clauses"] == 0, "SAT model violates frozen CNF")
        candidate = validate_original_candidate(prep, model)
        save_json(work / "CANDIDATE.json", candidate)
        candidate_text = lean_candidate(candidate)
        with (work / "Candidate.lean").open("xb") as stream:
            stream.write(candidate_text.encode("utf-8"))
            stream.flush()
            os.fsync(stream.fileno())
        with (work / "CandidateImportedAudit.lean").open("xb") as stream:
            stream.write(lean_candidate_audit().encode("utf-8"))
            stream.flush()
            os.fsync(stream.fileno())
        result.update(
            status="SAT_VALIDATED_COMPUTATIONAL_CANDIDATE_LEAN_PENDING",
            solver_status="SAT",
            validated_model_variables=FIXED["variables"],
            validated_CNF_clauses=FIXED["clauses"],
            original_compatible_laps=3,
            original_validated_steps=240,
            original_selected_closure=True,
            candidate_period=3,
            first_lap_distinct=True,
            second_lap_distinct=True,
            three_cores_distinct=True,
            all_middle_states_validated=241,
            actual_head25=candidate["actual_head25"],
            head25_signed_bits=FIXED["head_binding"]["signed_bits"],
            candidate_status="VALIDATED_COMPUTATIONAL_CANDIDATE_LEAN_PENDING",
            least_period_claim=False,
            candidate_lean_pin=pin_file(work / "Candidate.lean"),
            candidate_imported_audit_pin=pin_file(work / "CandidateImportedAudit.lean"),
            hard_final_equality_required=True,
            intermediate_distinct_required=True,
            selected_mass_filters=[],
            positive_filters=FIXED["positive_filters"],
            center_filter=FIXED["center_filter"],
            inner_port_binding_claim=False,
            formal_exclusion=False,
            original_scalar_validator="direct_integer_transcription_of_pinned_compactMap_only",
        )
        return 0
    except BaseException as error:
        if proc is not None and proc.poll() is None:
            try:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.wait(timeout=10)
            except BaseException as cleanup_error:
                result["child_cleanup_error"] = repr(cleanup_error)
        result.update(
            status="UNKNOWN_NO_EXCLUSION" if result["solver_calls"] else
                   "PRECHECK_BLOCKED_NO_SOLVER_ENTRY",
            error={"type": type(error).__name__, "message": str(error),
                   "traceback": traceback.format_exc()},
            formal_exclusion=False,
        )
        return 2
    finally:
        result["ended_utc"] = datetime.now(timezone.utc).isoformat()
        try:
            outputs = []
            for path in sorted(work.rglob("*")):
                if path.is_file() and path.name not in ("RESULT.json", "OUTPUT_MANIFEST.json") \
                        and not path.name.endswith(".tmp"):
                    require(not path.is_symlink(), "unexpected output symlink")
                    outputs.append({"relative_path": path.relative_to(work).as_posix(),
                                    "original_local_path": str(path), "pin": pin_file(path)})
            manifest_pin = save_json(work / "OUTPUT_MANIFEST.json", {
                "schema": "p196.exact-native-sat-output-manifest.v1",
                "attempt_id": ATTEMPT,
                "outputs": outputs,
                "original_receipt_paths_rewritten": False,
                "cleanup_performed": False,
            })
            result["output_manifest_pin"] = manifest_pin
        except BaseException as export_error:
            result["output_manifest_error"] = repr(export_error)
            result["status"] = "UNKNOWN_NO_EXCLUSION" if result["solver_calls"] else \
                               "PRECHECK_BLOCKED_NO_SOLVER_ENTRY"
        save_json(work / "RESULT.json", result)
        print(json.dumps({
            "attempt_id": ATTEMPT,
            "status": result["status"],
            "solver_calls": result["solver_calls"],
            "result_path": str(work / "RESULT.json"),
            "result_pin": pin_file(work / "RESULT.json"),
        }, sort_keys=True), flush=True)
        if "output_manifest_error" in result:
            return 2

if __name__ == "__main__":
    sys.exit(main())
