#!/usr/bin/env python3
"""One separately authorized CaDiCaL attempt on n48/u0, two laps, all mass classes,
with original C160=C0, C80!=C0 and a qualified original input artifact.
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

FIXED = json.loads(r'''{"attempt_id":"n48-u0-two-lap-distinct-cadical-original01","n":48,"u":0,"laps":2,"variables":198725,"clauses":682614,"literals":1822157,"input_pins":{"cnf":{"git_blob":"2562ce6a972922e46acfcf25aac4819420486800","bytes":14064199,"sha256":"fbda6ac0373376bedd574fa9c6fb1ec2e89e37445080b1e44fd24c964c369874"},"preparation":{"git_blob":"30cd8e325c95b77f27ea463df11201a481006238","bytes":91966,"sha256":"1053e4230ed441bc58846de64cde40695be6647d2e8c8741406550874bab20f3"},"encoder":{"git_blob":"478b13b64c5a835662419b282ce5ad4c75a4fc4b","bytes":4620,"sha256":"ab5481df406a645c9085167b376bfb6794f6b05283b8fc7f09f5a88c81c6d389"},"original_map":{"git_blob":"3ee40d62abf8e3d1b5e01994ea5ea78869a9e0a8","bytes":2659,"sha256":"6bc40f61db41ec159217fa1cb78380d3ae7cafc590039c7601badeffd8fce263"},"encoder_base":{"git_blob":"142f72f5136450cf9b83c9b158374949b106e5fa","bytes":3928,"sha256":"77f6ee9917887d0b68711f5cea2e77354350b68ebe2dbbc466a4ba9e32879bfe"},"encoder_inverse":{"git_blob":"11c394b27e1871d8331825b86741d55d96d003b8","bytes":2778,"sha256":"908f1b4327bf005ad750689ccede3d65af8496389a1dee94c88762809e88bb01"},"ports":{"git_blob":"f11a3e71e70cce35020e5bf55aada6f1f578d31a","bytes":642,"sha256":"e13558b33243d7a64eed2a4f145e4d471aceb2d70da85d3598e3626e1450d6b4"},"renderer":{"git_blob":"691dbbebada9eba6f230211144976693934d95f7","bytes":3373,"sha256":"5d9c7d715f5e94f199909cef4e589435e583d5ecb4e60faa40b24e78b9c59658"},"input_readback":{"git_blob":"3a515ce8b00df2c24beb87c9e9ef0cfbc577e7b7","bytes":2690,"sha256":"9593ba48451adc7cd97fcd1c57800a037cfecf75c02c00b320dc8b05eb88b508"},"generation_result":{"git_blob":"051fd032d0925f1e2241339334cb2e6d7fedc622","bytes":3316,"sha256":"f20f7da49f5fad77b45c6d70e2fe46610436f15198b350aac40bd9de247b1a19"},"cnf_custody":{"git_blob":"c232bfb4b088887b5b535340384667ef253ed583","bytes":4356,"sha256":"1cdb3fac4d21fb741b148ab6a879485cc81021a6f91346d5c7001a04065610b9"}},"input_names":{"cnf":"instance.cnf","preparation":"PREPARATION.json","encoder":"encoder_two_lap48.js","original_map":"original_compact_map.js","encoder_base":"encoder_original.js","encoder_inverse":"ENCODER_INVERSE.json","ports":"PORTS.json","renderer":"render_candidate.js","input_readback":"INPUT_READBACK.json","generation_result":"GENERATION_RESULT.json","cnf_custody":"CNF_CUSTODY.json"},"initialHalf":[[2,3,4,5,6],[7,8,9,10,11],[12,13,14,15,16],[17,18,19,20,21],[22,23,24,25,26],[27,28,29,30,31],[32,33,34,35,36],[37,38,39,40,41],[42,43,44,45,46],[47,48,49,50,51],[52,53,54,55,56],[57,58,59,60,61],[62,63,64,65,66],[67,68,69,70,71],[72,73,74,75,76],[77,78,79,80,81],[82,83,84,85,86],[87,88,89,90,91],[92,93,94,95,96],[97,98,99,100,101],[102,103,104,105,106],[107,108,109,110,111],[112,113,114,115,116],[117,118,119,120,121]],"ports":[[1,1,8],[1,1,0],[0,0,6],[1,1,0],[0,0,0],[0,0,0],[0,1,5],[1,1,0],[0,0,1],[0,0,0],[0,1,0],[1,0,0],[0,0,3],[1,0,0],[0,1,1],[0,0,0],[1,1,8],[1,1,0],[0,0,5],[0,0,0],[1,1,3],[0,0,0],[1,1,7],[1,1,0],[1,1,5],[0,0,0],[1,1,6],[0,1,0],[1,0,0],[0,1,0],[1,1,2],[1,0,0],[0,1,8],[1,1,0],[0,0,5],[1,0,0],[0,1,3],[1,1,0],[0,0,4],[1,1,0],[0,0,2],[0,0,0],[0,0,7],[0,1,0],[1,0,4],[1,0,0],[0,1,4],[1,1,0],[0,0,7],[0,1,0],[1,0,5],[1,0,0],[0,1,3],[0,1,0],[1,0,1],[0,0,0],[0,1,4],[0,0,0],[1,1,8],[0,1,0],[1,1,2],[1,0,0],[0,1,2],[0,0,0],[1,1,6],[0,0,0],[1,1,9],[1,1,0],[1,0,4],[0,1,0],[1,0,7],[1,1,0],[1,0,8],[1,1,0],[1,0,5],[0,1,0],[1,0,2],[1,0,0],[0,0,1],[0,0,0]],"ports_pin":{"git_blob":"f11a3e71e70cce35020e5bf55aada6f1f578d31a","bytes":642,"sha256":"e13558b33243d7a64eed2a4f145e4d471aceb2d70da85d3598e3626e1450d6b4"},"solver":{"artifact_id":17786433755,"original_run_id":51633588102,"manifest":{"git_blob":"fe59cc889495bd7c2e6adbab6080b03d8fcdf431","bytes":1755326,"sha256":"7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"},"manifest_row":{"path":"runtime/toolchain/bin/cadical","kind":"regular_file","mode":493,"bytes":1405384,"sha256":"3c7d860b0492309be6ebb54d60e68841a06d2cf92e833ef033d13aa666e1a80c"},"authority":"Root fully fetched and verified manifest; no binary/version call in this lane"},"limits":{"cpus":1,"as_bytes":8589934592,"cpu_seconds":900,"wall_seconds":960},"lean_consumer":{"bytes":4793,"git_blob":"18f617062bf4b5ad52d143fd994a8631e40e5c27","sha256":"2e7ba6175a0e4f255748428bc616de081b3c2f0a8685182057db3011d3c0ed07"},"selected_mass_filters":[],"prior_consumed_attempts":{"n24_one_lap":"3bdb0454c8531ee72317dd0102cc8b5040ea53b5","n16_three_lap_mass02":"7493e0c59a68d02ac734e5277d3e4e5fc0545271","n24_JS_memory256":"5b8bd4cd192aae98b23ef0ca156c49f442f7f240","n24_three_lap_allmass":"289ea4e436f8dddee9fe3410486cf41a27fab67c","n48_generation01_unknown":"3f70b57052cce66c71af57af6faa0ff9b6764a3f","n48_time25_head6_native":"e3880be159df3115fbf6b504295b9a0abcca8779","n48_time25head8_time45head9_native":"015dcd2c3e850d468b125ecc7494cb9d9ce07b9b","n64_six_return":"615c960339f6d8e38a780abdd88850808df0df92","n64_exact_head":"beaf9386789c91e187323219b67298970870463b"},"preparation_artifact":{"status":"QUALIFIED_ORIGINAL_N48_TWO_LAP_PREPARATION01_ARTIFACT","repository":"taco-jpg/p196-algorithm","generation_attempt_id":"n48-u0-two-lap-distinct-inputs-original01","run_id":52888444495,"head_sha":"2cd1e56935864594005652a0d0f57a48e0172351","artifact_id":18298875312,"artifact_name":"p196-root197-n48-two-lap-preparation01-52888444495-attempt-1","archive_pin":{"bytes":28354939,"sha256":"8285b2bb6d379265b59d9bfa87beefa094bae83838e5c5b594c2818d8542d055"},"exact_members":{"instance.cnf":{"member":"p196-n48-two-lap-generated01/outputs/instance.cnf","pin":{"git_blob":"2562ce6a972922e46acfcf25aac4819420486800","bytes":14064199,"sha256":"fbda6ac0373376bedd574fa9c6fb1ec2e89e37445080b1e44fd24c964c369874"}},"PREPARATION.json":{"member":"p196-n48-two-lap-generated01/outputs/PREPARATION.json","pin":{"git_blob":"30cd8e325c95b77f27ea463df11201a481006238","bytes":91966,"sha256":"1053e4230ed441bc58846de64cde40695be6647d2e8c8741406550874bab20f3"}},"encoder_two_lap48.js":{"member":"p196-n48-two-lap-generated01/inputs/encoder_two_lap48.js","pin":{"git_blob":"478b13b64c5a835662419b282ce5ad4c75a4fc4b","bytes":4620,"sha256":"ab5481df406a645c9085167b376bfb6794f6b05283b8fc7f09f5a88c81c6d389"}},"original_compact_map.js":{"member":"p196-n48-two-lap-generated01/inputs/original_compact_map.js","pin":{"git_blob":"3ee40d62abf8e3d1b5e01994ea5ea78869a9e0a8","bytes":2659,"sha256":"6bc40f61db41ec159217fa1cb78380d3ae7cafc590039c7601badeffd8fce263"}},"encoder_original.js":{"member":"p196-n48-two-lap-generated01/inputs/encoder_original.js","pin":{"git_blob":"142f72f5136450cf9b83c9b158374949b106e5fa","bytes":3928,"sha256":"77f6ee9917887d0b68711f5cea2e77354350b68ebe2dbbc466a4ba9e32879bfe"}},"ENCODER_INVERSE.json":{"member":"p196-n48-two-lap-generated01/inputs/ENCODER_INVERSE.json","pin":{"git_blob":"11c394b27e1871d8331825b86741d55d96d003b8","bytes":2778,"sha256":"908f1b4327bf005ad750689ccede3d65af8496389a1dee94c88762809e88bb01"}},"PORTS.json":{"member":"p196-n48-two-lap-generated01/inputs/PORTS.json","pin":{"git_blob":"f11a3e71e70cce35020e5bf55aada6f1f578d31a","bytes":642,"sha256":"e13558b33243d7a64eed2a4f145e4d471aceb2d70da85d3598e3626e1450d6b4"}},"render_candidate.js":{"member":"p196-n48-two-lap-generated01/inputs/render_candidate.js","pin":{"git_blob":"691dbbebada9eba6f230211144976693934d95f7","bytes":3373,"sha256":"5d9c7d715f5e94f199909cef4e589435e583d5ecb4e60faa40b24e78b9c59658"}},"INPUT_READBACK.json":{"member":"p196-n48-two-lap-generated01/outputs/INPUT_READBACK.json","pin":{"git_blob":"3a515ce8b00df2c24beb87c9e9ef0cfbc577e7b7","bytes":2690,"sha256":"9593ba48451adc7cd97fcd1c57800a037cfecf75c02c00b320dc8b05eb88b508"}},"GENERATION_RESULT.json":{"member":"p196-n48-two-lap-generated01/outputs/RESULT.json","pin":{"git_blob":"051fd032d0925f1e2241339334cb2e6d7fedc622","bytes":3316,"sha256":"f20f7da49f5fad77b45c6d70e2fe46610436f15198b350aac40bd9de247b1a19"}},"CNF_CUSTODY.json":{"member":"p196-n48-two-lap-generated01/outputs/CNF_CUSTODY.json","pin":{"git_blob":"c232bfb4b088887b5b535340384667ef253ed583","bytes":4356,"sha256":"1cdb3fac4d21fb741b148ab6a879485cc81021a6f91346d5c7001a04065610b9"}}},"maximum_archive_bytes":268435456,"maximum_extracted_bytes":268435456,"maximum_member_count":1024,"original_intake":{"git_blob":"7564a18a37b87f4a72da634fdbbac517d7acb9c2","bytes":32641,"sha256":"8d119d77f9881ee3be4b564f7d07e471a939380a8496db784055dec1746d2be8"}},"preparation_metadata_source":{"pin":{"git_blob":"30cd8e325c95b77f27ea463df11201a481006238","bytes":91966,"sha256":"1053e4230ed441bc58846de64cde40695be6647d2e8c8741406550874bab20f3"},"signed_lap_arrays":"generated_instance.lapHalves","clause_histogram":"generated_instance.clause_length_histogram","original_prefix":"generated_instance.twoLapApplication.originalPrefix","comparison_nodes":"generated_instance.comparison_nodes","difference_terms":"generated_instance.twoLapApplication.differenceTerms","application_clauses":"generated_instance.application_clauses","no_regeneration":true,"reused_comparison_nodes":"generated_instance.reused_comparison_nodes"},"positive_filters":[],"selected_filters":["C80 differs from C0; actual center otherwise unconstrained"],"original_prefix":{"variables":198605,"clauses":682133,"nodes":198484},"differenceTerms":[198606,198607,198608,198609,198610,198611,198612,198613,198614,198615,198616,198617,198618,198619,198620,198621,198622,198623,198624,198625,198626,198627,198628,198629,198630,198631,198632,198633,198634,198635,198636,198637,198638,198639,198640,198641,198642,198643,198644,198645,198646,198647,198648,198649,198650,198651,198652,198653,198654,198655,198656,198657,198658,198659,198660,198661,198662,198663,198664,198665,198666,198667,198668,198669,198670,198671,198672,198673,198674,198675,198676,198677,198678,198679,198680,198681,198682,198683,198684,198685,198686,198687,198688,198689,198690,198691,198692,198693,198694,198695,198696,198697,198698,198699,198700,198701,198702,198703,198704,198705,198706,198707,198708,198709,198710,198711,198712,198713,198714,198715,198716,198717,198718,198719,198720,198721,198722,198723,198724,198725],"comparison_nodes":[{"z":198606,"op":"xor","a":2,"b":98956},{"z":198607,"op":"xor","a":3,"b":98959},{"z":198608,"op":"xor","a":4,"b":98964},{"z":198609,"op":"xor","a":5,"b":98969},{"z":198610,"op":"xor","a":-98972,"b":6},{"z":198611,"op":"xor","a":7,"b":98973},{"z":198612,"op":"xor","a":8,"b":98976},{"z":198613,"op":"xor","a":9,"b":98981},{"z":198614,"op":"xor","a":10,"b":98986},{"z":198615,"op":"xor","a":-98989,"b":11},{"z":198616,"op":"xor","a":12,"b":98990},{"z":198617,"op":"xor","a":13,"b":98993},{"z":198618,"op":"xor","a":14,"b":98998},{"z":198619,"op":"xor","a":15,"b":99003},{"z":198620,"op":"xor","a":-99006,"b":16},{"z":198621,"op":"xor","a":17,"b":99007},{"z":198622,"op":"xor","a":18,"b":99010},{"z":198623,"op":"xor","a":19,"b":99015},{"z":198624,"op":"xor","a":20,"b":99020},{"z":198625,"op":"xor","a":-99023,"b":21},{"z":198626,"op":"xor","a":22,"b":99024},{"z":198627,"op":"xor","a":23,"b":99027},{"z":198628,"op":"xor","a":24,"b":99032},{"z":198629,"op":"xor","a":25,"b":99037},{"z":198630,"op":"xor","a":-99040,"b":26},{"z":198631,"op":"xor","a":27,"b":99041},{"z":198632,"op":"xor","a":28,"b":99044},{"z":198633,"op":"xor","a":29,"b":99049},{"z":198634,"op":"xor","a":30,"b":99054},{"z":198635,"op":"xor","a":-99057,"b":31},{"z":198636,"op":"xor","a":32,"b":99058},{"z":198637,"op":"xor","a":33,"b":99061},{"z":198638,"op":"xor","a":34,"b":99066},{"z":198639,"op":"xor","a":35,"b":99071},{"z":198640,"op":"xor","a":-99074,"b":36},{"z":198641,"op":"xor","a":37,"b":99075},{"z":198642,"op":"xor","a":38,"b":99078},{"z":198643,"op":"xor","a":39,"b":99083},{"z":198644,"op":"xor","a":40,"b":99088},{"z":198645,"op":"xor","a":-99091,"b":41},{"z":198646,"op":"xor","a":42,"b":99092},{"z":198647,"op":"xor","a":43,"b":99095},{"z":198648,"op":"xor","a":44,"b":99100},{"z":198649,"op":"xor","a":45,"b":99105},{"z":198650,"op":"xor","a":-99108,"b":46},{"z":198651,"op":"xor","a":47,"b":99109},{"z":198652,"op":"xor","a":48,"b":99112},{"z":198653,"op":"xor","a":49,"b":99117},{"z":198654,"op":"xor","a":50,"b":99122},{"z":198655,"op":"xor","a":-99125,"b":51},{"z":198656,"op":"xor","a":52,"b":99126},{"z":198657,"op":"xor","a":53,"b":99129},{"z":198658,"op":"xor","a":54,"b":99134},{"z":198659,"op":"xor","a":55,"b":99139},{"z":198660,"op":"xor","a":-99142,"b":56},{"z":198661,"op":"xor","a":57,"b":99143},{"z":198662,"op":"xor","a":58,"b":99146},{"z":198663,"op":"xor","a":59,"b":99151},{"z":198664,"op":"xor","a":60,"b":99156},{"z":198665,"op":"xor","a":-99159,"b":61},{"z":198666,"op":"xor","a":62,"b":99160},{"z":198667,"op":"xor","a":63,"b":99163},{"z":198668,"op":"xor","a":64,"b":99168},{"z":198669,"op":"xor","a":65,"b":99173},{"z":198670,"op":"xor","a":-99176,"b":66},{"z":198671,"op":"xor","a":67,"b":99177},{"z":198672,"op":"xor","a":68,"b":99180},{"z":198673,"op":"xor","a":69,"b":99185},{"z":198674,"op":"xor","a":70,"b":99190},{"z":198675,"op":"xor","a":-99193,"b":71},{"z":198676,"op":"xor","a":72,"b":99194},{"z":198677,"op":"xor","a":73,"b":99197},{"z":198678,"op":"xor","a":74,"b":99202},{"z":198679,"op":"xor","a":75,"b":99207},{"z":198680,"op":"xor","a":-99210,"b":76},{"z":198681,"op":"xor","a":77,"b":99211},{"z":198682,"op":"xor","a":78,"b":99214},{"z":198683,"op":"xor","a":79,"b":99219},{"z":198684,"op":"xor","a":80,"b":99224},{"z":198685,"op":"xor","a":-99227,"b":81},{"z":198686,"op":"xor","a":82,"b":99228},{"z":198687,"op":"xor","a":83,"b":99231},{"z":198688,"op":"xor","a":84,"b":99236},{"z":198689,"op":"xor","a":85,"b":99241},{"z":198690,"op":"xor","a":-99244,"b":86},{"z":198691,"op":"xor","a":87,"b":99245},{"z":198692,"op":"xor","a":88,"b":99248},{"z":198693,"op":"xor","a":89,"b":99253},{"z":198694,"op":"xor","a":90,"b":99258},{"z":198695,"op":"xor","a":-99261,"b":91},{"z":198696,"op":"xor","a":92,"b":99262},{"z":198697,"op":"xor","a":93,"b":99265},{"z":198698,"op":"xor","a":94,"b":99270},{"z":198699,"op":"xor","a":95,"b":99275},{"z":198700,"op":"xor","a":-99278,"b":96},{"z":198701,"op":"xor","a":97,"b":99279},{"z":198702,"op":"xor","a":98,"b":99282},{"z":198703,"op":"xor","a":99,"b":99287},{"z":198704,"op":"xor","a":100,"b":99292},{"z":198705,"op":"xor","a":-99295,"b":101},{"z":198706,"op":"xor","a":102,"b":99296},{"z":198707,"op":"xor","a":103,"b":99299},{"z":198708,"op":"xor","a":104,"b":99304},{"z":198709,"op":"xor","a":105,"b":99309},{"z":198710,"op":"xor","a":-99312,"b":106},{"z":198711,"op":"xor","a":107,"b":99313},{"z":198712,"op":"xor","a":108,"b":99316},{"z":198713,"op":"xor","a":109,"b":99321},{"z":198714,"op":"xor","a":110,"b":99326},{"z":198715,"op":"xor","a":-99329,"b":111},{"z":198716,"op":"xor","a":112,"b":99330},{"z":198717,"op":"xor","a":113,"b":99333},{"z":198718,"op":"xor","a":114,"b":99338},{"z":198719,"op":"xor","a":115,"b":99343},{"z":198720,"op":"xor","a":-99346,"b":116},{"z":198721,"op":"xor","a":117,"b":99347},{"z":198722,"op":"xor","a":118,"b":99350},{"z":198723,"op":"xor","a":119,"b":99355},{"z":198724,"op":"xor","a":120,"b":99360},{"z":198725,"op":"xor","a":-99363,"b":121}],"application_clauses":[[-2,-98956,-198606],[2,98956,-198606],[2,-98956,198606],[-2,98956,198606],[-3,-98959,-198607],[3,98959,-198607],[3,-98959,198607],[-3,98959,198607],[-4,-98964,-198608],[4,98964,-198608],[4,-98964,198608],[-4,98964,198608],[-5,-98969,-198609],[5,98969,-198609],[5,-98969,198609],[-5,98969,198609],[98972,-6,-198610],[-98972,6,-198610],[-98972,-6,198610],[98972,6,198610],[-7,-98973,-198611],[7,98973,-198611],[7,-98973,198611],[-7,98973,198611],[-8,-98976,-198612],[8,98976,-198612],[8,-98976,198612],[-8,98976,198612],[-9,-98981,-198613],[9,98981,-198613],[9,-98981,198613],[-9,98981,198613],[-10,-98986,-198614],[10,98986,-198614],[10,-98986,198614],[-10,98986,198614],[98989,-11,-198615],[-98989,11,-198615],[-98989,-11,198615],[98989,11,198615],[-12,-98990,-198616],[12,98990,-198616],[12,-98990,198616],[-12,98990,198616],[-13,-98993,-198617],[13,98993,-198617],[13,-98993,198617],[-13,98993,198617],[-14,-98998,-198618],[14,98998,-198618],[14,-98998,198618],[-14,98998,198618],[-15,-99003,-198619],[15,99003,-198619],[15,-99003,198619],[-15,99003,198619],[99006,-16,-198620],[-99006,16,-198620],[-99006,-16,198620],[99006,16,198620],[-17,-99007,-198621],[17,99007,-198621],[17,-99007,198621],[-17,99007,198621],[-18,-99010,-198622],[18,99010,-198622],[18,-99010,198622],[-18,99010,198622],[-19,-99015,-198623],[19,99015,-198623],[19,-99015,198623],[-19,99015,198623],[-20,-99020,-198624],[20,99020,-198624],[20,-99020,198624],[-20,99020,198624],[99023,-21,-198625],[-99023,21,-198625],[-99023,-21,198625],[99023,21,198625],[-22,-99024,-198626],[22,99024,-198626],[22,-99024,198626],[-22,99024,198626],[-23,-99027,-198627],[23,99027,-198627],[23,-99027,198627],[-23,99027,198627],[-24,-99032,-198628],[24,99032,-198628],[24,-99032,198628],[-24,99032,198628],[-25,-99037,-198629],[25,99037,-198629],[25,-99037,198629],[-25,99037,198629],[99040,-26,-198630],[-99040,26,-198630],[-99040,-26,198630],[99040,26,198630],[-27,-99041,-198631],[27,99041,-198631],[27,-99041,198631],[-27,99041,198631],[-28,-99044,-198632],[28,99044,-198632],[28,-99044,198632],[-28,99044,198632],[-29,-99049,-198633],[29,99049,-198633],[29,-99049,198633],[-29,99049,198633],[-30,-99054,-198634],[30,99054,-198634],[30,-99054,198634],[-30,99054,198634],[99057,-31,-198635],[-99057,31,-198635],[-99057,-31,198635],[99057,31,198635],[-32,-99058,-198636],[32,99058,-198636],[32,-99058,198636],[-32,99058,198636],[-33,-99061,-198637],[33,99061,-198637],[33,-99061,198637],[-33,99061,198637],[-34,-99066,-198638],[34,99066,-198638],[34,-99066,198638],[-34,99066,198638],[-35,-99071,-198639],[35,99071,-198639],[35,-99071,198639],[-35,99071,198639],[99074,-36,-198640],[-99074,36,-198640],[-99074,-36,198640],[99074,36,198640],[-37,-99075,-198641],[37,99075,-198641],[37,-99075,198641],[-37,99075,198641],[-38,-99078,-198642],[38,99078,-198642],[38,-99078,198642],[-38,99078,198642],[-39,-99083,-198643],[39,99083,-198643],[39,-99083,198643],[-39,99083,198643],[-40,-99088,-198644],[40,99088,-198644],[40,-99088,198644],[-40,99088,198644],[99091,-41,-198645],[-99091,41,-198645],[-99091,-41,198645],[99091,41,198645],[-42,-99092,-198646],[42,99092,-198646],[42,-99092,198646],[-42,99092,198646],[-43,-99095,-198647],[43,99095,-198647],[43,-99095,198647],[-43,99095,198647],[-44,-99100,-198648],[44,99100,-198648],[44,-99100,198648],[-44,99100,198648],[-45,-99105,-198649],[45,99105,-198649],[45,-99105,198649],[-45,99105,198649],[99108,-46,-198650],[-99108,46,-198650],[-99108,-46,198650],[99108,46,198650],[-47,-99109,-198651],[47,99109,-198651],[47,-99109,198651],[-47,99109,198651],[-48,-99112,-198652],[48,99112,-198652],[48,-99112,198652],[-48,99112,198652],[-49,-99117,-198653],[49,99117,-198653],[49,-99117,198653],[-49,99117,198653],[-50,-99122,-198654],[50,99122,-198654],[50,-99122,198654],[-50,99122,198654],[99125,-51,-198655],[-99125,51,-198655],[-99125,-51,198655],[99125,51,198655],[-52,-99126,-198656],[52,99126,-198656],[52,-99126,198656],[-52,99126,198656],[-53,-99129,-198657],[53,99129,-198657],[53,-99129,198657],[-53,99129,198657],[-54,-99134,-198658],[54,99134,-198658],[54,-99134,198658],[-54,99134,198658],[-55,-99139,-198659],[55,99139,-198659],[55,-99139,198659],[-55,99139,198659],[99142,-56,-198660],[-99142,56,-198660],[-99142,-56,198660],[99142,56,198660],[-57,-99143,-198661],[57,99143,-198661],[57,-99143,198661],[-57,99143,198661],[-58,-99146,-198662],[58,99146,-198662],[58,-99146,198662],[-58,99146,198662],[-59,-99151,-198663],[59,99151,-198663],[59,-99151,198663],[-59,99151,198663],[-60,-99156,-198664],[60,99156,-198664],[60,-99156,198664],[-60,99156,198664],[99159,-61,-198665],[-99159,61,-198665],[-99159,-61,198665],[99159,61,198665],[-62,-99160,-198666],[62,99160,-198666],[62,-99160,198666],[-62,99160,198666],[-63,-99163,-198667],[63,99163,-198667],[63,-99163,198667],[-63,99163,198667],[-64,-99168,-198668],[64,99168,-198668],[64,-99168,198668],[-64,99168,198668],[-65,-99173,-198669],[65,99173,-198669],[65,-99173,198669],[-65,99173,198669],[99176,-66,-198670],[-99176,66,-198670],[-99176,-66,198670],[99176,66,198670],[-67,-99177,-198671],[67,99177,-198671],[67,-99177,198671],[-67,99177,198671],[-68,-99180,-198672],[68,99180,-198672],[68,-99180,198672],[-68,99180,198672],[-69,-99185,-198673],[69,99185,-198673],[69,-99185,198673],[-69,99185,198673],[-70,-99190,-198674],[70,99190,-198674],[70,-99190,198674],[-70,99190,198674],[99193,-71,-198675],[-99193,71,-198675],[-99193,-71,198675],[99193,71,198675],[-72,-99194,-198676],[72,99194,-198676],[72,-99194,198676],[-72,99194,198676],[-73,-99197,-198677],[73,99197,-198677],[73,-99197,198677],[-73,99197,198677],[-74,-99202,-198678],[74,99202,-198678],[74,-99202,198678],[-74,99202,198678],[-75,-99207,-198679],[75,99207,-198679],[75,-99207,198679],[-75,99207,198679],[99210,-76,-198680],[-99210,76,-198680],[-99210,-76,198680],[99210,76,198680],[-77,-99211,-198681],[77,99211,-198681],[77,-99211,198681],[-77,99211,198681],[-78,-99214,-198682],[78,99214,-198682],[78,-99214,198682],[-78,99214,198682],[-79,-99219,-198683],[79,99219,-198683],[79,-99219,198683],[-79,99219,198683],[-80,-99224,-198684],[80,99224,-198684],[80,-99224,198684],[-80,99224,198684],[99227,-81,-198685],[-99227,81,-198685],[-99227,-81,198685],[99227,81,198685],[-82,-99228,-198686],[82,99228,-198686],[82,-99228,198686],[-82,99228,198686],[-83,-99231,-198687],[83,99231,-198687],[83,-99231,198687],[-83,99231,198687],[-84,-99236,-198688],[84,99236,-198688],[84,-99236,198688],[-84,99236,198688],[-85,-99241,-198689],[85,99241,-198689],[85,-99241,198689],[-85,99241,198689],[99244,-86,-198690],[-99244,86,-198690],[-99244,-86,198690],[99244,86,198690],[-87,-99245,-198691],[87,99245,-198691],[87,-99245,198691],[-87,99245,198691],[-88,-99248,-198692],[88,99248,-198692],[88,-99248,198692],[-88,99248,198692],[-89,-99253,-198693],[89,99253,-198693],[89,-99253,198693],[-89,99253,198693],[-90,-99258,-198694],[90,99258,-198694],[90,-99258,198694],[-90,99258,198694],[99261,-91,-198695],[-99261,91,-198695],[-99261,-91,198695],[99261,91,198695],[-92,-99262,-198696],[92,99262,-198696],[92,-99262,198696],[-92,99262,198696],[-93,-99265,-198697],[93,99265,-198697],[93,-99265,198697],[-93,99265,198697],[-94,-99270,-198698],[94,99270,-198698],[94,-99270,198698],[-94,99270,198698],[-95,-99275,-198699],[95,99275,-198699],[95,-99275,198699],[-95,99275,198699],[99278,-96,-198700],[-99278,96,-198700],[-99278,-96,198700],[99278,96,198700],[-97,-99279,-198701],[97,99279,-198701],[97,-99279,198701],[-97,99279,198701],[-98,-99282,-198702],[98,99282,-198702],[98,-99282,198702],[-98,99282,198702],[-99,-99287,-198703],[99,99287,-198703],[99,-99287,198703],[-99,99287,198703],[-100,-99292,-198704],[100,99292,-198704],[100,-99292,198704],[-100,99292,198704],[99295,-101,-198705],[-99295,101,-198705],[-99295,-101,198705],[99295,101,198705],[-102,-99296,-198706],[102,99296,-198706],[102,-99296,198706],[-102,99296,198706],[-103,-99299,-198707],[103,99299,-198707],[103,-99299,198707],[-103,99299,198707],[-104,-99304,-198708],[104,99304,-198708],[104,-99304,198708],[-104,99304,198708],[-105,-99309,-198709],[105,99309,-198709],[105,-99309,198709],[-105,99309,198709],[99312,-106,-198710],[-99312,106,-198710],[-99312,-106,198710],[99312,106,198710],[-107,-99313,-198711],[107,99313,-198711],[107,-99313,198711],[-107,99313,198711],[-108,-99316,-198712],[108,99316,-198712],[108,-99316,198712],[-108,99316,198712],[-109,-99321,-198713],[109,99321,-198713],[109,-99321,198713],[-109,99321,198713],[-110,-99326,-198714],[110,99326,-198714],[110,-99326,198714],[-110,99326,198714],[99329,-111,-198715],[-99329,111,-198715],[-99329,-111,198715],[99329,111,198715],[-112,-99330,-198716],[112,99330,-198716],[112,-99330,198716],[-112,99330,198716],[-113,-99333,-198717],[113,99333,-198717],[113,-99333,198717],[-113,99333,198717],[-114,-99338,-198718],[114,99338,-198718],[114,-99338,198718],[-114,99338,198718],[-115,-99343,-198719],[115,99343,-198719],[115,-99343,198719],[-115,99343,198719],[99346,-116,-198720],[-99346,116,-198720],[-99346,-116,198720],[99346,116,198720],[-117,-99347,-198721],[117,99347,-198721],[117,-99347,198721],[-117,99347,198721],[-118,-99350,-198722],[118,99350,-198722],[118,-99350,198722],[-118,99350,198722],[-119,-99355,-198723],[119,99355,-198723],[119,-99355,198723],[-119,99355,198723],[-120,-99360,-198724],[120,99360,-198724],[120,-99360,198724],[-120,99360,198724],[99363,-121,-198725],[-99363,121,-198725],[-99363,-121,198725],[99363,121,198725],[198606,198607,198608,198609,198610,198611,198612,198613,198614,198615,198616,198617,198618,198619,198620,198621,198622,198623,198624,198625,198626,198627,198628,198629,198630,198631,198632,198633,198634,198635,198636,198637,198638,198639,198640,198641,198642,198643,198644,198645,198646,198647,198648,198649,198650,198651,198652,198653,198654,198655,198656,198657,198658,198659,198660,198661,198662,198663,198664,198665,198666,198667,198668,198669,198670,198671,198672,198673,198674,198675,198676,198677,198678,198679,198680,198681,198682,198683,198684,198685,198686,198687,198688,198689,198690,198691,198692,198693,198694,198695,198696,198697,198698,198699,198700,198701,198702,198703,198704,198705,198706,198707,198708,198709,198710,198711,198712,198713,198714,198715,198716,198717,198718,198719,198720,198721,198722,198723,198724,198725]],"original_prefix_cnf_pin":{"git_blob":"97c0a9a92b58114accf5914fc0cba4d0b110dc4a","bytes":14053941,"sha256":"c6b91425bb3290ac34f30586b6cf3565fa8884695d4077148ccb1b8784fc721e"},"reused_comparison_nodes":[]}''')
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
        require(len(core) == [47, 47, 48, 48][t % 4], "original width schedule mismatch")
        trace.append({"lap": lap_number, "step": t, "global_step": 80 * lap_number + t,
                      "port": [lo, hi, delay], "input": before, "normalized": normalized,
                      "final_carry": carry, "carry_ok": carry_ok, "delay_ok": delay_ok,
                      "output": list(core)})
    return {"C": core, "carryFailures": carry_failures, "delayFailures": delay_failures,
            "firstFailure": first_failure,
            "ok": carry_failures == 0 and delay_failures == 0, "trace": trace}

def validate_original_candidate(preparation, model):
    z = preparation["generated_instance"]
    halves = [decode_half(bits, model) for bits in z["lapHalves"]]
    boundaries = [h + list(reversed(h)) for h in halves]
    require(len(boundaries) == 3 and all(len(c) == 48 for c in boundaries),
            "wrong checkpoint widths")
    ports = preparation["original_donor_binding"]["selected_ports"]
    current = boundaries[0]
    laps = []
    for lap in range(2):
        result = compact_map_original_semantics(current, ports, lap)
        require(result["ok"], "original compatibility failed at lap " + str(lap))
        require(result["C"] == boundaries[lap + 1],
                "model/original-map checkpoint mismatch at lap " + str(lap + 1))
        laps.append(result)
        current = result["C"]
    require(boundaries[2] == boundaries[0], "actual C160 differs from C0")
    require(boundaries[1] != boundaries[0], "actual C80 equals C0")
    def truth(lit):
        return model[abs(lit)] == (1 if lit > 0 else 2)
    difference_truths = []
    terms = z["twoLapApplication"]["differenceTerms"]
    for index, (initial, middle) in enumerate(zip(
            [lit for row in z["initialHalf"] for lit in row],
            [lit for row in z["lapHalves"][1] for lit in row])):
        expected = truth(initial) != truth(middle)
        require(truth(terms[index]) == expected,
                "comparison literal does not match actual checkpoint bits")
        difference_truths.append(expected)
    require(any(difference_truths), "complete assignment has no intermediate mismatch")
    residues = [sum(h) % 9 for h in halves]
    return {"status": "VALIDATED_COMPUTATIONAL_CANDIDATE_NOT_LEAN_PROOF",
            "u": 0, "n": 48, "halves": halves, "rows": boundaries,
            "half_mass_mod9": residues, "selected_mass_filters": [], "laps": laps,
            "all_two_flags": [r["ok"] for r in laps],
            "candidate_period": 2, "candidate_rows": boundaries,
            "selected_exact_closure": True, "first_lap_distinct": True,
            "difference_terms": terms, "difference_truths": difference_truths,
            "least_period_claim": False, "positive_filters": [],
            "hard_final_equality_required": True,
            "Lean_status": "NOT_EXECUTED", "literal196_entry_claim": False}

def lean_candidate(candidate):
    rows = candidate["rows"]
    require(len(rows) == 3 and rows[2] == rows[0] and rows[1] != rows[0],
            "invalid literal two-lap table")
    require(all(len(row) == 48 and row == list(reversed(row)) and
                all(type(x) is int and 0 <= x <= 18 for x in row) for row in rows),
            "invalid literal width48 coefficient row")
    def literal(row):
        return "[" + ", ".join(str(x) for x in row) + "]"
    lines = [
        "import CompactArbitraryCycle",
        "namespace Root197TwoLap48",
        "open Agent120.Neutral LatticeBand P8UniversalPump Rec0Rotation",
        "open Rec0Rotation.CompactArbitraryCycle",
        "set_option autoImplicit false",
        "set_option Elab.async false",
        "set_option maxRecDepth 100000",
        "set_option maxHeartbeats 0",
        "def firstCore : List Nat := " + literal(rows[0]),
        "def secondCore : List Nat := " + literal(rows[1]),
        "def cycleRows (j : Nat) : List Nat := if j = 1 then secondCore else firstCore",
        "theorem witness : compactCycleCheck 0 2 cycleRows = true := by decide +kernel",
        "theorem first_lap_distinct : (compactRun 0 firstCore 80).1 ≠ firstCore := by",
        "  have he := (compactCycleCheck_iff 0 2 cycleRows).mp witness",
        "  have h0 : (compactRun 0 firstCore 80).1 = secondCore := by",
        "    simpa [cycleRows] using (he.2.2 0 (by omega)).2",
        "  have hd : secondCore ≠ firstCore := by decide +kernel",
        "  rw [h0]",
        "  exact hd",
        "theorem seed (q : Nat) (hq : 160 ≤ q) :",
        "    0 < val 10 (template 0 q (replaceCore 0 periodicDonor firstCore)) ∧",
        "      Lychrel 10 (val 10 (template 0 q (replaceCore 0 periodicDonor firstCore))) ∧",
        "      wordIter 160 (template 0 q (replaceCore 0 periodicDonor firstCore)) =",
        "        template 0 (q+2) (replaceCore 0 periodicDonor firstCore) := by",
        "  have hs := compactCycleCheck_seed (u := 0) (k := 2) (F := cycleRows)",
        "    (by omega) witness q (by omega)",
        "  simpa [cycleRows] using hs",
        "#print axioms witness",
        "#print axioms first_lap_distinct",
        "#print axioms seed",
        "end Root197TwoLap48",
        "",
    ]
    return "\n".join(lines)

def lean_candidate_audit():
    return "import Candidate\nopen Agent120.Neutral LatticeBand P8UniversalPump Rec0Rotation\nopen Rec0Rotation.CompactArbitraryCycle Root197TwoLap48\nexample : compactCycleCheck 0 2 cycleRows = true := witness\nexample : (compactRun 0 firstCore 80).1 ≠ firstCore := first_lap_distinct\nexample (q : Nat) (hq : 160 ≤ q) :\n    0 < val 10 (template 0 q (replaceCore 0 periodicDonor firstCore)) ∧\n      Lychrel 10 (val 10 (template 0 q (replaceCore 0 periodicDonor firstCore))) ∧\n      wordIter 160 (template 0 q (replaceCore 0 periodicDonor firstCore)) =\n        template 0 (q+2) (replaceCore 0 periodicDonor firstCore) :=\n  Root197TwoLap48.seed q hq\n#print axioms Root197TwoLap48.witness\n#print axioms Root197TwoLap48.first_lap_distinct\n#print axioms Root197TwoLap48.seed\n"

def validate_preparation(p):
    require(p["schema"] == "p196.n48-two-lap.preparation01.v1" and
            p["status"] == "GENERATED_AWAITING_INDEPENDENT_FILE_READBACK" and
            p["generation_attempt_id"] == FIXED["preparation_artifact"]["generation_attempt_id"] and
            p["solver_attempt_id"] == ATTEMPT, "wrong original preparation")
    require(p["selected_call"] == {"n": 48, "u": 0, "laps": 2,
                                   "selectMassThreeCycle": False}, "wrong prepared case")
    require(p["encoder"] == FIXED["input_pins"]["encoder"] and
            p["encoder_base"] == FIXED["input_pins"]["encoder_base"] and
            p["encoder_inverse"] == FIXED["input_pins"]["encoder_inverse"] and
            p["original_map"] == FIXED["input_pins"]["original_map"] and
            p["renderer"] == FIXED["input_pins"]["renderer"],
            "original source bindings changed")
    z = p["generated_instance"]
    application = z["twoLapApplication"]
    prefix = application["originalPrefix"]
    require(prefix == FIXED["original_prefix"] and
            z["initialHalf"] == FIXED["initialHalf"] and
            z["initialHalf"] == [[2 + 5*i + bit for bit in range(5)] for i in range(24)],
            "initial half or original prefix changed")
    require(len(z["lapHalves"]) == 3 and z["lapHalves"][0] == z["initialHalf"] and
            all(len(half) == 24 and all(len(bits) == 5 and
                all(type(lit) is int and 1 <= abs(lit) <= prefix["variables"] for lit in bits)
                for bits in half) for half in z["lapHalves"]),
            "invalid signed lap checkpoint arrays in exact preparation")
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
            z["cnf_pin"] == FIXED["input_pins"]["cnf"] and
            isinstance(z["clause_length_histogram"], dict), "prepared dimensions changed")
    require(z["selectedFilters"] == FIXED["selected_filters"] ==
                ["C80 differs from C0; actual center otherwise unconstrained"] and
            FIXED["selected_mass_filters"] == [] and
            z["positive_filters"] == FIXED["positive_filters"] == [],
            "unexpected mass/head restriction")
    require(z["checkpoints"] == [0, 80, 160] and len(z["stageMeta"]) == 160 and
            z["original_step_widths_period4"] == [47, 47, 48, 48] and
            all(stage["t"] == i and stage["width"] == [47, 47, 48, 48][i % 4]
                for i, stage in enumerate(z["stageMeta"])),
            "prepared original-step schedule changed")
    require(application["schema"] == "p196.compact-two-lap48.original01" and
            application["n"] == 48 and application["u"] == 0 and application["laps"] == 2 and
            application["all_mass"] is True and application["center_filter"] is None and
            application["hard_final_return"] is True and
            application["intermediate_return"] is False and
            application["require_intermediate_distinct"] is True and
            z["hard_final_equality"] is True, "two-lap application contract changed")
    terms = application["differenceTerms"]
    nodes = z["comparison_nodes"]
    require(terms == FIXED["differenceTerms"] and len(terms) == 120 and
            all(type(lit) is int and 1 <= abs(lit) <= FIXED["variables"] for lit in terms) and
            nodes == FIXED["comparison_nodes"] and
            prefix["variables"] == z["stageMeta"][-1]["variables"] and
            FIXED["variables"] == prefix["variables"] + len(nodes),
            "comparison metadata changed")
    def normalized(clause):
        unique = list(dict.fromkeys(clause))
        if 1 in unique or any(-lit in unique for lit in unique):
            return None
        return [lit for lit in unique if lit != -1]
    closure = []
    for initial_bits, final_bits in zip(z["initialHalf"], z["lapHalves"][2]):
        for initial, final in zip(initial_bits, final_bits):
            for raw in ([-initial, final], [initial, -final]):
                clause = normalized(raw)
                if clause is not None:
                    closure.append(clause)
    require(z["original_return_clauses"] == closure and
            prefix["clauses"] == z["stageMeta"][-1]["clauses"] + len(closure),
            "original hard final return changed")
    reused = z["reused_comparison_nodes"]
    require(reused == FIXED["reused_comparison_nodes"] and isinstance(reused, list),
            "reused comparison metadata changed")
    reused_pairs = {}
    reused_ids = set()
    reused_indices = set()
    for node in reused:
        require(set(node) == {"z", "op", "a", "b", "clause_indices"} and
                node["op"] == "xor" and type(node["z"]) is int and
                1 < node["z"] <= prefix["variables"] and
                type(node["a"]) is int and type(node["b"]) is int and
                1 < abs(node["a"]) < node["z"] and
                1 < abs(node["b"]) < node["z"] and
                node["a"] < node["b"] and node["a"] != -node["b"] and
                isinstance(node["clause_indices"], list) and len(node["clause_indices"]) == 4 and
                all(type(index) is int and 0 <= index < z["stageMeta"][-1]["clauses"]
                    for index in node["clause_indices"]) and
                len(set(node["clause_indices"])) == 4,
                "invalid reused original-XOR node")
        pair = (node["a"], node["b"])
        require(pair not in reused_pairs and node["z"] not in reused_ids and
                not (set(node["clause_indices"]) & reused_indices),
                "duplicate reused comparison binding")
        reused_pairs[pair] = node["z"]
        reused_ids.add(node["z"])
        reused_indices.update(node["clause_indices"])
    suffix = []
    pairs = {}
    for offset, node in enumerate(nodes):
        require(set(node) == {"z", "op", "a", "b"} and node["op"] == "xor" and
                node["z"] == prefix["variables"] + offset + 1 and
                type(node["a"]) is int and type(node["b"]) is int and
                1 < abs(node["a"]) <= prefix["variables"] and
                1 < abs(node["b"]) <= prefix["variables"] and
                node["a"] < node["b"] and node["a"] != -node["b"],
                "invalid original-XOR comparison node")
        a, b, v = node["a"], node["b"], node["z"]
        require((a, b) not in pairs and (a, b) not in reused_pairs,
                "duplicate comparison node pair")
        pairs[(a, b)] = v
        for raw in ([-a, -b, -v], [a, b, -v], [a, -b, v], [-a, b, v]):
            clause = normalized(raw)
            if clause is not None:
                suffix.append(clause)
    used_pairs = set()
    used_reused_pairs = set()
    for i, (initial, middle) in enumerate(zip(
            [lit for bits in z["initialHalf"] for lit in bits],
            [lit for bits in z["lapHalves"][1] for lit in bits])):
        if initial == -1:
            expected = middle
        elif middle == -1:
            expected = initial
        elif initial == 1:
            expected = -middle
        elif middle == 1:
            expected = -initial
        elif initial == middle:
            expected = -1
        elif initial == -middle:
            expected = 1
        else:
            pair = tuple(sorted((initial, middle)))
            if pair in pairs:
                expected = pairs[pair]
                used_pairs.add(pair)
            else:
                require(pair in reused_pairs, "unbound existing-prefix comparison literal")
                expected = reused_pairs[pair]
                used_reused_pairs.add(pair)
        require(terms[i] == expected, "difference term does not match existing XOR interface")
    require(used_pairs == set(pairs) and used_reused_pairs == set(reused_pairs),
            "unused comparison auxiliary or reused binding")
    last = normalized(terms)
    if last is not None:
        suffix.append(last)
    require(z["application_clauses"] == FIXED["application_clauses"] == suffix and
            z["clauses"] == prefix["clauses"] + len(suffix) and
            z["original_prefix_cnf_pin"] == FIXED["original_prefix_cnf_pin"],
            "comparison suffix or original prefix changed")
    require(p["encoder_calls"] == 1 and p["solver_calls"] == p["native_proof_calls"] == 0,
            "preparation entry accounting changed")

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
    reused_clauses = {}
    for node in FIXED["reused_comparison_nodes"]:
        a, b, v = node["a"], node["b"], node["z"]
        for index, clause in zip(node["clause_indices"],
                ([-a, -b, -v], [a, b, -v], [a, -b, v], [-a, b, v])):
            require(index not in reused_clauses, "duplicate reused clause index")
            reused_clauses[index] = clause
    reused_seen = 0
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
                if index in reused_clauses:
                    require(raw == (" ".join(map(str, reused_clauses[index])) + " 0\n").encode("ascii"),
                            "reused original XOR defining clause differs")
                    reused_seen += 1
                if index >= transition_count:
                    clause = z["original_return_clauses"][index - transition_count]
                    require(raw == (" ".join(map(str, clause)) + " 0\n").encode("ascii"),
                            "literal original hard-return clause differs")
            else:
                offset = index - prefix["clauses"]
                require(offset < len(FIXED["application_clauses"]), "extra application clause")
                clause = FIXED["application_clauses"][offset]
                require(raw == (" ".join(map(str, clause)) + " 0\n").encode("ascii"),
                        "literal comparison suffix differs")
    actual = {"git_blob": git.hexdigest(), "bytes": size, "sha256": sha.hexdigest()}
    require(seen == FIXED["clauses"] and actual == expected and
            reused_seen == 4 * len(FIXED["reused_comparison_nodes"]),
            "complete original prefix or reused XOR readback differs")
    return {"status": "PASSED", "original_prefix_cnf_pin": actual,
            "reused_comparison_node_count": len(FIXED["reused_comparison_nodes"]),
            "reused_comparison_clauses_verified": True,
            "original_return_clause_count": len(z["original_return_clauses"]),
            "comparison_clause_count": len(FIXED["application_clauses"]),
            "comparison_node_count": len(FIXED["comparison_nodes"]),
            "difference_terms": FIXED["differenceTerms"], "encoder_calls": 0}

def require_qualified_input_binding():
    binding = FIXED["preparation_artifact"]
    require(binding["status"] == "QUALIFIED_ORIGINAL_N48_TWO_LAP_PREPARATION01_ARTIFACT",
            "HELD: original n48 two-lap preparation01 artifact has not been fully pinned")
    require(binding["repository"] == "taco-jpg/p196-algorithm" and
            binding["generation_attempt_id"] == "n48-u0-two-lap-distinct-inputs-original01",
            "wrong artifact authority")
    require(type(binding["run_id"]) is int and binding["run_id"] > 0 and
            type(binding["artifact_id"]) is int and binding["artifact_id"] > 0 and
            re.fullmatch(r"[0-9a-f]{40}", binding["head_sha"] or "") is not None and
            binding["artifact_name"] ==
                "p196-root197-n48-two-lap-preparation01-" + str(binding["run_id"]) + "-attempt-1",
            "unbound original run/artifact identity")
    require(all(isinstance(pin, dict) and set(pin) == {"git_blob", "bytes", "sha256"} and
                type(pin["bytes"]) is int and pin["bytes"] > 0 and
                re.fullmatch(r"[0-9a-f]{40}", pin["git_blob"]) is not None and
                re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]) is not None
                for pin in FIXED["input_pins"].values()), "unbound exact input pin")
    archive = binding["archive_pin"]
    require(isinstance(archive, dict) and set(archive) == {"bytes", "sha256"} and
            type(archive["bytes"]) is int and 0 < archive["bytes"] <= binding["maximum_archive_bytes"] and
            re.fullmatch(r"[0-9a-f]{64}", archive["sha256"]) is not None,
            "unbound original archive identity")
    prefix = FIXED["original_prefix"]
    require(type(FIXED["variables"]) is int and FIXED["variables"] >= 121 and
            type(FIXED["clauses"]) is int and FIXED["clauses"] > 0 and
            type(FIXED["literals"]) is int and FIXED["literals"] >= FIXED["clauses"] and
            isinstance(prefix, dict) and set(prefix) == {"variables", "clauses", "nodes"} and
            all(type(prefix[k]) is int and prefix[k] >= 0 for k in prefix) and
            121 <= prefix["variables"] <= FIXED["variables"] and
            0 < prefix["clauses"] <= FIXED["clauses"] and
            isinstance(FIXED["differenceTerms"], list) and len(FIXED["differenceTerms"]) == 120 and
            isinstance(FIXED["comparison_nodes"], list) and
            isinstance(FIXED["reused_comparison_nodes"], list) and
            isinstance(FIXED["application_clauses"], list),
            "unbound generated dimensions or comparison suffix")
    old_pin = FIXED["original_prefix_cnf_pin"]
    require(isinstance(old_pin, dict) and set(old_pin) == {"git_blob", "bytes", "sha256"} and
            type(old_pin["bytes"]) is int and 0 < old_pin["bytes"] <= FIXED["input_pins"]["cnf"]["bytes"] and
            re.fullmatch(r"[0-9a-f]{40}", old_pin["git_blob"]) is not None and
            re.fullmatch(r"[0-9a-f]{64}", old_pin["sha256"]) is not None,
            "unbound complete original clause prefix")
    require(FIXED["preparation_metadata_source"]["pin"] == FIXED["input_pins"]["preparation"],
            "signed arrays/histogram do not bind exact preparation")
    require(isinstance(binding["exact_members"], dict) and
            set(binding["exact_members"]) == set(FIXED["input_names"].values()) and
            all(binding["exact_members"][FIXED["input_names"][name]]["pin"] == pin
                for name, pin in FIXED["input_pins"].items()),
            "artifact member/input binding differs")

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
            terminal["returncode"] == 0 and terminal["process_calls"] == 1 and
            terminal["encoder_entry_observed"] is True and
            terminal["solver_calls"] == terminal["native_proof_calls"] == 0,
            "original n48 two-lap preparation01 did not qualify")
    require(readback["preparation_pin"] == FIXED["input_pins"]["preparation"] and
            readback["cnf_pin"] == FIXED["input_pins"]["cnf"] and
            readback["variables"] == FIXED["variables"] and
            readback["clauses"] == FIXED["clauses"] and
            readback["literals"] == FIXED["literals"] and
            readback["original_prefix"] == FIXED["original_prefix"] and
            readback["differenceTerms"] == FIXED["differenceTerms"] and
            readback["comparison_node_count"] == len(FIXED["comparison_nodes"]) and
            readback["reused_comparison_node_count"] == len(FIXED["reused_comparison_nodes"]) and
            readback["reused_comparison_clauses_verified"] is True and
            readback["application_clause_count"] == len(FIXED["application_clauses"]) and
            readback["original_prefix_cnf_pin"] == FIXED["original_prefix_cnf_pin"] and
            readback["application_suffix_matches"] is True and
            readback["whole_original_prefix_verified"] is True and
            readback["all_mass"] is True and readback["center_filter"] is None and
            readback["hard_final_equality"] is True and
            readback["intermediate_distinct"] is True and
            readback["checkpoint_count"] == 3 and readback["original_flag_count"] == 160 and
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
        "schema": "p196.n48-two-lap-native-cadical-result.v1",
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
            "difference_terms": FIXED["differenceTerms"],
            "original_prefix_cnf_pin": FIXED["original_prefix_cnf_pin"],
            "application_readback": application_readback,
            "positive_filters": [],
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
                    "n": 48, "u": 0, "laps": 2,
                    "hard_final_equality_required": True,
                    "intermediate_distinct_required": True,
                    "actual_center_filter": None,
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
            original_compatible_laps=2,
            original_validated_steps=160,
            original_selected_closure=True,
            candidate_period=2,
            first_lap_distinct=True,
            candidate_status="VALIDATED_COMPUTATIONAL_CANDIDATE_LEAN_PENDING",
            least_period_claim=False,
            candidate_lean_pin=pin_file(work / "Candidate.lean"),
            candidate_imported_audit_pin=pin_file(work / "CandidateImportedAudit.lean"),
            hard_final_equality_required=True,
            intermediate_distinct_required=True,
            selected_mass_filters=[],
            positive_filters=[],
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
