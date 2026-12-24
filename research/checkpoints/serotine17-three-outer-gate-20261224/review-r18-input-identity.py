import json,pathlib,hashlib,re,ast
p=json.loads("{\"dependencies\":[\"{\\n  \\\"original_dependencies\\\": {\\n    \\\"P196.Foundations.LychrelDigitSums\\\": {\\n      \\\"source_sha256\\\": \\\"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57\\\",\\n      \\\"object_sha256\\\": \\\"a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4\\\",\\n      \\\"trace_sha256\\\": \\\"9af53c037aa6845257c9320960ec6bda44cdcbae6968922b9ec5cfb065966eea\\\",\\n      \\\"accepted_key\\\": \\\"24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7\\\"\\n    },\\n    \\\"P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction\\\": {\\n      \\\"source_sha256\\\": \\\"16c980f7c35972080a9e03e614b763f89082cf1f0da95492be0f5573ef62b1da\\\",\\n      \\\"object_sha256\\\": \\\"d9d0de75de2312341174a403f67b2deedf7396f688b79fc5636dae7a69484e92\\\",\\n      \\\"trace_sha256\\\": \\\"9e462fb842e38f60ae8793e0501dfdc8929e909ad5fa66d3c0d7f88b91ea7972\\\",\\n      \\\"accepted_key\\\": \\\"f6bfa0ed8501ca1a0ae8cf7c14e50037993b3546423deef0e2d52b317625b0a9\\\"\\n    }\\n  },\\n  \\\"accepted_new_dependencies\\\": [],\\n  \\\"dependency_compilations\\\": 0,\\n  \\\"dependency_replays\\\": 0\\n}\\n\",\"{\\n  \\\"original_dependencies\\\": {\\n    \\\"P196.Foundations.LychrelDigitSums\\\": {\\n      \\\"source_sha256\\\": \\\"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57\\\",\\n      \\\"object_sha256\\\": \\\"a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4\\\",\\n      \\\"trace_sha256\\\": \\\"9af53c037aa6845257c9320960ec6bda44cdcbae6968922b9ec5cfb065966eea\\\",\\n      \\\"accepted_key\\\": \\\"24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7\\\"\\n    },\\n    \\\"P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction\\\": {\\n      \\\"source_sha256\\\": \\\"16c980f7c35972080a9e03e614b763f89082cf1f0da95492be0f5573ef62b1da\\\",\\n      \\\"object_sha256\\\": \\\"d9d0de75de2312341174a403f67b2deedf7396f688b79fc5636dae7a69484e92\\\",\\n      \\\"trace_sha256\\\": \\\"9e462fb842e38f60ae8793e0501dfdc8929e909ad5fa66d3c0d7f88b91ea7972\\\",\\n      \\\"accepted_key\\\": \\\"f6bfa0ed8501ca1a0ae8cf7c14e50037993b3546423deef0e2d52b317625b0a9\\\"\\n    }\\n  },\\n  \\\"accepted_new_dependencies\\\": [\\n    {\\n      \\\"module\\\": \\\"P196.Direct196Nongrowth.OuterOneSupportScalar\\\",\\n      \\\"source_sha256\\\": \\\"7f4a9f43714ce0559a52fadf97b80ae7f2726d43b4b5949abc3be4c64b70eb13\\\",\\n      \\\"object_sha256\\\": \\\"d9296675753264a0611131356af9ecfe186be6b5a3c5203d09ad44d19575e29b\\\",\\n      \\\"result_sha256\\\": \\\"b6dc4eada57be5e375d9e6136e891f6c839fe3739e79e7bb7ffdc206c90a94b4\\\"\\n    }\\n  ],\\n  \\\"dependency_compilations\\\": 0,\\n  \\\"dependency_replays\\\": 0\\n}\\n\",\"{\\n  \\\"original_dependencies\\\": {\\n    \\\"P196.Foundations.LychrelDigitSums\\\": {\\n      \\\"source_sha256\\\": \\\"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57\\\",\\n      \\\"object_sha256\\\": \\\"a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4\\\",\\n      \\\"trace_sha256\\\": \\\"9af53c037aa6845257c9320960ec6bda44cdcbae6968922b9ec5cfb065966eea\\\",\\n      \\\"accepted_key\\\": \\\"24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7\\\"\\n    },\\n    \\\"P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction\\\": {\\n      \\\"source_sha256\\\": \\\"16c980f7c35972080a9e03e614b763f89082cf1f0da95492be0f5573ef62b1da\\\",\\n      \\\"object_sha256\\\": \\\"d9d0de75de2312341174a403f67b2deedf7396f688b79fc5636dae7a69484e92\\\",\\n      \\\"trace_sha256\\\": \\\"9e462fb842e38f60ae8793e0501dfdc8929e909ad5fa66d3c0d7f88b91ea7972\\\",\\n      \\\"accepted_key\\\": \\\"f6bfa0ed8501ca1a0ae8cf7c14e50037993b3546423deef0e2d52b317625b0a9\\\"\\n    }\\n  },\\n  \\\"accepted_new_dependencies\\\": [\\n    {\\n      \\\"module\\\": \\\"P196.Direct196Nongrowth.OuterOneSupportScalar\\\",\\n      \\\"source_sha256\\\": \\\"7f4a9f43714ce0559a52fadf97b80ae7f2726d43b4b5949abc3be4c64b70eb13\\\",\\n      \\\"object_sha256\\\": \\\"d9296675753264a0611131356af9ecfe186be6b5a3c5203d09ad44d19575e29b\\\",\\n      \\\"result_sha256\\\": \\\"b6dc4eada57be5e375d9e6136e891f6c839fe3739e79e7bb7ffdc206c90a94b4\\\"\\n    },\\n    {\\n      \\\"module\\\": \\\"P196.Direct196Nongrowth.OuterOneSupportWitness\\\",\\n      \\\"source_sha256\\\": \\\"9718b4f0fe8902ab627ce45c5b7c05d982ff0ecca1eac20be0de409a327d0310\\\",\\n      \\\"object_sha256\\\": \\\"94210810d50d9c631c000cb4146e67d3a622f6b658011f1d01307300c6670db4\\\",\\n      \\\"result_sha256\\\": \\\"af00baf31b801c77d44cc288c4cf6c799458e909c734b3c349465c84afb05d8f\\\"\\n    }\\n  ],\\n  \\\"dependency_compilations\\\": 0,\\n  \\\"dependency_replays\\\": 0\\n}\\n\"]}")
r=pathlib.Path('/workspace/scratch/8614d5bda595/p196-r17-generic-eight');c=json.loads((r/'control.json').read_text());out={'checks':[]}
def check(label,test):
 assert test,label
 out['checks'].append(label)
def sha(b):return hashlib.sha256(b).hexdigest()
check('control hash matches exact workflow pin',sha((r/'control.json').read_bytes())=='7a5b91ce948f146692e88eea86a01af5fcc8f1cd9c18fa98762cfd26a4cc28cc')
for name,pin in c['files'].items():
 b=(r/name).read_bytes();check('frozen:'+name,len(b)==pin['bytes'] and sha(b)==pin['sha256'])
m=json.loads((r/'provenance/original91-publication-manifest.json').read_text())
for row in c['support_modules']:
 for kind,suffix in [('source','.lean'),('object','.olean')]:
  pin=m['files']['new-targets/'+row['module'].replace('.','/')+suffix]
  check('original91:'+row['module']+':'+kind,pin['sha256']==row[kind+'_sha256']==c['dependencies'][row['module']][kind+'_sha256'])
for i,raw in enumerate(p['dependencies']):
 name=['OuterOneSupportScalar','OuterOneSupportWitness','OuterOneSupport'][i]
 key='modules/%02d-'%i+name+'/evidence/dependency-reuse.json';pin=m['files'][key];check('genuine91 dependency receipt:'+name,sha(raw.encode())==pin['sha256'] and len(raw.encode())==pin['bytes'])
 d=json.loads(raw)
 for module,row in d['original_dependencies'].items():
  check('shared original context:'+name+':'+module,all(c['dependencies'][module][k]==row[k] for k in ['source_sha256','object_sha256']))
 for row in d['accepted_new_dependencies']:
  check('shared accepted support:'+name+':'+row['module'],all(c['dependencies'][row['module']][k]==row[k] for k in ['source_sha256','object_sha256']))
check('exact six import modules',len(c['dependencies'])==6)
for row in c['cache_modules']:
 check('original cache pair:'+row['module'],row['files']['source']['sha256']==c['dependencies'][row['module']]['source_sha256'] and row['files']['object']['sha256']==c['dependencies'][row['module']]['object_sha256'])
po=c['prefix_origin'];check('original prefix pair',po['files']['source']['sha256']==c['dependencies'][po['module']]['source_sha256'] and po['files']['object']['sha256']==c['dependencies'][po['module']]['object_sha256'])
known={'ThreeTenPredecessors':('d8fd957dfe4359a3a4fd4cc59f51cd3dfb0a1be48f4339eb45565c8935fa9896','644b13f392257c05cad9be280137404d9859bd062a8859fb94e17875e4cd3d04'), 'OuterThreeBound':('201102bf5c2f08f134eb05cd49263f0ffabc7d92e0ffa42c5dbeb5a596980982','494cd406cc2f10a1dad24f6d8ad0ae88dfe6420deb22ee8208e4115a0e881bc7')}
check('exact two module scope',set(row['short'] for row in c['modules'])==set(known))
for row in c['modules']:
 source=(r/row['source']).read_bytes();audit=(r/row['audit']).read_bytes();check('known reviewed source and audit:'+row['short'],(sha(source),sha(audit))==known[row['short']])
 names=re.findall(r'^theorem\s+(\w+)',source.decode(),re.M);check('exact four public declarations:'+row['short'],[row['module']+'.'+n for n in names]==row['endpoints'])
 check('intended audit count:'+row['short'],len(re.findall(r'^example\b',audit.decode(),re.M))==row['audit_example_count'])
 check('complete axiom query count:'+row['short'],re.findall(r'#print\s+axioms\s+([\w.]+)',audit.decode())==row['audit_print_names'])
 check('two unchanged direct imports:'+row['short'],re.findall(r'^import\s+([\w.]+)',source.decode(),re.M)==c['new_imports'])
 check('one corresponding audit import:'+row['short'],re.findall(r'^import\s+([\w.]+)',audit.decode(),re.M)==[row['module']])
check('no old native stages',c['dependency_compilations']==c['dependency_replays']==0 and c['new_native_stages']==6)
const={}
for node in ast.parse((r/'consumer_runtime_hydrate.py').read_text()).body:
 if isinstance(node,ast.Assign):
  for t in node.targets:
   if isinstance(t,ast.Name):
    try:const[t.id]=ast.literal_eval(node.value)
    except (ValueError,TypeError):pass
for old,new in [('MANIFEST_SHA','manifest_sha256'),('RECEIPT_SHA','export_receipt_sha256'),('LEAN_SHA','lean_sha256'),('CHECKER_SHA','checker_sha256')]:
 check('exact runtime hydrator pin:'+old,const[old]==c['runtime'][new])
check('exact original checker revision',const['CHECKER_COMMIT']==c['checker_commit'])
check('original runtime artifact ID',str(const['ARTIFACT_ID'])=='17786433755')
out.update(status='STATIC_INPUT_IDENTITY_REVIEW_PASS',candidate='88924708b6b76cfe18d0246ceb1a5a2212d57bee',native_commands=0,new_module_count=2,new_endpoint_count=8,old_module_count=6,runtime_artifact_id=const['ARTIFACT_ID'],runtime_manifest_sha256=c['runtime']['manifest_sha256'],runtime_postcondition='Pinned receipt/manifest and compiler/checker identity; not a claimed full post-native 5145-record inventory census',dependency_sources={k:v['source_sha256'] for k,v in c['dependencies'].items()},dependency_objects={k:v['object_sha256'] for k,v in c['dependencies'].items()})
(r/'review-r18-input-identity.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'status':out['status'],'checks':len(out['checks']),'native_commands':0,'receipt':str(r/'review-r18-input-identity.json'),'receipt_sha256':sha((r/'review-r18-input-identity.json').read_bytes())}))
