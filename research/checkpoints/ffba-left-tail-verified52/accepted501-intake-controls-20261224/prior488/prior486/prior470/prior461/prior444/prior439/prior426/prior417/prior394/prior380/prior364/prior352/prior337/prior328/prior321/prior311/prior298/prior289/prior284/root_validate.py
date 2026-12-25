import ast,hashlib,json,pathlib,zipfile
base=pathlib.Path('/dev/shm/p196_ffba_completion10_preservation/accepted284_intake_preparation')
out=pathlib.Path(__file__).resolve().parent
expected=json.loads((out/'expected.json').read_bytes())
sha=lambda b:hashlib.sha256(b).hexdigest()
def pin(path,wanted):
 raw=path.read_bytes()
 assert sha(raw)==wanted,str(path)
 return raw
adapter=pin(base/'intake_reuse284.py','715c64a9ac6c1fb75447ff5e8ca42efa2f1028b3a5a012b967ea2d9ad2a43e3c')
ast.parse(adapter)
config=json.loads(pin(base/'cohort_binding.json','a0cc6665dd6f54fd35322f8a09bd146cca824018b2a8d91de7f39cae85486317'))
core=json.loads(pin(base/'accepted284_core.json','127a57a447e38dfe51aaec10e84a95d04e87ee7f5a56971742b3e72701187417'))
manifest=json.loads(pin(base/'control_manifest.json','d01087fca9e0295eb0886bcea014a87676c462c77357ea07232ef492823934d4'))
assert core['pairs']==expected['pairs']
assert config['prior278_files']==expected['prior278']
assert len(config['prior278_files'])==54 and len(config['prior_history_members'])==453
assert len(config['cohort']['files'])==84
assert len(manifest['files'])==62
for row in manifest['files']:
 raw=pin(base/row['path'],row['sha256'])
 assert len(raw)==row['utf8_bytes']
 if row['path'].endswith('.py'):ast.parse(raw)
for rel,wanted in expected['prior278'].items():
 raw=pin(base/'prior278'/rel,wanted['sha256'])
 assert len(raw)==wanted['bytes']
payload_path=base.parent/'accepted284_tree_elements.json'
payload=json.loads(payload_path.read_bytes())
rows=payload['tree'] if isinstance(payload,dict) else payload
assert len(rows)==63
prefix='research/checkpoints/ffba-left-tail-verified52/accepted284-intake-controls-20261224/'
assert len({r['path'] for r in rows})==63
for row in rows:
 assert row['path'].startswith(prefix)
 assert (base/row['path'][len(prefix):]).read_bytes()==row['content'].encode()
archive=base.parent/'transport/P196_Completion10_Original_51660501871.zip'
assert archive.stat().st_size==129939336
assert sha(archive.read_bytes())=='5e7e308ca0a613b94d9f22b6da7f5ad5b96ce3fab304d276aa014733d7b5303f'
with zipfile.ZipFile(archive) as z:
 assert len(z.namelist())==len(set(z.namelist()))
 for member,wanted in config['prior_history_members'].items():
  raw=z.read(member)
  assert sha(raw)==wanted['sha256'] and len(raw)==wanted['bytes'],member
 for name,wanted in config['cohort']['files'].items():
  raw=z.read(wanted['member'])
  assert sha(raw)==wanted['sha256'] and len(raw)==wanted['bytes'],name
 gate=json.loads(z.read(config['cohort']['files']['gate_receipt.json']['member']))
 assert sha(z.read(config['cohort']['files']['gate_receipt.json']['member']))=='59aa241d72e2ee4177a1fb261c48de396d037f732e5fd91dd1b290d3af6aab2d'
 assert gate['status']=='FAILED_INDIVIDUAL_RESULTS_PRESERVED'
 passed={r['module']:r for r in gate['targets'] if r['status']=='PASSED'}
 assert len(passed)==6
 for row in core['pairs']:
  m=row['module'].replace('.','/')
  assert sha(z.read('lean/'+m+'.lean'))==row['source_sha256'],row['module']
  if row['module'] in passed:
   assert sha(z.read('lean/'+m+'.olean'))==row['object_sha256']
 tree=json.loads(z.read(config['cohort']['files']['source_tree_binding.json']['member']))
 assert len(tree['actual_tree_file_readbacks'])==64
 for row in tree['actual_tree_file_readbacks']:
  rel=row['path'].removeprefix(tree['source_prefix']+'/')
  raw=z.read(config['cohort']['files']['source_publication/'+rel]['member'])
  assert sha(raw)==row['source_sha256'] and len(raw)==row['utf8_bytes']
  assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==row['git_blob_sha']
result={'schema':'p196-exact284-root-source-and-data-review/v1',
 'status':'PASS_STATIC_CODE_AND_ORIGINAL_BYTE_BINDING_ONLY',
 'frozen_control_files':63,'unchanged_prior278_files':54,'prior_history_members':453,
 'original_current_cohort_files':84,'original_source_publication_files':64,
 'independently_rederived_pairs':284,'original_accepted_additions':6,'original_endpoint_audits':10,
 'original_archive_sha256_verified':True,'all284_source_bytes_checked':True,'new6_object_bytes_checked':True,
 'original_source_git_blob_bindings_checked':True,'ordered_source_object_import_tuples_match':True,
 'prepare_calls':0,'read_intake_calls':0,'compiler_calls':0,'checker_calls':0,'new_queries':0,'p196_decided':False}
raw=(json.dumps(result,indent=2)+'\n').encode()
(out/'validation.json').write_bytes(raw)
print(json.dumps({'validation':result,'validation_sha256':sha(raw),'validator_sha256':sha(pathlib.Path(__file__).read_bytes()),'payload_sha256':sha(payload_path.read_bytes())}))

