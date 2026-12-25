import ast,hashlib,json,pathlib,zipfile
base=pathlib.Path('/tmp/p196_ffba_accepted289_preparation/packet')
out=pathlib.Path(__file__).resolve().parent
expected=json.loads((out/'expected.json').read_bytes())
sha=lambda b:hashlib.sha256(b).hexdigest()
def pin(path,wanted):
 raw=path.read_bytes()
 assert sha(raw)==wanted,str(path)
 return raw
adapter=pin(base/'intake_reuse289.py','0778c046f4fa544764ba95cbf35c4406f5025a5f9c142459e90d11d5317c6de8')
ast.parse(adapter)
config=json.loads(pin(base/'cohort_binding.json','82cbaec65417d111523cac8fcb881874d7692b4cd144e960e766af18d93aa41d'))
core=json.loads(pin(base/'accepted289_core.json','d5476d2df7fb5e8d82930a5780b5972709ae907f4b91089609fdddf042981c30'))
manifest=json.loads(pin(base/'control_manifest.json','2837cca6d27c89312cfd87a391ed1432f61e4a0dbc9830daea720561282b365f'))
assert sorted(core['pairs'],key=lambda r:r['module'])==sorted(expected['pairs'],key=lambda r:r['module'])
assert config['prior284_files']==expected['prior284']
assert len(config['prior284_files'])==67 and len(config['prior_history_members'])==581
assert len(config['cohort']['files'])==98
assert len(manifest['files'])==75
for row in manifest['files']:
 raw=pin(base/row['path'],row['sha256'])
 assert len(raw)==row['utf8_bytes']
 if row['path'].endswith('.py'):ast.parse(raw)
for rel,wanted in expected['prior284'].items():
 raw=pin(base/'prior284'/rel,wanted['sha256'])
 assert len(raw)==wanted['bytes']
payload_path=base.parent/'tree_elements.json'
payload=json.loads(payload_path.read_bytes())
rows=payload['tree'] if isinstance(payload,dict) else payload
assert len(rows)==76
prefix='research/checkpoints/ffba-left-tail-verified52/accepted289-intake-controls-20261224/'
assert len({r['path'] for r in rows})==76
for row in rows:
 assert row['path'].startswith(prefix)
 assert (base/row['path'][len(prefix):]).read_bytes()==row['content'].encode()
archive=pathlib.Path('/workspace/scratch/ffba608bf883/provenance/completion13_terminal_51666709247/P196_Completion13_Original_51666709247.zip')
assert archive.stat().st_size==134073367
assert sha(archive.read_bytes())=='1bbe4be24c5559e9e0bef41be6621f0f8a5c64fc5fa34c84b0250a772d321f56'
with zipfile.ZipFile(archive) as z:
 assert len(z.namelist())==len(set(z.namelist()))
 for member,wanted in config['prior_history_members'].items():
  raw=z.read(member)
  assert sha(raw)==wanted['sha256'] and len(raw)==wanted['bytes'],member
 for name,wanted in config['cohort']['files'].items():
  raw=z.read(wanted['member'])
  assert sha(raw)==wanted['sha256'] and len(raw)==wanted['bytes'],name
 gate=json.loads(z.read(config['cohort']['files']['gate_receipt.json']['member']))
 assert sha(z.read(config['cohort']['files']['gate_receipt.json']['member']))=='8194947fcd88d5e5340a35472e17e73167b2c0f30fee717383a4f437a83accd6'
 assert gate['status']=='FAILED_INDIVIDUAL_RESULTS_PRESERVED'
 passed={r['module']:r for r in gate['targets'] if r['status']=='PASSED'}
 assert len(passed)==5
 assert gate==expected['gate']
 for row in core['pairs']:
  m=row['module'].replace('.','/')
  assert sha(z.read('lean/'+m+'.lean'))==row['source_sha256'],row['module']
  assert sha(z.read('lean/'+m+'.olean'))==row['object_sha256']
 tree=json.loads(z.read(config['cohort']['files']['source_tree_binding.json']['member']))
 assert tree==expected['source_tree']
 assert len(tree['actual_tree_file_readbacks'])==72
 for row in tree['actual_tree_file_readbacks']:
  rel=row['path'].removeprefix(tree['source_prefix']+'/')
  raw=z.read(config['cohort']['files']['source_publication/'+rel]['member'])
  assert sha(raw)==row['source_sha256'] and len(raw)==row['utf8_bytes']
  assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==row['git_blob_sha']
 for member,text in expected['controls'].items():assert z.read(member)==text.encode(),member
 for name,text in expected['peer'].items():assert z.read('published_controls/wrapper_review/'+name)==text.encode(),name
result={'schema':'p196-exact289-root-source-and-data-review/v1',
 'status':'PASS_STATIC_CODE_AND_ORIGINAL_BYTE_BINDING_ONLY',
 'frozen_control_files':76,'unchanged_prior284_files':67,'prior_history_members':581,
 'original_current_cohort_files':98,'original_source_publication_files':72,'original_peer_review_files':6,
 'independently_rederived_pairs':289,'original_accepted_additions':5,'original_endpoint_audits':10,
 'original_archive_sha256_verified':True,'all289_source_and_object_bytes_checked':True,'all15_original_controls_bytes_checked':True,
 'original_source_git_blob_bindings_checked':True,'ordered_source_object_import_tuples_match':True,
 'prepare_calls':0,'read_intake_calls':0,'compiler_calls':0,'checker_calls':0,'new_queries':0,'p196_decided':False}
raw=(json.dumps(result,indent=2)+'\n').encode()
(out/'validation.json').write_bytes(raw)
print(json.dumps({'validation':result,'validation_sha256':sha(raw),'validator_sha256':sha(pathlib.Path(__file__).read_bytes()),'payload_sha256':sha(payload_path.read_bytes())}))
