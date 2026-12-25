import pathlib,json,hashlib,re,shutil
author=pathlib.Path('/tmp/p196_completion28_root_repairs')
original=pathlib.Path('/tmp/p196_completion28_transport1_terminal_51735367690/failures')
out=pathlib.Path('/workspace/scratch/ffba608bf883/provenance/completion28_root_repairs_tail_review')
out.mkdir(parents=True,exist_ok=True)
checks=json.loads(r'''[{"module":"RootEightPhaseTwelveSecondBound","original_source":"742c731862e2dda21e1b5ca49f6e495851aaca3205f2438514031488aab93279","current_source":"041ff97c70cb3e2626f09f639d70fcddc80eb14cc3d328092891819462a7569f","receipt":"008572b702cf9d9decc2da33b1ce3540713fcd3e6617aebef29fd1087533b3a9","log":"f5793b15b8aa80a47caaea4c5f0d2b6b4609c3ca252f4ba64b5dbc14e3ae148a","diff":"2645171726164532e82eaa2e93f5483175b4f40b05c6eb41e03fa1bfc90f8ae5","all_headers":2,"public_headers":["phase12_head_two_six_second_bound","returning_phase12_two_thirteen_second_bound"],"exact_forward_inverse_delta":true,"all_other_source_bytes_unchanged":true},{"module":"RootEightPhaseFourteenHeadTenSecond","original_source":"5adb4fc0be8184f9906110a798dc7cfe2082b4656948a703b1f8fb63ee8e7dbc","current_source":"ad682edddf81a58467771faa7805daa683f1931d9a8663f68e238d775dd8ce4e","receipt":"b928b5156fc975735853c247359c6a88a70c218dc52344190103a35d1ff5b282","log":"f65dd55d28c251df765a0c39a618f4992c037932a05cb06d2b189cb8d0ce4f8a","diff":"25065a52abfb743b007d2142be61e469198a64f9f6bfc6daafcebe9cfcb23ef7","all_headers":2,"public_headers":["phase14_head_ten_second_states"],"exact_forward_inverse_delta":true,"all_other_source_bytes_unchanged":true}]''')
replacements=json.loads(r'''[{"module":"RootEightPhaseTwelveSecondBound","pairs":[{"before":"        left\n        omega\n      · rw [he] at h6","after":"        left\n        have hquot_nonneg : 0 ≤ (p+q)/10 := Nat.zero_le _\n        omega\n      · rw [he] at h6"}]},{"module":"RootEightPhaseFourteenHeadTenSecond","pairs":[{"before":"      have hz : B=[] := List.length_eq_zero.mp (by omega)","after":"      have hz : B=[] := by simpa using hlen"},{"before":"          have hC : C=[] := List.length_eq_zero.mp (by simp at hBlen; omega)","after":"          have hC : C=[] := by simpa using hBlen"}]}]''')
results=[]
for row in checks:
 name=row['module']; d=author/name
 old=(d/'source.before.lean.txt').read_bytes(); new=(d/(name+'.lean')).read_bytes()
 assert old==(original/name/(name+'.lean')).read_bytes()
 for fn in ['receipt.json','compile.log']:
  assert (d/fn).read_bytes()==(original/name/fn).read_bytes()
 receipt=json.loads((d/'receipt.json').read_text())
 assert hashlib.sha256(old).hexdigest()==receipt['source_sha256']==row['original_source']
 assert hashlib.sha256((d/'compile.log').read_bytes()).hexdigest()==receipt['steps'][0]['log_sha256']==row['log']
 assert hashlib.sha256(new).hexdigest()==row['current_source']
 text=old.decode()
 pairs=next(x['pairs'] for x in replacements if x['module']==name)
 for pair in pairs:
  assert text.count(pair['before'])==1
  text=text.replace(pair['before'],pair['after'])
 assert text.encode()==new
 for pair in reversed(pairs):text=text.replace(pair['after'],pair['before'])
 assert text.encode()==old
 headers=lambda b:re.findall(rb'^(?:private )?theorem [A-Za-z0-9_]+[\s\S]*?:= by',b,re.M)
 assert headers(old)==headers(new)
 assert re.findall(rb'^(?:import|set_option) .*',old,re.M)==re.findall(rb'^(?:import|set_option) .*',new,re.M)
 target=out/'evidence'/name;target.mkdir(parents=True,exist_ok=True)
 for p in d.iterdir():
  if p.is_file():shutil.copyfile(p,target/p.name)
 results.append({'module':name,'source_sha256':row['current_source'],'original_zip_extraction_bytes_matched':True,'reversible_exact_delta':True,'all_headers_unchanged':True,'imports_options_unchanged':True})
result={'schema':'p196-completion28-root-repair-peer-data/v1','status':'PASS_DATA_ONLY','results':results,'compiler_calls':0,'checker_calls':0,'numeric_queries':0,'artifact_downloads':0}
(out/'data_validation.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
