from pathlib import Path
import ast,difflib,hashlib,json
R=Path('/workspace/scratch/2fda1e9ac317');O=Path('/dev/shm/p196_root_delta11_2fda1e9ac317')
old=(R/'cap_analysis/recovery01_delta10/hydrate_accepted299_to309.py').read_text()
assert hashlib.sha256(old.encode()).hexdigest()=='37c334b8363161195e29ebdd0e0dcf57b0aa472f824a6fdfef782e7b1867fb44'
m=json.loads((O/'ACCEPTED299_TO310_DELTA_MANIFEST.json').read_bytes())
def one(s,a,b):
 assert s.count(a)==1,(a,s.count(a))
 return s.replace(a,b)
new=old.replace('299-to309','299-to310')
pins={'CHECKPOINT_REGISTRY_BLOB':m['checkpoint']['registry_blob'],'MANIFEST_SHA':hashlib.sha256((O/'ACCEPTED299_TO310_DELTA_MANIFEST.json').read_bytes()).hexdigest(),'NEW_REGISTRY_SHA':m['new_registry']['sha256'],'BUNDLE_SHA':m['bundle']['sha256'],'BUNDLE_BYTES':m['bundle']['bytes'],'ADDED_RAW_BYTES':m['bundle']['raw_member_bytes'],'TOTAL_RAW_BYTES':m['bundle']['total_raw_member_bytes']}
for k,v in pins.items():
 lines=[l for l in new.splitlines() if l.startswith(k+'=')];assert len(lines)==1
 new=one(new,lines[0],k+'='+json.dumps(v))
changes=[
('addition of ten immutable','addition of eleven immutable'),
('170801,1)}','170801,1),\n "ready":("ff8813d42c3fe673c06e3b9bc00b9cd834b25883","422b35c1f0e22f2823ca50639459dbc2e8c07475c5a019c96b32274b070d0193",175924,1)}'),
('add twenty fresh files, then verify all618','add twenty-two fresh files, then verify all620'),
('manifest["new_registry"]["count"]==309','manifest["new_registry"]["count"]==310'),
('registry_members(json.loads(newb),309)','registry_members(json.loads(newb),310)'),
('len(added)==10','len(added)==11'),('len(delta_expected)==20','len(delta_expected)==22'),
('bundle["added_pairs"]==10 and bundle["member_count"]==20','bundle["added_pairs"]==11 and bundle["member_count"]==22'),
('len(parts)==2 and [p["index"] for p in parts]==[0,1]','len(parts)==3 and [p["index"] for p in parts]==[0,1,2]'),
('packet["added_pair_count"]==10 and packet["member_count"]==20','packet["added_pair_count"]==11 and packet["member_count"]==22'),
('("new_registry",newb,NEW_REGISTRY_SHA,309)','("new_registry",newb,NEW_REGISTRY_SHA,310)'),
('len(files)==20','len(files)==22'),('len(members)==618','len(members)==620'),
('EXACT_ACCEPTED309_INPUT_BYTES_RESTORED','EXACT_ACCEPTED310_INPUT_BYTES_RESTORED'),
('"accepted_pairs":309','"accepted_pairs":310'),
('"added_pairs":10,"members":618','"added_pairs":11,"members":620'),
('twenty_fresh_readonly_files_added_to_exact_299','twenty_two_fresh_readonly_files_added_to_exact_299')]
for a,b in changes:new=one(new,a,b)
new=one(new,'        receipt=json.loads(rb)\n','        receipt=json.loads(rb)\n        is_ready=group=="ready"\n')
more=[
('receipt["schema"]=="p196.root-original-hosted-group-acceptance.v1"','receipt["schema"]==("p196.root-original-hosted-continuation02-acceptance.v1" if is_ready else "p196.root-original-hosted-group-acceptance.v1")'),
('receipt["input_count"]==299','receipt["input_count"]==(304 if is_ready else 299)'),
('receipt["input_registry_sha256"]==OLD_REGISTRY_SHA','receipt["input_registry_sha256"]==("8df43c173bf5849d22067516ed7f080402468a2e62fe40374061880b039c222f" if is_ready else OLD_REGISTRY_SHA)'),
('receipt["all598_input_bytes_verified"]','receipt["all608_input_bytes_verified" if is_ready else "all598_input_bytes_verified"]'),
('receipt["source_commit"]=="52268e27ab7a70d970efbad8a7ef7d4b67b93fca"','receipt["source_commit"]==("2d1d7c765b12bf5697c19f196f9d9352c030a69e" if is_ready else "52268e27ab7a70d970efbad8a7ef7d4b67b93fca")'),
('receipt["run_id"]=="51715795281"','receipt["run_id"]==("51720408338" if is_ready else "51715795281")')]
for a,b in more:new=one(new,a,b)
ast.parse(old);tree=ast.parse(new)
assert [n.name for n in tree.body if isinstance(n,ast.FunctionDef)]==[n.name for n in ast.parse(old).body if isinstance(n,ast.FunctionDef)]
source=O/'hydrate_accepted299_to310.py';assert not source.exists();source.write_text(new);source.chmod(0o444)
diff=''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile='hydrate_accepted299_to309.py',tofile='hydrate_accepted299_to310.py'))
(O/'HYDRATOR_EXACT_SOURCE_DELTA.diff').write_text(diff)
record={'schema':'p196.accepted299-to310.hydrator-source-revision.v1','status':'STATIC_SOURCE_PREPARED_INDEPENDENT_REVIEW_PENDING','old':{'blob':'1f4f96359586453d5d30fb77e096a271a1f3c906','sha256':hashlib.sha256(old.encode()).hexdigest(),'bytes':len(old.encode())},'new':{'path':str(source),'sha256':hashlib.sha256(new.encode()).hexdigest(),'bytes':len(new.encode())},'exact_delta':diff,'changes':'Exact310 data pins,11 additions,22 files,620 totals,3 parts, and one explicitly pinned original Continuation02 receipt with its distinct304-input schema. Original299 inventory, path, immutable-write, bounded-decode and network guards retained.','ast_parse_only':True,'function_names_unchanged':True,'hydrator_invocations':0,'proof_invocations':0,'accepted_proof_rebuilds':0}
(O/'HYDRATOR_SOURCE_REVISION_PROVENANCE.json').write_text(json.dumps(record,sort_keys=True,indent=2)+'\n')
print(json.dumps({'source':record['new'],'delta_chars':len(diff),'proof_invocations':0}))
