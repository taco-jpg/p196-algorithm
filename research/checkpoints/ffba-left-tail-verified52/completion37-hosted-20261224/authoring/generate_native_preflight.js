function buildNative37Preflight(hosted,p,api) {
 let current=hosted;const replacements=[];
 function change(before,after){if(current.split(before).length!==2)throw Error("Native delta anchor missing/duplicated: "+before.slice(0,100));current=current.replace(before,after);replacements.push({before,after});}
 change('"""Blocking hosted source/control validation; no artifact intake or proof."""','"""Blocking local selected-source/control validation; immutable full history remains Git-bound; no intake or proof."""');
 change('control=json.loads((PACKET/"control_manifest.json").read_bytes())','control=json.loads(frozen(PACKET/"control_manifest.json",NATIVE_CONTROL_MANIFEST_SHA))');
 const constants=[
  'NATIVE_CONTROL_MANIFEST_SHA='+JSON.stringify(p.controlSha),
  'NATIVE_SOURCE_BINDING_SHA='+JSON.stringify(p.sourceBindingSha),
  'NATIVE_MANIFEST_SHA='+JSON.stringify(p.manifestSha),
  'NATIVE_CHECKOUT=pathlib.Path('+JSON.stringify(p.checkout)+')',
  'NATIVE_WORK=pathlib.Path('+JSON.stringify(p.work)+')',
  'NATIVE_LEAN=pathlib.Path('+JSON.stringify(p.lean)+')',
  'NATIVE_CHECKER=pathlib.Path('+JSON.stringify(p.checker)+')',
  'NATIVE_ORIGINAL=pathlib.Path('+JSON.stringify(p.originalArtifact)+')',
  '',
  'def local_execution_partition(rows):',
  ' assert ROOT==NATIVE_CHECKOUT.resolve(),"Unexpected native checkout"',
  ' assert not NATIVE_WORK.exists(),"Native work already exists; no silent restart"',
  ' assert NATIVE_ORIGINAL.is_file() and NATIVE_ORIGINAL.stat().st_size==153528871',
  ' assert sha(NATIVE_LEAN.read_bytes())=="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"',
  ' assert sha(NATIVE_CHECKER.read_bytes())=="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"',
  ' assert OUT!=ROOT and ROOT not in OUT.parents and OUT!=NATIVE_WORK and NATIVE_WORK not in OUT.parents',
  ' binding=json.loads(frozen(PACKET/"source_tree_binding.json",NATIVE_SOURCE_BINDING_SHA))',
  ' manifest=json.loads(frozen(SOURCE/"manifest.json",NATIVE_MANIFEST_SHA))',
  ' assert binding["source_commit"]=='+JSON.stringify(p.sourceCommit),
  ' assert binding["source_tree"]=='+JSON.stringify(p.sourceTree),
  ' assert binding["source_subtree"]=="0f2127757a9437cd4866fc13fe1d267639ada0ce"',
  ' source_prefix=str(PREFIX/"completion37-source-20261224")+"/"',
  ' bound={r["path"]:r for r in binding["actual_tree_file_readbacks"]}',
  ' published={r["path"]:r for r in rows if r["path"].startswith(source_prefix)}',
  ' assert len(bound)==len(published)==1064 and set(bound)==set(published)',
  ' for path,row in bound.items():',
  '  assert row["exact"] is True and row["source_sha256"]==published[path]["sha256"]',
  '  assert row["utf8_bytes"]==published[path]["bytes"]',
  '  assert re.fullmatch(r"[0-9a-f]{40}",row["git_blob_sha"])',
  '  assert row["path"]==source_prefix+row["relative_path"] and ".." not in pathlib.PurePosixPath(row["relative_path"]).parts',
  ' selected={source_prefix+r["source_path"] for r in manifest["targets"]}',
  ' assert len(selected)==36 and len(manifest["targets"])==36',
  ' local_source=selected|{source_prefix+"manifest.json",source_prefix+"registry.json"}',
  ' assert len(local_source)==38 and local_source.issubset(bound)',
  ' omitted=set(bound)-local_source',
  ' assert len(omitted)==1026',
  ' local_rows=[r for r in rows if r["path"] not in omitted]',
  ' assert len(local_rows)==226 and len(local_rows)+len(omitted)==len(rows)',
  ' return local_source,omitted,local_rows',
  ''
 ].join("\n");
 change("def main():",constants+"\ndef main():");
 change(' for row in rows:\n  raw=frozen(ROOT/row["path"],row["sha256"])\n  assert len(raw)==row["bytes"]\n  if row["path"].endswith(".py"):ast.parse(raw)',
 ' local_source,omitted_source_paths,local_rows=local_execution_partition(rows)\n for row in local_rows:\n  raw=frozen(ROOT/row["path"],row["sha256"])\n  assert len(raw)==row["bytes"]\n  if row["path"].endswith(".py"):ast.parse(raw)');
 change(' for row in binding["actual_tree_file_readbacks"]:\n  raw=frozen(ROOT/row["path"],row["source_sha256"])\n  assert len(raw)==row["utf8_bytes"] and row["exact"] is True\n  assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\\x00"+raw).hexdigest()==row["git_blob_sha"]',
 ' for row in binding["actual_tree_file_readbacks"]:\n  if row["path"] in omitted_source_paths:\n   continue\n  assert row["path"] in local_source\n  raw=frozen(ROOT/row["path"],row["source_sha256"])\n  assert len(raw)==row["utf8_bytes"] and row["exact"] is True\n  assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\\x00"+raw).hexdigest()==row["git_blob_sha"]');
 change(' "input_files":len(rows),"source_files":len(source_paths),"intake_files":178,',
 ' "input_files":len(rows),"source_files":len(source_paths),"intake_files":178,\n "execution_context":"LOCAL_NATIVE_STATIC_SELECTED_SOURCE_AND_IMMUTABLE_HISTORY_BINDING",\n "local_input_files":len(local_rows),"local_source_files":len(local_source),\n "immutable_history_files_adopted_from_published_binding":len(omitted_source_paths),\n "all_published_source_bytes_read_locally":False,"all36_selected_source_bytes_read_locally":True,\n "source_commit":'+JSON.stringify(p.sourceCommit)+',"source_tree":'+JSON.stringify(p.sourceTree)+',\n "source_binding_sha256":NATIVE_SOURCE_BINDING_SHA,"fresh_native_work":str(NATIVE_WORK),\n "restored_runtime_binaries_hash_checked":True,"original_archive_stat_only_before_prepare":True,');
 for(const [before,after] of [
  ['"p196-completion37-hosted-static-validation/v1"','"p196-completion37-native-static-validation/v1"'],
  ['"PASS_HOSTED_STATIC_SOURCE_CONTROL_AND_INTERFACE"','"PASS_NATIVE_SELECTED_SOURCE_CONTROL_AND_IMMUTABLE_HISTORY_BINDING"'],
  ['"HOSTED_PYTHON_STATIC_VALIDATION"','"LOCAL_NATIVE_PYTHON_STATIC_VALIDATION"']
 ]){const n=current.split(before).length-1;if(n<1)throw Error(before);current=current.split(before).join(after);replacements.push({before,after,occurrences:n});}
 let inverse=current;
 for(const r of [...replacements].reverse()){
  if(inverse.split(r.after).length-1!==(r.occurrences||1))throw Error("Inverse ambiguity");
  inverse=inverse.split(r.after).join(r.before);
 }
 if(inverse!==hosted)throw Error("Native inverse did not recover hosted validator");
 return {source:current,replacements,report:{schema:"p196-completion37-native-preflight-delta/v1",status:"EXACT_INVERSE_TO_REVIEWED_HOSTED_VALIDATOR",
  hosted_validator_sha256:api.sha256(hosted),native_validator_sha256:api.sha256(current),
  published_inputs:1252,locally_required_inputs:226,local_selected_source_files:36,local_source_manifest_registry_files:2,
  adopted_immutable_history_files:1026,intake_files:178,controls:9,downloader_files:1,
  source_commit:p.sourceCommit,source_tree:p.sourceTree,source_tree_binding_sha256:p.sourceBindingSha,
  no_runner_change:true,protected_gate_functions_unchanged:true,
  all_non_source_inputs_still_locally_hash_checked:true,only_exact_frozen_source_history_omitted:true,
  archive_bytes_not_read_by_static_preflight:true,archive_full_hash_required_by_prepare:true,
  preflight_execution:false,adapter_imports:0,prepare_calls:0,read_intake_calls:0,compiler_calls:0,checker_calls:0,
  native_launch_authorization:"PENDING_ROOT_FINAL_REVIEW"}};
}