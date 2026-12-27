function checkTransport(input, hash) {
 const checks=[];
 function check(name,ok,details=null){checks.push({name,passed:!!ok,...(details===null?{}:{details})});}
 const base=input.baseline, runtime=input.runtime;
 const names=["restore_original_members.py","restore_union91.py","prepare_nine_union91_gate.py"];
 const reconstructed={}; for(const name of names)reconstructed[name]=base[name];
 check("nineteen_exact_transport_frames",input.frames.length===19);
 for(let i=0;i<input.frames.length;i++){
  const f=input.frames[i],count=reconstructed[f.file].split(f.before).length-1;
  check("forward_frame_"+i,count===1,{file:f.file,occurrences:count});
  if(count===1)reconstructed[f.file]=reconstructed[f.file].replace(f.before,f.after);
 }
 for(const name of names)check("complete_forward_bytes_"+name,reconstructed[name]===runtime[name]);
 const inverse=Object.fromEntries(names.map(n=>[n,runtime[n]]));
 for(let i=input.frames.length-1;i>=0;i--){
  const f=input.frames[i],count=inverse[f.file].split(f.after).length-1;
  check("inverse_frame_"+i,count===1,{file:f.file,occurrences:count});
  if(count===1)inverse[f.file]=inverse[f.file].replace(f.after,f.before);
 }
 for(const name of names)check("complete_inverse_bytes_"+name,inverse[name]===base[name]);
 for(const [name,pin] of Object.entries(input.expected))check("complete_current_pin_"+name,JSON.stringify(hash(runtime[name]))===JSON.stringify(pin));
 function blocks(s){const ms=[...s.matchAll(/^(?:def|class) ([A-Za-z_0-9]+).*$/gm)];return Object.fromEntries(ms.map((m,i)=>[m[1],s.slice(m.index,i+1<ms.length?ms[i+1].index:s.length)]));}
 const allowed={
 "restore_original_members.py":new Set(["fetch_commit","verify_origin_commit","bound_origin"]),
 "restore_union91.py":new Set(["ensure_commit","verify_origin_commit","git_member","restore_received"]),
 "prepare_nine_union91_gate.py":new Set(["origin_cache","review_bytes","bind_control_review","preflight","union_module","prepare"])
 };
 const changes={};
 for(const n of names){const a=blocks(base[n]),b=blocks(runtime[n]);changes[n]=[];for(const name of new Set([...Object.keys(a),...Object.keys(b)])){if(a[name]!==b[name])changes[n].push(name);else check("unchanged_callable_"+n+":"+name,true);}check("only_bounded_callables_"+n,changes[n].every(x=>allowed[n].has(x)),changes[n]);}
 const ctrl=runtime["prepare_nine_union91_gate.py"],reader=runtime["git_origin_cache.py"],union=runtime["restore_union91.py"],legacy=runtime["restore_original_members.py"];
 check("restore_carrier_repair_byte_identical",blocks(base["restore_union91.py"]).restore_carrier===blocks(union).restore_carrier);
 check("native_gate_byte_identical",blocks(base["prepare_nine_union91_gate.py"]).NativeGate===blocks(ctrl).NativeGate);
 for(const n of ["native_limits","child_limits","observed_axioms","execute","collect","main","load_scope"])check("native_control_unchanged_"+n,blocks(base["prepare_nine_union91_gate.py"])[n]===blocks(ctrl)[n]);
 check("no_historical_fetch_in_restorers",!/(?:fetch_commit|ensure_commit|["']fetch["'])/.test(legacy+union));
 check("current_control_commit_git_fetch_preserved",ctrl.includes('commits={scope["source_commit"],scope["activation_base"]}')&&ctrl.includes('commits.update(pin["commit"] for _,pin in control_reviews)')&&ctrl.includes('"fetch","--no-tags","--depth=1","origin",commit'));
 check("historical_source_fetch_removed",!ctrl.includes('commits.update(t[role+"_origin_commit"]')&&!ctrl.includes('commits.update(pin["commit"] for pin in reviews)'));
 check("all_nine_reviews_use_historical_mode",ctrl.includes('review_bytes(target["original_source_review"],historical=True)'));
 check("current_controls_use_direct_git",blocks(ctrl).bind_control_review.includes("raw=review_bytes(pin)")&&blocks(ctrl).review_bytes.includes('if not historical:')&&blocks(ctrl).review_bytes.includes('raw=origin_cache().read(pin,pin["bytes"]) if historical else git("show",origin)'));
 check("source_core_current_roles_still_checked",blocks(ctrl).bind_control_review.includes('git("rev-parse",scope["source_commit"]+":"+tracked)')&&blocks(ctrl).bind_control_review.includes('git("show",scope["source_commit"]+":"+tracked)==path.read_bytes()'));
 check("reader_has_no_network_fetch",!reader.includes('"fetch"')&&!reader.includes("urlopen")&&!reader.includes("requests."));
 for(const [label,literal] of Object.entries({
 strict_json_keys:'object_pairs_hook=no_duplicates',
 canonical_relative_path:'str(path) == value',
 exact_current_tree:'cache_tree == self.snapshot_cache_tree',
 exact_current_address_set:'set(actual) == set(self.cache_paths)',
 duplicate_original_address:'key not in self.entries',
 original_tree_chain:'item["parent_tree_sha"] == tree',
 snapshot_tree_chain:'item["tree"] == tree',
 leaf_byte_size:'item["size"] == expected["bytes"]',
 original_full_hash:'pins(data) == selected',
 caller_cap:'0 <= origin["bytes"] <= maximum',
 unknown_address:'(commit, path) in self.entries',
 current_leaf_git:'git(self.root, "rev-parse", target)',
 current_leaf_size:'git(self.root, "cat-file", "-s", target)',
 no_historical_existence_claim:'"historical_local_git_existence_claimed": False'
 }))check("reader_guard_"+label,reader.includes(literal));
 const binding=JSON.parse(runtime["ORIGIN_CACHE_BINDING.json"]),manifest=JSON.parse(runtime["GIT_ORIGIN_CACHE_MANIFEST.json"]),scope=JSON.parse(input.scope),contract=JSON.parse(runtime["CONTROL_REVIEW_CONTRACT.json"]),addresses=JSON.parse(input.addresses);
 check("actual_snapshot_identity",binding.snapshot_commit===input.snapshot.sha&&binding.snapshot_tree===input.snapshot.tree.sha&&JSON.stringify(binding.snapshot_actual_metadata)===JSON.stringify(input.snapshot));
 check("snapshot_manifest_pins_exact",["bytes","sha256","git_blob"].every(k=>binding.manifest_origin[k]===hash(runtime["GIT_ORIGIN_CACHE_MANIFEST.json"])[k]));
 const entries=manifest.entries,commits=manifest.original_api_commits;
 check("exact153_addresses",entries.length===153);
 check("exact28_api_commits",Object.keys(commits).length===28);
 check("exact14_opaque_entries",entries.filter(x=>x.content_kind==="opaque_binary").length===14);
 check("original_byte_total",entries.reduce((n,e)=>n+e.expected.bytes,0)===38903898);
 const mapped=new Map();
 for(const e of entries){
  const key=e.original_commit+":"+e.original_path;
  check("unique_original_address_"+key,!mapped.has(key));mapped.set(key,e);
  let tree=commits[e.original_commit].tree.sha,ok=tree===e.original_root_tree;
  const parts=e.original_path.split("/");
  ok=ok&&parts.length===e.original_path_chain.length;
  e.original_path_chain.forEach((v,i)=>{ok=ok&&v.parent_tree_sha===tree&&v.path===parts[i];if(i+1<parts.length){ok=ok&&v.type==="tree"&&v.mode==="040000";tree=v.sha;}else ok=ok&&v.type==="blob"&&v.mode==="100644"&&v.sha===e.expected.git_blob_sha1&&v.size===e.expected.bytes;});
  check("complete_original_path_"+key,ok);
  check("exact_cache_path_"+key,e.cache_path===binding.cache_prefix+"/"+e.original_commit+"/"+e.original_path);
 }
 for(const t of scope.targets){
  for(const role of ["source","audit"]){
   const e=mapped.get(t[role+"_origin_commit"]+":"+t[role+"_origin_path"]);
   check("nine_"+role+"_mapping_"+t.module,!!e&&e.expected.bytes===t[role+"_bytes"]&&e.expected.sha256===t[role+"_sha256"]&&e.expected.git_blob_sha1===t[role+"_git_blob"]);
  }
  const p=t.original_source_review,e=mapped.get(p.commit+":"+p.path);
  check("nine_genuine_review_mapping_"+t.module,!!e&&e.expected.bytes===p.bytes&&e.expected.sha256===p.sha256&&e.expected.git_blob_sha1===p.git_blob);
 }
 check("original_inventory153",addresses.unique_addresses===153&&addresses.read_calls===153&&addresses.entries.length===153);
 check("original_inventory_commit_set",JSON.stringify([...addresses.origin_commits].sort())===JSON.stringify(Object.keys(commits).sort()));
 for(const item of addresses.entries){
  const key=item.original_commit+":"+item.original_path,e=mapped.get(key);
  check("original_inventory_pin_"+key,!!e&&["bytes","sha256","git_blob_sha1","mode","type"].every(k=>e.expected[k]===item[k]));
  check("original_inventory_caps_"+key,!!e&&JSON.stringify(e.read_roles)===JSON.stringify(item.read_roles)&&item.read_roles.every(r=>Number.isSafeInteger(r.maximum_bytes)&&r.maximum_bytes>=item.bytes));
 }
 const original=JSON.parse(input.original_api_metadata);
 check("original_metadata28",original.commits.length===28);
 for(const item of original.commits)check("retained_original_api_metadata_"+item.sha,JSON.stringify(commits[item.sha])===JSON.stringify(item));
 check("nine_scope_exact_counts",scope.targets.length===9&&scope.targets.reduce((n,t)=>n+t.endpoints.length,0)===9);
 check("scope_remains_inactive",scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
 check("twenty_current_contract_roles",Object.keys(contract.roles).length===20);
 check("contract_remains_unbound",contract.reviewed_commit===null&&contract.source_identity_binding_pending===true&&contract.current_approval===false);
 for(const [role,p] of Object.entries(contract.roles)){const name=p.path.split("/").pop();if(runtime[name])check("current_role_pin_"+role,["bytes","sha256","git_blob"].every(k=>p[k]===hash(runtime[name])[k]));}
 for(const key of ["historical_origin_cache_ready","original_authority_preserved"])check("required_literal_"+key,contract.required_literals[key]===true);
 check("zero_historical_fetch_required",contract.required_literals.historical_git_fetches===0);
 return {schema:"p196-root-origin-cache-prepublication-checks-v1",status:checks.every(x=>x.passed)?"SOURCE_CHECKS_PASS_ACTUAL_CORE_BINDING_PENDING":"FAIL",checks_passed:checks.filter(x=>x.passed).length,checks_failed:checks.filter(x=>!x.passed).length,checks,changed_callables:changes,native_execution:false,actual_core_binding_pending:true};
}
