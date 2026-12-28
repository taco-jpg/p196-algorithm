"use strict";
function checkCacheBinding(input,H,helpers){
 const checks=[],f=input.files,b=input.baseline;
 const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
 const eq=(a,z)=>JSON.stringify(stable(a))===JSON.stringify(stable(z)),ok=(id,pass)=>checks.push({id,pass:!!pass});
 const memo=new Map(),pin=s=>{if(!memo.has(s))memo.set(s,H(s));return memo.get(s);};
 const current=JSON.parse(f["GIT_ORIGIN_CACHE_MANIFEST.json"]),old=JSON.parse(b["GIT_ORIGIN_CACHE_MANIFEST.json"]),binding=JSON.parse(f["ORIGIN_CACHE_BINDING.json"]),scope=JSON.parse(f["scope.json"]);
 ok("cache.manifest-schema",current.schema==="p196-git-origin-cache-v1");
 ok("cache.fixed-counts",current.entries.length===481&&Object.keys(current.original_api_commits).length===101&&current.entries.filter(e=>e.content_kind==="opaque_binary").length===46);
 ok("cache.binding-fixed-counts",binding.address_count===481&&binding.original_api_commit_count===101&&binding.opaque_member_count===46);
 ok("cache.scope-counts",current.scope.addresses===481&&current.scope.original_commits===101&&current.scope.opaque_binary_entries===46&&current.scope.inherited_addresses===467&&current.scope.new_addresses===14);
 ok("cache.ordinary-no-native-claims",binding.original_endpoint_requests===0&&binding.opaque_payloads_read_during_preparation===0&&binding.original_log_body_reads===0&&binding.historical_git_fetches===0);
 ok("cache.actual-data-root",input.dataCommit.sha===binding.snapshot_commit&&input.dataCommit.tree.sha===binding.snapshot_tree&&binding.snapshot_commit==="4e291a582281e62515b3cb32d39ab093c9a8bef8");
 ok("cache.embedded-data-metadata-actual",eq(binding.snapshot_actual_metadata,input.dataCommit));
 ok("cache.manifest-origin",binding.manifest_origin.commit===binding.snapshot_commit&&binding.manifest_origin.path===input.prefix+"/GIT_ORIGIN_CACHE_MANIFEST.json"&&["bytes","sha256","git_blob"].every(k=>binding.manifest_origin[k]===pin(f["GIT_ORIGIN_CACHE_MANIFEST.json"])[k]));
 ok("cache.current-root-coupled",binding.cache_prefix===input.prefix+"/origin-cache"&&current.cache_prefix===binding.cache_prefix&&scope.actual_data_snapshot===binding.snapshot_commit);
 let expectedTree=binding.snapshot_tree;
 for(let i=0;i<input.dataCachePathChecks.length;i++){
  const actual=input.dataCachePathChecks[i],declared=binding.snapshot_cache_path_chain[i];
  ok("cache.actual-data-path."+i,actual.tree===expectedTree&&declared.tree===actual.tree&&declared.path===actual.path&&declared.sha===actual.entry.sha&&declared.mode===actual.entry.mode&&declared.type===actual.entry.type);
  expectedTree=actual.entry.sha;
 }
 ok("cache.actual-subtree",expectedTree===binding.snapshot_cache_tree&&input.currentCacheTree===binding.snapshot_cache_tree);
 const by=Object.fromEntries(current.entries.map(e=>[e.original_commit+":"+e.original_path,e]));
 ok("cache.unique481-origin-addresses",Object.keys(by).length===481);
 const omitPath=e=>Object.fromEntries(Object.entries(e).filter(([k])=>k!=="cache_path"));
 for(const e of old.entries){
  const n=by[e.original_commit+":"+e.original_path];
  ok("cache.literal-old-entry."+e.original_commit+":"+e.original_path,n&&eq(omitPath(n),omitPath(e))&&n.cache_path===input.prefix+"/origin-cache/"+e.original_commit+"/"+e.original_path);
 }
 for(const [sha,m]of Object.entries(old.original_api_commits))ok("cache.literal-old-origin."+sha,eq(current.original_api_commits[sha],m));
 const oldKeys=new Set(old.entries.map(e=>e.original_commit+":"+e.original_path)),added=current.entries.filter(e=>!oldKeys.has(e.original_commit+":"+e.original_path));
 ok("cache.exact14-new-addresses",added.length===14&&added.filter(e=>e.content_kind==="opaque_binary").length===1);
 const actualLeaves=Object.fromEntries(input.currentLeaves.map(e=>[e.path,e]));
 const safe=s=>typeof s==="string"&&s&&!s.includes("\\")&&!s.includes("\0")&&!s.startsWith("/")&&!s.split("/").some(p=>p==="."||p===".."||p==="");
 let bytes=0;
 for(const e of current.entries){
  const id=e.original_commit+":"+e.original_path,relative=e.cache_path.slice(input.prefix.length+1),leaf=actualLeaves[relative],api=current.original_api_commits[e.original_commit],p=e.expected;
  ok("cache.safe-address."+id,/^[0-9a-f]{40}$/.test(e.original_commit)&&safe(e.original_path)&&e.cache_path===binding.cache_prefix+"/"+e.original_commit+"/"+e.original_path);
  ok("cache.actual-current-leaf."+id,leaf&&leaf.type==="blob"&&leaf.mode==="100644"&&leaf.size===p.bytes&&leaf.sha===p.git_blob_sha1&&p.mode==="100644"&&p.type==="blob");
  ok("cache.origin-root."+id,api&&api.sha===e.original_commit&&api.tree.sha===e.original_root_tree);
  const parts=e.original_path.split("/");let tree=e.original_root_tree,valid=e.original_path_chain.length===parts.length;
  for(let i=0;i<e.original_path_chain.length;i++){const row=e.original_path_chain[i];valid=valid&&row.parent_tree_sha===tree&&row.path===parts[i]&&row.type===(i===parts.length-1?"blob":"tree")&&row.mode===(i===parts.length-1?"100644":"040000");tree=row.sha;}
  ok("cache.complete-origin-path."+id,valid&&tree===p.git_blob_sha1&&e.original_leaf.sha===p.git_blob_sha1&&e.original_leaf.size===p.bytes);
  bytes+=p.bytes;
 }
 ok("cache.total-declared-byte-size",bytes===current.scope.total_bytes);
 for(const [sha,m]of Object.entries(input.originCommitMetadata).filter(([sha])=>Object.hasOwn(current.original_api_commits,sha)))ok("cache.new-origin-actual-metadata."+sha,eq(current.original_api_commits[sha],m));
 for(const e of added){
  const id=e.original_commit+":"+e.original_path,body=input.newOrdinaryBodies[id];
  if(e.content_kind==="opaque_binary")ok("cache.new-opaque-metadata-only",body===undefined&&e.expected.git_blob_sha1==="2a0833e0aa3b2502356efbc4e7fd216f15bbe18a"&&e.expected.bytes===1272328);
  else ok("cache.new-whole-ordinary-body."+id,typeof body==="string"&&pin(body).bytes===e.expected.bytes&&pin(body).sha256===e.expected.sha256&&pin(body).git_blob===e.expected.git_blob_sha1);
 }
 const bound=JSON.parse(input.bindingBodies["binding/ACTUAL_SOURCE_BINDING.json"]),contract=JSON.parse(input.bindingBodies["CONTROL_REVIEW_CONTRACT.json"]),readiness=JSON.parse(input.bindingBodies["READINESS.json"]),coreContract=JSON.parse(f["CONTROL_REVIEW_CONTRACT.json"]);
 ok("binding.actual-core-identity",bound.source_commit===input.coreMeta.sha&&bound.source_tree===input.coreMeta.tree.sha&&bound.source_subtree===input.currentSubtree&&bound.source_prefix===input.prefix);
 ok("binding.embedded-source-metadata",eq(bound.source_actual_metadata,input.coreMeta));
 ok("binding.actual-binding-parent",input.bindingMeta.parents.length===1&&input.bindingMeta.parents[0].sha===bound.source_commit);
 ok("binding.fixed1-4-3-124-125",eq(bound.fixed_counts,{modules:1,endpoints:4,native_stages:3,retained_providers:124,prospective_modules:125}));
 ok("binding.source-scope-pin",eq(bound.scope_pin,pin(f["scope.json"])));
 ok("binding.data-snapshot",bound.data_core===binding.snapshot_commit&&eq(bound.data_cache_binding,binding));
 ok("binding.roles-exact",eq(bound.roles,contract.roles)&&eq(bound.roles,coreContract.roles)&&Object.keys(bound.roles).length===72);
 const controller=f["prepare_next_history_gate.py"],pins=helpers.pyJSON(helpers.pyAssignment(controller,"INPUT_PINS").raw);
 ok("binding.all69-controller-inputs",eq(bound.input_pins,pins)&&Object.keys(pins).length===69);
 ok("binding.strict-stage-pin",eq(bound.strict_stage,pin(helpers.methods(controller).stage)));
 ok("binding.task32-descriptor",eq(bound.task32_descriptor,scope.received_task32_descriptor));
 ok("binding.control-remains-source-only",bound.current_native_acceptance===false&&bound.root_control_pending===true&&bound.independent_control_pending===true&&Object.values(bound.operations).every(v=>v===0));
 ok("binding.contract-current-source",contract.reviewed_commit===bound.source_commit&&contract.actual_installer_core===bound.source_commit&&contract.source_identity_binding_pending===false);
 const changes=helpers.diffJson(coreContract,contract);
 ok("binding.contract-three-fields-only",eq(changes.map(r=>r.path.join(".")).sort(),["actual_installer_core","reviewed_commit","source_identity_binding_pending"]));
 ok("binding.readiness-current-source",readiness.current_source_core===bound.source_commit&&readiness.actual_data_core===binding.snapshot_commit&&readiness.native_ready===false&&eq(readiness.scope,{retained:124,new_modules:1,new_endpoints:4,new_stages:3,prospective:125}));
 ok("binding.author-disclosure-explicit",contract.author_disclosure.includes("v1_minimal_review")&&contract.author_disclosure.includes("Native117 authored100db and the Task32 receiver"));
 ok("binding.current-report-requirements",contract.required_report_schema==="p196-next-one-union124-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&eq(contract.controls_required,["root","independent"]));
 const receipt=input.authorReceipt,parser=input.parserContract,finalBy=Object.fromEntries(input.finalLeaves.map(e=>[e.path,e]));
 ok("handoff.actual-author-final",input.finalMeta.sha==="6a2e2861f1d48a4c1d492fb1cbb599241223dae5"&&input.finalMeta.tree.sha==="989ed89554527fe65ef3c19a171626dc5e73b42b"&&input.finalMeta.parents.length===1&&input.finalMeta.parents[0].sha===receipt.reproduction_snapshot);
 ok("handoff.receipt-source-and-data",receipt.source_core===bound.source_commit&&receipt.source_tree===bound.source_tree&&receipt.source_subtree===bound.source_subtree&&receipt.data_core===binding.snapshot_commit);
 ok("handoff.receipt-source-only",receipt.native_ready===false&&receipt.current_native_acceptance===false&&receipt.status==="SOURCE_AUTHOR_SEALED_NATIVE_CONTROLS_PENDING");
 for(const[role,p]of Object.entries(contract.roles)){
  const name=p.path.slice(input.prefix.length+1),leaf=finalBy[name];
  ok("handoff.final-role-preserved."+role,leaf&&leaf.sha===p.git_blob&&leaf.size===p.bytes&&leaf.mode==="100644"&&leaf.type==="blob");
 }
 ok("handoff.final-scope-preserved",finalBy["scope.json"].sha===pin(f["scope.json"]).git_blob);
 ok("handoff.final-cache-preserved",input.finalCacheTree===binding.snapshot_cache_tree);
 ok("handoff.parser-current-source-counts",parser.current_native_source===bound.source_commit&&eq(parser.fixed_counts,bound.fixed_counts)&&eq(parser.native_stage_pin,bound.strict_stage));
 ok("handoff.parser-source-only-owner",parser.status==="SOURCE_ONLY_SYNTHETIC_CHECKED_ACTUAL_INPUT_PENDING"&&parser.one_shot_owner==="Root"&&parser.future_original_read===false&&parser.future_original_parsed===false&&parser.previous_original_logs_read_or_reparsed===false&&parser.current_actual_original_invocations===0&&parser.original_endpoint_requests===0);
 return {schema:"p196-native117-one-target-cache-binding-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,failures:checks.filter(x=>!x.pass)};
}
module.exports={checkCacheBinding};
