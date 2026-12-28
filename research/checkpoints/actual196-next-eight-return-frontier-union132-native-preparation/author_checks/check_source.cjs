"use strict";
const {hashText}=require("./hash_runtime.cjs");
function verify(input){
 const C=input.current,B=input.baseline,checks=[],failures=[];
 const ck=(id,ok,detail=null)=>{checks.push({id,pass:!!ok,...(ok?{}:{detail})});if(!ok)failures.push(id);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const parse=n=>JSON.parse(C[n]);
 const scope=parse("scope.json"),project=parse("PROJECT_CLOSURE.json"),union=parse("PROVIDER_UNION132.json"),oldUnion=JSON.parse(B["PROVIDER_UNION129.json"]),plan=parse("EXTRA_RECEIVED_UPPER_FOURTH_THREE_PLAN.json"),contract=parse("CONTROL_REVIEW_CONTRACT.json"),code=C["prepare_next_history_gate.py"],prefix=input.prefix;
 const pin=(n)=>hashText(C[n]);
 const modules=scope.targets.map(t=>t.module),endpoints=scope.targets.flatMap(t=>t.endpoints);
 ck("fixed-scope",scope.schema==="p196-next-eight-return-frontier-fixed-scope-v1"&&scope.new_module_count===8&&scope.new_endpoint_count===21&&scope.new_native_stages===24&&scope.old_module_count===132&&scope.provider_union_count===132);
 ck("fixed-module-endpoint-cardinality",modules.length===8&&new Set(modules).size===8&&endpoints.length===21&&new Set(endpoints).size===21);
 ck("not-armed",scope.status==="PREPARED_CURRENT_CONTROLS_PENDING"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 ck("no-old-replay",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries","receiver_original_requests_in_this_gate"].every(k=>scope[k]===0)&&scope.canonical_verifier_invoked===false);
 ck("provider-counts",union.provider_count===132&&union.ready_provider_count===132&&union.source_object_files===264&&union.ready_source_object_files===264&&union.root_custody_admission_confirmed===true);
 ck("retained129-literal",eq(union.providers.slice(0,129),oldUnion.providers)&&eq(union.order.slice(0,129),oldUnion.order));
 ck("exact-upper-three",eq(union.order.slice(129),plan.module_order)&&plan.module_order.length===3);
 ck("project-fixed-counts",project.schema==="p196-next-eight-return-frontier-project-closure-v1"&&project.old_module_count===132&&project.new_module_count===8&&project.new_endpoint_count===21&&project.new_native_stages===24);
 ck("project-order",eq(project.project_order,[...union.order,...modules])&&project.project_order.length===140);
 const seen=new Set();
 for(const row of project.old_modules.concat(project.new_modules)){
   ck("project-edge/"+row.module,eq(project.project_edges[row.module],row.imports.filter(x=>x.startsWith("P196."))));
   ck("topological/"+row.module,row.imports.filter(x=>x.startsWith("P196.")).every(x=>seen.has(x)));seen.add(row.module);
 }
 ck("project-exact-edges",Object.values(project.project_edges).reduce((n,x)=>n+x.length,0)===274&&project.unselected_dependencies.length===0);
 for(let i=0;i<132;i++)ck("old-row-projection/"+i,eq(project.old_modules[i],Object.fromEntries(["module","imports","source","object","restoration","accepted_key","acceptance_kind"].map(k=>[k,union.providers[i][k]]))));
 ck("new-row-projection",eq(project.new_modules,scope.targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints}))));
 const pblock=code.match(/^INPUT_PINS=(\{[\s\S]*?\n\})/m),pins=JSON.parse(pblock[1]);
 ck("exact-input-count",Object.keys(pins).length===82);
 for(const[name,p]of Object.entries(pins))ck("current-input/"+name,typeof C[name]==="string"&&eq(hashText(C[name]),p));
 const expected=JSON.parse(code.match(/    expected=(\{[\s\S]*?\n    \})/)[1]);
 ck("exact-role-count",Object.keys(expected).length===85&&Object.keys(contract.roles).length===85);
 for(const[role,name]of Object.entries(expected))ck("role/"+role,eq(contract.roles[role],{path:prefix+"/"+name,...pin(name)}));
 const controlFiles=JSON.parse(code.match(/^CONTROL_FILES=(\[[\s\S]*?\n\])/m)[1]),execFiles=JSON.parse(code.match(/^EXECUTABLE_INPUT_FILES=(\[[\s\S]*?\n\])/m)[1]);
 ck("control-file-completeness",controlFiles.length===121&&controlFiles.every(n=>typeof C[n]==="string"));
 ck("executable-file-completeness",execFiles.length===112&&execFiles.every(n=>typeof C[n]==="string"));
 ck("control-schema-match",contract.required_report_schema==="p196-next-eight-return-frontier-control-review-v1"&&code.includes('review["schema"]=="'+contract.required_report_schema+'"'));
 ck("control-fixed-counts",contract.new_module_count===8&&contract.new_endpoint_count===21&&contract.new_native_stages===24&&contract.old_module_count===132);
 ck("two-independent-controls",eq(contract.controls_required,["root","independent"])&&contract.distinct_reviewer_strings_required===true&&contract.excluded_runtime_author_agent==="/root/verification_access");
 ck("five-freeze-fields",eq([...contract.freeze_fields].sort(),["activation_base","independent_control_review","root_control_review","source_commit","status"]));
 for(const[k,v]of Object.entries(contract.required_literals))ck("control-literal/"+k,code.includes('review["'+k+'"]')&&(typeof v==="boolean"||v===0||Array.isArray(v)));
 const allow=parse("SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"),types=parse("FULL_TYPE_INVENTORY.json");
 ck("allowlist-three-way",allow.schema==="p196-next-eight-source-review-schema-allowlist-v1"&&code.includes(allow.schema)&&C["source_review_contract.py"].includes(allow.schema));
 ck("only-standard-report-schema",eq(allow.allowed,["p196-independent-source-api-review-v1"]));
 ck("full-type-inventory-count",types.new_module_count===8&&types.new_endpoint_count===21&&eq(types.modules.map(m=>m.module),modules));

 const byRef=input.source_refs;
 const trimMap=o=>Object.fromEntries(Object.entries(o).map(([k,v])=>[k,v.trim()]));
 const mapValues=(o,es)=>Array.isArray(o)?o:es.map(e=>o[e]);
 const imports=s=>[...s.matchAll(/^import ([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
 const prints=s=>[...s.matchAll(/^#print axioms ([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
 const keysEq=(o,es)=>o&&typeof o==="object"&&!Array.isArray(o)&&eq(Object.keys(o).sort(),[...es].sort());
 function origin(r,t,role,label){
  const aliases=role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"];
  const values=aliases.filter(k=>k in r).map(k=>r[k]),entry=r[role];
  if(entry&&"commit" in entry)values.push(entry.commit);
  ck(label+"/origin",values.length>0&&values.every(v=>typeof v==="string"&&v===t[role+"_origin_commit"]));
  ck(label+"/identity",entry&&entry.path===t[role+"_origin_path"]&&entry.bytes===t[role+"_bytes"]&&entry.sha256===t[role+"_sha256"]);
  const blobs=entry?["git_blob","git_blob_sha1"].filter(k=>k in entry).map(k=>entry[k]):[];
  ck(label+"/git-aliases",blobs.length>0&&blobs.every(v=>v===t[role+"_git_blob"]));
 }
 for(let i=0;i<scope.targets.length;i++){
  const t=scope.targets[i],short=t.module.split(".").pop(),es=t.endpoints;
  const body=C[t.source_path.slice(prefix.length+1)],audit=C[t.audit_path.slice(prefix.length+1)];
  const review=parse(t.original_source_review.local_file),api=parse("source-api/"+short+"/API_BINDINGS.json"),inventory=types.modules[i];
  const pub={};for(const m of body.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){const e=t.module+"."+m[1];ck("public-unique/"+e,!(e in pub));pub[e]=body.slice(m.index+m[0].length,body.indexOf(":=",m.index+m[0].length));}
  const examples=[...audit.matchAll(/^example\b/gm)],expanded={};
  ck("audit-example-count/"+short,examples.length===es.length);
  for(let j=0;j<es.length;j++){const m=examples[j];if(m)expanded[es[j]]=audit.slice(m.index+m[0].length,audit.indexOf(":=",m.index+m[0].length));}
  ck("public-set/"+short,keysEq(pub,es));
  ck("source-imports/"+short,eq(imports(body),t.imports));
  ck("audit-import/"+short,eq(imports(audit),[t.module]));
  ck("source-namespace/"+short,body.includes("namespace "+t.module)&&body.includes("end "+t.module));
  ck("source-prints/"+short,eq(prints(body),t.source_axiom_commands)&&eq(t.source_axiom_commands,es));
  ck("audit-prints/"+short,eq(prints(audit),t.audit_axiom_commands)&&eq(t.audit_axiom_commands,es));
  ck("source-pin/"+short,eq(hashText(body),{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob}));
  ck("audit-pin/"+short,eq(hashText(audit),{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob}));
  for(const role of ["source","audit","api","genuine"]){
    const ref=byRef[short+"/"+role],local=role==="source"?body:role==="audit"?audit:role==="api"?C["source-api/"+short+"/API_BINDINGS.json"]:C[t.original_source_review.local_file];
    ck("whole-original/"+short+"/"+role,typeof ref.text==="string"&&ref.text===local&&eq(hashText(ref.text),ref.pin)&&/^[a-f0-9]{40}$/.test(ref.commit)&&ref.path.length>0);
  }
  ck("review-schema/"+short,review.schema===t.source_review_schema&&review.schema===allow.per_module[t.module]&&review.schema==="p196-independent-source-api-review-v1");
  ck("review-status/"+short,review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.checks_failed===0&&review.native_acceptance===false&&eq(review.blockers,[]));
  ck("review-snapshot/"+short,review.reviewed_commit===t.review_snapshot_commit&&t.review_snapshot_commit===allow.reviewed_snapshot_commit_per_module[t.module]);
  ck("review-module/"+short,review.module===t.module&&eq(review.endpoints,es));
  ck("review-representation/"+short,t.source_review_representation==="standard-endpoint-maps-trimmed"&&allow.representation_per_module[t.module]===t.source_review_representation&&review.full_expanded_audit_matches_public_type_byte_for_byte===true);
  for(const role of ["source","audit"])origin(review,t,role,"review/"+short+"/"+role);
  for(const [kind,obj]of [["review",review],["api",api],["inventory",inventory]]){
    for(const [name,expected]of [["raw_public_types",pub],["raw_expanded_types",expanded],["full_public_types",trimMap(pub)],["full_expanded_types",trimMap(expanded)]]){
      ck(kind+"/"+short+"/"+name,keysEq(obj[name],es)&&es.every(e=>obj[name][e]===expected[e]));
    }
    ck(kind+"/"+short+"/call-counts",keysEq(obj.explicit_argument_counts,es)&&es.every(e=>obj.explicit_argument_counts[e]===t.explicit_argument_counts[e]));
    ck(kind+"/"+short+"/call-vectors",keysEq(obj.argument_order,es)&&es.every(e=>eq(typeof obj.argument_order[e]==="string"?obj.argument_order[e].split(/\s+/):obj.argument_order[e],t.argument_order[e])));
  }
  ck("exact-numeric-imported-count/"+short,allow.explicit_imported_types_representation_per_module[t.module]==="exact-count"&&Number.isInteger(review.explicit_imported_types)&&review.explicit_imported_types===es.length&&Number.isInteger(api.explicit_imported_types)&&api.explicit_imported_types===es.length&&t.explicit_imported_types===es.length);
  for(const key of ["full_type_count","full_endpoint_count"])if(key in review)ck("review-declared-count/"+short+"/"+key,Number.isInteger(review[key])&&review[key]===es.length);
  for(const e of es){
    ck("full-type-equality/"+e,pub[e].trim()===expanded[e].trim());
    const idx=es.indexOf(e),m=examples[idx],end=idx+1<examples.length?examples[idx+1].index:audit.length,proof=audit.slice(audit.indexOf(":=",m.index)+2,end);
    const call=t.argument_order[e].join(" ");
    ck("literal-explicit-caller/"+e,[e+" "+call,"by exact "+e+" "+call].includes(proof.split(/\n\s*\n/)[0].trim().replace(/\s+/g," ")));
    ck("caller-count/"+e,t.argument_order[e].length===t.explicit_argument_counts[e]&&Number.isInteger(t.explicit_argument_counts[e]));
  }
 }

 const canonical=v=>Array.isArray(v)?v.map(canonical):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])])):v;
 const same=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const delta=parse("PROGRAM_DELTA.json"),functions=parse("FUNCTION_BINDINGS.json");
 const count=(s,x)=>s.split(x).length-1;
 function substitutions(before,after,frames,label){
   let s=before;
   for(const f of frames){ck(label+"/forward-count/"+f.id,count(s,f.before)===f.count);s=s.split(f.before).join(f.after);}
   ck(label+"/whole-forward",s===after);
   s=after;for(const f of [...frames].reverse()){ck(label+"/inverse-count/"+f.id,count(s,f.after)===f.count);s=s.split(f.after).join(f.before);}
   ck(label+"/whole-inverse",s===before);
 }
 ck("controller-frame-count",delta.controller.frames.length===46);
 ck("controller-before-pin",eq(hashText(B["prepare_next_history_gate.py"]),delta.controller.before));
 ck("controller-after-pin",eq(pin("prepare_next_history_gate.py"),delta.controller.after));
 substitutions(B["prepare_next_history_gate.py"],code,delta.controller.frames,"controller");
 const rd=delta.new_upper_fourth_restorer,oldRestorer=B["restore_received_fourth_four_three.py"],newRestorer=C["restore_received_upper_fourth_three.py"];
 ck("restorer-before-pin",eq(hashText(oldRestorer),rd.before));ck("restorer-after-pin",eq(hashText(newRestorer),rd.after));ck("restorer-frame-count",rd.frames.length===42);
 let generated=oldRestorer;
 for(const f of [...rd.frames].sort((a,b)=>b.start-a.start)){ck("restorer-forward-position/"+f.id,generated.slice(f.start,f.start+f.before.length)===f.before);generated=generated.slice(0,f.start)+f.after+generated.slice(f.start+f.before.length);}
 ck("restorer-forward-full",generated===newRestorer);
 const positioned=rd.frames.map(f=>({...f,afterStart:f.start+rd.frames.filter(x=>x.start<f.start).reduce((n,x)=>n+x.after.length-x.before.length,0)}));
 let recovered=newRestorer;
 for(const f of [...positioned].sort((a,b)=>b.afterStart-a.afterStart)){ck("restorer-inverse-position/"+f.id,recovered.slice(f.afterStart,f.afterStart+f.after.length)===f.after);recovered=recovered.slice(0,f.afterStart)+f.before+recovered.slice(f.afterStart+f.after.length);}
 ck("restorer-inverse-full",recovered===oldRestorer);
 ck("helper-frame-count",delta.helper_frames.length===10);
 for(const name of [...new Set(delta.helper_frames.map(f=>f.file))])substitutions(B[name],C[name],delta.helper_frames.filter(f=>f.file===name),"helper/"+name);
 function blocks(s,indent=""){
   const re=indent?new RegExp("^"+indent+"def ([A-Za-z0-9_]+)\\b","gm"):/^(?:def|class) ([A-Za-z0-9_]+)\b/gm;
   const ms=[...s.matchAll(re)],out={};
   for(let i=0;i<ms.length;i++){let end=i+1<ms.length?ms[i+1].index:s.length;out[ms[i][1]]=indent&&i===ms.length-1?s.slice(ms[i].index,end).replace(/\n+$/,"\n"):s.slice(ms[i].index,end);}
   return out;
 }
 const beforeBlocks=blocks(B["prepare_next_history_gate.py"]),afterBlocks=blocks(code),beforeMethods=blocks(beforeBlocks.NativeGate,"    "),afterMethods=blocks(afterBlocks.NativeGate,"    ");
 ck("all-controller-blocks",Object.keys(beforeBlocks).length===28&&Object.keys(afterBlocks).length===28&&functions.controller_blocks.length===28);
 for(const r of functions.controller_blocks)ck("function/"+r.name,eq(hashText(beforeBlocks[r.name]),r.before)&&eq(hashText(afterBlocks[r.name]),r.after)&&(beforeBlocks[r.name]===afterBlocks[r.name])===r.literal);
 ck("literal-controller-block-count",functions.controller_blocks.filter(r=>r.literal).length===23);
 ck("all-native-methods",Object.keys(beforeMethods).length===7&&Object.keys(afterMethods).length===7&&functions.native_methods.length===7);
 for(const r of functions.native_methods)ck("native-method/"+r.name,eq(hashText(beforeMethods[r.name]),r.before)&&eq(hashText(afterMethods[r.name]),r.after)&&(beforeMethods[r.name]===afterMethods[r.name])===r.literal);
 ck("literal-native-method-count",functions.native_methods.filter(r=>r.literal).length===5);
 ck("exact-native-stage",beforeMethods.stage===afterMethods.stage&&hashText(afterMethods.stage).bytes===5290&&hashText(afterMethods.stage).git_blob==="c42ff67d89c91817eccde743721f1a97c8fcdb7d");
 ck("literal-validator",C["validate_received_originals.py"]===B["validate_received_originals.py"]&&pin("validate_received_originals.py").bytes===14690&&same(functions.literal_validator,{path:prefix+"/validate_received_originals.py",...pin("validate_received_originals.py")}));
 const rb=blocks(oldRestorer),ra=blocks(newRestorer),literalUtilities=Object.keys(rb).filter(k=>k!=="restore"&&rb[k]===ra[k]);
 ck("nine-literal-restorer-utilities",literalUtilities.length===9&&functions.new_restorer_utilities_literal===9);

 const cache=parse("GIT_ORIGIN_CACHE_MANIFEST.json"),oldCache=JSON.parse(B["GIT_ORIGIN_CACHE_MANIFEST.json"]),binding=parse("ORIGIN_CACHE_BINDING.json");
 ck("cache-counts",cache.entries.length===627&&Object.keys(cache.original_api_commits).length===160&&cache.entries.filter(x=>x.content_kind==="opaque_binary").length===54&&cache.scope.addresses===627&&cache.scope.opaque_binary_entries===54);
 ck("cache-binding-schema-status",binding.schema==="p196-git-origin-cache-binding-v1"&&binding.status==="ACTUAL_DATA_SNAPSHOT_BOUND"&&C["git_origin_cache.py"].includes('"ACTUAL_DATA_SNAPSHOT_BOUND"'));
 ck("cache-binding-manifest",binding.manifest_origin.commit===binding.snapshot_commit&&binding.manifest_origin.path===prefix+"/GIT_ORIGIN_CACHE_MANIFEST.json"&&same({bytes:binding.manifest_origin.bytes,sha256:binding.manifest_origin.sha256,git_blob:binding.manifest_origin.git_blob},pin("GIT_ORIGIN_CACHE_MANIFEST.json")));
 ck("cache-actual-data",binding.snapshot_commit===input.data_commit&&binding.snapshot_tree===input.data_tree&&binding.snapshot_actual_metadata.sha===input.data_commit&&binding.snapshot_actual_metadata.tree.sha===input.data_tree);
 let tree=input.data_tree;for(const [i,e]of binding.snapshot_cache_path_chain.entries()){ck("cache-root-path/"+i,e.tree===tree&&e.type==="tree"&&e.mode==="040000");tree=e.sha;}
 ck("cache-tree-bound",tree===binding.snapshot_cache_tree&&tree===input.cache_tree&&binding.cache_prefix===prefix+"/origin-cache");
 const cacheBy=new Map(cache.entries.map(e=>[e.original_commit+":"+e.original_path,e]));
 ck("cache-addresses-unique",cacheBy.size===627);
 let total=0;
 for(const [i,e]of cache.entries.entries()){
  const parts=e.original_path.split("/"),record=cache.original_api_commits[e.original_commit],chain=e.original_path_chain;
  ck("cache-origin/"+i,record&&record.sha===e.original_commit&&record.tree.sha===e.original_root_tree&&/^[a-f0-9]{40}$/.test(record.tree.sha));
  ck("cache-exact-path/"+i,chain.length===parts.length&&e.cache_path===prefix+"/origin-cache/"+e.original_commit+"/"+e.original_path&&!parts.some(p=>p===".."||!p));
  let parent=e.original_root_tree,ok=true;
  for(let j=0;j<chain.length;j++){const x=chain[j];ok=ok&&x.parent_tree_sha===parent&&x.path===parts[j]&&/^[a-f0-9]{40}$/.test(x.sha)&&(j===chain.length-1?x.type==="blob"&&x.mode==="100644":x.type==="tree"&&x.mode==="040000");parent=x.sha;}
  const leaf=chain[chain.length-1],p=e.expected;total+=p.bytes;
  ck("cache-whole-chain/"+i,ok&&leaf.sha===p.git_blob_sha1&&leaf.size===p.bytes&&p.type==="blob"&&p.mode==="100644"&&Number.isInteger(p.bytes)&&p.bytes>=0&&/^[a-f0-9]{64}$/.test(p.sha256));
  ck("cache-leaf-alias/"+i,["path","mode","type","sha","size"].every(k=>e.original_leaf[k]===leaf[k]));
 }
 ck("cache-total",total===cache.scope.total_bytes);
 for(const [i,e]of oldCache.entries.entries()){const now=cacheBy.get(e.original_commit+":"+e.original_path),copy=JSON.parse(JSON.stringify(e));copy.cache_path=copy.cache_path.replace(input.baseline_prefix,prefix);ck("retained-cache/"+i,same(now,copy));}
 for(const [commit,record]of Object.entries(oldCache.original_api_commits))ck("retained-origin/"+commit,same(cache.original_api_commits[commit],record));
 ck("cache-append-count",cache.entries.length-oldCache.entries.length===50&&Object.keys(cache.original_api_commits).length-Object.keys(oldCache.original_api_commits).length===18);
 for(const r of input.new_cache_origins){const e=cacheBy.get(r.commit+":"+r.path);ck("new-cache-identity/"+r.id,e&&e.expected.bytes===r.bytes&&e.expected.sha256===r.sha256&&e.expected.git_blob_sha1===r.git_blob);if(typeof r.text==="string")ck("new-cache-whole-body/"+r.id,same(hashText(r.text),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));else ck("opaque-metadata-only/"+r.id,r.content_kind==="opaque_binary"&&r.path.endsWith(".olean"));}

 const group=plan.groups[0],descriptor=JSON.parse(input.received_descriptor.text),caseBody=C[group.case_file],caseData=JSON.parse(caseBody),pair=p=>({bytes:p.bytes,sha256:p.sha256});
 ck("new-plan-ready",plan.schema==="p196-next-return-received-upper-fourth-three-restoration-plan-v1"&&plan.status==="VERIFIED_RECEIVED_MEMBERS"&&plan.groups.length===1&&newRestorer.includes(plan.schema)&&newRestorer.includes(plan.status));
 ck("new-plan-counts",plan.provider_count_before===129&&plan.provider_count_after===132&&plan.extra_provider_count===3&&plan.source_object_files_before===258&&plan.source_object_files_after===264&&plan.source_object_files_added===6);
 ck("new-plan-pin-chain",eq(plan.base_union_pin,pin("PROVIDER_UNION129.json"))&&eq(plan.complete_union_pin,pin("PROVIDER_UNION132.json"))&&eq(plan.validator_pin,pin("validate_received_originals.py")));
 ck("new-plan-limits",same(plan.limits,{max_object_bytes:2969992,max_metadata_bytes:1048576,max_total_bytes:16777216})&&plan.measured_largest_object_bytes===2969992&&plan.measured_selected_and_descriptor_bytes===5560076);
 ck("new-plan-no-actions",["original_endpoint_requests","accepted_proof_replays","native_processes","canonical_keys_created","trace_files_created","ref_mutations"].every(k=>plan[k]===0)&&plan.production_intake_performed_by_this_preparation===false);
 ck("received-case-whole",caseBody===input.received_case.text&&eq(hashText(caseBody),group.case_pin));
 ck("received-descriptor-whole",same(hashText(input.received_descriptor.text),{bytes:group.descriptor_origin.bytes,sha256:group.descriptor_origin.sha256,git_blob:group.descriptor_origin.git_blob}));
 ck("received-descriptor-status",descriptor.schema==="p196-verified-original-modules-receiving-v2"&&descriptor.status==="VERIFIED"&&descriptor.selected_member_count===24&&descriptor.original_stage_receipts===9);
 ck("received-exact-order",same(descriptor.module_order,plan.module_order)&&same(caseData.providers.map(p=>p.module),plan.module_order)&&same(group.module_order,plan.module_order));
 ck("received-run-partition",same(descriptor.original,group.original)&&same(caseData.original,group.original)&&same(descriptor.original_partition,group.original_partition)&&same(descriptor.receiver,group.receiver_identity)&&same(descriptor.carrier,group.carrier));
 ck("received-historical129",descriptor.historical_context_provider_count===129&&caseData.original_old_module_count===129&&Object.keys(caseData.expected_old_objects).length===129&&same(descriptor.expected_old_objects,caseData.expected_old_objects));
 for(const p of oldUnion.providers)ck("received-old-object/"+p.module,same(caseData.expected_old_objects[p.module],pair(p.object)));
 const memberNames=Object.keys(group.carrier.members);
 ck("received-24-members",memberNames.length===24&&memberNames.filter(k=>k.endsWith("/object")).length===3);
 let sum=group.descriptor_origin.bytes;
 for(const [key,p]of Object.entries(group.carrier.members)){
   sum+=p.bytes;const e=cacheBy.get(p.commit+":"+p.path);
   ck("received-member-cache/"+key,e&&e.expected.bytes===p.bytes&&e.expected.sha256===p.sha256&&e.expected.git_blob_sha1===p.git_blob&&p.commit===group.carrier.commit);
   ck("received-member-cap/"+key,p.bytes<= (key.endsWith("/object")?plan.limits.max_object_bytes:plan.limits.max_metadata_bytes));
   if(!key.endsWith("/object")){const r=input.received_bodies[p.commit+":"+p.path];ck("received-member-body/"+key,r&&same(hashText(r.text),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));}
 }
 ck("received-aggregate-cap",sum===plan.measured_selected_and_descriptor_bytes&&sum<=plan.limits.max_total_bytes);
 const allProviders=new Map(union.providers.map(p=>[p.module,p]));
 for(let i=0;i<caseData.providers.length;i++){
  const p=caseData.providers[i],u=union.providers[129+i],d=descriptor.providers[p.module],record=descriptor.accepted_records.find(r=>r.module===p.module);
  ck("received-provider/"+p.module,u.module===p.module&&same(u.imports,p.imports)&&same(pair(u.source),pair(p.source))&&same(pair(u.object),pair(p.object))&&same(d.source,pair(p.source))&&same(d.object,pair(p.object))&&u.restoration==="received_upper_fourth_three"&&u.accepted_key===null&&u.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT");
  ck("received-full-type/"+p.module,same(descriptor.full_public_types[p.module],p.full_type)&&same(record,p.accepted_record)&&same(u.acceptance.record,record));
  ck("received-accepted-record/"+p.module,record.status==="STANDALONE_ACCEPTED_MODULE"&&record.stage_receipts.length===3&&record.explicit_imported_types===p.endpoints.length&&record.stage_receipts.every(r=>r.status==="PASS"));
  for(const dep of p.imports){const want=p.direct_dependency_pins[dep],have=allProviders.get(dep);ck("received-direct-dependency/"+p.module+"/"+dep,have&&want&&same(want.source,pair(have.source))&&same(want.object,pair(have.object))&&union.order.indexOf(dep)<union.order.indexOf(p.module));}
  for(let j=0;j<3;j++){
    const stage=["compile","replay","audit"][j],origin=group.carrier.members[p.module+"/"+stage+"_receipt"],body=input.received_bodies[origin.commit+":"+origin.path].text,saved=p.saved_stage_records[j];
    ck("received-stage-record/"+p.module+"/"+stage,same(JSON.parse(body),saved)&&saved.kind===stage&&saved.module===p.module&&saved.status==="PASS"&&saved.returncode===0&&!saved.timed_out&&!saved.interrupted&&saved.warning_seen===false&&record.stage_receipts[j].sha256===hashText(body).sha256);
    const serialized=JSON.stringify(canonical(saved),null,2)+"\n";
    ck("received-stage-serialization/"+p.module+"/"+stage,serialized===body);
  }
 }
 ck("restorer-result-interface",newRestorer.includes('"status": "VERIFIED_RECEIVED_UPPER_FOURTH_THREE_DATA_ONLY"')&&code.includes('"VERIFIED_RECEIVED_UPPER_FOURTH_THREE_DATA_ONLY"')&&newRestorer.includes('"base_provider_count": 129')&&newRestorer.includes('"provider_count": 132')&&newRestorer.includes('"source_object_files": 6'));
 ck("restorer-caps-source",newRestorer.includes("MAX_OBJECT_BYTES = 2969992")&&newRestorer.includes("MAX_TOTAL_BYTES = 16777216"));
 const targetText=JSON.stringify(canonical(scope.targets)).replace(/[\u007f-\uffff]/g,ch=>"\\u"+ch.charCodeAt(0).toString(16).padStart(4,"0"));
 const targetHash=hashText(targetText).sha256;
 ck("target-digest",targetHash===contract.target_descriptor_sha256&&code.includes('TARGET_DESCRIPTOR_SHA="'+targetHash+'"'));
 ck("exact-controller-module-order",same(JSON.parse(code.match(/^EXPECTED_MODULES=(\[[\s\S]*?\n\])/m)[1]),modules));
 ck("exact-controller-endpoint-order",same(JSON.parse(code.match(/^EXPECTED_ENDPOINTS=(\[[\s\S]*?\n\])/m)[1]),endpoints));
 ck("no-current-source-execution",input.action_boundary.candidate_executions===0&&input.action_boundary.native_stages===0&&input.action_boundary.original_requests===0&&input.action_boundary.archive_requests===0&&input.action_boundary.opaque_body_reads===0&&input.action_boundary.ref_mutations===0);
 return {schema:"p196-next-eight-return-current-author-checks-v1",status:failures.length?"FAIL":"SOURCE_CHECKS_PASS_NATIVE_PENDING",checks_passed:checks.length-failures.length,checks_failed:failures.length,failures,checks,source_only:true,native_acceptance:false,old_suites_reexecuted:0};
}
module.exports={verify};

function verifyActualData(input){
 const checks=[],ck=(id,pass)=>checks.push({id,pass:!!pass}),C=input.current,cache=JSON.parse(C["GIT_ORIGIN_CACHE_MANIFEST.json"]),full=input.actual_data_tree,ct=input.actual_cache_tree,leaves=new Map(full.tree.map(e=>[e.path,e])),cacheLeaves=new Map(ct.tree.filter(e=>e.type==="blob").map(e=>[e.path,e]));
 ck("actual-data-tree-complete",full.sha===input.data_subtree&&!full.truncated);
 ck("actual-cache-tree-complete",ct.sha===input.cache_tree&&!ct.truncated&&cacheLeaves.size===627);
 for(const e of cache.entries){const path=e.original_commit+"/"+e.original_path,a=cacheLeaves.get(path);ck("actual-cache-leaf/"+path,a&&a.mode==="100644"&&a.type==="blob"&&a.sha===e.expected.git_blob_sha1&&a.size===e.expected.bytes);}
 const grafts=JSON.parse(C["ORIGINAL_GIT_BINDINGS.json"]).grafts;
 ck("exact111physical-grafts",grafts.length===111);
 for(const g of grafts){const a=leaves.get(g.path);ck("actual-legacy-leaf/"+g.path,a&&a.mode==="100644"&&a.sha===g.git_blob&&a.size===g.bytes);}
 const base=input.actual_baseline_tree.tree,selected=["original-members","original92-actual-evidence.tar.gz","minimal-dependency-closure.json","RESTORATION_CONTRACT.json","original-foundation-acceptance.json","original92_SHA256SUMS.json"];
 for(const p of selected){const a=leaves.get(p),b=base.find(e=>e.path===p);ck("whole-inherited-top/"+p,a&&b&&a.sha===b.sha&&a.mode===b.mode&&a.type===b.type);}
 return {checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,failures:checks.filter(c=>!c.pass).map(c=>c.id),checks};
}
function verifyCurrent(input){
 const a=verify(input),b=verifyActualData(input);
 return {...a,status:a.checks_failed+b.checks_failed?"FAIL":"SOURCE_CHECKS_PASS_NATIVE_PENDING",checks_passed:a.checks_passed+b.checks_passed,checks_failed:a.checks_failed+b.checks_failed,failures:[...a.failures,...b.failures],checks:[...a.checks,...b.checks],components:{source:a.checks_passed,actual_data:b.checks_passed}};
}
module.exports={verify:verifyCurrent,verifySource:verify,verifyActualData};
