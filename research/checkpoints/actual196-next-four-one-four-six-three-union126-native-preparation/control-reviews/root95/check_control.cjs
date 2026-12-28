"use strict";
function checkFourRuntime(T,E,H) {
 const checks=[],C=(name,pass)=>checks.push({name,pass:pass===true});
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),J=k=>JSON.parse(T[k]);
 const ascii=x=>JSON.stringify(canon(x)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 const scope=J("scope.json"),contract=J("CONTROL_REVIEW_CONTRACT.json"),pd=J("PROGRAM_DELTA.json"),binding=J("binding/ACTUAL_SOURCE_BINDING.json"),oldContract=J("baseline:CONTROL_REVIEW_CONTRACT.json");
 C("actual executable commit",E.core.sha==="9d803febb3cec0ece9cabbc2f5b2d4952626a74b"&&E.core.tree.sha==="97bc8f16265882e0e5b7871868f7fd07c4a49b29"&&E.core.parents.length===1&&E.core.parents[0].sha===E.data.sha);
 C("actual data commit",E.data.sha==="1014d9f8d757f274fb706aaae4f21809332104d9"&&E.data.tree.sha==="c317d4f10ca516cf93cf55f660fc3a95bb11fdb2");
 C("actual binding child",E.binding.sha==="f33bb391b9448627fbe71379b29c22cef33ab9ee"&&E.binding.parents.length===1&&E.binding.parents[0].sha===E.core.sha);
 C("actual source metadata bound",binding.source_commit===E.core.sha&&binding.source_tree===E.core.tree.sha&&eq(binding.source_metadata,E.core)&&binding.source_prefix_tree===E.prefixLeaf.sha);
 C("current four-nine-twelve scope",scope.new_module_count===4&&scope.new_endpoint_count===9&&scope.new_native_stages===12&&scope.targets.length===4&&scope.old_module_count===126&&scope.provider_union_count===126&&scope.prospective_selected_provider_count===130);
 C("unarmed exact five fields",scope.status==="PREPARED_CURRENT_CONTROLS_PENDING"&&scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
 C("current report contract",contract.required_report_schema==="p196-next-four-one-four-six-three-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&contract.reviewed_commit===E.core.sha&&!contract.source_identity_binding_pending);
 C("exact current target descriptor",H(ascii(scope.targets)).sha256===contract.target_descriptor_sha256&&contract.target_descriptor_sha256==="c6ac4da85662f37276ba09cbf3c1cba9773c76002d9a82fa559a2bc7891d6ec6");
 C("five future freeze fields",eq(contract.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]));
 C("all77 actual role leaves",Object.keys(contract.roles).length===77&&Object.keys(E.roleLeaves).length===77);
 const changedRoles=[];
 for(const [role,pin]of Object.entries(contract.roles)){
   const leaf=E.roleLeaves[role],old=oldContract.roles[role];
   C("actual role "+role,leaf&&leaf.path===pin.path&&leaf.sha===pin.git_blob&&leaf.size===pin.bytes&&leaf.type==="blob"&&leaf.mode==="100644");
   C("binding role "+role,binding.actual_roles[role].actual_leaf.sha===leaf.sha&&binding.actual_roles[role].actual_leaf.size===leaf.size&&binding.actual_roles[role].actual_leaf.mode===leaf.mode&&binding.actual_roles[role].actual_leaf.type===leaf.type&&binding.actual_roles[role].path===pin.path);
   if(old.git_blob!==pin.git_blob)changedRoles.push(role);
 }
 C("exact changed runtime roles",eq(changedRoles.sort(),["controller","workflow","project_closure","origin_cache_adapter","origin_cache_binding","origin_cache_manifest","source_review_schema_allowlist","source_review_contract","full_type_inventory"].sort()));
 for(const pair of pd.pairs){
   let old=T["baseline:"+pair.file],cur=T[pair.file],forward=old,inverse=cur;
   C("baseline program "+pair.file,eq(H(old),pair.before));C("current program "+pair.file,eq(H(cur),pair.after));
   for(const f of pair.frames){C("forward "+pair.file+" "+f.id,forward.split(f.before).length-1===f.count);forward=forward.split(f.before).join(f.after);}
   for(const f of pair.frames.slice().reverse()){C("inverse "+pair.file+" "+f.id,inverse.split(f.after).length-1===f.count);inverse=inverse.split(f.after).join(f.before);}
   C("whole reversible "+pair.file,forward===cur&&inverse===old);
 }
 C("four exact program pairs",pd.pairs.length===4&&pd.controller_frame_records===28&&pd.controller_frame_occurrences===29);
 const src=T["prepare_next_history_gate.py"],oldsrc=T["baseline:prepare_next_history_gate.py"],fb=J("FUNCTION_BINDINGS.json");
 function blocks(text){const marks=[...text.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)[(:]/gm)],out={};for(let i=0;i<marks.length;i++)out[marks[i][1]]=text.slice(marks[i].index,i+1<marks.length?marks[i+1].index:text.length);return out;}
 const curBlocks=blocks(src),oldBlocks=blocks(oldsrc);
 C("all28 top-level blocks",Object.keys(curBlocks).length===28&&eq(Object.keys(curBlocks),Object.keys(oldBlocks))&&eq(fb.controller.map(x=>x.name),Object.keys(curBlocks)));
 for(const x of fb.controller){C("current block "+x.name,eq(H(curBlocks[x.name]),x.after));C("baseline block "+x.name,eq(H(oldBlocks[x.name]),x.before));C("literal block "+x.name,(curBlocks[x.name]===oldBlocks[x.name])===x.literal);}
 C("24 literal blocks",fb.controller.filter(x=>x.literal).length===24&&curBlocks.prepare===oldBlocks.prepare);
 function methods(text){const marks=[...text.matchAll(/^    def ([A-Za-z_][A-Za-z0-9_]*)\(/gm)],out={};for(let i=0;i<marks.length;i++)out[marks[i][1]]=text.slice(marks[i].index,i+1<marks.length?marks[i+1].index:text.length);return out;}
 const cmeth=methods(curBlocks.NativeGate),ometh=methods(oldBlocks.NativeGate);
 C("all seven NativeGate methods",Object.keys(cmeth).length===7&&eq(fb.native_methods.map(x=>x.name),Object.keys(cmeth)));
 for(const x of fb.native_methods){C("current method "+x.name,eq(H(cmeth[x.name]),x.after));C("baseline method "+x.name,eq(H(ometh[x.name]),x.before));C("literal method "+x.name,(cmeth[x.name]===ometh[x.name])===x.literal);}
 C("six literal native methods",fb.native_methods.filter(x=>x.literal).length===6);
 C("strict5290 stage literal",cmeth.stage===ometh.stage&&eq(H(cmeth.stage),{bytes:5290,sha256:"70080dd2d6620a526914134aa1823674e0bb9be56857b2817c4f62e409ff6edc",git_blob:"c42ff67d89c91817eccde743721f1a97c8fcdb7d"}));
 function jsonAssignment(text,name){const start=text.indexOf(name+"=")+name.length+1;let depth=0,quote=false,esc=false,end=start;for(;end<text.length;end++){const ch=text[end];if(quote){if(esc)esc=false;else if(ch==="\\")esc=true;else if(ch==='"')quote=false;continue;}if(ch==='"')quote=true;else if(ch==="{")depth++;else if(ch==="}"&&--depth===0){end++;break;}}return JSON.parse(text.slice(start,end));}
 const pins=jsonAssignment(src,"INPUT_PINS"),oldPins=jsonAssignment(oldsrc,"INPUT_PINS");
 C("74 literal bound input pins",Object.keys(pins).length===74&&eq(pins,binding.input_pins));
 const changedPins=Object.keys(pins).filter(k=>!eq(pins[k],oldPins[k]));
 C("exact seven changed input pins",eq(changedPins.sort(),["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","git_origin_cache.py","ORIGIN_CACHE_BINDING.json","GIT_ORIGIN_CACHE_MANIFEST.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json","source_review_contract.py"].sort()));
 for(const name of changedPins)C("current whole input "+name,eq(H(T[name]),pins[name]));

 const union=J("PROVIDER_UNION126.json"),project=J("PROJECT_CLOSURE.json");
 C("literal selected126 union bytes",eq(H(T["PROVIDER_UNION126.json"]),{bytes:oldContract.roles.complete_provider_union.bytes,sha256:oldContract.roles.complete_provider_union.sha256,git_blob:oldContract.roles.complete_provider_union.git_blob}));
 C("126 complete unique provider rows",union.providers.length===126&&union.provider_count===126&&union.source_object_files===252&&new Set(union.order).size===126&&eq(union.order,union.providers.map(x=>x.module)));
 const keys=["module","imports","source","object","restoration","accepted_key","acceptance_kind"];
 C("literal seven-field old project",project.old_modules.length===126&&project.old_modules.every((r,i)=>eq(r,Object.fromEntries(keys.map(k=>[k,union.providers[i][k]])))));
 C("four actual new project targets",project.new_modules.length===4&&project.new_modules.every((x,i)=>x.module===scope.targets[i].module&&eq(x.imports,scope.targets[i].imports)&&eq(x.endpoints,scope.targets[i].endpoints)));
 const nodes=[...project.old_modules,...project.new_modules],edges=Object.fromEntries(nodes.map(x=>[x.module,x.imports.filter(y=>y.startsWith("P196."))]));
 C("complete130-node247-edge graph",nodes.length===130&&Object.values(edges).reduce((n,a)=>n+a.length,0)===247&&eq(edges,project.project_edges));
 C("full topological source-import order",eq(project.project_order,nodes.map(x=>x.module))&&nodes.every((x,i)=>edges[x.module].every(y=>project.project_order.indexOf(y)>=0&&project.project_order.indexOf(y)<i)));
 C("separate Task33 and Task42 excluded",scope.task33_selected_or_imported===false&&scope.task42_selected_or_imported===false&&scope.provider_append_required===false&&nodes.every(x=>!["P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction","P196.Actual196NongrowthAdjacency.OneFiveThirteenNineReturnFrontier"].includes(x.module)));
 const cache=J("GIT_ORIGIN_CACHE_MANIFEST.json"),oldCache=J("baseline:GIT_ORIGIN_CACHE_MANIFEST.json"),cb=J("ORIGIN_CACHE_BINDING.json"),stripPath=e=>Object.fromEntries(Object.entries(e).filter(([k])=>k!=="cache_path"));
 const oldKeys=new Set(oldCache.entries.map(e=>e.original_commit+":"+e.original_path)),added=cache.entries.filter(e=>!oldKeys.has(e.original_commit+":"+e.original_path));
 C("529 addresses123 origins48 opaque",cache.entries.length===529&&Object.keys(cache.original_api_commits).length===123&&cache.entries.filter(x=>x.content_kind==="opaque_binary").length===48);
 C("all517 prior mappings literal except path",oldCache.entries.length===517&&oldCache.entries.every((e,i)=>eq(stripPath(e),stripPath(cache.entries[i]))&&cache.entries[i].cache_path===cb.cache_prefix+"/"+e.original_commit+"/"+e.original_path));
 C("all115 original metadata records literal",Object.keys(oldCache.original_api_commits).length===115&&Object.entries(oldCache.original_api_commits).every(([k,v])=>eq(v,cache.original_api_commits[k])));
 C("twelve ordinary new addresses",added.length===12&&added.every(x=>x.content_kind==="utf8"));
 C("actual DATA cache binding",cb.snapshot_commit===E.data.sha&&cb.snapshot_tree===E.data.tree.sha&&eq(cb.snapshot_actual_metadata,E.data)&&cb.snapshot_cache_tree===E.cacheTree.sha&&E.cacheTree.sha==="de4a90bad909bc4a68f3964599ddf3dcb721af62"&&!E.cacheTree.truncated);
 C("current manifest full pin",eq(H(T["GIT_ORIGIN_CACHE_MANIFEST.json"]),{bytes:cb.manifest_origin.bytes,sha256:cb.manifest_origin.sha256,git_blob:cb.manifest_origin.git_blob}));
 const leaves=new Map(E.cacheTree.tree.filter(x=>x.type==="blob").map(x=>[cb.cache_prefix+"/"+x.path,x]));
 C("529 actual cache blobs",leaves.size===529);
 for(const e of cache.entries){const leaf=leaves.get(e.cache_path);C("cache leaf "+e.original_commit+":"+e.original_path,leaf&&leaf.sha===e.expected.git_blob_sha1&&leaf.size===e.expected.bytes&&leaf.mode===e.expected.mode&&leaf.type===e.expected.type);}
 C("eight authenticated new origins",Object.keys(E.addedOrigins).length===8);
 for(const [sha,v]of Object.entries(E.addedOrigins))C("actual original commit "+sha,eq(v,cache.original_api_commits[sha]));
 for(const e of added){const leaf=E.addedLeaves.find(x=>x.commit===e.original_commit&&x.path===e.original_path);C("actual original leaf "+e.original_path,leaf&&leaf.sha===e.expected.git_blob_sha1&&leaf.size===e.expected.bytes&&leaf.mode===e.expected.mode&&leaf.type===e.expected.type);}
 const inventory=J("FULL_TYPE_INVENTORY.json"),allow=J("SOURCE_REVIEW_SCHEMA_ALLOWLIST.json");
 C("four inventories nine endpoints",inventory.modules.length===4&&inventory.new_module_count===4&&inventory.new_endpoint_count===9&&scope.targets.reduce((n,x)=>n+x.endpoints.length,0)===9);
 const counts=[2,3,3,1];
 for(let ti=0;ti<scope.targets.length;ti++){
   const target=scope.targets[ti],row=inventory.modules[ti],rel=p=>p.slice(E.prefix.length+1),source=T[rel(target.source_path)],audit=T[rel(target.audit_path)],review=J(target.original_source_review.local_file);
   C("target source pin "+ti,eq(H(source),{bytes:target.source_bytes,sha256:target.source_sha256,git_blob:target.source_git_blob}));
   C("target audit pin "+ti,eq(H(audit),{bytes:target.audit_bytes,sha256:target.audit_sha256,git_blob:target.audit_git_blob}));
   C("target genuine pin "+ti,eq(H(T[target.original_source_review.local_file]),{bytes:target.original_source_review.bytes,sha256:target.original_source_review.sha256,git_blob:target.original_source_review.git_blob}));
   C("source review current origin "+ti,review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.checks_failed===0&&review.blockers.length===0&&review.source_origin_commit===target.source_origin_commit&&review.source_origin_path===target.source_origin_path&&review.audit_origin_commit===target.audit_origin_commit&&review.audit_origin_path===target.audit_origin_path);
   C("current import source text "+ti,eq([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),target.imports));
   C("single exact imported audit "+ti,eq([...audit.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[target.module]));
   C("complete module identity "+ti,row.module===target.module&&review.module===target.module&&eq(row.endpoints,target.endpoints)&&eq(review.endpoints,target.endpoints)&&target.explicit_imported_types===counts[ti]&&review.explicit_imported_types===counts[ti]);
   const publicRows=[...source.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(x=>{const st=x.index+x[0].length,en=source.indexOf(":= by",st);return{endpoint:target.module+"."+x[1],raw:source.slice(st,en)};});
   const imported=[...audit.matchAll(/^example\b/gm)].map(x=>{const st=x.index+x[0].length,en=audit.indexOf(":= by",st),call=audit.slice(en+5).match(/^\s*exact ([^\n]+)/);return{raw:audit.slice(st,en),call:call?.[1]};});
   C("exact public endpoint set "+ti,eq(publicRows.map(x=>x.endpoint),target.endpoints));
   C("complete imported count "+ti,imported.length===counts[ti]&&publicRows.length===counts[ti]);
   for(let ei=0;ei<publicRows.length;ei++){
     const d=publicRows[ei],ep=d.endpoint,args=row.argument_order[ep];
     C("full raw source and imported type "+ep,d.raw===imported[ei]?.raw&&d.raw===row.raw_public_types[ep]&&d.raw===row.raw_expanded_types[ep]&&d.raw===review.raw_public_types[ep]&&d.raw===review.raw_expanded_types[ep]);
     C("all trimmed public maps "+ep,row.full_public_types[ep]===d.raw.trim()&&row.full_expanded_types[ep]===d.raw.trim()&&review.full_public_types[ep]===d.raw.trim()&&review.full_expanded_types[ep]===d.raw.trim());
     C("full caller "+ep,imported[ei]?.call===ep+" "+args.join(" ")&&eq(args,target.argument_order[ep])&&eq(args,review.argument_order[ep])&&row.explicit_argument_counts[ep]===args.length&&target.explicit_argument_counts[ep]===args.length);
   }
   C("source axiom declarations "+ti,eq([...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),target.source_axiom_commands));
   C("audit axiom declarations "+ti,eq([...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),target.audit_axiom_commands));
   C("no proof escapes "+ti,!/\b(sorry|admit|axiom|native_decide)\b/.test(source+"\n"+audit));
 }

 C("exact current allowlist",allow.schema==="p196-next-four-source-review-schema-allowlist-v1"&&eq(allow.allowed,["p196-independent-source-api-review-v1"])&&eq(Object.keys(allow.per_module),scope.targets.map(t=>t.module)));
 for(const t of scope.targets){
   const r=J(t.original_source_review.local_file);
   C("strict source review selection "+t.module,r.schema===t.source_review_schema&&r.schema===allow.per_module[t.module]&&t.source_review_representation===allow.representation_per_module[t.module]&&t.review_snapshot_commit===allow.reviewed_snapshot_commit_per_module[t.module]&&r.reviewed_commit===t.review_snapshot_commit&&allow.explicit_imported_types_representation_per_module[t.module]==="exact-count"&&r.native_acceptance===false);
   for(const role of ["source","audit"]){
     const aliases=role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"];
     const vals=aliases.filter(k=>k in r).map(k=>r[k]);if("commit" in r[role])vals.push(r[role].commit);
     const blobs=["git_blob","git_blob_sha1"].filter(k=>k in r[role]).map(k=>r[role][k]);
     C("strict all origin aliases "+t.module+" "+role,vals.length>0&&vals.every(v=>v===t[role+"_origin_commit"])&&blobs.length>0&&blobs.every(v=>v===t[role+"_git_blob"])&&r[role].path===t[role+"_origin_path"]&&r[role].bytes===t[role+"_bytes"]&&r[role].sha256===t[role+"_sha256"]);
   }
 }
 C("schema controller and helper coupled",src.includes('assert schemas["schema"]=="p196-next-four-source-review-schema-allowlist-v1"')&&T["source_review_contract.py"].includes('schemas["schema"] == "p196-next-four-source-review-schema-allowlist-v1"'));
 C("cache adapter prefix coupled",T["git_origin_cache.py"].includes(E.prefix+"/origin-cache")&&T["git_origin_cache.py"].includes("529")&&T["git_origin_cache.py"].includes("123")&&T["git_origin_cache.py"].includes("48"));
 C("binding selected exact counts",binding.role_count===77&&binding.input_pin_count===74&&binding.source_immutable===true&&binding.target_descriptor_sha256===contract.target_descriptor_sha256&&binding.current_activation_approved===false);
 C("binding no execution or opaque actions",["original_requests","archive_requests","opaque_body_reads","native_processes","accepted_proof_replays","ref_mutations"].every(k=>binding[k]===0));
 C("all old guard values",scope.old_builds===0&&scope.old_replays===0&&scope.new_tool_builds===0&&scope.new_trace_files===0&&scope.new_ledger_entries===0&&scope.canonical_verifier_invoked===false&&scope.receiver_original_requests_in_this_gate===0&&scope.target_sources_unchanged===true&&scope.authentic_original_receipt_binding===true);
 const w=T["research-serotine95-next-history.yml.txt"];
 C("same sole branch workflow",w.includes("branches: ["+scope.activation_branch+"]")&&w.includes("cancel-in-progress: false")&&!w.includes("workflow_dispatch"));
 C("read-only workflow permissions",w.includes("permissions:\n  contents: read\n  actions: read"));
 C("workflow one core eight GiB1200",w.includes('LEAN_NUM_THREADS: "1"')&&w.includes('KERNEL_REPLAY_JOBS: "1"')&&w.includes('KERNEL_REPLAY_BATCH_SIZE: "1"')&&w.includes("ulimit -v 8388608")&&w.includes("ulimit -t 1200")&&w.includes('taskset -c "$R95_CPU" timeout --signal=TERM --kill-after=10s 1200'));
 C("five stage workflow invocations",[" preflight"," prepare"," execute"," collect"].every(cmd=>w.includes(E.prefix+"/prepare_next_history_gate.py"+cmd))&&w.includes("python3 -m py_compile "+E.prefix+"/prepare_next_history_gate.py"));
 C("strict native stage flags preserved",src.includes('-DwarningAsError=true')&&src.includes("CAP=8*1024**3")&&src.includes("BUDGET=1200")&&cmeth.stage===ometh.stage);
 C("all restoration roles literal",Object.entries(contract.roles).filter(([r])=>r.endsWith("_restorer")||r==="received_original_validator").every(([r,p])=>p.git_blob===oldContract.roles[r].git_blob));
 C("Task19Task26 received authority preserved",eq(scope.received_task19_task26_descriptor,J("baseline:scope.json").received_task19_task26_descriptor)&&scope.received_task19_task26_restoration_binding_pending===false&&scope.received_task19_task26_output_final==="557cd3754f23962e7ef28f0e45f431cf848b0e77");
 C("all required legacy control literals preserved",Object.entries(contract.required_literals).every(([k,v])=>eq(v,oldContract.required_literals[k])));
 for(const r of E.references)C("whole ordinary input "+r.id,eq(H(T[r.id]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));
 return {schema:"p196-four-connected-root-control-checks-v1",checks_passed:checks.filter(r=>r.pass).length,checks_failed:checks.filter(r=>!r.pass).length,checks,original_requests:0,original_parser_invocations:0,opaque_body_reads:0,native_processes:0,accepted_proof_replays:0};
}
module.exports={checkFourRuntime};
