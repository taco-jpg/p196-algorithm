
function checkOneTarget(I,H){
 const out=[],check=(name,ok)=>out.push({name,pass:!!ok});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const J=n=>JSON.parse(I.files[n]),s=I.files["prepare_next_history_gate.py"],scope=J("scope.json"),union=J("PROVIDER_UNION124.json"),base=J("PROVIDER_UNION123.json"),project=J("PROJECT_CLOSURE.json"),plan=J("EXTRA_RECEIVED_TASK32_PLAN.json"),manifest=J("GIT_ORIGIN_CACHE_MANIFEST.json"),binding=J("ORIGIN_CACHE_BINDING.json"),contract=J("CONTROL_REVIEW_CONTRACT.json");
 const functions=x=>{const a=[...x.matchAll(/^(?:def|class) ([A-Za-z_]\w*)[(:]/gm)];return Object.fromEntries(a.map((m,i)=>[m[1],x.slice(m.index,i+1<a.length?a[i+1].index:x.indexOf("\nif __name__",m.index)).trimEnd()]));};
 const methods=x=>{const a=[...x.matchAll(/^    def ([A-Za-z_]\w*)\(/gm)];return Object.fromEntries(a.map((m,i)=>[m[1],x.slice(m.index,i+1<a.length?a[i+1].index:x.indexOf("\ndef execute(",m.index))]));};
 const pins=JSON.parse(s.match(/^INPUT_PINS=(\{[\s\S]*?\n\})\n/m)[1]),oldFunctions=functions(I.baseline),newFunctions=functions(s),om=methods(I.baseline),nm=methods(s);
 check("one target exact",scope.targets.length===1&&scope.targets[0].module.endsWith(".OneSixFourteenEightReturnObstruction"));
 check("fixed counts",eq([scope.new_module_count,scope.new_endpoint_count,scope.new_native_stages,scope.old_module_count,scope.provider_union_count],[1,4,3,124,124]));
 check("inputs ready but inactive",s.includes("RECOVERY_INPUTS_READY=True")&&scope.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
 check("actual receiving ready",scope.portable_provider_ready_count===124&&scope.received_task32_restoration_binding_pending===false&&scope.origin_cache_snapshot_binding_pending===false&&eq(scope.pending124_dependencies,[]));
 let restored=s;for(const f of I.frames.slice().reverse()){check("inverse "+f.label,restored.split(f.after).length===2);restored=restored.replace(f.after,f.before);}check("whole inverse100db",restored===I.baseline);
 const changed=new Set(["load_scope","bind_control_review","preflight","prepare","NativeGate"]);
 check("same top-level declarations",eq(Object.keys(oldFunctions),Object.keys(newFunctions)));
 for(const [n,b]of Object.entries(oldFunctions))if(!changed.has(n))check("literal function "+n,b===newFunctions[n]);
 for(const n of["sources","objects","require_integrity","direct_dependencies","stage"])check("literal native "+n,om[n]===nm[n]);
 check("strict5290 stage",eq(H(nm.stage),I.stage_pin)&&H(nm.stage).bytes===5290);
 for(const [n,p]of Object.entries(pins))check("INPUT_PIN "+n,typeof I.files[n]==="string"&&eq(H(I.files[n]),p));
 for(const [r,p]of Object.entries(contract.roles)){const n=p.path.slice(I.prefix.length+1);check("role "+r,typeof I.files[n]==="string"&&eq(H(I.files[n]),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));}
 check("contract current",contract.required_report_schema==="p196-next-one-union124-control-review-v1"&&eq([contract.new_module_count,contract.new_endpoint_count,contract.new_native_stages,contract.old_module_count],[1,4,3,124]));

 check("123 rows preserved",eq(union.providers.slice(0,123),base.providers)&&eq(union.order.slice(0,123),base.order));
 check("124 ready",union.providers.length===124&&union.provider_count===124&&union.ready_provider_count===124&&union.source_object_files===248);
 const last=union.providers[123],selected=scope.targets[0];check("only Task32 appended",last.module==="P196.Actual196NongrowthAdjacency.OneSixFourteenEightIncoming"&&last.restoration==="received_task32"&&last.accepted_proof_replay_allowed===false&&last.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT");
 check("Task33 alone new",!union.order.includes(selected.module)&&selected.endpoints.length===4);
 for(let i=0;i<124;i++){const row=union.providers[i],proj=Object.fromEntries(["module","imports","source","object","restoration","accepted_key","acceptance_kind"].map(k=>[k,row[k]]));check("project row "+i,eq(project.old_modules[i],proj));check("provider order "+i,union.order[i]===row.module);}
 check("project125",eq(project.project_order,[...union.order,selected.module])&&project.project_order.length===125);
 const indexes=Object.fromEntries(project.project_order.map((m,i)=>[m,i]));let edges=0;
 for(const row of [...union.providers,{module:selected.module,imports:selected.imports}]){check("full edges "+row.module,eq(project.project_edges[row.module],row.imports));for(const dep of row.imports){check("edge "+row.module+" <- "+dep,project.standard_modules.includes(dep)||indexes[dep]<indexes[row.module]);if(!project.standard_modules.includes(dep))edges++;}}
 check("240 project edges",edges===240);

 for(const m of s.matchAll(/restoration(\d+)=\{"status":"VERIFIED","provider_count":(\d+),"source_object_files":(\d+)/g))check("restoration boundary "+m[1],+m[1]===+m[2]&&+m[3]===2*(+m[2]));
 check("Task32 base123 files246",s.includes('restoration123={"status":"VERIFIED","provider_count":123,"source_object_files":246,'));
 check("final124 context files248",s.includes('"old_module_count":124,"provider_union_count":124,')&&s.includes('"source_object_files":248,"lake_trace_synthesized":False'));

 const cs=J("received-task32-groups/run-52250630316/CASE.json"),d=I.descriptor;
 check("actual descriptor",eq(scope.received_task32_descriptor,I.descriptor_origin)&&eq(plan.groups[0].descriptor_origin,I.descriptor_origin));
 check("historical context123",cs.original_old_module_count===123&&d.historical_context_provider_count===123&&plan.groups[0].historical_context_provider_count===123);
 check("ten members three receipts",cs.selected_member_count===10&&d.selected_member_count===10&&d.original_stage_receipts===3&&Object.keys(d.carrier.members).length===10);
 check("actual carrier",eq(plan.groups[0].carrier,d.carrier)&&eq(plan.groups[0].receiver_identity,d.receiver));
 check("original partition",eq(plan.groups[0].original_partition,cs.original_partition)&&eq(d.original_partition,cs.original_partition)&&eq(cs.original_partition.accepted,[last.module])&&eq(cs.original_partition.failed,[selected.module]));
 check("restoration counts",eq([plan.provider_count_before,plan.provider_count_after,plan.source_object_files_before,plan.source_object_files_added,plan.source_object_files_after],[123,124,246,2,248]));
 check("caps unchanged",eq(plan.limits,{max_object_bytes:8388608,max_metadata_bytes:1048576,max_total_bytes:16777216}));
 check("literal validator",eq(H(I.files["validate_received_originals.py"]),plan.validator_pin));
 check("plan unions",eq(plan.base_union_pin,H(I.files["PROVIDER_UNION123.json"]))&&eq(plan.complete_union_pin,H(I.files["PROVIDER_UNION124.json"])));
 check("CASE bytes",eq(plan.groups[0].case_pin,H(I.files["received-task32-groups/run-52250630316/CASE.json"])));
 check("accepted record",eq(cs.providers[0].accepted_record,d.accepted_records[0])&&eq(last.acceptance.record,cs.providers[0].accepted_record));
 for(const role of["source","object"])check("received "+role,last[role].bytes===d.providers[last.module][role].bytes&&last[role].sha256===d.providers[last.module][role].sha256);
 for(const dep of cs.providers[0].imports){const row=base.providers.find(x=>x.module===dep);for(const role of["source","object"])check("import "+dep+"/"+role,eq(cs.providers[0].direct_dependency_pins[dep][role],{bytes:row[role].bytes,sha256:row[role].sha256}));}
 check("original context membership",Object.keys(cs.expected_old_objects).length===123&&eq(Object.keys(cs.expected_old_objects).sort(),base.order.slice().sort()));
 for(const row of base.providers)check("original object "+row.module,eq(cs.expected_old_objects[row.module],{bytes:row.object.bytes,sha256:row.object.sha256}));

 check("cache schema/status",manifest.schema==="p196-git-origin-cache-v1"&&binding.schema==="p196-git-origin-cache-binding-v1"&&binding.status==="ACTUAL_DATA_SNAPSHOT_BOUND");
 check("cache481/101/46",manifest.entries.length===481&&Object.keys(manifest.original_api_commits).length===101&&manifest.entries.filter(x=>x.content_kind==="opaque_binary").length===46);
 check("reader exact counts/prefix",I.files["git_origin_cache.py"].includes('ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 481, 101, 46')&&I.files["git_origin_cache.py"].includes('CACHE_PREFIX = "'+I.prefix+'/origin-cache"'));
 const physical=new Map(I.cache_listing.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));check("actual481 leaves",physical.size===481&&!I.cache_listing.truncated);
 for(const e of manifest.entries){const leaf=physical.get(e.original_commit+"/"+e.original_path);check("cache "+e.original_commit+":"+e.original_path,!!leaf&&leaf.sha===e.expected.git_blob_sha1&&leaf.size===e.expected.bytes&&e.cache_path===I.prefix+"/origin-cache/"+e.original_commit+"/"+e.original_path);let tree=manifest.original_api_commits[e.original_commit].tree.sha;let ok=e.original_root_tree===tree;for(const [i,x]of e.original_path_chain.entries()){ok=ok&&x.parent_tree_sha===tree&&x.path===e.original_path.split("/")[i];tree=x.sha;}check("origin "+e.original_commit+":"+e.original_path,ok&&tree===e.expected.git_blob_sha1);}
 check("snapshot exact",binding.snapshot_cache_tree===I.cache_listing.sha&&binding.cache_prefix===I.prefix+"/origin-cache"&&binding.manifest_origin.git_blob===H(I.files["GIT_ORIGIN_CACHE_MANIFEST.json"]).git_blob);
 const inv=J("FULL_TYPE_INVENTORY.json"),allow=J("SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"),review=J(selected.original_source_review.local_file);
 check("genuine schema/status",review.schema==="p196-independent-source-api-review-v1"&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.explicit_imported_types===4);
 check("string origins and paths",review.source_origin===selected.source_origin_commit&&review.audit_origin===selected.audit_origin_commit&&review.source.path===selected.source_origin_path&&review.audit.path===selected.audit_origin_path);
 for(const k of["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])check("full "+k,eq(inv.modules[0][k],review[k]));
 check("only one type inventory",inv.modules.length===1&&inv.new_module_count===1&&inv.new_endpoint_count===4);
 check("literal strict schema convention",allow.schema==="p196-next-two-source-review-schema-allowlist-v1"&&eq(Object.keys(allow.per_module),[selected.module])&&allow.reviewed_snapshot_commit_per_module[selected.module]===selected.source_origin_commit);
 for(const role of["source","audit"]){const n=selected[role+"_path"].slice(I.prefix.length+1);check("exact selected "+role,eq(H(I.files[n]),{bytes:selected[role+"_bytes"],sha256:selected[role+"_sha256"],git_blob:selected[role+"_git_blob"]}));}
 check("only selected native loop",nm.execute.includes('for index,target in enumerate(self.scope["targets"],1):')&&nm.execute.includes("len(self.receipts)==3 and len(self.accepted)==1"));
 check("Task32 import-only verification",s.includes('t32_result["selected_member_count"]==10')&&s.includes('sf_result,n119_result,t16_result,t32_result):'));
 check("no invented control approvals",scope.root_control_review===null&&scope.independent_control_review===null);
 return {schema:"p196-one-target-author-checks-v1",checks_passed:out.filter(x=>x.pass).length,checks_failed:out.filter(x=>!x.pass).length,checks:out,qualification:"Pure source/data checks; no Python/Lean/native process, original endpoint or opaque body execution/read."};
}

module.exports={checkOneTarget};
