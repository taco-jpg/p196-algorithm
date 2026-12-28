const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
function lines(s){return s.match(/[^\n]*\n|[^\n]+$/g)||[];}
function textFrames(s,F,inverse=false){const a=lines(s);for(const f of [...F].reverse()){const before=inverse?f.after:f.before,after=inverse?f.before:f.after,at=inverse?f.after_line:f.before_line,b=lines(before);if(a.slice(at,at+b.length).join("")!==before)throw Error("Text frame "+at);a.splice(at,b.length,...lines(after));}return a.join("");}
function jsonFrames(value,F,inverse=false){let root=JSON.parse(JSON.stringify(value));const list=inverse?[...F].reverse():F;
 for(const f of list){const before=inverse?f.after:f.before,after=inverse?f.before:f.after,bp=inverse?f.after_present:f.before_present,ap=inverse?f.before_present:f.after_present;let target=root;for(const p of f.path)target=target[p];
 if(f.op==="splice"){if(!Array.isArray(target)||!eq(target.slice(f.index,f.index+before.length),before))throw Error("Splice frame");target.splice(f.index,before.length,...after);}
 else{let parent=root;for(const p of f.path.slice(0,-1))parent=parent[p];const key=f.path.at(-1);if(f.op==="property"){if(Object.hasOwn(parent,key)!==bp||(bp&&!eq(parent[key],before)))throw Error("Property frame "+f.path.join("."));if(ap)parent[key]=after;else delete parent[key];}
 else if(f.op==="value"){if(!eq(target,before))throw Error("Value frame "+f.path.join("."));if(f.path.length)parent[key]=after;else root=after;}else throw Error("Unknown frame "+f.op);}
 }return root;}
function blocks(S,indent=""){const re=new RegExp("^"+indent+"(?:def|class) ([A-Za-z0-9_]+)","gm"),ms=[...S.matchAll(re)],out={};for(let i=0;i<ms.length;i++)out[ms[i][1]]=S.slice(ms[i].index,i+1<ms.length?ms[i+1].index:S.length);return out;}
function constant(S,name){const m=new RegExp("^"+name+"\\s*=\\s*","m").exec(S);if(!m)throw Error("Constant "+name);let start=m.index+m[0].length,d=0,q=false,e=false;for(let i=start;i<S.length;i++){const c=S[i];if(q){if(e)e=false;else if(c==="\\")e=true;else if(c==='"')q=false;}else if(c==='"')q=true;else if(c==="["||c==="{")d++;else if(c==="]"||c==="}"){d--;if(d===0){const r=S.slice(start,i+1);return JSON.parse(name==="FREEZE_FIELDS"?"["+r.slice(1,-1)+"]":r);}}}throw Error("Unclosed constant");}

export function checkControl(T,B,I,H){
 const C=[],c=(name,ok)=>C.push({name,ok:!!ok}),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}),P=I.prefix,contract=I.bound_contract,scope=JSON.parse(T["scope.json"]),S=T["prepare_next_history_gate.py"],leaves=new Map(I.leaves.map(x=>[x.path,x]));
 c("actual-core-tree-and-parent",I.core.sha==="77c91587f6d053e1a0e923f1506034d53efc221d"&&I.core.tree.sha==="5bac4234bde72ca6a27b43149dc90c9c925766d9"&&I.core.parents.length===1&&I.core.parents[0].sha===I.data.sha);
 c("actual-data-approved-retired-parent",I.data.sha==="74800fb49bb866fd6843e4acadb8c452684f0181"&&I.data.parents.length===1&&I.data.parents[0].sha===I.approved_inactive_parent);
 c("actual-source-subtree",I.core_prefix.leaf.sha==="4ff024e33df1c1ec03cfe63a29c064c95f7f3a04");
 c("bound-child-and-four-file-delta",I.bound.parents.length===1&&I.bound.parents[0].sha===I.core.sha&&I.binding_delta.length===4&&eq(I.binding_delta.map(x=>x.path).sort(),["CONTROL_REVIEW_CONTRACT.json","READINESS.json","binding/ACTUAL_SOURCE_BINDING.json","binding/BINDING_CHECKS.json"].sort()));
 const oldContract=JSON.parse(T["CONTROL_REVIEW_CONTRACT.json"]),expectedContract={...oldContract,reviewed_commit:I.core.sha,source_identity_binding_pending:false},oldReady=JSON.parse(T["READINESS.json"]);
 c("only-four-documentary-fields",eq(contract,expectedContract)&&eq(I.bound_readiness,{...oldReady,source_core:I.core.sha,current_source_identity_bound:true}));
 c("current-contract-source-bound",contract.reviewed_commit===I.core.sha&&contract.source_identity_binding_pending===false&&I.bound_source.source_commit===I.core.sha);
 c("fixed-five-seven-fifteen-119",scope.targets.length===5&&scope.new_module_count===5&&scope.new_endpoint_count===7&&scope.new_native_stages===15&&scope.old_module_count===119&&scope.provider_union_count===119&&scope.portable_provider_ready_count===119);
 c("legacy-six-and111-unchanged",scope.legacy_module_count===6&&scope.legacy_graft_count===111);
 c("scope-inactive-five-future-fields",scope.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null)&&eq(constant(S,"FREEZE_FIELDS"),contract.freeze_fields));
 c("no-old-builds-or-replays",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries","receiver_original_requests_in_this_gate"].every(k=>scope[k]===0));
 c("target-list-and-endpoints-exact",eq(scope.targets.map(x=>x.module),constant(S,"EXPECTED_MODULES"))&&eq(scope.targets.flatMap(x=>x.endpoints),constant(S,"EXPECTED_ENDPOINTS")));
 c("current-target-descriptor-sha",H(JSON.stringify(norm(scope.targets))).sha256===contract.target_descriptor_sha256);
 c("accepted-width11-smallfourth-import-only",scope.targets.every(t=>!/(?:Actual196WidthElevenProfile|TwoFourteenFourteenSmallFourthIncoming)$/.test(t.module)));
 c("all60-current-roles",Object.keys(contract.roles).length===60);
 for(const[k,r]of Object.entries(contract.roles)){const n=r.path.slice(P.length+1),b=leaves.get(n);c("role:"+k,eq(H(T[n]),pin(r))&&b?.sha===r.git_blob&&b?.size===r.bytes&&b?.mode==="100644");}
 const pins=constant(S,"INPUT_PINS"),controls=constant(S,"CONTROL_FILES"),execs=constant(S,"EXECUTABLE_INPUT_FILES");
 c("57-input-pins-77-controls-68-executables",Object.keys(pins).length===57&&controls.length===77&&execs.length===68);
 for(const[n,r]of Object.entries(pins)){const b=leaves.get(n);c("input:"+n,eq(H(T[n]),pin(r))&&b?.sha===r.git_blob&&b?.size===r.bytes);}
 c("all-current-control-and-executable-leaves",[...new Set([...controls,...execs])].every(n=>{const p=H(T[n]),b=leaves.get(n);return b?.sha===p.git_blob&&b?.size===p.bytes&&b?.mode==="100644";}));
 const delta=JSON.parse(T["CONTROL_DELTA.json"]);
 c("exact17-component-delta",delta.file_pairs.length===17&&delta.baseline_runtime==="62b716de0cb2a34fd2953bf919f39865e78bc366");
 for(const f of delta.file_pairs){const before=B[f.path],after=T[f.path];c("whole-component-pins:"+f.path,eq(H(before),f.before_pin)&&eq(H(after),f.after_pin));
 c("forward-inverse:"+f.path,f.format==="text"?(textFrames(before,f.frames)===after&&textFrames(after,f.frames,true)===before):(eq(jsonFrames(JSON.parse(before),f.frames),JSON.parse(after))&&eq(jsonFrames(JSON.parse(after),f.frames,true),JSON.parse(before))));}
 const F=JSON.parse(T["FUNCTION_BINDINGS.json"]),newB=blocks(S),oldB=blocks(B["prepare_next_history_gate.py"]);
 c("23of28-controller-blocks-literal",F.controller.length===28&&F.controller.filter(x=>x.literal).length===23);
 for(const f of F.controller)c("controller:"+f.name,eq(H(newB[f.name]),f.after)&&eq(H(oldB[f.name]),f.before)&&(!f.literal||newB[f.name]===oldB[f.name]));
 const N=blocks(newB.NativeGate,"    "),O=blocks(oldB.NativeGate,"    ");
 c("five-of-seven-native-methods-literal",F.native_methods.length===7&&F.native_methods.filter(x=>x.literal).length===5);
 for(const f of F.native_methods)c("native:"+f.name,eq(H(N[f.name]),f.after)&&eq(H(O[f.name]),f.before)&&(!f.literal||N[f.name]===O[f.name]));
 c("native-stage5290-completely-literal",N.stage===O.stage&&H(N.stage).bytes===5290&&H(N.stage).sha256==="70080dd2d6620a526914134aa1823674e0bb9be56857b2817c4f62e409ff6edc");
 c("strict-native-flags",S.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]'));
 c("native-resource-budget-unchanged",newB.native_limits===oldB.native_limits&&newB.child_limits===oldB.child_limits&&S.includes("BUDGET=1200"));
 c("origin-reader-callables-literal",eq(blocks(T["git_origin_cache.py"]),blocks(B["git_origin_cache.py"])));
 c("source-review-helper-two-label-frames",delta.file_pairs.find(x=>x.path==="source_review_contract.py").frames.length===2);
 c("source-review-original-validators-retained",T["validate_received_originals.py"]===T["@literal_validator"]);
 const rd=JSON.parse(T["RESTORATION_DELTA.json"]),rest=T["restore_received_small_fourth.py"],oldRest=T["@width_eleven_restorer"],RB=blocks(rest),OB=blocks(oldRest);
 c("21-new-restorer-reversible-frames",rd.frames.length===21&&textFrames(oldRest,rd.frames)===rest&&textFrames(rest,rd.frames,true)===oldRest);
 c("nine-restorer-utilities-literal",Object.keys(OB).filter(n=>n!=="restore").length===9&&Object.keys(OB).filter(n=>n!=="restore").every(n=>OB[n]===RB[n]));
 c("new-object-cap-only-exact10447616",rd.new_object_cap_bytes===10447616&&rest.includes("MAX_OBJECT_BYTES = 10447616")&&rd.metadata_cap_bytes===1048576&&rd.aggregate_cap_bytes===16777216&&rd.prior118_pipeline_changed===false);
 const U=JSON.parse(T["PROVIDER_UNION119.json"]),oldU=JSON.parse(T["PROVIDER_UNION118.json"]),sf=U.providers.at(-1),byOld=Object.fromEntries(oldU.providers.map(x=>[x.module,x]));
 c("all118-provider-rows-literal",U.provider_count===119&&U.source_object_files===238&&oldU.providers.length===118&&eq(U.providers.slice(0,118),oldU.providers)&&eq(U.order.slice(0,118),oldU.order));
 c("single-smallfourth-append",sf.module==="P196.Actual196NongrowthAdjacency.TwoFourteenFourteenSmallFourthIncoming"&&U.providers.length===119&&U.order.at(-1)===sf.module&&sf.accepted_proof_replay_allowed===false&&sf.accepted_key===null&&sf.trace===null);
 const plan=JSON.parse(T["EXTRA_RECEIVED_SMALL_FOURTH_PLAN.json"]),caseS=JSON.parse(T["received-small-fourth-groups/run-52201256345/CASE.json"]),desc=JSON.parse(T["@received_descriptor"]),cp=caseS.providers[0],g=plan.groups[0];
 c("received-case-literal-root-validated",eq(H(T["received-small-fourth-groups/run-52201256345/CASE.json"]),I.prior_small_fourth_case_pin));
 c("actual-received-data-and-descriptor",g.carrier.commit===I.received_data_commit&&g.descriptor_origin.commit===I.received_descriptor_commit&&eq(H(T["@received_descriptor"]),pin(g.descriptor_origin))&&g.receiver_identity.run_id===52204575089);
 c("exact-original-partition-and-context",caseS.original.run_id===52201256345&&caseS.original.job_id===161423333465&&caseS.original.run_attempt===1&&caseS.original_old_module_count===118&&Object.keys(caseS.expected_old_objects).length===118&&eq(caseS.original_partition,desc.original_partition)&&eq(caseS.expected_old_objects,desc.expected_old_objects));
 c("accepted-record-and-all-four-type-maps",eq(desc.accepted_records,caseS.original_accepted_records)&&eq(desc.full_public_types[sf.module],cp.full_type)&&cp.endpoints.length===2&&Object.keys(cp.full_type.raw_public_types).length===2);
 c("complete-original-six-target-scope",caseS.original_scope.targets.length===6&&caseS.original_partition.accepted.length===1&&caseS.original_partition.failed.length===1&&caseS.original_partition.unattempted.length===4);
 c("smallfourth-exact-original-object",sf.object.bytes===10447616&&sf.object.sha256==="2035db4520cef13af4ad5301f907de6d6260dff47b794e8b8ce2abb61091181e"&&sf.object.git_blob==="454dbda48ec51c000f0848759355682b136b418a"&&sf.object.commit===I.received_data_commit&&eq(cp.object,{bytes:sf.object.bytes,sha256:sf.object.sha256}));
 c("source-literal-received-authority",eq(H(T["accepted-source-inputs/TwoFourteenFourteenSmallFourthIncoming.lean.txt"]),pin(sf.source)));
 c("direct-imports-and-original-pins",eq(sf.imports,cp.imports)&&sf.imports.every(m=>["source","object"].every(r=>eq(cp.direct_dependency_pins[m][r],{bytes:byOld[m][r].bytes,sha256:byOld[m][r].sha256}))));
 c("ten-selected-members-and-bounds",plan.groups.length===1&&g.selected_member_count===10&&plan.measured_selected_and_descriptor_bytes===10953741&&plan.measured_largest_object_bytes===10447616&&plan.measured_selected_and_descriptor_bytes<=16777216);
 c("new-restoration-zero-process-contract",["original_endpoint_requests","accepted_proof_replays","native_processes","canonical_keys_created","trace_files_created","ref_mutations"].every(k=>plan[k]===0)&&plan.production_intake_performed_by_this_preparation===false);
 c("restoration-snapshot-and-native-integrity",S.includes("old118_snapshot=canonical_json(old)")&&S.includes('assert canonical_json({m:old[m] for m in EXPECTED_UNION118_MODULES})==old118_snapshot')&&N.__init__.includes('self.bound["received_small_fourth_result_sha256"]==digest(sf_path)'));
 const project=JSON.parse(T["PROJECT_CLOSURE.json"]),oldProject=JSON.parse(B["PROJECT_CLOSURE.json"]);
 c("full124-topological-order-and-edges-literal",project.project_order.length===124&&eq(project.project_order,oldProject.project_order)&&eq(project.project_edges,oldProject.project_edges));
 const M=JSON.parse(T["GIT_ORIGIN_CACHE_MANIFEST.json"]),oldM=JSON.parse(B["GIT_ORIGIN_CACHE_MANIFEST.json"]),entryKey=x=>x.original_commit+":"+x.original_path,byNew=new Map(M.entries.map(x=>[entryKey(x),x])),oldKeys=new Set(oldM.entries.map(entryKey));
 c("cache414-origins79-opaque41",M.entries.length===414&&Object.keys(M.original_api_commits).length===79&&M.entries.filter(x=>x.content_kind==="opaque_binary").length===41);
 c("all401-prior-mappings-preserved",oldM.entries.length===401&&oldM.entries.every(x=>{const y=byNew.get(entryKey(x));return y&&eq({...x,cache_path:x.cache_path.replace(delta.baseline_prefix,P)},y);}));
 c("all414-current-cache-leaves",M.entries.every(x=>{const n=x.cache_path.slice(P.length+1),b=leaves.get(n);return x.cache_path.startsWith(P+"/origin-cache/")&&b?.sha===x.expected.git_blob_sha1&&b?.size===x.expected.bytes&&b?.mode==="100644";}));
 const extra=M.entries.filter(x=>!oldKeys.has(entryKey(x)));
 c("13-new-origin-leaves-and-four-commit-trees",extra.length===13&&I.extra_actual_leaves.length===13&&I.extra_actual_commits.length===4&&extra.every(x=>{const a=I.extra_actual_leaves.find(z=>z.commit===x.original_commit&&z.path===x.original_path),d=I.extra_actual_commits.find(z=>z.sha===x.original_commit);return a?.leaf.sha===x.expected.git_blob_sha1&&a?.leaf.size===x.expected.bytes&&d?.tree.sha===x.original_root_tree;}));
 const inventory=JSON.parse(T["FULL_TYPE_INVENTORY.json"]),schemas=JSON.parse(T["SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"]),runtime=JSON.parse(T["RUNTIME_TARGETS.json"]);
 c("five-runtime-targets-seven-full-interfaces",runtime.targets.length===5&&eq(runtime.targets,scope.targets)&&inventory.modules.length===5&&inventory.new_endpoint_count===7);
 const sourceEvidence=[];
 for(const t of scope.targets){const stem=t.module.split(".").pop(),src=T[t.source_path.slice(P.length+1)],aud=T[t.audit_path.slice(P.length+1)],rv=JSON.parse(T[t.original_source_review.local_file]),it=inventory.modules.find(x=>x.module===t.module),endpoints=t.endpoints;
 c("source-file:"+stem,eq(H(src),{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob}));
 c("audit-file:"+stem,eq(H(aud),{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob}));
 c("source-review-file:"+stem,eq(H(T[t.original_source_review.local_file]),pin(t.original_source_review)));
 c("current-source-review-contract:"+stem,rv.schema===t.source_review_schema&&rv.schema===schemas.per_module[t.module]&&rv.status==="SOURCE_API_PASS_NATIVE_PENDING"&&rv.checks_failed===0&&rv.native_acceptance===false&&rv.module===t.module&&eq(rv.endpoints,endpoints));
 for(const role of ["source","audit"]){const r=rv[role],aliases=(role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"]).filter(k=>k in rv).map(k=>rv[k]);if("commit"in r)aliases.push(r.commit);const blobs=["git_blob","git_blob_sha1"].filter(k=>k in r).map(k=>r[k]);c("strict-origin-"+role+":"+stem,aliases.length>0&&aliases.every(x=>x===t[role+"_origin_commit"])&&r.path===t[role+"_origin_path"]&&r.bytes===t[role+"_bytes"]&&r.sha256===t[role+"_sha256"]&&blobs.length>0&&blobs.every(x=>x===t[role+"_git_blob"]));}
 const pubs={};for(const m of src.matchAll(/^theorem (\w+)\b/gm)){const e=t.module+"."+m[1],a=m.index+m[0].length;pubs[e]=src.slice(a,src.indexOf(":=",a));}
 const examples=[...aud.matchAll(/^example\b/gm)],expanded=Object.fromEntries(endpoints.map((e,i)=>{const m=examples[i];if(!m)return[e,null];const a=m.index+m[0].length;return[e,aud.slice(a,aud.indexOf(":=",a))];}));
 const ordered=(v)=>Array.isArray(v)?v:endpoints.map(e=>v[e]);
 c("all-source-audit-full-types:"+stem,eq(Object.keys(pubs),endpoints)&&examples.length===endpoints.length&&endpoints.every(e=>pubs[e].trim()===expanded[e]?.trim()&&pubs[e]===it.raw_public_types[e]&&expanded[e]===it.raw_expanded_types[e]&&pubs[e].trim()===it.full_public_types[e]&&expanded[e].trim()===it.full_expanded_types[e]));
 c("selected-full-review-representation:"+stem,t.source_review_representation==="standard-endpoint-maps-trimmed"?eq(ordered(rv.full_public_types),endpoints.map(e=>pubs[e].trim()))&&eq(ordered(rv.full_expanded_types),endpoints.map(e=>expanded[e].trim())):t.source_review_representation==="root95-ordered-raw-arrays"&&eq(rv.raw_public_types,endpoints.map(e=>pubs[e]))&&eq(rv.raw_expanded_types,endpoints.map(e=>expanded[e])));
 c("raw-review-aliases:"+stem,(!rv.raw_public_types||eq(ordered(rv.raw_public_types),endpoints.map(e=>pubs[e])))&&(!rv.raw_expanded_types||eq(ordered(rv.raw_expanded_types),endpoints.map(e=>expanded[e]))));
 c("all-explicit-caller-vectors:"+stem,endpoints.every(e=>it.explicit_argument_counts[e]===t.explicit_argument_counts[e]&&eq(it.argument_order[e],t.argument_order[e])));
 c("selected-direct-source-imports:"+stem,eq([...src.matchAll(/^import (\S+)/gm)].map(m=>m[1]),t.imports)&&eq(project.new_modules.find(x=>x.module===t.module).imports,t.imports));
 sourceEvidence.push({module:t.module,endpoints,raw_type_bytes:endpoints.map(e=>H(pubs[e]).bytes),callers:endpoints.map(e=>t.explicit_argument_counts[e])});
 }
 c("repair-current-standard-map-not-old81fc",scope.targets[0].source_origin_commit==="408cdb157f607d8c222765eefc1ee0ba525d915c"&&scope.targets[0].audit_origin_commit==="eddb3b8dfcc7004a0b9c8c253ab1491905cf2479"&&scope.targets[0].source_review_representation==="standard-endpoint-maps-trimmed"&&scope.targets[0].original_source_review.commit==="6a2b2d20b60d7065834f53ba11f2998d8775ddb1");
 const wf=T["research-serotine95-next-history.yml.txt"];
 c("workflow-one-CPU-8GiB1200s",wf.includes('LEAN_NUM_THREADS: "1"')&&wf.includes("ulimit -v 8388608")&&wf.includes("ulimit -t 1200")&&wf.includes('taskset -c "$R95_CPU" timeout --signal=TERM --kill-after=10s 1200'));
 c("workflow-checks-new-restorer-before-native",wf.includes("python3 -m py_compile")&&wf.includes("restore_received_small_fourth.py")&&wf.indexOf(" py_compile")<wf.indexOf(' prepare 2>&1')&&wf.indexOf(' prepare 2>&1')<wf.indexOf(' execute 2>&1'));
 c("current-review-fetch-is-explicit-and-historical-cache-retained",newB.preflight.includes('commits.update(pin["commit"] for _,pin in control_reviews)')&&newB.preflight.includes('"fetch","--no-tags","--depth=1","origin",commit')&&newB.review_bytes.includes("origin_cache().read(pin,pin[\"bytes\"]) if historical"));
 c("final-new-proof-stage-counts",N.execute.includes("len(self.receipts)==15 and len(self.accepted)==5")&&N.execute.includes('"endpoint_count":7,"explicit_imported_types":7')&&N.execute.includes('"old_module_builds":0,"old_module_replays":0'));
 c("all-four-bound-document-leaves",I.binding_delta.length===4&&I.binding_delta.every(x=>typeof I.bound_documents[x.path]==="string"&&H(I.bound_documents[x.path]).bytes===x.after.size&&H(I.bound_documents[x.path]).git_blob===x.after.sha));
 return {schema:"p196-native119-root-current-control-checks-v1",checks:C,checks_passed:C.filter(x=>x.ok).length,checks_failed:C.filter(x=>!x.ok).length,source_api_evidence:sourceEvidence,original_requests:0,opaque_body_reads:0,accepted_proof_processes:0,native_processes:0,qualification:"Current control/source binding review; no new native acceptance. JSON frames are exact structural inverses over complete hash-pinned original texts; text frames recover every byte."};
}
