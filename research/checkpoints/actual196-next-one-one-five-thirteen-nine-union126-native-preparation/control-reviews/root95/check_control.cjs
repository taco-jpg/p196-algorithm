"use strict";
function checkCurrentTask42Runtime(T,E,H) {
 const checks=[],C=(name,pass)=>checks.push({name,pass:pass===true}),J=k=>JSON.parse(T[k]);
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x,eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const scope=J("scope.json"),contract=J("CONTROL_REVIEW_CONTRACT.json"),pd=J("PROGRAM_DELTA.json"),rd=J("RESTORATION_DELTA.json");
 C("actual source commit",E.core.sha==="d06c3647d214c0af59e5f964caf565d65fc5d440"&&E.core.tree.sha==="3cc569804e2ec7f42f9df57fe6cec06b58e1c2f2"&&E.core.parents.length===1&&E.core.parents[0].sha==="ec76d08c5be8aea26829ab35ebed93af820f23b7");
 C("fixed scope counts",scope.targets.length===1&&scope.new_module_count===1&&scope.new_endpoint_count===8&&scope.old_module_count===126&&scope.new_native_stages===3);
 C("unarmed source",scope.status==="PREPARED_CURRENT_CONTROLS_PENDING"&&scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
 C("exact current control schema",contract.required_report_schema==="p196-next-one-one-five-thirteen-nine-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
 C("current77 runtime roles",Object.keys(contract.roles).length===77&&Object.keys(E.roleLeaves).length===77);
 for(const [name,pin]of Object.entries(contract.roles)){const leaf=E.roleLeaves[name];C("actual role leaf "+name,leaf&&leaf.path===pin.path&&leaf.sha===pin.git_blob&&leaf.size===pin.bytes&&leaf.mode==="100644"&&leaf.type==="blob");}
 for(const pair of pd.pairs){
  let before=T["baseline:"+pair.file],after=T[pair.file],f=before,r=after;
  C("whole original program "+pair.file,eq(H(before),pair.before));
  C("whole current program "+pair.file,eq(H(after),pair.after));
  for(let i=0;i<pair.frames.length;i++){const frame=pair.frames[i];C("forward frame "+pair.file+" "+i,f.split(frame.before).length-1===frame.count);f=f.split(frame.before).join(frame.after);}
  for(let i=pair.frames.length-1;i>=0;i--){const frame=pair.frames[i];C("inverse frame "+pair.file+" "+i,r.split(frame.after).length-1===frame.count);r=r.split(frame.after).join(frame.before);}
  C("complete reversible program "+pair.file,f===after&&r===before);
 }
 C("four exact program deltas",pd.pairs.length===4&&pd.pairs[0].frames.length===48&&pd.pairs[0].frames.reduce((n,f)=>n+f.count,0)===49);
 const src=T["prepare_next_history_gate.py"],oldsrc=T["baseline:prepare_next_history_gate.py"],fb=J("FUNCTION_BINDINGS.json");
 function topBlocks(text){const marks=[...text.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)[(:]/gm)],out={};for(let i=0;i<marks.length;i++){const end=i+1<marks.length?marks[i+1].index:text.length;out[marks[i][1]]=text.slice(marks[i].index,end<0?text.length:end);}return out;}
 const oldBlocks=topBlocks(oldsrc),blocks=topBlocks(src);
 C("all28 controller block names",Object.keys(blocks).length===28&&eq(Object.keys(blocks),Object.keys(oldBlocks))&&eq(Object.keys(blocks),Object.keys(fb.top_level)));
 for(const [name,item]of Object.entries(fb.top_level)){C("current callable "+name,eq(H(blocks[name]),item.current));C("baseline callable "+name,eq(H(oldBlocks[name]),item.baseline));C("callable literal declaration "+name,(blocks[name]===oldBlocks[name])===item.literal);}
 C("23 literal controller blocks",Object.values(fb.top_level).filter(x=>x.literal).length===23);
 const stageStart=src.indexOf("    def stage("),stageEnd=src.indexOf("    def execute(self):",stageStart),stage=src.slice(stageStart,stageEnd);
 C("literal strict5290 stage",eq(H(stage),{bytes:5290,sha256:"70080dd2d6620a526914134aa1823674e0bb9be56857b2817c4f62e409ff6edc",git_blob:"c42ff67d89c91817eccde743721f1a97c8fcdb7d"}));
 C("complete literal donor and current restorer",rd.complete_donor===T["baseline:restore_received_task32.py"]&&rd.complete_current===T["restore_received_task19_task26.py"]&&eq(H(rd.complete_donor),{bytes:rd.donor.bytes,sha256:rd.donor.sha256,git_blob:rd.donor.git_blob})&&eq(H(rd.complete_current),rd.current));
 const donorBlocks=topBlocks(rd.complete_donor),restorerBlocks=topBlocks(rd.complete_current);
 for(const name of rd.utility_functions_literal)C("literal restorer utility "+name,donorBlocks[name]===restorerBlocks[name]);
 C("exact nine utility donors",rd.utility_functions_literal.length===9&&rd.old_donor_file_modified===false);
 const union=J("PROVIDER_UNION126.json"),old=J("PROVIDER_UNION124.json"),project=J("PROJECT_CLOSURE.json");
 C("literal entire124 provider prefix",old.providers.length===124&&union.providers.length===126&&eq(union.providers.slice(0,124),old.providers));
 C("126 provider unique order",new Set(union.providers.map(x=>x.module)).size===126&&eq(union.order,union.providers.map(x=>x.module)));
 const keys=["module","imports","source","object","restoration","accepted_key","acceptance_kind"];
 C("complete126 project projection",project.old_modules.length===126&&project.old_modules.every((row,i)=>eq(row,Object.fromEntries(keys.map(k=>[k,union.providers[i][k]])))));
 C("project target same",project.new_modules.length===1&&project.new_modules[0].module===scope.targets[0].module&&eq(project.new_modules[0].imports,scope.targets[0].imports)&&eq(project.new_modules[0].endpoints,scope.targets[0].endpoints));
 const nodes=[...project.old_modules,...project.new_modules],edges=Object.fromEntries(nodes.map(row=>[row.module,row.imports.filter(x=>x.startsWith("P196."))]));
 C("127 nodes and244 exact edges",nodes.length===127&&Object.keys(project.project_edges).length===127&&Object.values(edges).reduce((n,a)=>n+a.length,0)===244&&eq(edges,project.project_edges));
 C("exact topological order",eq(project.project_order,nodes.map(x=>x.module))&&nodes.every((row,i)=>edges[row.module].every(dep=>project.project_order.indexOf(dep)>=0&&project.project_order.indexOf(dep)<i)));
 C("union source-object counts",union.provider_count===126&&union.source_object_files===252&&old.provider_count===124&&old.source_object_files===248);

 const cm=J("GIT_ORIGIN_CACHE_MANIFEST.json"),oldcm=J("baseline:GIT_ORIGIN_CACHE_MANIFEST.json"),cb=J("ORIGIN_CACHE_BINDING.json");
 const stripPath=e=>Object.fromEntries(Object.entries(e).filter(([k])=>k!=="cache_path")),oldKeys=new Set(oldcm.entries.map(e=>e.original_commit+":"+e.original_path));
 C("cache51711548 exact",cm.entries.length===517&&Object.keys(cm.original_api_commits).length===115&&cm.entries.filter(e=>e.content_kind==="opaque_binary").length===48);
 C("literal496 historical entries except destination",oldcm.entries.length===496&&oldcm.entries.every((e,i)=>eq(stripPath(e),stripPath(cm.entries[i]))&&cm.entries[i].cache_path===cb.cache_prefix+"/"+e.original_commit+"/"+e.original_path));
 C("all111 old original metadata literal",Object.keys(oldcm.original_api_commits).length===111&&Object.entries(oldcm.original_api_commits).every(([k,v])=>eq(cm.original_api_commits[k],v)));
 const added=cm.entries.filter(e=>!oldKeys.has(e.original_commit+":"+e.original_path));
 C("exact21 appended addresses",added.length===21&&added.filter(e=>e.content_kind==="opaque_binary").length===2&&added.filter(e=>e.content_kind==="utf8").length===19);
 C("actual cache snapshot identity",cb.snapshot_commit==="ec76d08c5be8aea26829ab35ebed93af820f23b7"&&cb.snapshot_tree==="d5d57763e5f44e505d243da937704642a0e64ef9"&&cb.snapshot_cache_tree==="f0eea740899bcddeae1d425235fe101c033f09b8"&&E.cacheTree.sha===cb.snapshot_cache_tree&&!E.cacheTree.truncated);
 C("complete manifest pin",eq(H(T["GIT_ORIGIN_CACHE_MANIFEST.json"]),{bytes:cb.manifest_origin.bytes,sha256:cb.manifest_origin.sha256,git_blob:cb.manifest_origin.git_blob}));
 const actualCache=new Map(E.cacheTree.tree.filter(e=>e.type==="blob").map(e=>[cb.cache_prefix+"/"+e.path,e]));
 C("exact517 physical cache files",actualCache.size===517);
 for(const e of cm.entries){const leaf=actualCache.get(e.cache_path);C("cache leaf "+e.original_commit+":"+e.original_path,leaf&&leaf.sha===e.expected.git_blob_sha1&&leaf.size===e.expected.bytes&&leaf.mode===e.expected.mode&&leaf.type===e.expected.type);}
 for(const [sha,record]of Object.entries(E.addedOrigins))C("current original metadata "+sha,eq(cm.original_api_commits[sha],record));
 C("four new authentic origins",Object.keys(E.addedOrigins).length===4);
 for(const e of added){const l=E.addedLeaves.find(x=>x.commit===e.original_commit&&x.path===e.original_path);C("original added leaf "+e.original_path,l&&l.sha===e.expected.git_blob_sha1&&l.size===e.expected.bytes&&l.mode===e.expected.mode&&l.type===e.expected.type);}
 const plan=J("EXTRA_RECEIVED_TASK19_TASK26_PLAN.json"),rc=J("RESTORATION_CONTRACT.json"),descriptor=J("received_descriptor");
 C("exact ready restoration counts",plan.status==="VERIFIED_RECEIVED_MEMBERS"&&plan.provider_count_before===124&&plan.provider_count_after===126&&plan.source_object_files_before===248&&plan.source_object_files_added===4&&plan.source_object_files_after===252);
 C("restoration pin identities",eq(plan.base_union_pin,H(T["PROVIDER_UNION124.json"]))&&eq(plan.complete_union_pin,H(T["PROVIDER_UNION126.json"]))&&eq(rc.restorer_pin,H(T["restore_received_task19_task26.py"]))&&eq(rc.plan_pin,H(T["EXTRA_RECEIVED_TASK19_TASK26_PLAN.json"])));
 C("literal receiver validator",plan.validator_pin.git_blob==="a8167954ca8451bdab4cc1f75341918e0f822349"&&plan.validator_pin.bytes===14690);
 const g=plan.groups[0];
 C("one admitted group17 members",plan.groups.length===1&&g.case_id==="run-52289908648"&&g.selected_member_count===17&&eq(g.module_order,descriptor.module_order));
 C("same actual admitted descriptor",g.descriptor_origin.commit==="4dd8786f4d04da5c10fe6dd978cbd30885160965"&&eq({bytes:g.descriptor_origin.bytes,sha256:g.descriptor_origin.sha256,git_blob:g.descriptor_origin.git_blob},H(T["received_descriptor"])));
 C("same17 received original member bindings",eq(g.carrier,descriptor.carrier)&&Object.keys(g.carrier.members).length===17&&eq(g.original,descriptor.original));
 C("prior1 plus receiver1 preserved",descriptor.prior_archive_tool_requests===1&&descriptor.receiver_archive_requests===1&&descriptor.combined_archive_transfers===2&&eq(rc.historical_transport,{prior_archive_tool:1,receiver:1,combined:2}));
 C("Root admission61 retained",rc.root_custody_admission.passed===61&&rc.root_custody_admission.failed===0&&rc.root_custody_admission.checkpoint==="153b859f73b9e5ea0ff1a51ca7f9925e246222f3");
 for(const module of descriptor.module_order){const row=union.providers.find(r=>r.module===module),accepted=descriptor.providers[module];C("accepted import-only provider "+module,row&&row.restoration==="received_task19_task26"&&row.accepted_key===null&&row.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&eq(row.imports,accepted.imports)&&["source","object"].every(role=>row[role].bytes===accepted[role].bytes&&row[role].sha256===accepted[role].sha256)&&scope.targets.every(t=>t.module!==module));}
 const target=scope.targets[0],inventory=J("FULL_TYPE_INVENTORY.json");
 C("Task42 source and audit exact",target.source_origin_commit==="e239adf758721315335a28fc16ca5633f7fb4cae"&&target.source_bytes===52383&&target.source_git_blob==="a8548e7c2505c481e821704c88ef6a101b43795b"&&target.audit_origin_commit==="8a73f6b359e2b9a9bafbb5b10a0da51932f4a37f"&&target.audit_bytes===8711&&target.audit_git_blob==="253288e7a594be4dd34fd1dcdebd87744ef1b3ca");
 C("same eight full types",inventory.modules.length===1&&inventory.new_endpoint_count===8&&eq(inventory.modules[0],J("baseline_parser_static").fullTypes.modules[2]));
 C("current source genuine reused",target.original_source_review.commit==="9d0cb3fa4e2a7513a1a464c35cf81bd989248921"&&target.source_review_final==="9835574983b96b07e804b12c3f5da31737bce111");
 C("all current imported types and dependencies",target.explicit_imported_types===8&&target.endpoints.length===8&&target.imports.every(m=>m==="Std"||union.order.includes(m)));
 const bound=J("binding/ACTUAL_SOURCE_BINDING.json"),actualContract=J("bound:CONTROL_REVIEW_CONTRACT.json");
 C("actual bound core",bound.source_commit===E.core.sha&&bound.source_tree===E.core.tree.sha&&eq(bound.actual_source_metadata,E.core)&&bound.source_subtree==="7b2dd69208d63892c700608be02f0408d8c8eb6b");
 C("actual binding sole parent",E.binding.sha==="75614d9c8b5a71de945873b3fd66766cf9df0ea9"&&E.binding.parents.length===1&&E.binding.parents[0].sha===E.core.sha);
 C("bound77 roles unchanged",eq(actualContract.roles,contract.roles)&&actualContract.reviewed_commit===E.core.sha&&!actualContract.source_identity_binding_pending);
 C("binding zero original native opaque actions",["original_requests","original_parser_invocations","archive_requests","opaque_body_reads","accepted_proof_processes","native_processes","ref_mutations"].every(k=>bound[k]===0));
 C("five exact future activation fields",eq(actualContract.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]));
 C("Task33 remains unselected",scope.task33_selected_or_imported===false&&bound.task33_selected===false&&!union.order.includes("P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction"));
 for(const r of E.references)C("whole ordinary input "+r.id,eq(H(T[r.id]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));
 return {schema:"p196-task42-root-current-control-checks-v1",checks_passed:checks.filter(r=>r.pass).length,checks_failed:checks.filter(r=>!r.pass).length,checks,original_requests:0,parser_invocations:0,opaque_body_reads:0,native_processes:0,accepted_proof_replays:0};
}
module.exports={checkCurrentTask42Runtime};
