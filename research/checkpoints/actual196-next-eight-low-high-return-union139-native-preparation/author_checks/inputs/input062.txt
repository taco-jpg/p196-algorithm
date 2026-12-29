"use strict";
function canonical(v){if(Array.isArray(v))return"["+v.map(canonical).join(",")+"]";if(v&&typeof v==="object")return"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";return JSON.stringify(v);}
function run(I,H){
const checks=[];function ck(label,condition){checks.push({label,pass:!!condition});}
function eq(a,b){return canonical(a)===canonical(b);}
const C=I.config,F=I.current,B=I.baseline,J=(m,p)=>JSON.parse(m[p]),pin=t=>H(t),pair=x=>({bytes:x.bytes,sha256:x.sha256});
function forward(before,frames){let s=before;for(const f of frames){const pos=[];for(let p=0;(p=s.indexOf(f.before,p))>=0;p+=f.before.length)pos.push(p);ck("frame count "+f.label,pos.length===f.count);ck("frame positions "+f.label,eq(pos,f.positions_before));let out="",end=0;for(const p of pos){out+=s.slice(end,p)+f.after;end=p+f.before.length;}s=out+s.slice(end);}return s;}
function inverse(after,frames){let s=after;for(const f of [...frames].reverse())for(const p of [...f.positions_after].reverse()){ck("inverse window "+f.label,s.slice(p,p+f.after.length)===f.after);s=s.slice(0,p)+f.before+s.slice(p+f.after.length);}return s;}
for(const p of I.programs){ck("whole forward "+p.path,forward(B[p.baseline_path],p.frames)===F[p.path]);ck("whole inverse "+p.path,inverse(F[p.path],p.frames)===B[p.baseline_path]);ck("whole baseline pin "+p.path,eq(H(B[p.baseline_path]),p.before));ck("whole current pin "+p.path,eq(H(F[p.path]),p.after));}
const scope=J(F,"scope.json"),union=J(F,"PROVIDER_UNION139.json"),base=J(B,"PROVIDER_UNION138.json"),project=J(F,"PROJECT_CLOSURE.json"),plan=J(F,"EXTRA_RECEIVED_TASK33_PLAN.json"),subset=J(F,"TASK33_CONTEXT_SUBSET.json");
ck("prepared scope",scope.status==="PREPARED_CURRENT_CONTROLS_PENDING"&&scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
ck("scope8/19/24/139/147",scope.new_module_count===8&&scope.new_endpoint_count===19&&scope.new_native_stages===24&&scope.old_module_count===139&&scope.prospective_selected_provider_count===147);
ck("source intake actual",scope.source_intake_final===C.intake_commit);
ck("real DATA binding",scope.actual_data_snapshot===I.data_commit&&scope.actual_data_binding===I.data_commit&&scope.origin_cache_snapshot_binding_pending===false);
ck("independent NEXT2 acceptance",scope.separate_next2_acceptance.commit==="f84f59ec019c4224861a5f13a8212fdd7dbcb5fc"&&scope.separate_next2_acceptance.selected===false&&scope.separate_next2_acceptance.dependency===false);
ck("selected Task33 import only",scope.task33_selected_or_imported===true&&scope.task33_acceptance_separate===false&&scope.received_task33_restoration_binding_pending===false);
ck("138 literal rows",eq(union.providers.slice(0,138),base.providers));
ck("union139 full order",union.provider_count===139&&union.source_object_files===278&&union.providers.length===139&&eq(union.order,union.providers.map(r=>r.module))&&new Set(union.order).size===139);
ck("sole new provider",eq(union.order.slice(138),[I.task33.module])&&union.providers[138].restoration==="received_task33");
for(let i=0;i<138;i++)ck("literal provider "+base.providers[i].module,eq(base.providers[i],union.providers[i]));
const oldBy=Object.fromEntries(base.providers.map(x=>[x.module,x])),des=I.descriptor,cas=J(F,"received-task33-groups/run-52270398887/CASE.json"),ctx=JSON.parse(I.task33_members.dependency_context);
ck("plan actual unions",eq(plan.base_union_pin,H(B["PROVIDER_UNION138.json"]))&&eq(plan.complete_union_pin,H(F["PROVIDER_UNION139.json"])));
ck("plan exact boundary",plan.provider_count_before===138&&plan.provider_count_after===139&&plan.extra_provider_count===1&&plan.source_object_files_before===276&&plan.source_object_files_added===2&&plan.source_object_files_after===278);
ck("plan ten members",plan.groups.length===1&&plan.groups[0].selected_member_count===10&&plan.groups[0].historical_context_provider_count===124);
ck("plan original CASE pin",eq(plan.groups[0].case_pin,H(F[plan.groups[0].case_file])));
ck("plan original identity",eq(plan.groups[0].original,des.original)&&eq(plan.groups[0].original_partition,des.original_partition)&&eq(plan.groups[0].receiver_identity,des.receiver));
ck("descriptor whole source",eq(H(I.descriptor_text),{bytes:I.task33.descriptor.bytes,sha256:I.task33.descriptor.sha256,git_blob:I.task33.descriptor.git_blob}));
ck("literal original CASE",F[plan.groups[0].case_file]===I.original_case);
ck("descriptor v2",des.schema==="p196-verified-original-modules-receiving-v2"&&des.status==="VERIFIED");
ck("descriptor original context",eq(des.expected_old_objects,cas.expected_old_objects)&&des.historical_context_provider_count===124&&des.selected_member_count===10&&des.original_stage_receipts===3);
ck("descriptor no proof process",des.received_original_requests===1&&des.accepted_proof_processes===0&&des.native_processes===0&&des.ref_mutations===0);
ck("descriptor accepted records",eq(des.accepted_records,cas.providers.map(p=>p.accepted_record)));
ck("all original accepted types",eq(des.full_public_types,Object.fromEntries(cas.providers.map(p=>[p.module,p.full_type]))));
ck("124 current-context rows",Object.keys(ctx.dependencies).length===124&&subset.rows.length===124&&subset.matched_pairs===124&&eq(Object.keys(ctx.dependencies).sort(),Object.keys(cas.expected_old_objects).sort()));
for(const [m,p]of Object.entries(ctx.dependencies)){ck("historical source "+m,eq(pair(p.source),pair(oldBy[m].source)));ck("historical object "+m,eq(pair(p.object),pair(oldBy[m].object))&&eq(pair(p.object),cas.expected_old_objects[m]));const r=subset.rows.find(x=>x.module===m);ck("documented subset "+m,!!r&&eq(r.historical,r.selected138)&&eq(r.historical,{source:pair(p.source),object:pair(p.object)}));}
const cp=cas.providers[0],row=union.providers[138];
ck("Task33 module/import/type custody",cp.module===I.task33.module&&eq(cp.imports,row.imports)&&eq(cp.accepted_record,row.acceptance.record)&&eq(cp.full_type,des.full_public_types[cp.module]));
for(const dep of cp.imports)for(const role of ["source","object"])ck("Task33 direct "+dep+"/"+role,eq(cp.direct_dependency_pins[dep][role],pair(oldBy[dep][role])));
for(const [key,origin]of Object.entries(des.carrier.members)){ck("member exact commit "+key,origin.commit===des.carrier.commit);ck("member descriptor authority "+key,eq(origin,I.task33.carrier.members[key]));if(!key.endsWith("/object"))ck("member whole UTF8 "+key,eq(H(I.task33_members[key]),{bytes:origin.bytes,sha256:origin.sha256,git_blob:origin.git_blob}));}
ck("original object metadata only",I.opaque_body_reads===0&&row.object.bytes===1840280&&row.object.git_blob==="3ec39b83fd123003081aef14e43bc88fa96d2dc9");
ck("measured immutable member caps",plan.measured_selected_and_descriptor_bytes===I.task33.descriptor.bytes+Object.values(des.carrier.members).reduce((n,x)=>n+x.bytes,0)&&plan.measured_selected_and_descriptor_bytes<=plan.limits.max_total_bytes&&plan.measured_largest_object_bytes===plan.limits.max_object_bytes);
for(const k of ["original_endpoint_requests","accepted_proof_replays","native_processes","canonical_keys_created","trace_files_created","ref_mutations"])ck("plan zero "+k,plan[k]===0);
const iv=J(F,"FULL_TYPE_INVENTORY.json"),sch=J(F,"SOURCE_REVIEW_SCHEMA_ALLOWLIST.json");
ck("full target counts",scope.targets.length===8&&iv.modules.length===8&&scope.targets.reduce((n,t)=>n+t.endpoints.length,0)===19);
ck("exact selected order",eq(scope.targets.map(t=>t.module),I.candidates.map(x=>x.module)));
function extract(body,rx){return [...body.matchAll(rx)].map(m=>({name:m[1],raw:body.slice(m.index+m[0].length,body.indexOf(":=",m.index+m[0].length))}));}
for(let i=0;i<scope.targets.length;i++){
const t=scope.targets[i],c=I.candidates[i],s=F[t.source_path.slice(C.preparation_prefix.length+1)],a=F[t.audit_path.slice(C.preparation_prefix.length+1)],g=JSON.parse(F[t.original_source_review.local_file]),ar=iv.modules[i];
ck("target exact source "+t.module,eq(H(s),{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob})&&t.source_origin_commit===c.source.commit&&t.source_origin_path===c.source.path);
ck("target exact audit "+t.module,eq(H(a),{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob})&&t.audit_origin_commit===c.audit.commit&&t.audit_origin_path===c.audit.path);
ck("target genuine origin "+t.module,t.original_source_review.commit===c.genuine.commit&&eq(H(F[t.original_source_review.local_file]),{bytes:c.genuine.bytes,sha256:c.genuine.sha256,git_blob:c.genuine.git_blob}));
ck("source imports "+t.module,eq((s.match(/^import .+$/gm)||[]).map(v=>v.slice(7)),t.imports));
ck("audit imports "+t.module,eq((a.match(/^import .+$/gm)||[]).map(v=>v.slice(7)),[t.module]));
const pub=extract(s,/^theorem ([A-Za-z0-9_]+)\b/gm),aud=extract(a,/^example\b/gm);
ck("complete public/audit counts "+t.module,pub.length===t.endpoints.length&&aud.length===t.endpoints.length);
ck("all namespace clauses "+t.module,eq((s.match(/^namespace .+$/gm)||[]).map(v=>v.slice(10)),[t.module])&&eq((s.match(/^end .+$/gm)||[]).map(v=>v.slice(4)),[t.module]));
const cmds=[...s.matchAll(/^#print axioms (.+)$/gm)],acmds=(a.match(/^#print axioms .+$/gm)||[]).map(v=>v.slice(14));
ck("source print commands "+t.module,eq(cmds.map(m=>m[1]),t.source_axiom_commands));
ck("audit print commands "+t.module,eq(acmds,t.endpoints));
const resolved=cmds.map(m=>m[1].includes(".")?m[1]:t.module+"."+m[1]);
ck("resolved source prints "+t.module,eq(resolved,t.endpoints)&&cmds.every(m=>m[1].includes(".")||(m.index>s.indexOf("namespace "+t.module+"\n")&&m.index<s.lastIndexOf("end "+t.module))));
ck("strict source-review status "+t.module,g.schema==="p196-independent-source-api-review-v1"&&g.status==="SOURCE_API_PASS_NATIVE_PENDING"&&g.native_acceptance===false&&g.checks_failed===0&&eq(g.blockers,[])&&g.reviewed_commit===t.review_snapshot_commit);
ck("strict genuine endpoints "+t.module,g.module===t.module&&eq(g.endpoints,t.endpoints)&&g.explicit_imported_types===t.endpoints.length&&g.full_expanded_audit_matches_public_type_byte_for_byte===true);
for(const role of ["source","audit"]){const aliases=role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"];const values=aliases.filter(k=>k in g).map(k=>g[k]);if("commit"in g[role])values.push(g[role].commit);ck("exact genuine origin aliases "+t.module+"/"+role,values.length>0&&values.every(v=>v===t[role+"_origin_commit"]));ck("genuine complete file entry "+t.module+"/"+role,g[role].path===t[role+"_origin_path"]&&g[role].bytes===t[role+"_bytes"]&&g[role].sha256===t[role+"_sha256"]&&["git_blob","git_blob_sha1"].filter(k=>k in g[role]).length>0&&["git_blob","git_blob_sha1"].filter(k=>k in g[role]).every(k=>g[role][k]===t[role+"_git_blob"]));}
for(let e=0;e<t.endpoints.length;e++){const name=t.endpoints[e],pr=pub[e]?.raw,au=aud[e]?.raw;ck("public endpoint "+name,pub[e]&&t.module+"."+pub[e].name===name);ck("raw current source/audit "+name,pr===ar.raw_public_types[name]&&au===ar.raw_expanded_types[name]&&pr.trim()===au.trim());for(const [k,want]of [["full_public_types",pr?.trim()],["full_expanded_types",au?.trim()],["raw_public_types",pr],["raw_expanded_types",au]])ck("full current/genuine map "+name+"/"+k,ar[k][name]===want&&g[k]?.[name]===want&&c[k][name]===want);ck("caller order "+name,eq(t.argument_order[name],c.argument_order[name])&&t.explicit_argument_counts[name]===c.explicit_argument_counts[name]&&t.explicit_argument_counts[name]===t.argument_order[name].length);}
ck("schema selector "+t.module,sch.per_module[t.module]===g.schema&&sch.representation_per_module[t.module]==="standard-endpoint-maps-trimmed"&&sch.explicit_imported_types_representation_per_module[t.module]==="exact-count"&&sch.reviewed_snapshot_commit_per_module[t.module]===g.reviewed_commit);
}
ck("project complete old projection",eq(project.old_modules,union.providers.map(p=>Object.fromEntries(["module","imports","source","object","restoration","accepted_key","acceptance_kind"].map(k=>[k,p[k]])))));
ck("project complete new projection",eq(project.new_modules,scope.targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints}))));
ck("project order",eq(project.project_order,union.order.concat(scope.targets.map(t=>t.module)))&&new Set(project.project_order).size===147);
const seen=new Set();let edgeCount=0;for(const node of project.old_modules.concat(project.new_modules)){const deps=node.imports.filter(m=>m.startsWith("P196."));ck("exact P196 adjacency "+node.module,eq(project.project_edges[node.module],deps));ck("topological predecessor set "+node.module,deps.every(m=>seen.has(m)));edgeCount+=deps.length;seen.add(node.module);}
ck("147/287 DAG",seen.size===147&&edgeCount===287&&eq(project.unselected_dependencies,[]));
const manifest=J(F,"GIT_ORIGIN_CACHE_MANIFEST.json"),bm=J(B,"GIT_ORIGIN_CACHE_MANIFEST.json"),leaves=new Map(I.actual_cache.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
ck("719/187/61 cache",manifest.entries.length===719&&Object.keys(manifest.original_api_commits).length===187&&manifest.entries.filter(x=>x.content_kind==="opaque_binary").length===61&&leaves.size===719);
ck("cache prefix scope",manifest.cache_prefix===C.preparation_prefix+"/origin-cache"&&manifest.scope.selected_provider_count===139&&manifest.scope.task33_selected===true);
for(let i=0;i<683;i++){const old=bm.entries[i],current=manifest.entries[i];ck("inherited cache leaf "+i,eq({...old,cache_path:manifest.cache_prefix+"/"+old.original_commit+"/"+old.original_path},current));}
for(const e of manifest.entries){const key=e.original_commit+"/"+e.original_path,x=leaves.get(key),commit=manifest.original_api_commits[e.original_commit];ck("actual cache Git leaf "+key,!!x&&x.sha===e.expected.git_blob_sha1&&x.size===e.expected.bytes&&x.mode==="100644"&&x.type==="blob");ck("cache original tree root "+key,commit?.sha===e.original_commit&&commit?.tree?.sha===e.original_root_tree);let tree=e.original_root_tree;const parts=e.original_path.split("/");ck("complete original path length "+key,e.original_path_chain.length===parts.length);for(let n=0;n<parts.length;n++){const item=e.original_path_chain[n];if(item.parent_tree_sha!==tree||item.path!==parts[n]){ck("original path edge "+key,false);break;}tree=item.sha;}ck("cache original leaf "+key,tree===e.expected.git_blob_sha1&&e.original_leaf.sha===e.expected.git_blob_sha1&&e.original_leaf.size===e.expected.bytes);}
const physical=JSON.parse(B["ORIGINAL_GIT_BINDINGS.json"]).grafts,actual=new Map(I.actual_preparation.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
for(const g of physical){const x=actual.get(g.path);ck("physical historical destination "+g.path,!!x&&x.sha===g.git_blob&&x.size===g.bytes);}
ck("111 physical completeness",physical.length===111);
for(const [p,expected]of Object.entries(I.input_pins)){const body=F[p];const leaf=actual.get(p);ck("current input "+p,body!==undefined?eq(H(body),expected):!!leaf&&leaf.sha===expected.git_blob&&leaf.size===expected.bytes);}
ck("95 inputs/98 roles",Object.keys(I.input_pins).length===95&&Object.keys(I.role_paths).length===98);
for(const [role,p]of Object.entries(I.role_paths))ck("role complete "+role,F[p]!==undefined||actual.has(p));
for(const p of I.control_files)ck("complete control copy "+p,F[p]!==undefined||actual.has(p)||I.documentary_files.includes(p));
for(const p of I.executable_files)ck("complete executable copy "+p,F[p]!==undefined||actual.has(p));
ck("Task33 subset guard body",F["restore_received_task33.py"].includes('pair_pin(original[role]) == base[dep][role]')&&F["restore_received_task33.py"].includes('for dep, original in historical_dependencies.items():'));
ck("Task33 union filenames",F["restore_received_task33.py"].includes('union = read_pinned(here / "PROVIDER_UNION138.json", BASE_UNION_PIN)')&&F["restore_received_task33.py"].includes('complete = read_pinned(here / "PROVIDER_UNION139.json", COMPLETE_UNION_PIN)'));
ck("controller intermediate138 unchanged",F["prepare_next_history_gate.py"].includes('restoration138={"status":"VERIFIED","provider_count":138,"source_object_files":276,')&&F["prepare_next_history_gate.py"].includes('assert len(old)==138 and len(old)*2==276 and set(old)==set(EXPECTED_UNION138_MODULES)'));
ck("controller final139/278",F["prepare_next_history_gate.py"].includes('"source_object_files":278,"lake_trace_synthesized":False')&&F["prepare_next_history_gate.py"].includes('assert len(old)==139 and len(old)*2==278 and set(old)==set(EXPECTED_OLD_MODULES)'));
ck("no old executable prefix",!F["prepare_next_history_gate.py"].includes(C.baseline_prefix)&&!F["research-serotine95-next-history.yml.txt"].includes(C.baseline_prefix));
ck("literal5290 strict stage",I.functions.literal_stage_pin.bytes===5290&&I.functions.controller.methods.find(x=>x.name==="stage").literal);
ck("literal23/28 controller blocks",I.functions.controller.top_level.length===28&&I.functions.controller.top_level.filter(x=>x.literal).length===23);
ck("literal5/7 NativeGate methods",I.functions.controller.methods.length===7&&I.functions.controller.methods.filter(x=>x.literal).length===5);
ck("literal9/10 restorer functions",I.functions.new_task33_restorer.length===10&&I.functions.new_task33_restorer.filter(x=>x.literal).length===9);
ck("strict limits retained",F["prepare_next_history_gate.py"].includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&F["prepare_next_history_gate.py"].includes('CAP=8*1024**3\nBUDGET=1200'));
ck("no preparation operations",I.opaque_body_reads===0&&I.original_requests===0&&I.native_calls===0&&I.parser_invocations===0&&I.ref_mutations===0);
const failures=checks.filter(x=>!x.pass);return{schema:"p196-fixed-eight-low-high-return-current-source-checks-v1",checks_passed:checks.length-failures.length,checks_failed:failures.length,failures,checks};
}
module.exports={run,canonical};
