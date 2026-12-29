"use strict";
function run(I,H){
 const checks=[];const ok=(label,value)=>checks.push({label,pass:!!value});
 const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const get=n=>I.files[n]??I.bodies[n],json=n=>JSON.parse(get(n));
 const scope=json("scope.json"),project=json("PROJECT_CLOSURE.json"),base=json("PROVIDER_UNION139.json"),union=json("PROVIDER_UNION141.json"),types=json("FULL_TYPE_INVENTORY.json"),cache=json("GIT_ORIGIN_CACHE_MANIFEST.json"),contract=json("CONTROL_REVIEW_CONTRACT.json"),plan=json("EXTRA_RECEIVED_TASK51_HIGH_FAMILY_PLAN.json"),caseBody=json("received-task51-high-family-groups/run-52428315379/CASE.json");
 ok("fixed6/15/18/141",scope.new_module_count===6&&scope.new_endpoint_count===15&&scope.new_native_stages===18&&scope.old_module_count===141);
 ok("prepared unarmed scope",scope.status==="PREPARED"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 ok("actual pair transport",scope.received_task51_high_family_restoration_binding_pending===false&&eq(scope.received_task51_high_family_descriptor,plan.groups[0].descriptor_origin)&&plan.groups[0].carrier?.commit==="64c963cca613d1a41f8813edb8ea3cfec47b72c1"&&plan.status==="VERIFIED_RECEIVED_MEMBERS");
 ok("accepted pair import-only",I.pair.every(m=>!scope.targets.some(t=>t.module===m))&&eq(union.order.slice(139),I.pair));
 ok("literal139 document",H(get("PROVIDER_UNION139.json")).git_blob==="8ec4e314e36e41f47ab6306cac584f46e9ca5118");
 ok("literal139 full rows",eq(union.providers.slice(0,139),base.providers));
 ok("141 admitted counts",union.provider_count===141&&union.ready_provider_count===141&&union.source_object_files===282&&union.ready_source_object_files===282&&union.historical_root_custody_admission_confirmed===true);
 ok("141 unique ordered providers",union.providers.length===141&&new Set(union.order).size===141&&eq(union.order,union.providers.map(r=>r.module)));
 const projection=union.providers.map(r=>Object.fromEntries(["module","imports","source","object","restoration","accepted_key","acceptance_kind"].map(k=>[k,r[k]])));
 ok("all141 seven-field projections",eq(project.old_modules,projection));
 const rows=[...project.old_modules,...project.new_modules],order=new Map(project.project_order.map((m,i)=>[m,i]));
 ok("147 nodes/287 edges",rows.length===147&&order.size===147&&Object.values(project.project_edges).reduce((n,a)=>n+a.length,0)===287);
 for(const row of rows){const deps=row.imports.filter(m=>m.startsWith("P196."));ok("graph "+row.module,eq(project.project_edges[row.module],deps)&&deps.every(m=>order.has(m)&&order.get(m)<order.get(row.module)));}
 ok("six fifteen-type inventory",types.modules.length===6&&types.new_endpoint_count===15&&types.new_module_count===6);
 const maps=["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"];
 for(let i=0;i<scope.targets.length;i++){
  const t=scope.targets[i],name=t.module.split(".").pop(),source=get(t.source_path.slice(I.prefix.length+1)),audit=get(t.audit_path.slice(I.prefix.length+1)),report=json("source-reviews/"+name+"/COMBINED_REVIEW.json"),inv=types.modules[i],sp=H(source),ap=H(audit);
  ok(name+" source pin",sp.bytes===t.source_bytes&&sp.sha256===t.source_sha256&&sp.git_blob===t.source_git_blob);
  ok(name+" audit pin",ap.bytes===t.audit_bytes&&ap.sha256===t.audit_sha256&&ap.git_blob===t.audit_git_blob);
  ok(name+" current genuine",report.schema==="p196-independent-source-api-review-v1"&&report.status==="SOURCE_API_PASS_NATIVE_PENDING"&&report.checks_failed===0&&report.blockers.length===0);
  ok(name+" exact origins",report.source_origin===t.source_origin_commit&&report.audit_origin===t.audit_origin_commit&&report.source.path===t.source_origin_path&&report.audit.path===t.audit_origin_path);
  const pub=[...source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],aud=[...audit.matchAll(/^example\b/gm)];
  ok(name+" complete public/audit count",pub.length===aud.length&&pub.length===t.endpoints.length&&report.explicit_imported_types===t.endpoints.length&&t.explicit_imported_types===t.endpoints.length);
  ok(name+" endpoint order",eq(pub.map(m=>t.module+"."+m[1]),t.endpoints)&&eq(report.endpoints,t.endpoints)&&eq(inv.endpoints,t.endpoints));
  for(let j=0;j<pub.length;j++){
   const ep=t.module+"."+pub[j][1],raw=source.slice(pub[j].index+pub[j][0].length,source.indexOf(":=",pub[j].index)),eraw=audit.slice(aud[j].index+aud[j][0].length,audit.indexOf(":=",aud[j].index));
   ok(name+" raw source "+j,raw===inv.raw_public_types[ep]&&raw===report.raw_public_types[ep]);
   ok(name+" raw audit "+j,eraw===inv.raw_expanded_types[ep]&&eraw===report.raw_expanded_types[ep]);
   ok(name+" trimmed full pair "+j,raw.trim()===eraw.trim()&&raw.trim()===report.full_public_types[ep]&&eraw.trim()===report.full_expanded_types[ep]);
  }
  for(const k of maps)ok(name+" complete map "+k,eq(report[k],inv[k]));
  ok(name+" complete callers",eq(report.argument_order,inv.argument_order)&&eq(report.explicit_argument_counts,inv.explicit_argument_counts));
  ok(name+" direct imports",eq([...source.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(x=>x[1]).filter(x=>x.startsWith("P196.")),t.imports));
 }
 ok("first repaired authority",scope.targets[0].source_origin_commit==="3c708690d61553b4b37f4309fd30f759af3d3cd3"&&scope.targets[0].original_source_review.commit==="3c3b9255b7e6eacc59c3b6f526e437c3fcbe7a73");
 ok("139 plus2 files boundary",plan.provider_count_before===139&&plan.provider_count_after===141&&plan.source_object_files_before===278&&plan.source_object_files_added===4&&plan.source_object_files_after===282);
 ok("original139/17 member case",caseBody.original_old_module_count===139&&caseBody.selected_member_count===17&&caseBody.providers.length===2);
 const available=Object.fromEntries(base.providers.map(r=>[r.module,Object.fromEntries(["source","object"].map(k=>[k,{bytes:r[k].bytes,sha256:r[k].sha256}]))]));
 ok("139 exact historical object map",eq(caseBody.expected_old_objects,Object.fromEntries(Object.keys(caseBody.expected_old_objects).map(m=>[m,available[m].object]))));
 for(const r of caseBody.providers){for(const dep of r.imports)ok("accepted dependency "+r.module+" "+dep,eq(r.direct_dependency_pins[dep],available[dep]));available[r.module]={source:{bytes:r.source.bytes,sha256:r.source.sha256},object:{bytes:r.object.bytes,sha256:r.object.sha256}};}
 ok("six original receipts",caseBody.providers.reduce((n,r)=>n+Object.keys(r.saved_stage_records).length,0)===6);
 const rootAdmission=json("custody/ROOT_ADMISSION.json"),descriptor=json("custody/VERIFIED_ORIGINALS.json");
 ok("actual Root admission",rootAdmission.status==="PASS"&&rootAdmission.admission==="ACCEPTED_ORIGINAL_GIT_CUSTODY"&&rootAdmission.checks_failed===0&&rootAdmission.selected_available_provider_count===141&&rootAdmission.reproduction.returned==="PASSED_237_FAILED_0");
 ok("current descriptor equality",eq(rootAdmission.descriptor,plan.groups[0].descriptor_origin)&&eq(rootAdmission.carrier,descriptor.carrier)&&eq(descriptor.carrier,plan.groups[0].carrier));
 ok("complete new context139 remains exact",descriptor.historical_context_provider_count===139&&descriptor.original_stage_receipts===6&&descriptor.selected_member_count===17);
 ok("future original identity unresolved",json("PREPARATION_STATE.json").future_original_identity===null);
 ok("ready documentary plan agrees",json("RESTORATION_DELTA.json").current_plan_status===plan.status);
 ok("ready documentary provider count agrees",json("PREPARATION_STATE.json").scope.retained_ready===141);
 ok("ready source closure complete pair agrees",eq(json("SELECTED_SOURCE_CLOSURE.json").additional_import_only,union.providers.slice(139)));
 const controller=get("prepare_next_history_gate.py");let reversed=controller;for(const f of [...I.frames].reverse()){ok("controller frame "+f.label+" @"+f.at,reversed.slice(f.at,f.at+f.after.length)===f.after);reversed=reversed.slice(0,f.at)+f.before+reversed.slice(f.at+f.after.length);}ok("whole controller inverse",reversed===I.baselineController);
 ok("strict5290 stage",I.stage.bytes===5290&&I.stage.git_blob==="c42ff67d89c91817eccde743721f1a97c8fcdb7d");
 ok("23/28 and5/7 literal blocks",I.literalTop===23&&I.literalMethods===5);
 ok("recovery completed and ready guards retained",controller.includes("RECOVERY_INPUTS_READY=True")&&controller.includes('assert RECOVERY_INPUTS_READY is True')&&controller.includes('assert pair_plan["status"]=="VERIFIED_RECEIVED_MEMBERS"'));
 ok("278 intermediate /282 complete",controller.includes('restoration139={"status":"VERIFIED","provider_count":139,"source_object_files":278')&&controller.includes('assert len(old)==141 and len(old)*2==282'));
 for(const [name,pin] of Object.entries(I.inputPins)){const body=get(name),leaf=I.tree[name];ok("input "+name,body?eq(H(body),pin):leaf?.sha===pin.git_blob&&leaf?.size===pin.bytes);}
 ok("99 input pins",Object.keys(I.inputPins).length===99);
 for(const [role,row] of Object.entries(contract.roles)){const name=row.path.slice(I.prefix.length+1),body=get(name),leaf=I.tree[name];ok("role "+role,row.path.startsWith(I.prefix+"/")&&(body?eq(H(body),{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob}):leaf?.sha===row.git_blob&&leaf?.size===row.bytes));}
 ok("102 roles",Object.keys(contract.roles).length===102);
 for(const name of I.controlFiles)ok("control file "+name,!!get(name)||I.tree[name]?.type==="blob");
 for(const name of I.executableFiles)ok("executable file "+name,!!get(name)||I.tree[name]?.type==="blob");
 ok("132 control/123 executable unique paths",I.controlFiles.length===132&&I.executableFiles.length===123&&new Set(I.controlFiles).size===132&&new Set(I.executableFiles).size===123);
 ok("740/191/63 actual cache",cache.entries.length===740&&Object.keys(cache.original_api_commits).length===191&&cache.entries.filter(e=>e.content_kind!=="utf8").length===63);
 for(const e of cache.entries){const leaf=I.tree[e.cache_path.slice(I.prefix.length+1)];ok("cache "+e.original_commit+":"+e.original_path,leaf?.sha===e.expected.git_blob_sha1&&leaf?.size===e.expected.bytes);}
 const grafts=json("ORIGINAL_GIT_BINDINGS.json").grafts;ok("111 physical graft inventory",grafts.length===111);for(const g of grafts)ok("physical "+g.path,I.tree[g.path]?.sha===g.git_blob&&I.tree[g.path]?.size===g.bytes);
 ok("nine literal installer utilities",I.installerUtilities===9);
 ok("strict source helper single schema correction",get("source_review_contract.py").split("p196-next-six-source-review-schema-allowlist-v1").length===2&&H(get("source_review_contract.py").replace("p196-next-six-source-review-schema-allowlist-v1","p196-next-eight-source-review-schema-allowlist-v1")).git_blob==="482de105444f0e09ed2e40835e06b084eef76638");
 ok("helper/controller/allowlist schema equality",json("SOURCE_REVIEW_SCHEMA_ALLOWLIST.json").schema==="p196-next-six-source-review-schema-allowlist-v1"&&get("source_review_contract.py").includes('schemas["schema"] == "p196-next-six-source-review-schema-allowlist-v1"')&&controller.includes('"p196-next-six-source-review-schema-allowlist-v1"'));
 ok("member validator literal",H(get("validate_received_originals.py")).bytes===14690&&H(get("validate_received_originals.py")).git_blob==="a8167954ca8451bdab4cc1f75341918e0f822349");
 ok("current non-author contract",contract.excluded_runtime_author_agent==="/root/v1_minimal_review"&&contract.current_approval===false&&contract.new_module_count===6&&contract.new_endpoint_count===15&&contract.new_native_stages===18&&contract.old_module_count===141);
 ok("workflow current prefix",!get("research-serotine95-next-history.yml.txt").includes(I.baselinePrefix)&&get("research-serotine95-next-history.yml.txt").includes(I.prefix+"/restore_received_task51_high_family.py"));
 return{schema:"p196-next-six-low-high-return-author-checks-v1",status:checks.every(x=>x.pass)?"SOURCE_READY_CONTROLS_PENDING":"SOURCE_READY_CHECK_FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,native_processes:0,original_requests:0,parser_invocations:0,accepted_proof_replays:0,qualification:"Text/API/data checks only; actual141 custody is admitted. Current independent controls, fresh parser binding and Root freeze remain required. No native/controller/installer/parser process was invoked."};
}
module.exports={run};
