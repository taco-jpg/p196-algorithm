function checkObservationGateIntegration(B,H){
 const checks=[],negatives=[];const canonical=v=>Array.isArray(v)?v.map(canonical):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const ok=(x,name)=>{if(!x)throw Error(name);checks.push({name,passed:true});};
 const block=(t,n)=>{const a=t.split("\n"),s=a.findIndex(l=>new RegExp("^def "+n+"\\(").test(l));if(s<0)throw Error(n);let e=s+1;while(e<a.length&&(!/^\S/.test(a[e])||/^#/.test(a[e])))e++;return a.slice(s,e).join("\n")+"\n";};
 const jc=(t,n)=>{const p=t.indexOf(n+" = json.loads(");if(p<0)throw Error(n);const z=t.slice(p+(n+" = json.loads(").length);if(z.startsWith("r'''"))return JSON.parse(z.slice(4,z.indexOf("'''",4)));const l=z.split("\n")[0];return JSON.parse(JSON.parse(l.slice(0,l.lastIndexOf(")"))));};
 const one=(t,n)=>t.split("\n").filter(l=>new RegExp("^"+n+"\\s*=").test(l));
 const {files:F}=B,c=F.controller.text,old=F.old_controller.text,mixed=F.mixed14_controller.text,r=F.renderer.text;
 const m=JSON.parse(F.manifest.text),cat=JSON.parse(F.current_catalog.text),p=JSON.parse(F.current_policy.text),providers=JSON.parse(F.old_providers.text),budget=JSON.parse(F.budget.text);
 const ns=B.namespace,src=cat.sources.map(t=>t.source_identity.git_blob);
 for(const [name,file]of Object.entries(F))ok(eq(H(file.text),file.identity),"complete input text identity: "+name);
 const d=JSON.parse(F.controller_delta.text),rd=JSON.parse(F.renderer_delta.text);
 function applyDelta(base,cur,delta,label){let t=base;for(const [i,s]of delta.spans.entries()){ok(t.split(s.before).length===2,label+" forward unique "+i);t=t.replace(s.before,s.after);}ok(t===cur,label+" exact forward");for(const [i,s]of [...delta.spans].reverse().entries()){ok(t.split(s.after).length===2,label+" inverse unique "+i);t=t.replace(s.after,s.before);}ok(t===base,label+" exact inverse");}
 applyDelta(old,c,d,"controller");applyDelta(F.mixed14_renderer.text,r,rd,"renderer");
 ok(d.spans.length===22&&rd.spans.length===19,"bounded 22/19 exact spans");
 ok(eq(d.basis,F.old_controller.identity)&&eq(d.current,F.controller.identity),"controller delta whole identities");
 const names=[...c.matchAll(/^def (\w+)\(/gm)].map(v=>v[1]),oldNames=[...old.matchAll(/^def (\w+)\(/gm)].map(v=>v[1]);
 ok(new Set(names).size===names.length&&names.length===76&&oldNames.length===70,"complete 70 to76 function inventory");
 for(const item of d.functions){const now=block(c,item.name),before=oldNames.includes(item.name)?block(old,item.name):null;
  const status=before===null?"ADDED":before===now?"LITERAL":"ADAPTED";
  ok(status===item.status&&eq(H(now),item.current)&&(before===null?item.prior===null:eq(H(before),item.prior)),"whole function delta: "+item.name);
 }
 ok(eq(["LITERAL","ADAPTED","ADDED"].map(s=>d.functions.filter(v=>v.status===s).length),[60,10,6]),"60 literal10 adapted6 added");
 const process=["current_entry_path","read_original_zero_entry_authority","assert_continuation_paths_absent","revalidate_continuation_before_process"];
 for(const n of process.concat(["configure_deadline","root_binding_expected","read_root_binding","reserve_original","check_target"]))ok(block(c,n)===block(mixed,n),"accepted mixed implementation literal: "+n);
 for(const n of ["run_process","direct_dependency_plan","resolve_direct_dependencies","hydrate_providers","await_root_bindings","build_imported_audit","validate_legacy_copy_catalog","validate_literal_core_original_pass","validate_literal_core_physical_copy","validate_causal_support_original_pass","validate_causal_support_physical_copy","validate_fixed_geometry_original_pass","validate_fixed_geometry_physical_copy","network_allowed","observe_http_failure","require_entry_budget","read_only_diagnostic_preflight"])ok(block(c,n)===block(old,n),"original current9 implementation literal: "+n);
 ok(c.includes(F.helper.text)&&block(c,"validate_observation_original_evidence")+block(c,"validate_zero_entry_evidence")===F.helper.text,"two exact original-record helper bodies inserted");
 const snippets=F.helper.text+process.map(n=>block(c,n)).join("");
 const stripped=snippets.replace(/"""[\s\S]*?"""|'''[\s\S]*?'''|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|#[^\n]*/g,"");
 const globals=[...new Set(stripped.match(/\b[A-Z][A-Z0-9_]*\b/g)||[])].sort();
 for(const n of globals)ok(one(c,n).length===1,"exact assembled assignment for referenced global: "+n);
 ok(one(c,"CONTINUATION_PREFIX")[0]==="CONTINUATION_PREFIX = CONTINUATION_ENTRY_PREFIX","continuation prefix alias assigned");
 ok(eq(jc(c,"ZERO_ENTRY_POLICY"),p)&&eq(jc(c,"ZERO_ENTRY_POLICY_PIN"),F.current_policy.identity)&&eq(m.zero_entry_continuation_policy,p)&&eq(m.zero_entry_continuation_policy_identity,F.current_policy.identity),"both literal policy copies and identity");
 ok(eq(jc(c,"OBSERVATION_SOURCE_REVIEW"),m.review_evidence.source_review)&&eq(jc(c,"OBSERVATION_REPAIR_PEER_PIN"),m.review_evidence.source_review.peer),"exact closed repaired-source review");
 ok(one(c,"OWNER_ANCHOR")[0]==="OWNER_ANCHOR = 8302706624"&&m.owner_anchor===8302706624&&r.includes("m.owner_anchor===8302706624"),"new live owner in controller manifest renderer");
 ok(p.original_owner_anchor===8297535583&&JSON.parse(F.old_manifest.text).owner_anchor===8297535583,"historical original owner literal");
 ok(block(c,"validate_causal_support_original_pass").includes("8297535583")&&block(c,"validate_fixed_geometry_original_pass").includes('old_m["owner_anchor"]'),"accepted copied-original historical owners remain original");
 ok(eq(m.provider_catalog,F.old_providers.identity)&&providers.count===9&&providers.required_union===9&&providers.unused_providers===0&&providers.accepted_pairs.length===6&&providers.compiled_proof_providers.length===3&&providers.donors.length===0,"literal exact9 copied context");
 ok(block(c,"hydrate_providers").includes("len(PROVIDER_PINS) != 9 or len(INITIAL_PROVIDER_MODULES) != 9")&&block(c,"await_root_bindings").includes("len(INITIAL_PROVIDER_MODULES) != 9"),"both actual hydration and await9 count predicates");
 const pf=block(c,"preflight");
 ok(pf.includes("len(TARGETS) != 3 or len(TARGET_SPECS) != 3")&&cat.sources.length===3&&cat.copied_context_count===9,"actual source loop3 and copied9");
 ok(eq(jc(c,"TARGET_SPECS").map(x=>x.source.git_blob),src)&&eq(src,["6d13a73be614cf3edd6ef862d1c8379c0527b54a","32b4f270552a366c57055b65675080e4ad76c0b0","8d7552866eaf171de04592c8b3e883107464f2cd"]),"exact fresh and held source sequence");
 ok(eq(cat.audit_vector,[0,0,0])&&eq(cat.imported_full_type_vector,[44,72,1]),"zero axiom vector and full typed117");
 ok(eq(cat.selected_target_dependencies.map(e=>[e.consumer_index,e.provider_index]),[[2,1],[3,2]]),"two exact same-run edges");
 const copied=providers.accepted_pairs.concat(providers.compiled_proof_providers).map(x=>x.source.git_blob);
 ok(src.every(x=>!copied.includes(x))&&!src.includes("6d48a2c32e3fca26f18065421a6642776f998c3f")&&one(c,"EXCLUDED_PRIOR_SOURCES")[0].includes("6d48a2c32e3fca26f18065421a6642776f998c3f"),"no accepted source replay and failed original excluded");
 ok(p.maximum_continuation_claims_per_source===1&&p.maximum_total_compiler_entries_per_source===1&&p.recursive_continuation===false&&p.old_global_file_overwrites===false&&eq(p.continued_target_indices,[2,3])&&eq(p.fresh_target_indices,[1]),"one original first continuation per exact held source");
 ok(p.source_contracts[0].original_direct_parent_status==="COMPILE_OR_INLINE_AUDIT_REJECTED"&&p.source_contracts[1].original_direct_parent_status==="UNENTERED_BLOCKED"&&p.source_contracts[1].current_parent_is_continued===true,"truthful immediate parent statuses and continued Part02");
 ok(pf.indexOf("validate_zero_entry_evidence()")<pf.indexOf("assert_continuation_paths_absent()")&&pf.indexOf("assert_continuation_paths_absent()")<pf.indexOf("configure_deadline()"),"original evidence then exact absent current paths before setup/probe");
 const main=block(c,"main");
 ok(main.indexOf("preflight()")<main.indexOf("audit_bridge_probe(")&&main.indexOf("hydrate_providers(")<main.indexOf("await_root_bindings("),"actual main ordering");
 ok(block(c,"reserve_original").indexOf("resolve_direct_dependencies(target)")<block(c,"reserve_original").indexOf('open("xb")'),"same-run dependency resolution before exclusive local intent");
 const target=block(c,"check_target"),guard=block(c,"revalidate_continuation_before_process");
 for(const [label,stage]of [["compile","compile"],["official-checker","official_checker"],["imported-audit","imported_audit"]])ok(target.indexOf('revalidate_continuation_before_process(target, record, name + "-'+label+'", "'+stage+'")')<target.indexOf('run_process(name + "-'+label+'"')&&target.includes('revalidate_continuation_before_process(target, record, name + "-'+label+'", "'+stage+'")'),"continued authority guard before "+stage+" process");
 const resolver=block(c,"resolve_direct_dependencies");
 for(const literal of ['record.get("status") != PASS','record.get("verification_status") != PASS','record.get("transport_status") != "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED"','record.get("compile_preserved_before_checker") is not True','set(record["stages"]) != {"compile", "official_checker", "imported_axiom_audit"}'])ok(resolver.includes(literal),"same-run full-gate prerequisite: "+literal);
 ok(resolver.includes('for key in ("compile_carrier", "final_carrier"):')&&resolver.includes('carrier["run"] != RUN or carrier["head"] != HEAD'),"both actual same-run artifacts required");
 ok(guard.includes('resolve_direct_dependencies(target)')&&guard.includes('entry["resolved_project_providers_before_entry"]')&&guard.includes('ZERO_ENTRY_POLICY["per_native_guard_metadata_seconds"]'),"per-process resolved objects and finite authority revalidation");
 const api=block(c,"api"),paths=src.slice(1).map(x=>"/contents/"+p.continuation_entry_prefix+"/"+x+".json?ref=main");
 ok(paths.every((x,i)=>api.includes('or path == "/contents/" + CONTINUATION_ENTRY_PREFIX + "/'+src[i+1]+'.json?ref=main"'))&&api.split('or path == "/contents/" + CONTINUATION_ENTRY_PREFIX').length===3,"only two exact continuation route literals");
 const rootpath=p.global_entry_prefix,owner=String(m.owner_anchor),run="777777777777";
 function allowed(path,method="GET",payload=null){if(method!=="GET"||payload!==null)return false;return /^\/git\/blobs\/[0-9a-f]{40}$/.test(path)||/^\/commits\/[0-9a-f]{40}$/.test(path)||src.some(s=>path==="/contents/"+rootpath+"/"+s+".json?ref=main")||paths.includes(path)||path==="/issues/comments/"+owner||path==="/actions/runs/"+run||path==="/actions/runs/"+run+"/attempts/1/jobs?per_page=100"||/^\/actions\/artifacts\/[0-9]+$/.test(path);}
 for(const x of paths)ok(allowed(x),"actual exact route accepted: "+x);
 const denied=[paths[0].replace("?ref=main",""),paths[0].replace("ref=main","ref=dev"),paths[0].replace("ref=main","ref=main&x=1"),paths[0].replace("/32b4","/032b4"),"/contents/"+p.continuation_entry_prefix+"/"+src[0]+".json?ref=main","/contents/"+p.continuation_entry_prefix+"/6d48a2c32e3fca26f18065421a6642776f998c3f.json?ref=main",paths[1]+"/","/issues/comments/8297535583","/actions/runs/"+p.original_run_id+"/logs","/actions/artifacts/123/zip","/commits?path=x","/contents/"+rootpath+"/6d48a2c32e3fca26f18065421a6642776f998c3f.json?ref=main"];
 for(const [i,x]of denied.entries()){if(allowed(x))throw Error("route negative "+i);negatives.push({name:"finite exact route rejects near-path "+i,rejected:true});}
 for(const method of ["POST","PUT","PATCH","DELETE"]){if(allowed(paths[0],method))throw Error(method);negatives.push({name:"mutation method "+method,rejected:true});}
 for(const payload of [{},[],false,""]){if(allowed(paths[0],"GET",payload))throw Error("payload");negatives.push({name:"GET with payload "+JSON.stringify(payload),rejected:true});}
 ok(api.includes('if method != "GET" or payload is not None:')&&api.includes("API_REQUESTS >= 750")&&api.includes("response.read(8 * 1024 * 1024 + 1)"),"actual API method request response bounds literal");
 ok(block(c,"upload_package").includes('name = "'+ns+'-" + RUN + "-" + label')&&r.includes('artifact.name==="'+ns+'-"+String(run.id)+"-"+suffix'),"uploader and typed pre-entry artifact exact namespace");
 ok(F.workflow.text.includes(ns+"/ACTIVATE.json")&&F.workflow.text.includes("name: "+ns+"-$"+"{{ github.run_id }}-$"+"{{ github.run_attempt }}-fallback")&&F.workflow.text.includes('("'+ns+'-" + os.environ["GITHUB_RUN_ID"])'),"workflow activate/fallback/local-root namespace");
 ok(F.workflow.text.includes("cancel-in-progress: false")&&F.workflow.text.includes("persist-credentials: false")&&F.workflow.text.includes("timeout-minutes: 360")&&F.workflow.text.includes("overwrite: false"),"literal finite inert workflow policies");
 ok(m.prefix==="research/checkpoints/"+ns&&m.workflow_path===".github/workflows/"+ns+".yml"&&m.claim_marker===B.claim_marker,"manifest live namespace joins");
 for(const [field,key]of [["controller_identity","controller"],["launcher_identity","launcher"],["action_identity","action"],["workflow_identity","workflow"],["source_catalog","current_catalog"],["provider_catalog","old_providers"]])ok(eq(m[field],F[key].identity),"manifest identity: "+field);
 ok(eq(m.root_binding_details.typed_renderer,F.renderer.identity)&&eq(m.execution_budget.model,F.budget.identity),"manifest renderer/budget identity");
 ok(eq(budget.controller,F.controller.identity)&&budget.source_count===3&&budget.copy_count===9,"budget controller/source/provider join");
 const imm=budget.immutable_GETs,mt=budget.actual_run_metadata_GETs,wait=budget.binding_wait_GETs,ent=budget.entered_target_GETs,pathsBudget=budget.current_path_preflight_GETs,gs=budget.continuation_stage_revalidation_GETs,art=budget.artifacts;
 ok(imm.total===51&&imm.saved_original_continuation_evidence_new_GETs===11&&p.runtime_evidence_names.length===12,"eleven new cached original evidence GETs");
 ok(gs.total===2*3*4&&pathsBudget.total===2+3&&ent.maximum_total===3*3+2,"actual extra held-path and process guard GET arithmetic");
 ok(imm.total+mt.total+wait.normal_total+ent.maximum_total+pathsBudget.total+gs.total+art.normal_metadata_GETs===111&&budget.normal_all_PASS_GETs===111,"normal111 exact GET arithmetic");
 ok(imm.total+mt.total+wait.maximum_total+ent.maximum_total+pathsBudget.total+gs.total+art.maximum_metadata_GETs===205&&budget.conservative_all_entered_GETs===205,"conservative205 exact GET arithmetic");
 ok(1+1+3*2+1===art.controller_maximum&&art.controller_maximum===9&&art.total_maximum===10&&art.fallback===1,"9controller plus1fallback under15plus1");
 ok(eq(m.limits,{per_process_seconds:1200,address_space_bytes:8589934592,threads:1})&&m.cohort_budget_seconds===19800&&m.job_timeout_seconds===21600&&m.maximum_artifacts===16,"unchanged actual resource caps");
 const upload=600+110,reserve=3*1200+2*upload+120+120+3*120,final=upload+300;
 ok(reserve===5620&&final===1010&&19800-reserve-final===13170&&m.execution_budget.maximum_target_reserve_seconds===reserve&&m.execution_budget.entry_cutoff_after_actual_job_start===13170,"actual configure_deadline arithmetic13170");
 ok(p.per_native_guard_metadata_seconds===60&&budget.continuation_guard_deadlines.actual_per_native_metadata_seconds===60&&budget.continuation_guard_deadlines.reserved_per_native_metadata_seconds===120,"actual60 distinct from reserved120");
 ok(budget.maximum_project_processes===9&&budget.probe_processes===2&&budget.outcome_masks.length===8&&budget.stage_patterns.length===64&&budget.cutoff_prefixes.length===4,"all bounded stage/outcome/cutoff alternatives retained");
 ok(m.status==="PREPARED_INERT_REQUIRES_DISTINCT_ROOT_CONTROL_REVIEW"&&m.preparation.native_processes===0&&m.preparation.source_entry_claims===0&&m.preparation.ref_mutations===0&&m.preparation.Python_fixture_execution==="UNEXECUTED","honest inert/pre-native status");
 return{schema:"ENV_OBSERVATION_CURRENT9_INTEGRATION_REPRODUCTION_V1",qualification:"Exact text reconstruction and concrete JavaScript predicate translation only. No Python/native execution, endpoints, archive/payload acquisition, claims or refs.",check_count:checks.length,checks,negative_count:negatives.length,negatives,referenced_new_helper_globals:globals,function_inventory:{literal:60,adapted:10,added:6},controller_spans:22,renderer_spans:19};
}