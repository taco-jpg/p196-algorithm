(function verifyLeading716Native02Core(I,B,H,G){
"use strict";
const checks=[]; const add=(id,ok,detail=null)=>checks.push({id,status:ok?"PASS":"FAIL",detail});
const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
const pin=(s)=>G.textPin(s),txt=p=>{const k=typeof p==="string"?p:p.git_blob;if(!B[k])throw Error("missing ordinary input "+k);return B[k].text;},js=p=>JSON.parse(txt(p));
const P=I.pins; for(const [role,p] of Object.entries(P))add("input:"+role,eq(pin(txt(p)),p),p);
const old=js(P.old_outer),cur=js(P.outer),inv=js(P.inverse),api=js(P.API),meta=js(P.metadata_inverse),runtime=js(P.runtime),sb=js(P.source_bindings),source=txt(P.source),sourceAPI=js(P.source_API),deps=js(P.source_dependencies),actual=js(P.admission),plan=js(P.source_plan),freeze=js(P.freeze),map=js(P.input_map),req=js(P.required101),staging=js(P.staging),pub=js(P.original_publication),graft=js(P.original_audit);
function at(x,ks){for(const k of ks){if(x===null||typeof x!=="object"||!Object.prototype.hasOwnProperty.call(x,k))return{exists:false};x=x[k];}return{exists:true,value:x};}
function put(x,ks,val,exists=true){if(!ks.length)return val;let o=x;for(const k of ks.slice(0,-1))o=o[k];if(exists)o[ks.at(-1)]=val;else delete o[ks.at(-1)];return x;}
function invertJSON(label,before,after,groups){
 let v=JSON.parse(before);for(let i=0;i<groups.length;i++){const g=groups[i],ks=Array.isArray(g.path)?g.path:g.path.split(".").filter(Boolean),old=at(v,ks);add(label+":pre:"+i,old.exists===(g.before_exists!==false)&&(!old.exists||eq(old.value,g.before)));v=put(v,ks,g.after,g.after_exists!==false);}
 add(label+":whole_forward",JSON.stringify(v,null,2)+"\n"===after);
 let r=JSON.parse(after);for(let i=groups.length-1;i>=0;i--){const g=groups[i],ks=Array.isArray(g.path)?g.path:g.path.split(".").filter(Boolean),newv=at(r,ks);add(label+":post:"+i,newv.exists===(g.after_exists!==false)&&(!newv.exists||eq(newv.value,g.after)));r=put(r,ks,g.before,g.before_exists!==false);}
 add(label+":whole_reverse",JSON.stringify(r,null,2)+"\n"===before);
}
invertJSON("outer",txt(P.old_outer),txt(P.outer),inv.outer_groups);
add("outer:31_groups",inv.outer_groups.length===31);
let w=txt(P.old_workflow);for(let i=0;i<inv.workflow_groups.length;i++){const g=inv.workflow_groups[i],offsets=[];for(let at=0;(at=w.indexOf(g.before,at))>=0;at+=g.before.length)offsets.push(at);add("workflow:before_pin:"+i,eq(pin(w),g.before_pin));add("workflow:offsets:"+i,eq(offsets,g.offsets_utf16)&&offsets.length===g.occurrences);w=w.split(g.before).join(g.after);add("workflow:after_pin:"+i,eq(pin(w),g.after_pin));}
add("workflow:whole_forward",w===txt(P.workflow));for(const g of [...inv.workflow_groups].reverse())w=w.split(g.after).join(g.before);add("workflow:whole_reverse",w===txt(P.old_workflow));add("workflow:3_groups_40_regions",inv.workflow_groups.length===3&&inv.workflow_groups.reduce((n,g)=>n+g.occurrences,0)===40);
for(const rec of meta.records){const d=rec.inverse;add("metadata:"+rec.role+":before_pin",eq(pin(txt(d.before)),d.before));add("metadata:"+rec.role+":after_pin",eq(pin(txt(d.after)),d.after));invertJSON("metadata:"+rec.role,txt(d.before),txt(d.after),d.groups);}
add("metadata:five_units",eq(meta.records.map(x=>x.role),["config","API","runtime","source_bindings","contract"]));
function defs(s){const mm=[...s.matchAll(/^def ([A-Za-z_][A-Za-z_0-9]*)\([^\n]*?\)(?:[ \t]*->[^\n:]+)?[ \t]*:/gm)];return mm.map((m,i)=>({name:m[1],start_utf16:m.index,end_utf16:i+1<mm.length?mm[i+1].index:s.length,header_end_utf16:m.index+m[0].length,header:m[0],text:s.slice(m.index,i+1<mm.length?mm[i+1].index:s.length)}));}
let total=0;for(const f of api.function_files){const b=txt(f.before),a=txt(f.after),bd=defs(b),ad=defs(a);add("functions:"+f.role+":full_file",b===a&&f.whole_file_unchanged);add("functions:"+f.role+":complete_count",bd.length===f.declaration_count&&ad.length===bd.length);total+=ad.length;const rows=api.functions.filter(x=>x.role===f.role);add("functions:"+f.role+":all_names",eq(rows.map(x=>x.name),ad.map(x=>x.name)));for(let i=0;i<rows.length;i++){const r=rows[i];for(const side of ["before","after"]){const parsed=(side==="before"?bd:ad)[i],span=r[side];add("function:"+f.role+":"+r.name+":"+side+":span",eq({...parsed,pin:pin(parsed.text)},span));add("function:"+f.role+":"+r.name+":"+side+":contained",span.start_utf16<span.header_end_utf16&&span.header_end_utf16<=span.end_utf16);}add("function:"+f.role+":"+r.name+":unchanged",r.before.text===r.after.text&&r.before.header===r.after.header&&r.whole_body_unchanged&&r.header_unchanged);}}
add("functions:65_exact",total===65&&api.function_count===65&&api.unchanged_function_count===65&&api.all_headers_unchanged);
for(const k of ["accepted_input","intake_transport","limits","runtime_artifact","resources","output","proof_gate"])add("unchanged_outer:"+k,eq(old[k],cur[k]));
add("target:singleton",eq(cur.proof.target_order,["P196.NeutralNineCap.EightBulkSevenSixteenSecondCover"])&&eq(cur.proof.endpoint_counts,[2])&&cur.proof.target_count===1&&cur.proof.endpoint_count===2);
add("target:plan_same",eq(plan.target_order,cur.proof.target_order)&&eq(Object.keys(plan.modules),plan.target_order));
add("target:source_plan_pin",cur.proof.plan_sha256===P.source_plan.sha256&&cur.proof.plan_bytes===P.source_plan.bytes);
const target=plan.modules[plan.target_order[0]];
add("target:source_bytes",target.sha256===P.source.sha256&&target.bytes===P.source.bytes&&eq(sb.source,P.source)&&sb.source_text===source);
const imports=[...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
add("target:imports_exact",eq(imports,target.imports)&&eq(imports,sb.source_direct_imports)&&eq(imports,deps.direct_imports));
add("target:options_exact",eq([...source.matchAll(/^set_option .*$/gm)].map(m=>m[0]),target.options)&&eq(sb.source_options,target.options));
add("target:endpoints_exact",eq(target.endpoints,sb.endpoints)&&target.endpoints.length===2);
add("target:API_embedded",eq(api.source,sb));
add("target:API_declarations",eq(sb.source_declarations,sourceAPI.declarations)&&eq(sb.public_types,sourceAPI.public_types));
for(const d of sourceAPI.declarations){add("source_decl:"+d.name+":header",source.slice(d.start_utf16,d.type_end_utf16)===d.header&&eq(pin(d.header),d.header_pin));add("source_decl:"+d.name+":full",source.slice(d.start_utf16,d.end_utf16)===d.definition&&eq(pin(d.definition),d.definition_pin));}
add("source_review:reused_exact",eq(actual.source,P.source)&&eq(actual.source_genuine,P.source_genuine)&&eq(sb.source_genuine,P.source_genuine)&&/UNCOMPILED/.test(js(P.source_genuine).status));
add("freeze:exact",eq(sb.actual_freeze,freeze)&&eq(actual.actual_plan,P.source_plan)&&eq(actual.actual_freeze,P.freeze));
add("freeze:LOCAL_tuple",freeze.source_commit===cur.proof.source_commit&&freeze.source_tree===cur.proof.source_tree&&eq(actual.local_source.source_commit||actual.local_source.commit,cur.proof.source_commit)&&eq(actual.local_source.source_tree||actual.local_source.tree,cur.proof.source_tree));
add("freeze:bundle",freeze.bundle.sha256===cur.proof.source_bundle.sha256&&freeze.bundle.bytes===cur.proof.source_bundle.bytes&&freeze.source_input_plan_sha256===P.source_plan.sha256&&freeze.source_plan.path===cur.proof.plan_path);
add("freeze:uncompiled",freeze.all_new_targets_uncompiled&&freeze.compiler_invocations===0&&freeze.checker_invocations===0&&freeze.new_acceptance_claimed===false);
add("input:623",Object.keys(map).length===623&&cur.accepted_input.pairs===623&&eq(plan.native_input,cur.accepted_input)&&eq(freeze.actual_input,cur.accepted_input));
add("input:exact_identities",cur.accepted_input.modules_sha256===P.input_map.sha256&&cur.accepted_input.intake_receipt_sha256===P.input_receipt.sha256&&cur.accepted_input.source_plan_sha256===P.input_plan.sha256);
add("input:101",Object.keys(req.records).length===101&&Object.keys(deps.records).length===101&&Object.keys(sb.required_records).length===101&&Object.keys(staging.accepted_dependency_bindings).length===101);
const names=Object.keys(req.records).sort();add("input:name_sets",eq(Object.keys(deps.records).sort(),names)&&eq(Object.keys(sb.required_records).sort(),names));
for(const n of names){add("required_record:"+n,eq(req.records[n],map[n])&&eq(deps.records[n],map[n])&&eq(sb.required_records[n],map[n])&&eq(staging.accepted_dependency_bindings[n],map[n]));}
const visited=new Set,active=new Set,order=[];let cycle=false;function dfs(n){if(visited.has(n))return;if(active.has(n)){cycle=true;return;}active.add(n);for(const d of map[n]?.imports||[])if(d.startsWith("P196."))dfs(d);active.delete(n);visited.add(n);order.push(n);}for(const n of imports)dfs(n);
add("dependency:exact_DFS_closure",!cycle&&eq([...visited].sort(),names));add("dependency:record_order_set",eq([...deps.dependency_before_consumer_order].sort(),names));
const pos=Object.fromEntries(deps.dependency_before_consumer_order.map((n,i)=>[n,i]));for(const n of names)for(const d of map[n].imports.filter(x=>x.startsWith("P196.")))add("dependency:edge:"+d+"->"+n,Number.isInteger(pos[d])&&pos[d]<pos[n]);
add("input:no_reproof",plan.source_restoration_policy.no_accepted_pair_recompiled_or_replayed&&plan.source_restoration_policy.accepted_Crop_never_target&&plan.source_restoration_policy.reused_input_pairs===623&&plan.target_counts.restoration_modules===0);
add("input:runtime_limits",eq(plan.limits,{cpu_affinity_count:1,threads:1,address_space_bytes:8589934592,proof_action_cpu_seconds:1200,proof_action_wall_seconds:1210,native_attempt_is_fresh:true}));
for(const [k,sha] of [["runner_sha256","12a5326f29ee58194a72b9a645ca30c71a52eb0be90715d247b8e8db3ce41664"],["intake_sha256","54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26"],["utility_sha256","3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"]])add("plan:unchanged_"+k,plan[k]===sha);
const paths=runtime.paths,byPath=Object.fromEntries(paths.map(x=>[x.path,x]));
add("runtime:87_unique",paths.length===87&&new Set(paths.map(x=>x.path)).size===87);
const wf=txt(P.workflow),sparse=wf.split("sparse-checkout: |\n")[1].split("\n\n")[0].split("\n").map(x=>x.trim().replace(/^\//,"")).filter(Boolean);
add("runtime:sparse_exact",eq([...sparse].sort(),paths.map(x=>x.path).sort()));
for(const [role,d] of Object.entries({wrapper:cur.wrapper,...cur.helpers})){const r=byPath[d.path];add("helper:"+role+":checkout",!!r&&!r.opaque&&r.pin.sha256===d.sha256&&r.pin.bytes===d.bytes);if(r)add("helper:"+role+":full_bytes",eq(pin(txt(r.pin)),r.pin));}
for(const k of ["parts_manifest","delta_parts_manifest","original_delta_pack_receipt","inventory"]){const d=cur.intake_transport[k],r=byPath[d.path];add("transport:"+k,!!r&&!r.opaque&&r.pin.bytes===d.bytes&&r.pin.sha256===d.sha256);}
const originalByPath=Object.fromEntries(pub.files.map(x=>[x.path,x]));
for(const a of cur.scope.runtime_source_materialization.aliases){const f=originalByPath[a.origin_path],r=byPath[a.path];add("outer_alias:"+a.path,!!f&&f.git_blob_sha===a.pin.git_blob&&f.sha256===a.pin.sha256&&f.bytes===a.pin.bytes&&!!r&&eq(r.pin,a.pin));}
for(const a of paths.filter(x=>x.origin_path)){const f=originalByPath[a.origin_path];add("runtime_origin:"+a.path,!!f&&f.git_blob_sha===a.pin.git_blob&&f.sha256===a.pin.sha256&&f.bytes===a.pin.bytes,{path:a.origin_path,pin:a.pin});}
add("graft:393",graft.file_count===393&&graft.canonical_nodes===35&&graft.recursive.truncated===false&&graft.recursive.sha==="e272e1d7a28b72225b9440d07266b8b5e328c7d5");
const files=graft.recursive.tree.filter(x=>x.type==="blob");add("graft:publication_complete",files.length===393&&pub.files.length===393&&files.every(x=>{const y=originalByPath[graft.prefix+"/"+x.path];return y&&y.git_blob_sha===x.sha&&y.bytes===x.size;}));
for(const f of js(P.changed).files){const o=originalByPath[graft.prefix+"/original_output/freeze/changed_files/"+f.path];add("changed_original:"+f.path,!!o&&o.sha256===f.sha256&&o.bytes===f.bytes);}
add("original:custody",sb.original_collection.producer.ownlog==="UNREQUESTED_UNNECESSARY"&&sb.original_collection.collector.ownlog==="CONSUMED_FOREVER"&&sb.original_collection.artifacts.length===2&&sb.original_collection.artifacts.every(x=>x.disposition==="CONSUMED_FOREVER"));
add("baseline:executed_failure_preserved",cur.scope.inherited_executed_baseline.commit==="31f4cdb944d73af0bb29b4f591ee3da1becff8f6"&&cur.scope.inherited_executed_baseline.conclusion==="failure"&&cur.scope.inherited_executed_baseline.failure_stage==="strict-build-0"&&cur.scope.inherited_executed_baseline.restore_succeeded===true);
add("workflow:attempt_and_permissions",wf.includes("assert os.environ['GITHUB_RUN_ATTEMPT']=='1'")&&wf.includes("contents: read")&&wf.includes("actions: read")&&!wf.includes("contents: write")&&wf.includes("persist-credentials: false"));
const gate=txt(P.gate),utility=txt(P.utility);add("gate:axiom_only_type_qualification",gate.includes("util.run_targets(config, out, payload, compiler, checker")&&utility.includes("audit.write_text('import ' + name")&&utility.includes("'#print axioms ' + e")&&!utility.includes("#check")&&api.type_audit_qualification.includes("#print axioms only"));
add("workflow:strict_terminal",["test \"$GATE_OUTCOME\" = success","test \"$PACKAGE_OUTCOME\" = success","test \"$ARCHIVE_OUTCOME\" = success","test \"$RECEIPT_OUTCOME\" = success"].every(x=>wf.includes(x)));
add("workflow:preserve_failure",wf.includes("if: always() && steps.restore.outcome == 'success'")&&wf.includes("history/**")&&wf.includes("result_packet/**")&&wf.includes("ORIGINAL_GATE_OUTCOME"));
const bad=checks.filter(x=>x.status==="FAIL");return{schema:"p196.e8-leading716-native02-independent-core-checks.v1",status:bad.length?"ISSUES_IDENTIFIED":"PASS",checks,pass:checks.length-bad.length,fail:bad.length,failures:bad,scope:"Pure ordinary-text and metadata verification only. No compiler, native runtime, original, opaque body, LOCAL remote object or ref action.",source_compiled:false,native_result:null};
})