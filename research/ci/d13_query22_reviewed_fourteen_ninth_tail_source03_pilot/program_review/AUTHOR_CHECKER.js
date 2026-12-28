function reviewPilotPrograms(input,hash,gitHash){
const checks=[];function check(name,ok,detail){checks.push({name,ok:!!ok,...(detail===undefined?{}:{detail})});}
const P=input.programs,C=input.config,B=input.baseline_config,T=input.targets,order=Object.keys(T);
function fn(s,name){const a=s.indexOf("def "+name+"(");if(a<0)throw Error("Missing function "+name);const z=s.slice(a+1).search(/^def /m);return s.slice(a,z<0?s.length:a+1+z);}
function jsonConst(s,name){const a=s.indexOf(name+" = {");if(a<0)throw Error("Missing map "+name);const b=s.indexOf("\n}\n",a)+2;return JSON.parse(s.slice(a+name.length+3,b));}
for(const [role,v] of Object.entries(P)){
 const b=v.baseline.text,n=v.current.text,d=v.delta.body;
 check(role+"_baseline_identity",hash(b).sha256===v.baseline.pin.sha256&&hash(b).bytes===v.baseline.pin.bytes&&gitHash(b)===v.baseline.pin.blob);
 check(role+"_current_identity",hash(n).sha256===v.current.pin.sha256&&hash(n).bytes===v.current.pin.bytes&&gitHash(n)===v.current.pin.blob);
 let f=b;for(const e of d.edits){if(f.slice(e.index,e.index+e.old.length)!==e.old)throw Error(role+" forward region");f=f.slice(0,e.index)+e.new+f.slice(e.index+e.old.length);}
 let r=n;for(const e of [...d.edits].reverse()){if(r.slice(e.index,e.index+e.new.length)!==e.new)throw Error(role+" inverse region");r=r.slice(0,e.index)+e.old+r.slice(e.index+e.new.length);}
 check(role+"_whole_forward_inverse",f===n&&r===b,{regions:d.edits.length});
 check(role+"_fresh_identity_boundary",!n.includes(B.package)&&!n.includes(B.guard)&&!n.includes(B.branch)&&!n.includes(B.output_prefix));
}
check("one_target_three_endpoints",order.length===1&&T[order[0]].endpoints.length===3);
check("actual_source_identity",hash(input.source_text).sha256===T[order[0]].source_sha256&&hash(input.source_text).bytes===T[order[0]].source_bytes);
const sourceEndpoints=[...input.source_text.matchAll(/^#print axioms ([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
const auditEndpoints=[...input.audit_text.matchAll(/^#print axioms ([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
check("actual_source_and_imported_audit_three",JSON.stringify(sourceEndpoints)===JSON.stringify(auditEndpoints)&&JSON.stringify(sourceEndpoints)===JSON.stringify(T[order[0]].endpoints));
check("actual_import",input.source_text.startsWith("import "+T[order[0]].imports[0]+"\n")&&input.audit_text.startsWith("import "+order[0]+"\n"));
const maps={TARGET_SOURCE_PINS:Object.fromEntries(order.map(n=>[n,T[n].source_sha256])),TARGET_ENDPOINTS:Object.fromEntries(order.map(n=>[n,T[n].endpoints])),TARGET_AUDIT_NAMESPACES:Object.fromEntries(order.map(n=>[n,T[n].audit_namespace])),LANE_TARGETS:{chain:order}};
for(const [name,v] of Object.entries(maps))check(name+"_exact",JSON.stringify(jsonConst(P.gate.current.text,name))===JSON.stringify(v));
for(const name of ["sha","utc","atomic","query","imports","run","audit_axioms","download_pinned_artifact","verify_input_files","run_targets","validate_plan"])check("gate_"+name+"_literal",fn(P.gate.baseline.text,name)===fn(P.gate.current.text,name));
check("gate_main_only_output_identity",fn(P.gate.baseline.text,"main").split(B.output_prefix).join(C.output_prefix)===fn(P.gate.current.text,"main"));
for(const role of ["selected_hosted_helper","selected_adjacent_helper"])check(role+"_entire_original_validator_literal",fn(P[role].baseline.text,"validate_and_copy_original")===fn(P[role].current.text,"validate_and_copy_original"));
for(const name of ["new_target","hash_file","guarded"])check("publication_"+name+"_literal",fn(P.publication_helper.baseline.text,name)===fn(P.publication_helper.current.text,name));
check("wrapper_safe_literal",fn(P.wrapper.baseline.text,"safe")===fn(P.wrapper.current.text,"safe"));
check("wrapper_consumer_only_stage_count_comment",fn(P.wrapper.baseline.text,"restore").replace("len(expected_files) == 1054","len(expected_files) == 1021").replace("Stage only the34 reviewed suffix sources","Stage only the one reviewed pilot source")===fn(P.wrapper.current.text,"restore"));
check("full_accepted_file_map_preserved",Object.keys(input.accepted_files).length===1020&&Object.entries(input.accepted_files).every(([k,v])=>JSON.stringify(input.staged_files[k])===JSON.stringify(v)));
check("one_disjoint_new_source_map",Object.keys(input.staged_files).length===1021&&!input.accepted_files[T[order[0]].source]&&JSON.stringify(input.staged_files[T[order[0]].source])===JSON.stringify({sha256:T[order[0]].source_sha256,bytes:T[order[0]].source_bytes}));
check("current_wrapper_staged_count",P.wrapper.current.text.includes("len(expected_files) == 1021")&&!P.wrapper.current.text.includes("len(expected_files) == 1054"));
for(const role of ["gate","wrapper","report"])check(role+"_actual_publication_helper_hash",P[role].current.text.includes(P.publication_helper.current.pin.sha256)&&!P[role].current.text.includes(P.publication_helper.baseline.pin.sha256));
check("wrapper_actual_dual_hash",P.wrapper.current.text.includes(P.selected_hosted_helper.current.pin.sha256));
check("wrapper_actual_adjacent_hash",P.wrapper.current.text.includes(P.selected_adjacent_helper.current.pin.sha256));
const orderHash=hash(JSON.stringify(order)).sha256;
for(const role of ["publication_helper","publication_preflight"]){
 check(role+"_actual_order_hash",P[role].current.text.includes(orderHash));
 check(role+"_actual_inventory",P[role].current.text.includes(input.source_records.blob));
 check(role+"_fresh_guard",P[role].current.text.includes(C.guard));
}
check("envelope_binder_three_audits",P.publication_helper.current.text.includes('value["endpoint_audit_count"] == 3')&&P.publication_helper.current.text.includes('for n in selections) == 3'));
check("preflight_three_audits",P.publication_preflight.current.text.includes('envelope["endpoint_audit_count"] == 3'));
check("report_three_audits",P.report.current.text.includes("envelope['endpoint_audit_count'] == 3")&&P.report.current.text.includes("for name in pins['target_order']) == 3"));
check("pilot_no_guard_or_activation",C.guard_created===false&&C.ref_created===false&&C.activation_owner==="Root");
check("counts_derived",C.targets===1&&C.audits===3&&C.accepted_modules===420&&C.accepted_files===1020&&C.staged_files===1021&&C.reachable_accepted===228);
return {schema:"p196.ninth-tail-source03-pilot-program-author-checks.v1",status:checks.every(x=>x.ok)?"PASS_SOURCE_CONTROL_ONLY_NATIVE_PENDING":"FAIL",checks:checks.length,passed:checks.filter(x=>x.ok).length,failures:checks.filter(x=>!x.ok),results:checks,operations:{original:0,native:0,helper_execution:0,proof:0,ref:0},qualification:"Metadata and source comparison only; no Python/Lean/helper body invoked."};
}
