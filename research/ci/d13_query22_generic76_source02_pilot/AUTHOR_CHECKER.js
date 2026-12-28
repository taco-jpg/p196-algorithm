function checkGeneric76PilotInput(i,H,G){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),add=(id,ok)=>checks.push({id,pass:!!ok});
 const roles=["selected_hosted_helper","selected_adjacent_helper","publication_helper","publication_preflight","report","publisher","wrapper","gate"];
 add("roles",eq(Object.keys(i.programs),roles));add("regions47",Object.values(i.programs).reduce((n,p)=>n+p.edits.length,0)===47);
 for(const role of roles){const p=i.programs[role],b=p.baseline.text,c=p.current.text,tag=role+":";
  add(tag+"baseline_sha_bytes",eq(H(b),{sha256:p.baseline.pin.sha256,bytes:p.baseline.pin.bytes}));
  add(tag+"current_sha_bytes",eq(H(c),{sha256:p.current.pin.sha256,bytes:p.current.pin.bytes}));
  add(tag+"current_git",G(c)===p.current.pin.blob);let f=b;
  for(let n=0;n<p.edits.length;n++){const e=p.edits[n],ok=f.slice(e.index,e.index+e.old.length)===e.old;add(tag+"forward_region_"+n,ok);if(!ok)break;f=f.slice(0,e.index)+e.new+f.slice(e.index+e.old.length);}
  add(tag+"whole_forward",f===c);let r=c,spans=true;
  for(const e of p.edits.slice().reverse()){spans=spans&&r.slice(e.index,e.index+e.new.length)===e.new;r=r.slice(0,e.index)+e.old+r.slice(e.index+e.new.length);}
  add(tag+"whole_inverse",spans&&r===b);add(tag+"control_pin",eq(i.controls[role],p.current.pin));add(tag+"delta_regions",eq(i.deltas[role].document.regions,p.edits));
 }
 const fun=(s,n,indent=0)=>{const lines=s.split("\n"),start=lines.findIndex(x=>x.startsWith(" ".repeat(indent)+"def "+n+"("));if(start<0)throw Error("missing function "+n);let end=start+1;for(;end<lines.length;end++){const line=lines[end];if(line.trim()&&!line.trim().startsWith("#")&&line.search(/\S/)<=indent)break;}return lines.slice(start,end).join("\n");};
 const groups={gate:["run","audit_axioms","download_pinned_artifact","verify_input_files","run_targets","validate_plan"],publication_helper:["need","hash_file","guarded","valid_inventory","files","new_target","recovered_target","encode_object","copy_checked"],wrapper:["digest","safe"]};
 for(const[role,names]of Object.entries(groups))for(const n of names)add("literal:"+role+":"+n,fun(i.programs[role].baseline.text,n)===fun(i.programs[role].current.text,n));
 for(const role of["wrapper","selected_hosted_helper","selected_adjacent_helper"])add("literal:"+role+":public",fun(i.programs[role].baseline.text,"public",4)===fun(i.programs[role].current.text,"public",4));
 add("literal:wrapper:original_group_dispatch",fun(i.programs.wrapper.baseline.text,"inputs_for_original_group",4)===fun(i.programs.wrapper.current.text,"inputs_for_original_group",4));
 const oldRestore=fun(i.programs.wrapper.baseline.text,"restore"),newRestore=fun(i.programs.wrapper.current.text,"restore").replace("Stage only the2 reviewed generic76 sources","Stage only the16 reviewed suffix sources").replace("len(expected_files) == 1058","len(expected_files) == 1072");
 add("literal:wrapper:restore_except_two_staging_fields",oldRestore===newRestore);
 const rows=i.source_records.document.targets,order=rows.map(r=>r.module),targets=i.target_spec.document.targets;
 add("scope_two",rows.length===2&&eq(order,i.source_records.document.source_order));add("scope_nine",rows.reduce((n,r)=>n+r.endpoints.length,0)===9);add("namespace_core",rows[0].audit_namespace==="N228Construction.Rotation");
 add("order_core_then_generic",eq(order,["P196.N228LapRotation.Core","P196.UniformSixRelaxationProbe.Query22LapSeamTransport"]));
 for(const r of rows){const m=i.whole_current_sources.find(x=>x.module===r.module),t=targets[r.module];
  add(r.module+":source_identity",eq(H(m.source.text),{sha256:r.source.sha256,bytes:r.source.bytes})&&G(m.source.text)===r.source.blob);
  add(r.module+":audit_identity",eq(H(m.audit.text),{sha256:r.audit.sha256,bytes:r.audit.bytes})&&G(m.audit.text)===r.audit.blob);
  add(r.module+":imports",eq([...m.source.text.matchAll(/^\s*import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),r.imports));
  add(r.module+":endpoints",eq([...m.audit.text.matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm)].map(x=>x[1]),r.endpoints));
  add(r.module+":target_source",t.source==="sources/"+r.module.replaceAll(".","/")+".lean"&&t.source_sha256===r.source.sha256&&t.source_bytes===r.source.bytes&&t.public_source_path===r.source.path);
  add(r.module+":target_contract",eq(t.imports,r.imports)&&eq(t.endpoints,r.endpoints)&&t.audit_namespace===r.audit_namespace);
 }
 const accepted=JSON.parse(JSON.stringify(i.baseline.staged_files.files));for(const r of i.baseline.source_records_document.targets)delete accepted["sources/"+r.module.replaceAll(".","/")+".lean"];
 add("accepted_map1056",Object.keys(accepted).length===1056);
 for(const r of rows){const key=targets[r.module].source;add(r.module+":disjoint",!accepted[key]&&!accepted[targets[r.module].object]);accepted[key]={sha256:r.source.sha256,bytes:r.source.bytes};}
 add("exact_staged1058",Object.keys(accepted).length===1058&&eq(accepted,i.staged_files.document.files));
 add("staged_document_counts",i.staged_files.document.accepted_files===1056&&i.staged_files.document.new_source_files===2&&i.staged_files.document.total_files===1058);
 const acceptedNames=Object.keys(i.accepted_import_records),closure=i.import_closure.document,edges=[];
 for(const r of rows)for(const d of r.imports)edges.push([r.module,d]);
 for(const n of acceptedNames)for(const d of i.accepted_import_records[n].imports)edges.push([n,d]);
 const norm=x=>x.map(e=>JSON.stringify(e)).sort();
 add("closure143",acceptedNames.length===143&&eq(acceptedNames.slice().sort(),closure.accepted_project_dependencies.slice().sort()));
 add("closure246_edges",edges.length===246&&eq(norm(edges),norm(closure.edges)));
 const roots=[...new Set(edges.map(e=>e[1]).filter(n=>!acceptedNames.includes(n)&&!order.includes(n)))].sort();
 add("closure10_roots",roots.length===10&&eq(roots,closure.toolchain_roots));add("no_missing_project",roots.every(n=>!n.startsWith("P196.")));
 add("independent_current16",order.every(n=>!i.baseline.source_records_document.source_order.includes(n))&&closure.accepted_project_dependencies.every(n=>!i.baseline.source_records_document.source_order.includes(n)));
 add("compatibility_excluded",!order.includes(i.compatibility.excluded_module)&&!acceptedNames.includes(i.compatibility.excluded_module));
 const pub=i.programs.publication_helper.current.text,pre=i.programs.publication_preflight.current.text,gate=i.programs.gate.current.text,wrap=i.programs.wrapper.current.text;
 add("publication_two",pub.includes("len(order) == 2 and len(set(order)) == 2"));add("producer_selected_count2",pub.includes('"selected_count": 2')&&!pub.includes('"selected_count": 16'));
 add("publication_nine",pub.includes('value["endpoint_audit_count"] == 9')&&pub.includes('for n in selections) == 9'));
 add("publication_inventory",pub.includes(i.inventory.pin.blob)&&pre.includes(i.inventory.pin.blob));add("publication_order_hash",pub.includes(i.source_recipe.document.compact_target_order.sha256)&&pre.includes(i.source_recipe.document.compact_target_order.sha256));
 add("preflight_two_nine",pre.includes("len(set(order)) == 2")&&pre.includes('envelope["endpoint_audit_count"] == 9'));
 add("wrapper_three_helper_hashes",[i.controls.selected_hosted_helper.sha256,i.controls.selected_adjacent_helper.sha256,i.controls.publication_helper.sha256].every(h=>wrap.includes(h)));
 add("gate_helper_hash",gate.includes(i.controls.publication_helper.sha256));add("gate_core_namespace",gate.includes('"P196.N228LapRotation.Core": "N228Construction.Rotation"'));
 add("strict_cpu",i.limits.cpu_seconds===1200);add("strict_wall",i.limits.wall_seconds===1210);add("strict_memory",i.limits.address_space_bytes===8589934592);add("strict_thread",i.limits.threads===1);
 add("strict_object_limit",i.limits.object_limit_bytes===33554432);add("strict_metadata_limit",i.limits.default_metadata_limit===8388608);
 add("current_limits2_9",i.limits.exact_current_publication_targets===2&&i.limits.exact_current_endpoint_audits===9);
 add("fixed438_basis",i.context.modules===438&&i.context.files===1056&&i.config.selected_context.blob==="d60dbdac819dbc6027fa266564494693f9749e27");
 add("global439_preserved",i.context.global_later439_preserved===true);add("zero_authority",i.authority.native_ref===false&&i.authority.original===false&&i.authority.compiler_calls===0&&i.authority.program_body_calls===0);
 return{schema:"p196.generic76-pilot-author-metadata-checks.v1",status:checks.every(c=>c.pass)?"PASS_SOURCE_ONLY_NATIVE_PENDING":"FAIL_PRESERVED",checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),total:checks.length,program_body_execution:0,source_math_execution:0,original_requests:0};
}
