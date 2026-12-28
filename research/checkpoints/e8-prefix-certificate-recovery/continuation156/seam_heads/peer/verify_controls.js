function verifySeamHeadsControls(T,H,G){
 const checks=[],C=(id,p,detail)=>checks.push({id,result:p?"PASS":"FAIL",...(detail===undefined?{}:{detail})}),canon=x=>JSON.stringify(H.canon(x)),E=(id,a,b)=>C(id,canon(a)===canon(b),canon(a)===canon(b)?undefined:{actual:a,expected:b}),J=k=>JSON.parse(T[k]),pin=t=>G.textPin(t);
 const I=J("inverse_file"),A=J("api_file"),P=J("packet_file"),O=J("outer_file"),B=J("baseline_outer"),F=J("frozen_plan"),M=J("input_map"),R=J("required101"),rows=J("runtime_bindings_file").rows,scope=O.scope;
 const roleMap={wrapper:["baseline_wrapper","wrapper_file"],packer:["packer","packer_file"],assembler:["assembler","assembler_file"],transport:["baseline_transport","transport"],workflow:["baseline_workflow","workflow_file"],diagnostic:["diagnostic","diagnostic"]};
 const positions=(s,needle)=>{const a=[];for(let i=s.indexOf(needle);i>=0;i=s.indexOf(needle,i+needle.length))a.push(i);return a;};
 for(const role of ["wrapper","packer","assembler","transport","workflow"]){
  const [before,after]=roleMap[role],delta=I[role];E("inverse."+role+".before_pin",pin(T[before]),delta.before);E("inverse."+role+".after_pin",pin(T[after]),delta.after);
  let s=T[before];for(const [i,g]of delta.groups.entries()){const ps=positions(s,g.before);E("inverse."+role+"."+i+".positions",ps,g.offsets_utf16);E("inverse."+role+"."+i+".count",ps.length,g.occurrences);s=s.split(g.before).join(g.after);}
  E("inverse."+role+".complete_forward",pin(s),pin(T[after]));C("inverse."+role+".forward_bytes",s===T[after]);
  for(const g of [...delta.groups].reverse())s=s.split(g.after).join(g.before);
  E("inverse."+role+".complete_reverse",pin(s),pin(T[before]));C("inverse."+role+".reverse_bytes",s===T[before]);
 }
 const pathRef=(o,p)=>{const a=p.split("."),last=a.pop();for(const k of a){if(!o||typeof o!=="object")throw Error("missing path "+p);o=o[k];}return[o,last];};
 let jo=JSON.parse(T.baseline_outer);for(const g of I.outer.groups){const [p,k]=pathRef(jo,g.path);E("inverse.outer."+g.path+".pre_exists",Object.hasOwn(p,k),g.before_exists);if(g.before_exists)E("inverse.outer."+g.path+".before",p[k],g.before);p[k]=g.after;}
 C("inverse.outer.forward_bytes",JSON.stringify(jo,null,2)+"\n"===T.outer_file);
 for(const g of [...I.outer.groups].reverse()){const[p,k]=pathRef(jo,g.path);E("inverse.outer."+g.path+".after",p[k],g.after);if(g.before_exists)p[k]=g.before;else delete p[k];}
 C("inverse.outer.reverse_bytes",JSON.stringify(jo,null,2)+"\n"===T.baseline_outer);
 E("inverse.group_counts",["wrapper","packer","assembler","transport","workflow","outer"].map(k=>I[k].groups.length),[9,1,11,1,16,25]);
 E("API.complete_global_deltas",A.global_bindings,I);
 let topCount=0,unchanged=0;const changed=[];
 for(const c of A.controls){
  const names=[];
  for(const side of ["before","after"]){const text=T[roleMap[c.role][side==="before"?0:1]],actual=[...text.matchAll(/^([ \t]*)def ([A-Za-z_]\w*)\(/gm)].map(m=>({name:m[2],start:m.index,indent:m[1].length}));
   E("API."+c.role+"."+side+".all_definitions",actual,c.definitions.map(d=>({name:d.name,start:d[side].start_utf16,indent:d.indent})));
   E("API."+c.role+"."+side+".complete_source_pin",pin(text),c[side]);
   for(const d of c.definitions){
    const a=d[side],tag="API."+c.role+"."+d.name+"."+side;
    C(tag+".range",a.start_utf16<=a.header_end_utf16&&a.header_end_utf16<=a.definition_end_utf16&&a.definition_end_utf16<=text.length);
    C(tag+".header_slice",text.slice(a.start_utf16,a.header_end_utf16)===a.header);
    C(tag+".definition_slice",text.slice(a.start_utf16,a.definition_end_utf16)===a.definition);
    E(tag+".header_pin",pin(a.header),a.header_pin);E(tag+".definition_pin",pin(a.definition),a.definition_pin);
    C(tag+".colon_not_LF",a.header.endsWith(":")&&!a.header.endsWith("\n"));
    C(tag+".definition_prefix",a.definition.startsWith(a.header));
    if(d.name==="alarm")E(tag+".inline_signature",a.header,"def alarm(signum, frame):");
   }
  }
  for(const d of c.definitions){E("API."+c.role+"."+d.name+".same_header",d.before.header,d.after.header);E("API."+c.role+"."+d.name+".declared_body_status",d.before.definition===d.after.definition,d.body_unchanged);if(d.indent===0){topCount++;if(d.body_unchanged)unchanged++;else changed.push(c.role+"."+d.name);}names.push(d.name);}
  E("API."+c.role+".unique_definitions",new Set(names).size,names.length);
 }
 E("API.top_level_count",topCount,65);E("API.whole_unchanged_count",unchanged,61);E("API.changed_function_set",changed,["wrapper.common","wrapper.restore","wrapper.package","assembler.main"]);E("API.reported_changes",A.top_level_function_changes,changed);
 E("limits.exact_executed_baseline",O.limits,B.limits);E("runtime_artifact.exact_executed_baseline",O.runtime_artifact,B.runtime_artifact);
 E("compiler.exact_baseline",O.proof.compiler_sha256,B.proof.compiler_sha256);E("checker.exact_baseline",O.proof.checker_sha256,B.proof.checker_sha256);
 E("gate.exact_baseline",O.proof.controller_sha256,B.proof.controller_sha256);E("gate.full_body",pin(T.gate).sha256,O.proof.controller_sha256);
 E("utility.full_body",pin(T.utility).sha256,O.proof.utility_sha256);
 const validator=pin(T.input_validator),historical=pin(T.c458),transport=pin(T.transport),packer=pin(T.packer_file),wrapper=pin(T.wrapper_file);
 E("validator.expected_identity",validator.git_blob,"df79cd16ec1e326832c9e4a311bfd2c4f0b54cce");E("validator.frozen_required",F.required_result_intake,{path:F.intake_path,sha256:validator.sha256,bytes:validator.bytes});E("validator.frozen_selected",F.intake_sha256,validator.sha256);
 E("validator.outer_selected",O.proof.intake_sha256,validator.sha256);C("validator.wrapper_literal",T.wrapper_file.includes(validator.sha256));C("validator.packer_literal",T.packer_file.includes('RESULT_INTAKE = "'+validator.sha256+'"'));C("validator.transport_literal",T.transport.includes(validator.sha256));
 E("packer.outer_binding",O.helpers.packer.sha256,packer.sha256);C("packer.workflow_guard",T.workflow_file.includes("plan['helpers']['packer']['sha256']=='"+packer.sha256+"'"));C("packer.wrapper_guard",T.wrapper_file.includes(packer.sha256));
 E("transport.outer_binding",O.helpers.content_transport.sha256,transport.sha256);C("transport.wrapper_guard",T.wrapper_file.includes(transport.sha256));
 C("validator.adjacent_c458_support",F.support_files.some(r=>r.path.endsWith("intake_after_scalar_moving622_c458_history.py")&&r.sha256===historical.sha256&&r.bytes===historical.bytes));
 const targets=["P196.NeutralNineCap.EightBulkPhaseSevenLeftCropSeam","P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions"];
 E("scope.outer_order",O.proof.target_order,targets);E("scope.frozen_order",F.target_order,targets);E("scope.api_order",A.scope.target_order,targets);E("scope.counts",O.proof.endpoint_counts,[3,3]);E("scope.two_targets",O.proof.target_count,2);E("scope.six_endpoints",O.proof.endpoint_count,6);
 E("input.contract.frozen",F.native_input,O.accepted_input);E("input.contract.freeze",J("freeze").actual_input,O.accepted_input);E("input.contract.pack_receipt",J("pack_receipt").accepted_input,O.accepted_input);
 E("input.map_hash",pin(T.input_map).sha256,O.accepted_input.modules_sha256);E("input.receipt_hash",pin(T.input_receipt).sha256,O.accepted_input.intake_receipt_sha256);E("input.plan_hash",pin(T.input_plan).sha256,O.accepted_input.source_plan_sha256);E("input.total_records",Object.keys(M).length,624);
 E("input.required_records",Object.keys(R.records).length,101);E("input.required_record_count",R.record_count,101);E("input.selected_prerequisite_names",scope.required_project_dependency_names.slice().sort(),Object.keys(R.records).sort());
 const needed=new Set(),visit=n=>{if(needed.has(n))return;if(!n.startsWith("P196."))return;C("dependency.actual_record."+n,!!M[n]);if(!M[n])return;needed.add(n);for(const i of M[n].imports)visit(i);};
 for(let i=0;i<targets.length;i++){
  const name=targets[i],m=F.modules[name],text=T[i===0?"source_first":"source_second"],t=J("source_API").modules[i];
  C("scope.new_target_absent_from_parent."+name,!Object.hasOwn(M,name));E("source.full_hash."+name,pin(text).sha256,m.sha256);E("source.full_bytes."+name,pin(text).bytes,m.bytes);E("source.api_full_pin."+name,pin(text),{git_blob:t.source.git_blob,sha256:t.source.sha256,bytes:t.source.bytes});
  const imports=[...text.matchAll(/^import (.+)$/gm)].map(x=>x[1].trim());E("source.imports."+name,imports,m.imports);E("source.options."+name,[...text.matchAll(/^set_option .+$/gm)].map(x=>x[0]),m.options);
  E("source.three_public_types."+name,t.public_types.length,3);E("source.public_endpoint_order."+name,t.printed_endpoints,m.endpoints);
  for(const d of t.declarations){C("source.declaration_header."+name+"."+d.name,text.slice(d.start_utf16,d.type_end_utf16)===d.header);C("source.declaration_body."+name+"."+d.name,text.slice(d.start_utf16,d.end_utf16)===d.definition);E("source.declaration_header_pin."+name+"."+d.name,pin(d.header),d.header_pin);E("source.declaration_body_pin."+name+"."+d.name,pin(d.definition),d.definition_pin);}
  for(const imp of imports)if(!targets.includes(imp))visit(imp);else C("scope.pending_target_topological."+name,targets.indexOf(imp)<i);
 }
 E("dependency.complete_transitive_set",[...needed].sort(),Object.keys(R.records).sort());for(const[n,r]of Object.entries(R.records))E("dependency.full_original_record."+n,r,M[n]);
 const left="P196.NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts",crop="P196.NeutralNineCap.EightBulkLeftBoundaryCropClock"; E("input.accepted_LEFT_full_record",M[left],J("input_admission").actual.added_record); E("input.accepted_LEFT_root",pin(T.left_acceptance),J("input_admission").actual.accepted_theorem_root); C("input.Crop_context_not_required",Object.hasOwn(M,crop)&&!Object.hasOwn(R.records,crop)&&scope.Crop_context_only===true); E("input.decomposition",[scope.original_dependency_count,scope.accepted_LEFT_dependency_count,scope.accepted_crop_dependency_count],[100,1,0]);
 E("input.receipt_no_compilers",J("input_receipt").compilers_invoked,0);E("input.receipt_no_checkers",J("input_receipt").checkers_invoked,0);
 const selected=[...T.workflow_file.matchAll(/^            \/([^\r\n]+)$/gm)].map(m=>m[1]),paths=rows.map(r=>r.path);
 E("checkout.full_selector_count",selected.length,96);E("checkout.unique_selectors",new Set(selected).size,96);E("checkout.complete_binding_list",selected.slice().sort(),paths.slice().sort());
 const wanted=new Set([P.workflow,...Object.values(O.helpers).map(r=>r.path),O.wrapper.path,P.members.find(r=>r.role==="outer_file").path,P.members.find(r=>r.role==="diagnostic").path,O.proof.source_bundle.path,...scope.runtime_source_materialization.aliases.map(r=>r.path),O.intake_transport.parts_manifest.path,O.intake_transport.inventory.path,O.intake_transport.delta_parts_manifest.path,O.intake_transport.original_delta_pack_receipt.path]);
 const pm=J("parts"),bm=J("base_file_PARTS.json"),baseDir=O.intake_transport.parts_manifest.path.slice(0,O.intake_transport.parts_manifest.path.lastIndexOf("/"));
 let off=0;for(const [i,p]of pm.parts.entries()){wanted.add(p.path);E("parts.offset."+i,p.offset,off);off+=p.bytes;const r=rows.find(r=>r.path===p.path);C("parts.checkout."+i,!!r);if(r)E("parts.complete_identity."+i,r.pin,{git_blob:p.git_blob_sha,sha256:p.sha256,bytes:p.bytes});}
 for(const p of bm.parts)wanted.add(baseDir+"/"+p.path);
 E("parts.count",pm.parts.length,66);E("parts.total",off,276737673);E("parts.original_total",pm.original_member_bytes,off);E("parts.archive_pin",pm.original_member_sha256,O.intake_transport.delta_archive.sha256);E("parts.uncreated_whole",pm.original_member_git_blob_created,false);
 E("checkout.all_direct_consumers",[...wanted].sort(),paths.slice().sort());C("checkout.absent_part066",!selected.some(p=>p.endsWith("/part-066.bin")));
 E("scope.no_native_result",scope.actual_native_result,null);E("scope.no_accepted_compilation",scope.accepted_sources_recompiled,false);E("scope.no_accepted_replay",scope.accepted_objects_replayed,false);
 C("workflow.attempt_one",T.workflow_file.includes("GITHUB_RUN_ATTEMPT")&&T.workflow_file.includes("persist-credentials: false")&&T.workflow_file.includes("sparse-checkout-cone-mode: false"));
 for(const r of J("manifest").payloads){const body=T[r.role];C("custody.full_body."+r.role,typeof body==="string");if(typeof body==="string")E("custody.full_pin."+r.role,pin(body),{git_blob:r.git_blob,sha256:r.sha256,bytes:r.bytes});}
 const failed=checks.filter(c=>c.result!=="PASS");
 return {schema:"p196.e8-seam-heads-left624-native01.genuine-independent-static-checks.v1",status:failed.length?"BLOCKED":"PASS",subject:{candidate:"158193ee57fee4472df947fefac906bbdc97c206",packet:"ab45e8e85590919eaa6e7e4b2a8ecf4062f0b4cb"},checks,check_count:checks.length,failed,top_level_headers:topCount,unchanged_top_level_bodies:unchanged,changed_functions:changed,runtime_leaves:paths.length,accepted_dependencies:needed.size,targets:2,endpoints:6,source_executions:0,proof_executions:0,original_requests:0};
}
