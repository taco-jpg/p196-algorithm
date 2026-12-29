function verifyCompatible627(input,G){
 const rows=[],checked=(id,ok,detail)=>{rows.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});};
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const same=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const json=x=>JSON.stringify(x,null,2)+"\n";
 const body=role=>{if(!input.files[role])throw Error("Missing complete ordinary role "+role);return input.files[role].text;};
 const obj=role=>JSON.parse(body(role));
 const pin=role=>input.files[role].pin;
 const identity=(id,text,p)=>{const q=G.textPin(text);checked(id+".git",q.git_blob===p.git_blob);checked(id+".sha256",q.sha256===p.sha256);checked(id+".bytes",q.bytes===p.bytes);};
 const U=obj("author_recovery_utilities"), definitions=eval("("+U.definitionReader+")"), literal=eval("("+U.constantReader+")");
 const val=(role,name)=>literal(body(role),name).value;
 const ds=role=>definitions(body(role)), fn=(role,name)=>{const x=ds(role).find(x=>x.name===name);if(!x)throw Error("Missing function "+role+"."+name);return x.body;};
 const has=(id,role,name,strings)=>{const s=fn(role,name);for(let j=0;j<strings.length;j++)checked(id+"."+j,s.includes(strings[j]),strings[j]);};
 for(const [role,r]of Object.entries(input.files))identity("input."+role,r.text,r.pin);
 checked("fixed_parent",input.fixed_parent==="4f556474baf9b1323afc3acba468c9c0ee84643c");
 checked("fixed_tree",input.fixed_parent_tree==="760059c35025add366da5b1110f0b5eecedb4d1e");
 checked("branch",input.branch==="research/e8-upper-seventh-common625-intake01");
 const profileIndex=obj("profile_input_reconstruction");
 const byHash=new Map(Object.values(input.files).map(x=>[x.pin.git_blob,x.text]));
 const profileText=profileIndex.parts.map(p=>byHash.get(p.pin?.git_blob??p.git_blob)).join("");
 identity("profile_reconstruction",profileText,profileIndex.whole);
 checked("profile_whole_not_remote",profileIndex.whole_remote_blob_created===false&&profileIndex.whole_remote_get_performed===false);
 const profileInput=JSON.parse(profileText),profile=obj("composition_profile"),outer=obj("outer_plan"),plan=obj("composer_plan"),contract=obj("consumption_contract"),runtime=obj("runtime_inventory"),api=obj("function_api");
 checked("profile_generator",json(eval("("+body("profile_builder")+")")(profileInput,G))===body("composition_profile"));
 const ai=obj("reuse_adapter_inverse");
 let a=body("validator");for(let i=0;i<ai.groups.length;i++){const g=ai.groups[i];checked("adapter.group."+i+".before",a.slice(g.start_utf16,g.start_utf16+g.before.length)===g.before);identity("adapter.group."+i+".before_pin",g.before,g.before_pin);identity("adapter.group."+i+".after_pin",g.after,g.after_pin);a=a.slice(0,g.start_utf16)+g.after+a.slice(g.start_utf16+g.before.length);}
 checked("adapter.forward",a===body("reuse_adapter"));
 for(let i=ai.groups.length-1;i>=0;i--){const g=ai.groups[i];checked("adapter.group."+i+".after",a.slice(g.start_utf16,g.start_utf16+g.after.length)===g.after);a=a.slice(0,g.start_utf16)+g.before+a.slice(g.start_utf16+g.after.length);}
 checked("adapter.reverse",a===body("validator"));
 checked("adapter.generator",eval(body("adapter_generator"))({baseline:body("validator"),groups:ai.groups})===body("reuse_adapter"));
 function textInverse(label,inv,b,c){
  identity(label+".baseline",b,inv.baseline);identity(label+".current",c,inv.current);
  let forward=b,reverse=c;
  for(const [i,g]of inv.groups.entries()){checked(label+".span."+i+".before",b.slice(g.baseline_start_utf16,g.baseline_end_utf16)===g.before);checked(label+".span."+i+".after",c.slice(g.current_start_utf16,g.current_end_utf16)===g.after);identity(label+".span."+i+".old",g.before,g.before_pin);identity(label+".span."+i+".new",g.after,g.after_pin);}
  for(const g of [...inv.groups].reverse()){forward=forward.slice(0,g.baseline_start_utf16)+g.after+forward.slice(g.baseline_end_utf16);reverse=reverse.slice(0,g.current_start_utf16)+g.before+reverse.slice(g.current_end_utf16);}
  checked(label+".forward_full",forward===c);checked(label+".reverse_full",reverse===b);
 }
 for(const [gr,ir,cr,vr,br]of [
 ["composer_generator","composer_generator_input","composer_source","composer_inverse","fifth_split_source"],
 ["wrapper_generator","wrapper_generator_input","hosted_wrapper","wrapper_inverse","seventh_intake_wrapper"]]){
  const out=eval("("+body(gr)+")")(obj(ir),G);
  checked(cr+".generator_source",out.source===body(cr));checked(vr+".generator_inverse",json(out.inverse)===body(vr));
  textInverse(vr,obj(vr),body(br),body(cr));
 }
 const re=eval("("+body("reassembler_generator")+")")(obj("reassembler_input"),G), ri=obj("reassembler_inverses");
 for(const [cid,role]of [["upper","upper_reassembler"],["seventh","seventh_reassembler_current"]]){
  checked(role+".generator",re[cid].source===body(role));checked(role+".inverse_generator",same(re[cid].inverse,ri[cid]));
  textInverse(role+".inverse",ri[cid],body("seventh_reassembler"),body(role));
 }
 textInverse("output_transport.inverse",obj("output_transport_inverse"),body("transport"),body("output_transport"));
 const wi=obj("workflow_generator_input"), wr=eval("("+body("workflow_deriver")+")")(wi.baseline,wi.operations,G);
 checked("workflow.generator",wr.source===body("workflow"));checked("workflow.inverse_generator",json(wr.inverse)===body("workflow_inverse"));
 let ws=body("workflow");
 const wiv=obj("workflow_inverse");
 for(let i=wiv.operations.length-1;i>=0;i--){const st=wiv.operations[i];identity("workflow.reverse_stage."+i,ws,st.after_pin);for(const r of [...st.regions].reverse()){checked("workflow.stage."+i+".selected."+r.after_start,ws.slice(r.after_start,r.after_start+r.after.length)===r.after);ws=ws.slice(0,r.after_start)+r.before+ws.slice(r.after_start+r.after.length);}identity("workflow.baseline_stage."+i,ws,st.before_pin);}
 checked("workflow.reverse_full",ws===body("seventh_intake_workflow"));
 const oi=obj("outer_inverse");identity("outer_inverse.baseline",oi.baseline_complete_text,oi.baseline);identity("outer_inverse.current",oi.current_complete_text,oi.current);
 checked("outer_inverse.current_body",oi.current_complete_text===body("outer_plan"));checked("outer_inverse.baseline_body",oi.baseline_complete_text===body("seventh_intake_outer"));
 function put(root,path,present,value){let o=root;for(const k of path.slice(0,-1))o=o[k];if(present)o[path[path.length-1]]=JSON.parse(JSON.stringify(value));else delete o[path[path.length-1]];}
 let jf=JSON.parse(oi.baseline_complete_text),jr=JSON.parse(oi.current_complete_text);
 for(const [i,g]of oi.groups.entries()){const at=(o,p)=>p.reduce((v,k)=>v?.[k],o);checked("outer_inverse.group."+i+".before",g.baseline_present?same(at(jf,g.path),g.before):at(jf,g.path)===undefined);put(jf,g.path,g.current_present,g.after);checked("outer_inverse.group."+i+".after",g.current_present?same(at(jr,g.path),g.after):at(jr,g.path)===undefined);}
 for(const g of [...oi.groups].reverse())put(jr,g.path,g.baseline_present,g.before);
 checked("outer_inverse.forward",same(jf,outer));checked("outer_inverse.reverse",same(jr,JSON.parse(oi.baseline_complete_text)));
 checked("outer_inverse.key_orders",same(Object.keys(outer),oi.current_key_order)&&same(Object.keys(JSON.parse(oi.baseline_complete_text)),oi.baseline_key_order));
 const ci=obj("child_plan_inverses"),cb=JSON.parse(ci.baseline_complete_text);identity("child_inverse.baseline",ci.baseline_complete_text,ci.baseline);
 checked("child_inverse.original_result_plan",ci.baseline_complete_text===body("seventh_original_result_plan"));
 for(const cid of ["upper","seventh"]){const x=ci.children[cid],b=obj(cid+"_child_plan");identity("child_inverse."+cid,x.current_complete_text,x.current);checked("child_inverse."+cid+".body",x.current_complete_text===body(cid+"_child_plan"));const changed=[...new Set([...Object.keys(cb),...Object.keys(b)])].filter(k=>!same(cb[k],b[k]));checked("child_inverse."+cid+".exact_changed_fields",same(changed,x.changed_fields));const back=JSON.parse(x.current_complete_text);for(const k of x.changed_fields)back[k]=cb[k];checked("child_inverse."+cid+".complete_reverse",same(back,cb));}
 const roleByHash=new Map(Object.entries(input.files).map(([r,x])=>[x.pin.git_blob,r]));
 let total=0,unchanged=0,changed=0,added=0;
 for(const f of api.files){
  const br=roleByHash.get(f.baseline.git_blob),cr=roleByHash.get(f.current.git_blob);checked("API."+f.role+".full_roles",!!br&&!!cr);
  const bt=body(br),ct=body(cr);identity("API."+f.role+".baseline",bt,f.baseline);identity("API."+f.role+".current",ct,f.current);
  const bd=definitions(bt),cd=definitions(ct);checked("API."+f.role+".counts",bd.length===f.baseline_declarations&&cd.length===f.current_declarations&&f.complete_definitions.length===cd.length);
  checked("API."+f.role+".names",same(cd.map(x=>x.name).sort(),f.complete_definitions.map(x=>x.current_name).sort()));
  for(const d of f.complete_definitions){
   total++;
   for(const [side,txt]of [["baseline",bt],["current",ct]]){const q=d[side];if(!q)continue;const prefix="API."+f.role+"."+d.current_name+"."+side;
    checked(prefix+".definition_span",txt.slice(q.start_utf16,q.end_utf16)===q.complete_definition);
    checked(prefix+".header_span",txt.slice(q.start_utf16,q.header_end_utf16)===q.header);
    checked(prefix+".header_no_LF",!q.header.endsWith("\n"));identity(prefix+".definition",q.complete_definition,q.complete_definition_pin);identity(prefix+".header",q.header,q.header_pin);
    checked(prefix+".actual_parser",same(definitions(txt).find(x=>x.name===q.name)?.body,q.complete_definition));
   }
   const eq=d.baseline&&d.baseline.complete_definition===d.current.complete_definition;
   checked("API."+f.role+"."+d.current_name+".status",eq?d.status==="COMPLETE_BODY_BYTE_IDENTICAL":d.baseline?d.status==="DISCLOSED_COMPLETE_BODY_CHANGE":d.status==="DISCLOSED_NEW_COMPLETE_DEFINITION");
   checked("API."+f.role+"."+d.current_name+".header_relation",d.header_byte_identical===!!(d.baseline&&d.baseline.header===d.current.header));
   if(eq)unchanged++;else if(d.baseline)changed++;else added++;
  }
 }
 checked("API.total165",total===165);checked("API.unchanged143",unchanged===143);checked("API.changed20",changed===20);checked("API.added2",added===2);
 checked("API.schemas_plan",same(api.schemas.composer_plan,plan));checked("API.schemas_outer",same(api.schemas.outer_plan,outer));
 checked("API.schemas_profile",same(api.schemas.profile,pin("composition_profile")));checked("API.schemas_runtime",same(api.schemas.runtime,pin("runtime_inventory")));
 const dep=obj("q18_dependencies"),req=obj("required105"),common=obj("common_plan"),receipt=obj("common_receipt");
 checked("dependency_authority",same(profile.source_authority,pin("q18_dependencies"))&&same(profile.original625_binding_authority.dependencies,pin("q18_dependencies")));
 const recordRows=dep.full_parent_record_binding_rows;
 checked("complete625_authority",recordRows.length===625&&new Set(recordRows.map(x=>x.module)).size===625);
 for(const x of recordRows){checked("625."+x.module+".both_originals",x.upper_exact===true&&x.seventh_exact===true);checked("625."+x.module+".full_pin",/^[0-9a-f]{40}$/.test(x.complete_record_computed_pin.git_blob)&&/^[0-9a-f]{64}$/.test(x.complete_record_computed_pin.sha256)&&Number.isSafeInteger(x.complete_record_computed_pin.bytes)&&x.complete_record_computed_pin.bytes>0);}
 checked("625_no_fresh_master_or_map_claim",profile.original625_binding_authority.new_master_or_map_synthesized===false);
 checked("required105_count",req.count===105&&Object.keys(req.records).length===105&&Object.keys(dep.complete_required105_records).length===105);
 const order=profile.derived_required_order,position=new Map(order.map((n,i)=>[n,i]));
 checked("required105_DFS_count",order.length===105&&position.size===105&&order.every(n=>Object.hasOwn(req.records,n)));
 let edges=0;
 for(const [n,r]of Object.entries(req.records)){
  checked("105."+n+".complete_record",same(r,dep.complete_required105_records[n]));
  checked("105."+n+".common_binding_row",recordRows.some(x=>x.module===n));
  const rp=G.textPin(JSON.stringify(canon(r))+"\n"),bind=recordRows.find(x=>x.module===n);
  checked("105."+n+".complete_pin",same(rp,bind.complete_record_computed_pin));
  for(const imp of r.imports??[]){if(position.has(imp)){edges++;checked("105."+n+".import."+imp,position.get(imp)<position.get(n));}else checked("105."+n+".external."+imp,imp==="Init"||imp.startsWith("Lean")||imp.startsWith("Std"));}
 }
 checked("required105_edges159",edges===159);
 checked("original_parent_plan",profile.parent.plan.sha256===pin("common_plan").sha256&&profile.common_parent.source_plan_sha256===pin("common_plan").sha256);
 checked("original_parent_receipt",profile.parent.receipt.sha256===pin("common_receipt").sha256&&receipt.pairs===625&&receipt.reused_existing_pair_count===624&&receipt.accepted_target_count===1);
 checked("original_parent_zero_proofs",receipt.compilers_invoked===0&&receipt.checkers_invoked===0&&receipt.graph_queries_invoked===0);
 checked("original_parent_ancestry19",same(receipt.ancestry,profile.parent_ancestry)&&profile.parent_ancestry.serial_native_edges===3&&profile.parent_ancestry.maximum_effective_ancestry_depth===19);
 checked("child_ancestry20",profile.child_ancestry.serial_native_edges===4&&profile.child_ancestry.maximum_effective_ancestry_depth===20);
 checked("scope107",same(profile.runtime_scope,{logical_prerequisites:107,common_original_prerequisites:105,accepted_siblings:2,actual_output_pairs_pending:627}));
 for(const cid of ["upper","seventh"]){
  const p=profile.cohorts[cid],prov=dep.accepted_external_native_providers.find(x=>x.role.toLowerCase()===cid),sourcePlan=obj(cid+"_source_plan"),child=obj(cid+"_child_plan"),ctx=obj(cid+"_native_context"),art=child.transport_artifact;
  checked(cid+".accepted_authority",same(p.admission,prov.accepted_root)&&same(p.admission,pin(cid+"_acceptance")));
  checked(cid+".source",same(p.source,prov.source));checked(cid+".object",same(p.object,prov.opaque_object_metadata));
  checked(cid+".original_native_input",same(p.original_native_input,profile.common_parent)&&same(sourcePlan.native_input,profile.common_parent)&&same(prov.original_native_input_contract,profile.common_parent));
  checked(cid+".source_plan_pin",same(p.source_plan,pin(cid+"_source_plan")));
  checked(cid+".native_context",same(p.original_native_context,ctx));
  checked(cid+".original_input_validator",sourcePlan.intake_sha256===pin("validator").sha256&&sourcePlan.intake_path===common.intake_path&&common.intake_sha256===pin("validator").sha256);
  checked(cid+".child_validator",child.intake_sha256===pin("reuse_adapter").sha256&&child.intake_path===val("reuse_adapter","SELF_PATH"));
  checked(cid+".child_original_artifact",same(art,p.transport_artifact));
  checked(cid+".625_to626",art.baseline_pair_count===625&&art.accepted_pair_count===626&&art.accepted_target_order.length===1&&art.accepted_target_order[0]===p.module);
  checked(cid+".two_original_endpoints",p.endpoints.length===2&&same(p.endpoints,p.original_source_binding.endpoints));
  checked(cid+".complete_original_source_binding",same(sourcePlan.modules[p.module],p.original_source_binding)&&same(p.original_source_binding,prov.complete_original_source_binding));
  const record=p.expected_complete_original_record;
  checked(cid+".complete_record_source",record.source_sha256===p.source.sha256&&record.object_sha256===p.object.sha256&&same(record.imports,p.original_source_binding.imports)&&same(record.endpoints,p.endpoints));
  checked(cid+".complete_record_provenance",record.provenance.source_commit===ctx.source_commit&&record.provenance.native_run_id===ctx.native_run_id&&record.provenance.source_tree===ctx.source_tree&&record.provenance.native_context_sha256===pin(cid+"_native_context").sha256&&record.provenance.master_sha256===p.master.sha256&&record.provenance.target_receipt_sha256===p.target_receipt.sha256&&record.provenance.original_input_map_sha256===profile.common_parent.modules_sha256);
  checked(cid+".native_bundle_base",record.provenance.native_source_binding.base_commit===ctx.source_bundle_base_commit&&ctx.source_bundle_base_commit==="d788998ed6ac44d7ec5c3549ab48990e47ec417d"&&sourcePlan.base_commit==="8a4befbde3cb808e83ac470d0ae6cdf4e139331d");
  checked(cid+".native_packet",record.provenance.native_source_binding.packet_manifest_sha256===art.native_source_packet.manifest_sha256&&record.provenance.native_source_binding.bundle_sha256===art.native_source_packet.bundle_sha256&&record.provenance.native_source_binding.delta_sha256===art.native_source_packet.delta_sha256);
  checked(cid+".no_rebase",record.provenance.publication_commit===null&&record.provenance.native_source_commit_is_not_publication_identity===true&&p.actual_original626===null);
  checked(cid+".original_target_receipt",G.textPin(json(prov.complete_original_target)).sha256===p.target_receipt.sha256);
  checked(cid+".native_source_plan_runtime",same(child.runtime,common.runtime)&&same(child.limits,sourcePlan.limits)&&same(plan.runtime,common.runtime)&&same(plan.limits,child.limits));
  for(const t of p.public_types)checked(cid+".public_type."+t.name,p.endpoints.includes(t.name)&&typeof t.header==="string"&&t.header.includes("ReturningRightCaps (304*k) R")&&t.header.includes("(hk : 0<k)"));
 }
 for(const k of ["source_commit","source_tree","native_run_id","native_context_sha256","execution_sha256","source_plan_sha256","sha256"])checked("distinct_original."+k,profile.cohorts.upper.transport_artifact[k]!==profile.cohorts.seventh.transport_artifact[k]);
 checked("no_sibling_dependency",profile.cohorts.upper.original_source_binding.imports.every(x=>x!==profile.cohorts.seventh.module)&&profile.cohorts.seventh.original_source_binding.imports.every(x=>x!==profile.cohorts.upper.module));
 const wrapperConstants={PARENT:outer.accepted_parent,LIMITS:outer.limits,HELPERS:outer.helpers,ARTIFACTS:{base:outer.artifacts.base,delta:outer.artifacts.delta},SOURCE_BINDING:outer.source,ORIGINAL_INTAKE:outer.original_intake,RESULT_CONTROL:Object.fromEntries(Object.entries(outer.result_intake).filter(([k])=>k!=="plan")),RESULT_PLAN_CONTROL:Object.fromEntries(Object.entries(obj("upper_child_plan")).filter(([k])=>!["status","transport_artifact"].includes(k))),COMPOSITION_PLAN:plan,EXPECTED_RESULT:outer.expected_result,APPROVALS:outer.approvals,CHILD_CONTROLS:outer.child_intakes,PARENT_ANCESTRY:profile.parent_ancestry};
 for(const [k,v]of Object.entries(wrapperConstants))checked("wrapper.constant."+k,same(val("hosted_wrapper",k),v));
 checked("wrapper.old_parent_and_result_guard",val("hosted_wrapper","PARENT_INTAKE")===pin("validator").sha256&&val("hosted_wrapper","RESULT_INTAKE")===pin("validator").sha256);
 checked("wrapper.current_child_guard",val("hosted_wrapper","CURRENT_CHILD_INTAKE")===pin("reuse_adapter").sha256);
 checked("wrapper.current_composer_guard",val("hosted_wrapper","CURRENT_RESULT_INTAKE")===pin("composer_source").sha256&&outer.result_intake.controller_bytes===pin("composer_source").bytes);
 checked("wrapper.runner_hash_bytes",outer.runner.sha256===pin("hosted_wrapper").sha256&&outer.runner.bytes===pin("hosted_wrapper").bytes);
 checked("wrapper.current_transport_guard",val("hosted_wrapper","INPUT_TRANSPORT")===pin("transport").sha256&&val("hosted_wrapper","OUTPUT_TRANSPORT")===pin("output_transport").sha256);
 checked("composer.own_plan",plan.intake_sha256===pin("composer_source").sha256&&plan.intake_path===val("composer_source","SELF_PATH"));
 checked("composer.profile_pin",plan.composition_profile.sha256===pin("composition_profile").sha256&&plan.composition_profile.bytes===pin("composition_profile").bytes);
 checked("output_transport.only_current_path_hash_status",val("output_transport","INTAKE_PATH")===plan.intake_path&&val("output_transport","INTAKE_SHA")===pin("composer_source").sha256&&val("output_transport","INTAKE_STATUS")===val("composer_source","INTAKE_STATUS"));
 checked("adapter.old279f_pin",val("reuse_adapter","PRIOR_SIXTH625_AFTER622_SHA")===pin("validator").sha256&&val("reuse_adapter","PRIOR_SIXTH625_AFTER622_BYTES")===pin("validator").bytes);
 const sp=val("reuse_adapter","SIXTH625_PARENT_PROFILE");
 checked("adapter.exact625_profile",sp.pairs===625&&sp.source_plan_bytes===pin("common_plan").bytes&&sp.intake_receipt_sha256===pin("common_receipt").sha256&&sp.intake_receipt_bytes===pin("common_receipt").bytes&&sp.modules_sha256===profile.parent.map.sha256&&sp.modules_bytes===profile.parent.map.bytes&&sp.serial_native_edges===3&&sp.maximum_effective_ancestry_depth===19);
 checked("adapter.historical_profiles_unchanged",same(val("validator","HISTORICAL_PARENT_PROFILES"),val("reuse_adapter","HISTORICAL_PARENT_PROFILES"))&&same(val("validator","CARRY624_PARENT_PROFILE"),val("reuse_adapter","CARRY624_PARENT_PROFILE")));
 const unchangedRequired=["batch_context","bind_recursive","native_source_verify","verify_result","recovered","verify_storage","continued_ancestry","_validated_parent_context","_parent_result_identity"];
 for(const n of unchangedRequired)checked("adapter.required_unchanged."+n,fn("validator",n)===fn("reuse_adapter",n));
 has("O06_07","reuse_adapter","parent_recovered",["old_plan[\"intake_sha256\"] == PRIOR_SIXTH625_AFTER622_SHA","prior_sixth625_after622_helper()"]);
 has("O08","reuse_adapter","_validated_parent_context",["_PARENT_REUSE_MARKER","\"utility_module\": util","\"snapshot_json\": json.dumps(expected_snapshot, sort_keys=True)","\"result_identity\": _parent_result_identity(result)","parent_recovered(directory, old_plan, util, depth)"]);
 has("O09","composer_source","recover_shared_sixth",["baseline[\"modules\"] == fixed_map","metadata_json = json.dumps(metadata, sort_keys=True, allow_nan=False)","relocated[\"payload\"] = clone / \"payload\"","relocated[\"receipt_path\"] = clone / \"intake_receipt.json\"","prior._parent_result_identity(restored) == context[\"result_identity\"]","subtree_snapshot(snapshots[cid], \"parent_intake\") == snapshots[\"parent\"]","validated_parent=current_context"]);
 has("O10","composer_source","recovered",["result = validate_inputs(roots, plan, util, docs, snapshots, depth)","verify_output(directory, plan, result, snapshots, receipt)","tree_snapshot(root) == snapshots[key]"]);
 has("O11","hosted_wrapper","intake",["for cid in (\"upper\", \"seventh\")","\"fixed-original-\" + cid + \"-on625\"","\"--parent-intake\", str(c[\"root\"] / \"accepted625/intake\")","\"fixed-upper-seventh-common625-compose\"","\"--child-intake\", \"upper=\"","\"--child-intake\", \"seventh=\""]);
 has("O13_14","composer_source","validate_inputs_phase",["nonce = os.urandom(32).hex()","maximum = 64 * 1024**2","os.pipe()","pid = os.fork()","sort_keys=False","json.dumps(round_trip, sort_keys=False, allow_nan=False)","os.WIFEXITED(status) and os.WEXITSTATUS(status) == 0","packet[\"nonce\"] == nonce","packet[\"binding_sha256\"] == binding","os.kill(pid, signal.SIGKILL)","os.waitpid(pid, 0)","\"caller_wall_limit_reset\": False","\"persisted_validation_receipt_reused\": False"]);
 has("O12_23","hosted_wrapper","actual_intake",["all(modules[name] == item for name, item in old_modules.items())","modules[name] == fixed[\"expected_complete_original_record\"]","rec[\"compilers_invoked\"] == rec[\"checkers_invoked\"] == rec[\"graph_queries_invoked\"] == 0","rec[\"native_serial_edges_added_by_composition\"] == 0","\"maximum_effective_ancestry_depth\": 21","cohorts[cid][\"original_context_relabelled\"] is False"]);
 checked("composer.runtime_guard_unchanged",fn("composer_source","runtime_guard")===fn("fifth_split_source","runtime_guard"));
 checked("O15_fixed_limits",same(outer.limits,obj("seventh_intake_outer").limits)&&outer.limits.cpu_seconds===1200&&outer.limits.address_space_bytes===8589934592&&outer.limits.cpu_affinity_count===1&&outer.limits.intake_wall_seconds===3600);
 checked("O16_explicit_CPU_qualification",contract.resource_contract.aggregate_cpu_accounting_changed===true||JSON.stringify(contract.resource_contract).includes("SEPARATE")||JSON.stringify(contract.resource_contract).includes("separate"));
 checked("O17_fixed_storage",plan.storage.maximum_copy_bytes===25598848712&&plan.storage.minimum_free_after_bytes===268435456&&same(plan.storage,obj("upper_child_plan").storage)&&same(plan.storage,obj("seventh_child_plan").storage));
 checked("O20_input_transport_unchanged",pin("transport").git_blob==="39b5d8e10f8d772e7acc0b05b42ee113174d4fd7");
 checked("O21_actual_outputs_null",Object.values(profile.actual_output).every(x=>x===null)&&outer.expected_result.actual_output===null);
 checked("O22_not_serial_batch",fn("hosted_wrapper","actual_intake").includes("not any(key in rec for key in (\"master\", \"chain_length\", \"completed_targets\", \"workflow_run\"))"));
 checked("O23_no_new_credit",Object.values(profile.proof_actions).every(x=>x===0));
 checked("O25_obligation_inventory",contract.obligations.length===26&&contract.obligations.every((x,i)=>x.id==="O"+String(i+1).padStart(2,"0")));
 checked("O26_author_actions",Object.values(input.author_actions).every(x=>x===0));
 const leaves=runtime.leaves,pathSet=new Set(leaves.map(x=>x.path));
 checked("runtime181_count",leaves.length===181&&pathSet.size===181&&runtime.total_paths===181);
 checked("runtime33ordinary148opaque",leaves.filter(x=>x.opaque).length===148&&leaves.filter(x=>!x.opaque).length===33);
 checked("runtime.fixed_parent",runtime.fixed_parent.commit===input.fixed_parent&&runtime.fixed_parent.tree===input.fixed_parent_tree);
 const wf=body("workflow"),start=wf.indexOf("          sparse-checkout: |\n"),end=wf.indexOf("          sparse-checkout-cone-mode:",start);
 checked("workflow_sparse_block",start>=0&&end>start);
 const selectors=wf.slice(start,end).split("\n").filter(l=>/^            \//.test(l)).map(l=>l.trim().slice(1));
 checked("workflow181_selectors",same(selectors,[...pathSet].sort())||same(selectors,leaves.map(x=>x.path)));
 for(const l of leaves){checked("runtime.path."+l.path,!l.path.startsWith("/")&&l.path.split("/").every(p=>p&&p!=="."&&p!=="..")&&l.mode==="100644"&&l.type==="blob");checked("runtime.pin."+l.path,/^[0-9a-f]{40}$/.test(l.pin.git_blob)&&/^[0-9a-f]{64}$/.test(l.pin.sha256)&&Number.isSafeInteger(l.pin.bytes)&&l.pin.bytes>0);
  if(!l.opaque){const t=byHash.get(l.pin.git_blob);checked("runtime.ordinary_body."+l.path,typeof t==="string");if(t!==undefined)identity("runtime.ordinary_identity."+l.path,t,l.pin);}
 }
 checked("workflow.outer_hash",wf.includes(pin("outer_plan").sha256));
 checked("workflow.wrapper_hash_bytes",wf.includes("assert source.stat().st_size==runner['bytes']")&&wf.includes("assert hashlib.sha256(source.read_bytes()).hexdigest()==runner['sha256']")&&outer.runner.sha256===pin("hosted_wrapper").sha256&&outer.runner.bytes===pin("hosted_wrapper").bytes);
 checked("workflow.fixed_security",wf.includes("contents: read")&&wf.includes("persist-credentials: false")&&wf.includes("cancel-in-progress: false")&&wf.includes("timeout-minutes: 140")&&wf.includes("PYTHONOPTIMIZE: '0'"));
 checked("workflow.sole_branch",wf.includes("branches: ["+input.branch+"]")&&wf.includes("github.ref == 'refs/heads/"+input.branch+"'"));
 for(const cid of ["upper","seventh"]){const a=outer.artifacts.original_results[cid],child=obj(cid+"_child_plan");checked("transport."+cid+".exact_native_zip",same(a.archive,{bytes:child.transport_artifact.bytes,sha256:child.transport_artifact.sha256}));
  const rr=cid==="upper"?"upper_reassembler":"seventh_reassembler_current";
  checked("transport."+cid+".original_manifest",body(rr).includes(a.outer_manifest.sha256)&&body(rr).includes(String(a.outer_manifest.bytes)));
  checked("transport."+cid+".zip_pin",body(rr).includes(a.archive.sha256)&&body(rr).includes(String(a.archive.bytes)));
  checked("transport."+cid+".directory_pin",body(rr).includes(a.directory.sha256)&&body(rr).includes(String(a.directory.bytes)));
 }
 const bad=rows.filter(x=>!x.pass);
 return{schema:"p196.e8-upper-seventh627-full-static-checks.v1",status:bad.length?"FAIL":"PASS_STATIC_SOURCE_CONTROL_AND_BINDING",passed:rows.length-bad.length,failed:bad.length,counts:{declarations:total,unchanged,changed,added,required105_edges:edges,runtime_paths:leaves.length},qualification:{python_execution:false,compiler_execution:false,proof_replay:false,old625_full_binding_authority_reused:true,new_625_master_or_map_read:false,new627_output:false,canonical_physical_review_separate:true},checks:rows};
}