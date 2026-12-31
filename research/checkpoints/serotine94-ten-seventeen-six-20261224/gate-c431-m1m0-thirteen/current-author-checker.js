function validateCurrentRepair13(input,U){
 const checks=[],check=(label,pass,detail)=>checks.push({label,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(label,a,b)=>check(label,U.eq(a,b));
 const {manifest:M,plan:P,dispatch:D,context:C,catalog:CAT,source_plan:S,routes:R,bindings:B,restoration_map:RM,owner:O,prior_context:OLD,prior_catalog:OC,prior_manifest:OM,sparse:SP,acceptance_basis:AB,tree_readback:T}=input.json;
 const targetSet=new Set(M.targets.map(t=>t.module)),nodes=new Map(C.nodes.map(n=>[n.module,n]));
 check("manifest current schema",M.schema==="P196_C431_M1M0_THIRTEEN_ORIGINAL171_ACTUAL_V1");
 eq("manifest scope",M.scope,{target_modules:13,theorem_endpoints:29,full_explicit_inputs:212,import_only_originals:171});
 eq("original strict leaf authority unchanged",M.function_reuse,OM.function_reuse);
 eq("runtime identity unchanged",M.runtime,OM.runtime);eq("limits unchanged",M.limits,OM.limits);
 check("no source accepted rerun",M.accepted_provider_rebuilds===0&&M.accepted_provider_replays===0&&M.unknown_source_attempts_restarted===0);
 check("whole graph counts",C.nodes.length===184&&C.selected_original_order.length===171&&C.pending_modules.length===13&&C.project_edges.length===300&&C.standard_import_edges.length===39&&C.holes.length===0);
 eq("project edges literal",C.project_edges,OLD.project_edges);eq("standard edges literal",C.standard_import_edges,OLD.standard_import_edges);eq("topological order literal",C.topological_order,OLD.topological_order);
 eq("pending selection order",C.pending_modules,M.targets.map(t=>t.module));eq("dispatch target order",D.selected_order,C.pending_modules);eq("plan order",P.target_order,D.selected_order);
 eq("source plan order",S.target_order,D.selected_order);eq("catalog order",CAT.targets.map(t=>t.module),D.selected_order);
 eq("plan manifest targets",P.targets,M.targets);eq("original rows",P.accepted_members,R.rows);
 eq("original order",P.original_order,C.selected_original_order);eq("ready order",RM.selected_original_order,C.selected_original_order);
 eq("current archive only",P.original_archives,[O.archive]);eq("routes archive",R.archives,[O.archive]);eq("binding archives",B.archives,R.archives);
 check("global195 count",O.provider_nodes.length===195&&O.module_members.length===195&&O.historical_original192_prefix_count===192);
 eq("current3 restored order",O.selected_original_order.slice(192),D.completed_acceptances.map(r=>r.module));
 check("three complete current admissions",O.accepted_members.length===3&&Object.keys(O.original_acceptances).length===3);
 check("all current original3 selected restoration only",O.accepted_members.every(x=>C.selected_original_order.includes(x.module)&&!targetSet.has(x.module)));
 eq("historical qualifications exact",R.historical_qualification,O.historical_qualification);eq("parent historical qualifications exact",R.parent_historical_qualification,O.parent_historical_qualification);eq("historical13 records literal",R.historical13_qualifications_and_routes_literal,O.historical13_routes_literal);
 eq("unselected24 exact",RM.retained_unselected_original24_members_literal,O.retained_unselected_original24_members);
 check("no selected historical carrier",R.historical_routes.length===0&&RM.historical_routes.length===0);
 const identity=r=>{const x={bytes:r.bytes,sha256:r.sha256};if(r.blob||r.git_blob)x.blob=r.blob||r.git_blob;return x;};
 const actualIndex=input.json.current_file_index;let trace=0,nodeTrace=0;
 const moduleSet=new Set(C.nodes.map(n=>n.module)),edge=[];
 for(const n of C.nodes)for(const d of n.imports)if(moduleSet.has(d))edge.push([n.module,d]);
 eq("whole current import graph",edge.slice().sort(),C.project_edges.slice().sort());
 for(const [i,row] of R.rows.entries()){
  const n=nodes.get(row.module),oi=row.route.original_owner_index,member=O.module_members[oi],prefix=row.module+" ";
  check(prefix+"owner index",O.selected_original_order[oi]===row.module&&member.module===row.module);
  eq(prefix+"whole node conserved",n,O.provider_nodes[oi]);
  eq(prefix+"whole original record",n.original_record,O.provider_nodes[oi].original_record);
  eq(prefix+"operative member",row.complete_member_record,member);
  eq(prefix+"imports",row.imports,n.imports);
  check(prefix+"context selector",row.literal_context_selector==="/nodes/"+C.nodes.findIndex(x=>x.module===row.module));
  check(prefix+"owner selector",row.provider_selector==="/module_members/"+oi&&row.original_record_selector==="/provider_nodes/"+oi+"/original_record");
  eq(prefix+"projection authority",row.provider,R.authority_projection);eq(prefix+"record authority",row.original_record_authority,R.authority_projection);
  check(prefix+"record trace field",row.trace_field_present===Object.hasOwn(n.original_record,"trace"));
  check(prefix+"node trace field",row.source_node_trace_field_present===Object.hasOwn(n,"trace"));
  if(row.trace_field_present){trace++;check(prefix+"null record trace",row.trace===null&&row.trace_field_value===null&&n.original_record.trace===null);}else check(prefix+"absent trace retained",!Object.hasOwn(row,"trace")&&!Object.hasOwn(row,"trace_field_value"));
  if(row.source_node_trace_field_present){nodeTrace++;check(prefix+"null node trace",n.trace===null&&row.source_node_trace_field_value===null);}else check(prefix+"absent node trace retained",!Object.hasOwn(row,"source_node_trace_field_value"));
  eq(prefix+"binding projection",B.rows[i],Object.fromEntries(["module","literal_context_selector","provider","provider_selector","original_record_authority","original_record_selector","trace_field_present","source_node_trace_field_present","route"].map(k=>[k,row[k]])));
  check(prefix+"archive route",row.route.kind==="existing_archive_member"&&row.route.archive_id===O.archive.id);
  eq(prefix+"ready map member",RM.original_current_routes[i].operative_member_literal,member);
  eq(prefix+"ready source route",RM.original_current_routes[i].source_route,row.route.source_route);eq(prefix+"ready object route",RM.original_current_routes[i].object_route,row.route.object_route);
  for(const kind of ["source","object"]){
   eq(prefix+kind+" exact current member",row[kind],member[kind]);
   const original=n.original_record;
   const a=row.module==="P196.Actual196FourteenSourceEighteenOneGrowingModes"?original.complete_selected_original[kind]:
    ["P196.Actual196FourteenSourceEighteenOneNongrowing","P196.Actual196FourteenSourceEighteenNongrowingReturn"].includes(row.module)?original[kind+"_pin"]:
    row.module==="P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"?original[kind==="source"?"source":"original_object"]:original[kind];
   check(prefix+kind+" original identity",Object.entries(identity(a)).every(([k,v])=>identity(row[kind])[k]===v));
   check(prefix+kind+" node identity",Object.entries(identity(n[kind])).every(([k,v])=>identity(row[kind])[k]===v));
   eq(prefix+kind+" actual FILE_INDEX identity",identity(actualIndex.files[row[kind].member]),identity(row[kind]));
   check(prefix+kind+" canonical member",row[kind].member==="target-work/"+(kind==="source"?"sources":"objects")+"/"+row.module.replaceAll(".","/")+(kind==="source"?".lean":".olean"));
  }
  check(prefix+"no pending imports",row.imports.every(m=>!targetSet.has(m)));
 }
 check("trace counts preserved",trace===142&&nodeTrace===33);
 const oldTargets=new Map(OM.targets.map(t=>[t.module,t]));
 let endpoints=0,full=0,pred=0;
 for(const [i,t] of M.targets.entries()){
  const n=nodes.get(t.module),source=S.selected_targets[i],catalog=CAT.targets[i],old=oldTargets.get(t.module),prefix=t.module+" ";
  check(prefix+"pending object absent",n.object===undefined||n.object===null);
  eq(prefix+"selected source node",identity(t.source),identity(n.source));eq(prefix+"catalog source",t.source,catalog.source);
  eq(prefix+"source plan pin",t.source,source.source);eq(prefix+"audit literal",t.audit,old.audit);
  eq(prefix+"imports literal",t.imports,old.imports);eq(prefix+"all endpoint contracts literal",t.endpoints,old.endpoints);
  check(prefix+"full inputs unchanged",t.full_explicit_inputs===old.full_explicit_inputs);
  eq(prefix+"source complete",input.raw_by_blob[t.source.blob],n.complete_source_raw);
  eq(prefix+"source plan complete",source.complete_source_raw,n.complete_source_raw);eq(prefix+"catalog complete",catalog.complete_source_raw,n.complete_source_raw);
  eq(prefix+"audit complete",input.raw_by_blob[t.audit.blob],source.complete_audit_raw);eq(prefix+"catalog audit complete",catalog.complete_audit_raw,source.complete_audit_raw);
  eq(prefix+"source endpoints",source.endpoints.map(e=>e.qualified_name),t.endpoints);eq(prefix+"catalog endpoints",catalog.endpoint_queries.map(e=>e.name),t.endpoints);
  check(prefix+"source full arity",source.endpoints.reduce((s,e)=>s+e.full_inputs,0)===t.full_explicit_inputs);
  check(prefix+"catalog full arity",catalog.endpoint_queries.reduce((s,e)=>s+e.full_explicit_inputs,0)===t.full_explicit_inputs);
  eq(prefix+"pending dependency map",P.pending_dependencies[t.module],t.imports.filter(m=>targetSet.has(m)));
  check(prefix+"dependency precedes target",P.pending_dependencies[t.module].every(m=>D.selected_order.indexOf(m)<i));
  endpoints+=t.endpoints.length;full+=t.full_explicit_inputs;pred+=t.predicate_checks;
 }
 check("full audit scope29/212/15",endpoints===29&&full===212&&pred===15);
 eq("original16 remaining order",D.selected_order,OM.targets.filter(t=>!O.original_acceptances[t.module]).map(t=>t.module));
 check("actual partition2/11/3",D.consumed_failures.length===2&&D.preceding_zero_invocation_skips.length===11&&D.completed_acceptances.length===3);
 const scheduler=input.json.scheduler,states=new Map(scheduler.target_states.map(s=>[s.module,s]));
 eq("original failed order",scheduler.failed_modules,D.consumed_failures.map(f=>f.module));
 eq("original skipped order",scheduler.skipped_modules,D.preceding_zero_invocation_skips.map(s=>s.module));
 eq("original accepted order",scheduler.accepted_modules,D.completed_acceptances.map(s=>s.module));
 check("original actual scheduler partial",scheduler.status==="FAILED_WITH_PARTIAL_ACCEPTANCE"&&scheduler.global_integrity_confirmed===true&&scheduler.unrun_modules.length===0);
 check("original actual postcheck passed",input.json.postcheck.status==="passed"&&input.json.postcheck.selected_original_count===168);
 for(const item of D.consumed_failures){
  const t=M.targets.find(t=>t.module===item.module),prefix=item.module+" measured ";
  eq(prefix+"state",item.actual_state,states.get(item.module));eq(prefix+"old target",item.old_target,oldTargets.get(item.module));
  eq(prefix+"current source",item.new_source,t.source);check(prefix+"old source excluded",item.old_source.blob!==t.source.blob&&!item.old_source_reentry_authorized);
  eq(prefix+"same audit",item.audit,t.audit);
  eq(prefix+"failure raw",JSON.parse(input.raw_by_blob[item.failure.pin.blob]),item.failure.record);
  eq(prefix+"receipt raw",JSON.parse(input.raw_by_blob[item.compile.receipt.blob]),item.compile.record);
  check(prefix+"actual failed stage",item.compile.record.status==="failed"&&item.compile.record.returncode!==0);
  check(prefix+"actual log unchanged",U.bytes(input.raw_by_blob[item.compile.log.blob])===item.compile.record.log_bytes&&U.sha256(input.raw_by_blob[item.compile.log.blob])===item.compile.record.log_sha256);
  check(prefix+"peer bound",M.source_peers.some(p=>U.eq(p,item.repair.independent_peer)));
 }
 for(const item of D.preceding_zero_invocation_skips){
  const prefix=item.module+" skipped ";
  eq(prefix+"state",item.actual_state,states.get(item.module));
  eq(prefix+"whole target literal",item.old_target,M.targets.find(t=>t.module===item.module));
  eq(prefix+"actual receipt",JSON.parse(input.raw_by_blob[item.skip.pin.blob]),item.skip.record);
  check(prefix+"zero entry",item.skip.record.status==="SKIPPED_PENDING_DEPENDENCY"&&item.skip.record.proof_stage_invocations===0&&item.proof_stage_invocations===0);
 }
 for(const item of D.completed_acceptances){
  const a=O.original_acceptances[item.module],record=JSON.parse(input.raw_by_blob[item.acceptance.blob]),prefix=item.module+" accepted ";
  eq(prefix+"whole receipt",record,a.complete_record);eq(prefix+"pin",item.acceptance,a.pin);
  check(prefix+"same object original",record.status==="passed"&&record.same_object_preserved===true&&record.run_id==="52900200409"&&record.source_commit==="490643de4b53852530ef06456b474ca3c8362dfe");
  check(prefix+"restoration only",C.selected_original_order.includes(item.module)&&!targetSet.has(item.module)&&item.selected_for_current_restoration===true);
 }
 function inverse(label,row){let s=row.complete_before;for(const [i,e] of row.edits.entries()){check(label+" forward span"+i,s.slice(e.start,e.start+e.before.length)===e.before);s=s.slice(0,e.start)+e.after+s.slice(e.start+e.before.length);}eq(label+" whole forward",s,row.complete_after);for(const [i,e] of [...row.edits].reverse().entries()){check(label+" reverse span"+i,s.slice(e.start,e.start+e.after.length)===e.after);s=s.slice(0,e.start)+e.before+s.slice(e.start+e.after.length);}eq(label+" whole reverse",s,row.complete_before);}
 inverse("runner",input.json.controller_inverse.runner);inverse("publisher",input.json.controller_inverse.publisher);inverse("helper",input.json.helper_inverse);inverse("workflow",input.json.workflow_inverse);
 const runner=input.raw_by_blob[input.pins.runner.blob],pub=input.raw_by_blob[input.pins.publisher.blob],workflow=input.raw_by_blob[input.pins.workflow.blob],helper=input.raw_by_blob[input.pins.helper.blob];
 check("runner manifest schema",runner.includes('assert MANIFEST["schema"]=="'+M.schema+'"'));check("publisher manifest schema",pub.includes('manifest["schema"]=="'+M.schema+'"'));
 check("current initial target count",runner.includes('len(PLAN["targets"])==len(MANIFEST["targets"])==13'));
 check("current source arity field",runner.includes('a["full_explicit_inputs"]==b["full_explicit_inputs"]'));
 check("restoration before pending writes",runner.indexOf("preflight();restore_original171()")<runner.indexOf('data=exact(row["source"]);dest=module_path'));
 const support=["active_tree_unchanged","runtime","proof_environment","check_dependencies","decode_blob","acquire_part","selftest","fresh_acceptance_scan"];
 const functionText=(raw,name)=>{const start=raw.indexOf("def "+name+"(");if(start<0)return null;const tail=raw.slice(start),end=tail.slice(1).search(/\n(?:def |if __name__)/);return end<0?tail:tail.slice(0,end+1);};
 for(const name of support)eq("unchanged supporting function "+name,functionText(runner,name),functionText(input.json.controller_inverse.runner.complete_before,name));
 for(const name of ["transport_pointer","transport_identity","transport_base64","transport_inflate","acquire_original_carrier","original_transport_selftest","acquire_historical_original"])eq("literal transport support "+name,functionText(helper,name),functionText(input.json.helper_inverse.complete_before,name));
 check("sparse guard exact prior",M.sparse_checkout_guard.blob===OM.sparse_checkout_guard.blob);
 eq("sparse complete acceptance list",SP.acceptance_files,AB.acceptance_files.slice().sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0));
 check("sparse137 no omitted acceptance",SP.acceptance_files.length===137&&AB.complete_recursive_tree===true&&AB.truncated===false);
 check("sparse12 parts no remote",SP.archive_inputs.length===12&&SP.remote_only_carrier_inputs.length===0);
 eq("sparse current archive parts",SP.archive_inputs,O.archive.parts);
 eq("sparse runtime files",SP.runtime_paths,M.files.map(p=>p.path).sort());
 check("sparse exact234 paths",SP.checkout_paths.length===234&&new Set(SP.checkout_paths).size===234);
 const ws=workflow.slice(workflow.indexOf("          sparse-checkout: |\n")+28,workflow.indexOf("          sparse-checkout-cone-mode:")).trim().split("\n").map(x=>x.trim().slice(1));
 eq("workflow sparse list exact",ws,SP.checkout_paths);
 check("workflow manifest hash",workflow.includes("P196_EXPECTED_MANIFEST_SHA256: "+input.pins.manifest.sha256));
 check("workflow no cone",workflow.includes("sparse-checkout-cone-mode: false"));
 const triggers=workflow.slice(workflow.indexOf("    paths:\n"),workflow.indexOf("permissions:\n"));
 for(const t of M.targets)check(t.module+" exact source audit triggers",triggers.includes("'"+t.source.path+"'")&&triggers.includes("'"+t.audit.path+"'"));
 for(const a of D.completed_acceptances)check(a.module+" accepted trigger excluded",!triggers.includes("'"+a.source.path+"'")&&!triggers.includes("'"+a.audit.path+"'"));
 check("workflow frozen gate cap",workflow.includes("        timeout-minutes: 185"));check("workflow frozen job cap",workflow.includes("    timeout-minutes: 300"));
 check("workflow current result scope",workflow.includes('acceptance["endpoint_count"]==29')&&workflow.includes('acceptance["full_explicit_audit_arguments"]==212')&&workflow.includes('acceptance["fresh_target_imported_audit_processes"]==13'));
 check("workflow guard before preflight",workflow.indexOf('python3 -B "$P196_PACKET/check_sparse_inventory.py"')<workflow.indexOf('python3 -B "$P196_PACKET/run_gate.py" preflight'));
 check("current exact prepared diff",T.counts.ADD===22&&T.counts.MOD===1&&T.counts.DEL===0);
 for(const row of T.checks)check("actual prepared tree "+row.path,row.pass&&row.actual.sha===row.expected.blob&&row.actual.size===row.expected.bytes);
 for(const p of M.files){const raw=input.raw_by_blob[p.blob];check("runtime body "+p.path,typeof raw==="string"&&U.git(raw)===p.blob&&U.bytes(raw)===p.bytes&&U.sha256(raw)===p.sha256);}
 const failures=checks.filter(c=>!c.pass);return{schema:"P196_C431_CURRENT13_AUTHOR_METADATA_RESULT_V1",status:failures.length?"FAIL":"PASS",role:"AUTHOR_CURRENT_METADATA_CHECK_ONLY",checks,counts:{checks:checks.length,pass:checks.length-failures.length,fail:failures.length},scope:M.scope,native_execution:false,proof_execution:false,payload_or_codec_execution:false,prior_author_or_recovery_program_reexecution:false};
}
