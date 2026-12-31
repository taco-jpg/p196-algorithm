function buildOriginalResidualFive165Projection(I,U){
 const checks=[];function check(name,pass){checks.push({name,pass:!!pass});if(!pass)throw Error(name);}
 const V=I.receipt_result,C=I.custody_result,P=I.publication,plan=I.plan,parent=I.parent_projection,context=I.source_context;
 check("actual completed custody",C.status==="ACTUAL_ORIGINAL_CUSTODY_PASS"&&C.checks.length>0&&C.checks.every(r=>r.pass));
 check("actual complete receipt checks",V.checks.length>0&&V.checks.every(r=>r.pass)&&V.original_postcheck.status==="passed"&&V.original_postcheck.selected_original_count===165);
 check("exact source and attempt joins",C.source===I.source&&String(C.run_id)===String(I.run_id)&&String(C.attempt)===String(I.attempt)&&P.source_commit===I.source&&String(P.run_id)===String(I.run_id)&&String(P.attempt)===String(I.attempt));
 check("same original actual index",V.index_pin.blob===I.pins["FILE_INDEX.json"].blob&&U.eq(V.index_pin,I.pins["FILE_INDEX.json"]));
 const index=JSON.parse(I.raw["FILE_INDEX.json"]);
 check("exact165 original selection",plan.accepted_members.length===165&&U.eq(plan.accepted_order,plan.accepted_members.map(r=>r.module))&&U.eq(plan.accepted_order,context.original_order));
 const byModule=new Map(context.nodes.map(n=>[n.module,n])),oldNodes=plan.accepted_order.map(m=>byModule.get(m));
 check("all original nodes retained literally",oldNodes.every(n=>n&&n.original_record&&n.object)&&new Set(oldNodes.map(n=>n.module)).size===165);
 for(const old of plan.accepted_members){
   const node=byModule.get(old.module),authority=node.original_record;
   check("literal original source and object "+old.module,["source","object"].every(k=>["blob","bytes","sha256"].every(f=>!Object.hasOwn(node[k],f)||old[k][f]===node[k][f])));
   check("literal historical trace presence "+old.module,old.trace_field_present===Object.hasOwn(authority,"trace")&&(old.trace_field_present?old.trace_field_value===authority.trace&&authority.trace===null:!Object.hasOwn(old,"trace_field_value")));
   check("literal source-node trace presence "+old.module,old.source_node_trace_field_present===Object.hasOwn(node,"trace")&&(old.source_node_trace_field_present?old.source_node_trace_field_value===node.trace&&node.trace===null:!Object.hasOwn(old,"source_node_trace_field_value")));
 }
 check("all165 exact current original members retained",parent.module_members.length===165&&plan.accepted_members.every((r,i)=>r.module===parent.selected_original_order[i]&&r.provider_selector==="/module_members/"+i&&U.eq(r.complete_member_record,parent.module_members[i])));
 check("one exact C423 existing original archive",plan.original_archives.length===1&&U.eq(plan.original_archives[0],parent.archive));
 check("literal preceding156 original nodes",U.eq(oldNodes.slice(0,156),parent.historical_original156_nodes));
 check("literal nine preceding original acceptance records",parent.accepted_members.length===9&&U.eq(oldNodes.slice(156).map(n=>n.original_record),parent.accepted_members));
 for(let i=0;i<9;i++){const n=oldNodes[156+i],a=parent.accepted_members[i],admission=parent.original_acceptances[n.module];check("preceding complete original node "+n.module,U.eq(n.source,a.source)&&U.eq(n.object,a.object)&&U.eq(n.imports,a.imports)&&n.trace===null&&U.eq(admission.pin,a.acceptance)&&admission.complete_record.status==="passed");}
 check("literal current original qualification",context.current_original165_qualification===parent.qualification);
 check("literal plan and context historical qualification",U.eq(plan.original_historical_qualification,context.historical_qualification));
 check("literal inherited cross-run historical qualification",context.current_EightSeven_cross_run_qualification===parent.historical_qualification);
 const generic=oldNodes[132];
 check("cross-run generic original completion retained",U.eq(generic,parent.historical_original156_nodes[132]));
 const eightSeven=oldNodes[155],admission=parent.inherited_original_acceptances[eightSeven.module];
 check("EightSeven cross-run admission retained",U.eq(eightSeven.original_record.acceptance,admission.pin)&&U.eq(context.current_EightSeven_admission,admission.pin)&&eightSeven.original_record.verification_scope==="AUDIT_ONLY_CROSS_RUN_COMPLETION");
 check("EightSeven original stage qualification retained",eightSeven.original_record.source_compilations===0&&eightSeven.original_record.official_replay_invocations===0&&eightSeven.original_record.new_audit_invocations===1&&eightSeven.original_record.original_proof_stage_evidence.same_object_post_replay_check_reached===true&&eightSeven.original_record.original_proof_stage_evidence.final_original_post_audit_check_reached===false);
 check("no strengthening of historical four absent Git fields",oldNodes.filter(n=>!Object.hasOwn(n.object,"blob")&&!Object.hasOwn(n.object,"git_blob")).length===4);
 const modesNode=byModule.get("P196.Actual196FourteenSourceEighteenOneGrowingModes"),priorModes=parent.historical_original156_nodes.find(n=>n.module===modesNode.module);
 check("literal original Modes source/object authority preserved",U.eq(modesNode,priorModes));
 check("original Modes historical qualification not strengthened",U.eq(context.historical_qualification.modes,modesNode.original_record.qualifications));
 check("all actual accepted outcomes are complete",V.accepted_members.length===V.outcomes.filter(o=>o.status==="ACCEPTED").length&&V.accepted_members.every(r=>V.outcomes.some(o=>o.module===r.module&&o.status==="ACCEPTED"&&o.acceptance?.pin.blob===r.acceptance.blob)));
 const a=P.archive;
 const archive={id:I.archive_id,format:"tar.gz",bytes:a.bytes,sha256:a.sha256,source_commit:I.source,evidence_commit:I.evidence_commit,evidence_tree:I.evidence_tree,run_id:String(I.run_id),attempt:String(I.attempt),file_index:I.pins["FILE_INDEX.json"],publication:I.publication_pin,payload_acquisition_in_this_recovery:false,qualification:"Exact original published archive metadata and actual indexed member identities. No opaque archive payload acquisition or decode occurred in this recovery. Member Git hashes do not assert standalone object-blob accessibility."};
 if(a.storage==="concatenated_chunks"){
  check("actual archive descriptor bound",I.descriptor_pin.blob===a.parts_manifest_blob_sha&&I.descriptor_pin.sha256===a.parts_manifest_sha256);
  archive.parts=a.parts.map(p=>({path:p.path,blob:p.blob_sha,bytes:p.bytes,sha256:p.sha256,index:p.index,offset:p.offset}));archive.parts_manifest=I.descriptor_pin;
 }else{
  check("actual single original archive",a.storage==="single_blob"&&typeof a.blob_sha==="string");
  archive.blob={path:a.path,blob:a.blob_sha,bytes:a.bytes,sha256:a.sha256};
 }
 const newModules=V.accepted_members.map(r=>r.module),order=[...plan.accepted_order,...newModules],pool=new Set(order),imports={...Object.fromEntries(plan.accepted_members.map(r=>[r.module,r.imports])),...Object.fromEntries(V.accepted_members.map(r=>[r.module,r.imports]))};
 check("original and new module identities disjoint",new Set(order).size===order.length&&newModules.every(m=>!plan.accepted_order.includes(m)));
 const members=[],reroutes=[],identity_checks=[];
 function currentMember(module,kind,previous){
  const member=(kind==="source"?"target-work/sources/":"target-work/objects/")+module.replaceAll(".","/")+(kind==="source"?".lean":".olean"),p=index.files[member];
  check("actual current "+module+" "+kind,!!p&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&/^[0-9a-f]{40}$/.test(p.blob||"")&&/^[0-9a-f]{64}$/.test(p.sha256||""));
  check("literal identity "+module+" "+kind,["bytes","sha256","blob"].every(k=>!Object.hasOwn(previous,k)||previous[k]===p[k]));
  const row={archive_id:I.archive_id,member,...p};
  identity_checks.push({module,kind,previous,actual:row,pass:true});return row;
 }
 for(const old of plan.accepted_members){
  const row={module:old.module,source:currentMember(old.module,"source",old.source),object:currentMember(old.module,"object",old.object),trace_field_present:old.trace_field_present,source_node_trace_field_present:old.source_node_trace_field_present};
  if(old.trace_field_present)row.trace=old.trace_field_value;
  if(old.source_node_trace_field_present)row.source_node_trace_field_value=old.source_node_trace_field_value;
  members.push(row);reroutes.push({module:old.module,old_source:old.source,old_object:old.object,new_source:row.source,new_object:row.object,historical_record_unchanged:true,proof_processes:0});
 }
 const original_acceptances={};
 for(const accepted of V.accepted_members){
  check("new acceptance archive id literal "+accepted.module,accepted.source.archive_id===I.archive_id&&accepted.object.archive_id===I.archive_id);
  const outcome=V.outcomes.find(o=>o.module===accepted.module),row={module:accepted.module,source:currentMember(accepted.module,"source",accepted.source),object:currentMember(accepted.module,"object",accepted.object),trace:null};
  check("new complete acceptance literal member "+accepted.module,U.eq(row.source,accepted.source)&&U.eq(row.object,accepted.object));
  members.push(row);original_acceptances[accepted.module]={pin:outcome.acceptance.pin,complete_record:outcome.acceptance.record};
 }
 for(let i=0;i<order.length;i++){
  const m=order[i];check("exact closed import list "+m,Array.isArray(imports[m])&&imports[m].filter(d=>d.startsWith("P196.")).every(d=>pool.has(d)&&order.indexOf(d)<i));
 }
 const minimalSet=new Set();function visit(m){if(minimalSet.has(m))return;check("accepted dependency exists "+m,pool.has(m));minimalSet.add(m);for(const d of imports[m])if(d.startsWith("P196."))visit(d);}newModules.forEach(visit);
 const minimal=order.filter(m=>minimalSet.has(m));
 const edges=order.flatMap(m=>imports[m].filter(d=>d.startsWith("P196.")).map(d=>[m,d]));
 const minimalEdges=edges.filter(([m])=>minimalSet.has(m));
 const excluded=V.outcomes.filter(o=>o.status!=="ACCEPTED").map(o=>({module:o.module,source:o.source,status:o.status,state:o.state,stages:o.stages,skip:o.skip||null,failure:o.failure||null,eligible:false,reason:"No complete original compile, same-object official replay and imported full-type/axiom audit acceptance."}));
 check("no failed or uninvoked target in pool",excluded.every(o=>!pool.has(o.module)));
 check("all source object records have actual indexed identities",members.length===165+newModules.length&&identity_checks.length===2*members.length);
 check("none of original165 reexecuted",V.scheduler.accepted_dependency_rebuilds===0&&V.scheduler.accepted_dependency_replays===0&&V.original_postcheck.accepted_dependency_rebuilds===0&&V.original_postcheck.accepted_dependency_replays===0);
 return{schema:"R94_C424_ORIGINAL_RESIDUAL_FIVE_RESTORE_ONLY_PROJECTION_V1",status:"ACTUAL_ORIGINAL_OBJECTS_ONLY_NO_PROOF_REEXECUTION",source_run:{source_commit:I.source,evidence_commit:I.evidence_commit,evidence_tree:I.evidence_tree,run_id:String(I.run_id),attempt:String(I.attempt)},accepted_members:V.accepted_members,original_acceptances,archive,original165_source_context:I.source_context_pin,previous_original165_projection:I.parent_projection_pin,historical_original165_members:plan.accepted_members,historical_original165_nodes:oldNodes,inherited_original_acceptances:Object.fromEntries(Object.entries({...parent.inherited_original_acceptances,...parent.original_acceptances}).filter(([module])=>plan.accepted_order.includes(module))),historical_qualification:plan.original_historical_qualification,parent_historical_qualification:parent.historical_qualification,selected_original_order:order,module_members:members,imports,provider_pool:{modules:order.length,project_edges:edges.length,topological_order:order,edges},minimal_new_accepted_closure:{roots:newModules,modules:minimal.length,project_edges:minimalEdges.length,topological_order:minimal,edges:minimalEdges},exact_reroutes:reroutes,identity_checks,counts:{new_accepted_modules:newModules.length,new_theorem_endpoints:V.accepted_endpoint_count,new_full_explicit_inputs:V.accepted_full_explicit_inputs,restored_original_members:members.length,source_object_identities:members.length*2,null_traces:members.filter(r=>Object.hasOwn(r,"trace")&&r.trace===null).length,absent_trace_fields:members.filter(r=>!Object.hasOwn(r,"trace")).length,historical_source_node_null:36,historical_source_node_absent:129,retained_trace_payloads:0,source_bytes:members.reduce((n,r)=>n+r.source.bytes,0),object_bytes:members.reduce((n,r)=>n+r.object.bytes,0),trace_bytes:0},excluded_failed_or_uninvoked:excluded,receipt_verification:I.receipt_result_pin,custody_verification:I.custody_result_pin,projection_checks:checks,qualification:"All165 inherited source/object/history records and original nodes remain literal under historical_original165_members and historical_original165_nodes, with the complete previous165 projection linked. All156 earlier nodes, including the generic and EightSeven cross-run completions, and the nine C423 complete original admissions retain their exact records. Current archive identities transport only the same bytes after actual postcheck verification and never strengthen historical missing Git fields, trace145 null/20 absent or source-node36 null/129 absent. ModesC5 keeps its historical18-query and canonical qualification; the five main accepted providers retain original authorities. Newly accepted current modules require all original strict compile, same-object official replay and full imported type/axiom audit stages. No archive payload decoding, source recompilation or old proof replay occurs during metadata recovery. Canonical active integration remains separate; P196 is unresolved.",p196:"UNRESOLVED"};
}