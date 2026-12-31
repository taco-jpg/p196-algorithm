function buildOriginalResidualNineteen147Projection(I,U){
 const checks=[];function check(name,pass){checks.push({name,pass:!!pass});if(!pass)throw Error(name);}
 const V=I.receipt_result,C=I.custody_result,P=I.publication,plan=I.plan,parent=I.parent_projection,context=I.source_context;
 check("actual completed custody",C.status==="ACTUAL_ORIGINAL_CUSTODY_PASS"&&C.checks.length>0&&C.checks.every(r=>r.pass));
 check("actual complete receipt checks",V.checks.length>0&&V.checks.every(r=>r.pass)&&V.original_postcheck.status==="passed"&&V.original_postcheck.selected_original_count===147);
 check("exact source and attempt joins",C.source===I.source&&String(C.run_id)===String(I.run_id)&&String(C.attempt)===String(I.attempt)&&P.source_commit===I.source&&String(P.run_id)===String(I.run_id)&&String(P.attempt)===String(I.attempt));
 check("same original actual index",V.index_pin.blob===I.pins["FILE_INDEX.json"].blob&&U.eq(V.index_pin,I.pins["FILE_INDEX.json"]));
 const index=JSON.parse(I.raw["FILE_INDEX.json"]);
 check("exact147 original selection",plan.accepted_members.length===147&&U.eq(plan.accepted_order,plan.accepted_members.map(r=>r.module))&&U.eq(plan.accepted_order,context.original_order));
 const byModule=new Map(context.nodes.map(n=>[n.module,n])),oldNodes=plan.accepted_order.map(m=>byModule.get(m));
 check("all original nodes retained literally",oldNodes.every(n=>n&&n.original_record&&n.object)&&new Set(oldNodes.map(n=>n.module)).size===147);
 for(const old of plan.accepted_members){
   const node=byModule.get(old.module),authority=node.original_record;
   check("literal original source and object "+old.module,["source","object"].every(k=>["blob","bytes","sha256"].every(f=>!Object.hasOwn(node[k],f)||old[k][f]===node[k][f])));
   check("literal historical trace presence "+old.module,old.trace_field_present===Object.hasOwn(authority,"trace")&&(old.trace_field_present?old.trace_field_value===authority.trace&&authority.trace===null:!Object.hasOwn(old,"trace_field_value")));
   check("literal source-node trace presence "+old.module,old.source_node_trace_field_present===Object.hasOwn(node,"trace")&&(old.source_node_trace_field_present?old.source_node_trace_field_value===node.trace&&node.trace===null:!Object.hasOwn(old,"source_node_trace_field_value")));
 }
 check("all147 exact current original members retained",parent.module_members.length===147&&plan.accepted_members.every((r,i)=>r.module===parent.selected_original_order[i]&&r.provider_selector==="/module_members/"+i&&U.eq(r.complete_member_record,parent.module_members[i])));
 check("one exact C419 original archive",plan.original_archives.length===1&&U.eq(plan.original_archives[0],parent.archive));
 check("literal preceding138 original nodes",U.eq(oldNodes.slice(0,138),parent.historical_original138_nodes));
 check("literal nine preceding original acceptance records",parent.accepted_members.length===9&&U.eq(oldNodes.slice(138).map(n=>n.original_record),parent.accepted_members));
 for(let i=0;i<9;i++){const n=oldNodes[138+i],a=parent.accepted_members[i];check("preceding complete original node "+n.module,U.eq(n.source,a.source)&&U.eq(n.object,a.object)&&U.eq(n.imports,a.imports)&&n.trace===null);}
 check("literal current original qualification",context.current_original147_qualification===parent.qualification&&plan.original_historical_qualification===parent.qualification);
 const generic=oldNodes[132];
 check("cross-run generic original completion retained",U.eq(generic,parent.historical_original138_nodes[132]));
 check("no strengthening of historical four absent Git fields",oldNodes.filter(n=>!Object.hasOwn(n.object,"blob")&&!Object.hasOwn(n.object,"git_blob")).length===4);
 const modesNode=byModule.get("P196.Actual196FourteenSourceEighteenOneGrowingModes"),priorModes=parent.historical_original138_nodes.find(n=>n.module===modesNode.module);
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
 check("all source object records have actual indexed identities",members.length===147+newModules.length&&identity_checks.length===2*members.length);
 check("none of original147 reexecuted",V.scheduler.accepted_dependency_rebuilds===0&&V.scheduler.accepted_dependency_replays===0&&V.original_postcheck.accepted_dependency_rebuilds===0&&V.original_postcheck.accepted_dependency_replays===0);
 return{schema:"R94_C421_ORIGINAL_RESIDUAL_NINETEEN_RESTORE_ONLY_PROJECTION_V1",status:"ACTUAL_ORIGINAL_OBJECTS_ONLY_NO_PROOF_REEXECUTION",source_run:{source_commit:I.source,evidence_commit:I.evidence_commit,evidence_tree:I.evidence_tree,run_id:String(I.run_id),attempt:String(I.attempt)},accepted_members:V.accepted_members,original_acceptances,archive,original147_source_context:I.source_context_pin,previous_original147_projection:I.parent_projection_pin,historical_original147_members:plan.accepted_members,historical_original147_nodes:oldNodes,inherited_original_acceptances:Object.fromEntries(Object.entries({...parent.inherited_original_acceptances,...parent.original_acceptances}).filter(([module])=>plan.accepted_order.includes(module))),historical_qualification:plan.original_historical_qualification,selected_original_order:order,module_members:members,imports,provider_pool:{modules:order.length,project_edges:edges.length,topological_order:order,edges},minimal_new_accepted_closure:{roots:newModules,modules:minimal.length,project_edges:minimalEdges.length,topological_order:minimal,edges:minimalEdges},exact_reroutes:reroutes,identity_checks,counts:{new_accepted_modules:newModules.length,new_theorem_endpoints:V.accepted_endpoint_count,new_full_explicit_inputs:V.accepted_full_explicit_inputs,restored_original_members:members.length,source_object_identities:members.length*2,null_traces:members.filter(r=>Object.hasOwn(r,"trace")&&r.trace===null).length,absent_trace_fields:members.filter(r=>!Object.hasOwn(r,"trace")).length,historical_source_node_null:18,historical_source_node_absent:129,retained_trace_payloads:0,source_bytes:members.reduce((n,r)=>n+r.source.bytes,0),object_bytes:members.reduce((n,r)=>n+r.object.bytes,0),trace_bytes:0},excluded_failed_or_uninvoked:excluded,receipt_verification:I.receipt_result_pin,custody_verification:I.custody_result_pin,projection_checks:checks,qualification:"All147 inherited source/object/history records and original nodes remain literal under historical_original147_members and historical_original147_nodes, with the complete previous147 projection linked. The138 prior historical nodes retain their original field presence and qualifications; the nine C419 complete acceptances retain their exact original records. Current indexed identities are transported only after actual original postcheck verification. Four historical raw-object Git identities remain absent, and current archive observations never fabricate their history. Historical trace127 null/20 absent and source-node18 null/129 absent remain distinct. The inherited audit-only generic preserves its cross-run original compile/replay completion; ModesC5 preserves its historical18-query and canonical qualification; the five main accepted providers retain their original authorities. Newly accepted modules require original strict compile, same-object official replay and full imported type/axiom audit. No payload decoding, source recompilation or old proof replay occurred during this metadata recovery. Canonical active integration remains separate; P196 is unresolved.",p196:"UNRESOLVED"};
}