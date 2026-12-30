function buildCurrent19(I,U){
 const clone=x=>JSON.parse(JSON.stringify(x)),eq=(a,b)=>U.canonical(a)===U.canonical(b),ok=(b,m)=>{if(!b)throw Error(m)};
 const box=(path,data)=>{const raw=JSON.stringify(data,null,2)+"\n";return {pin:{path,blob:U.git(raw),bytes:U.bytes(raw),sha256:U.sha256(raw)},raw,data}};
 const C=I.prior_context.data,P=I.projection.data,S=I.prior_source_plan.data,B=I.base.data;
 const repairs=Object.fromEntries(I.repairs.map(r=>[r.module,r]));ok(Object.keys(repairs).length===5,"five repairs");
 ok(eq(P.historical_original138_nodes,C.nodes.slice(0,138)),"literal138");ok(eq(P.selected_original_order,B.original_order),"order147");
 const accepted=Object.fromEntries(P.accepted_members.map(r=>[r.module,r]));
 const nodes=B.original_order.map((m,i)=>i<138?clone(C.nodes[i]):{module:m,source:clone(accepted[m].source),object:clone(accepted[m].object),imports:clone(accepted[m].imports),trace:null,original_record:clone(accepted[m]),origin:"C419_COMPLETE_ORIGINAL_ACCEPTANCE_RESTORE_ONLY"});
 const targets=B.pending_order.map(m=>{
  const old=clone(S.selected_targets.find(r=>r.module===m)),node=clone(C.nodes.find(n=>n.module===m)),r=repairs[m];
  if(r){
   ok(eq(r.audit,old.audit),"literal audit "+m);ok(r.source.blob!==old.source.blob,"new repair "+m);
   ok(r.source.blob===U.git(r.raw)&&r.source.bytes===U.bytes(r.raw)&&r.source.sha256===U.sha256(r.raw),"source bytes "+m);
   ok(eq([...r.raw.matchAll(/^import ([A-Za-z0-9_.]+)\s*$/gm)].map(q=>q[1]),old.imports),"same imports "+m);
   for(const e of old.endpoints){ok(r.raw.includes(e.header+" := by"),"public header "+e.name);e.header_origin=clone(r.source)}
   node.source=clone(r.source);node.complete_source_raw=r.raw;old.source=clone(r.source);
  }
  ok(node.object===null,"no pending object");node.status="NOT_RUN_CURRENT_SOURCE_ONLY";node.native_acceptance=null;
  node.origin=r?"C420_MEASURED_REPAIR_DISTINCT_SOURCE_PEER_CLOSED_NATIVE_PENDING":"C419_ZERO_INVOCATION_SKIP_CARRIED_LITERAL_SOURCE";
  old.native_status="NOT_RUN_SELECTED_CURRENT_SOURCE";old.pending_dependencies=old.imports.filter(d=>B.pending_order.includes(d));
  old.original_dependencies=old.imports.filter(d=>B.original_order.includes(d));nodes.push(node);return old;
 });
 const counts={nodes:166,originals:147,pending:19,project_edges:260,standard_import_edges:37,theorem_endpoints:42,full_explicit_inputs:264,predicate_checks:20};
 ok(targets.reduce((n,r)=>n+r.endpoint_count,0)===42,"42 endpoints");ok(targets.reduce((n,r)=>n+r.full_explicit_inputs,0)===264,"264 inputs");ok(targets.reduce((n,r)=>n+r.audit_check_directives,0)===20,"20 predicates");
 const cx=box(I.prefix+"source-context.json",{
  schema:"P196_C420_RESIDUAL_NINETEEN_CONTEXT166_ORIGINAL147_V1",status:"SOURCE_ONLY_CURRENT19_NATIVE_NOT_RUN",author:"native_execution",
  original_source_context:I.prior_context.pin,original_projection:I.projection.pin,original_complete_recovery:I.recovery,extra_original_authority:C.extra_original_authority,
  nodes,topological_order:B.topological_order,project_edges:clone(C.project_edges),standard_import_edges:clone(C.standard_import_edges),external_imports:clone(C.external_imports),counts,
  roots:clone(B.pending_order),target_order:clone(B.pending_order),original_order:clone(B.original_order),
  original_source_selectors:Object.fromEntries(B.original_order.map((m,i)=>[m,"/nodes/"+i])),
  source_conservation:{prior_complete_context:I.prior_context.pin,historical_original138_nodes_literal:true,current_original9_records_literal:true,
   retained_unentered_sources:14,measured_repair_sources:5,accepted_source_reexecutions:0,source_graph_unchanged:true,historical_source_conservation:{pin:I.prior_context.pin,pointer:"/source_conservation"}},
  historical_qualification:clone(C.historical_qualification),extra_original_qualification:clone(C.extra_original_qualification),one_six_reuse:clone(C.one_six_reuse),
  current_original147_qualification:P.qualification,native:"NOT_RUN",proof_processes:0,opaque_payloads_acquired:0,p196:"UNRESOLVED"
 });
 const rows=nodes.slice(0,147).map((node,i)=>{
  const member=P.module_members[i],a=node.original_record,m=node.module;ok(member.module===m,"member order");
  const r={module:m,source:clone(member.source),object:clone(member.object),imports:clone(node.imports),literal_context_selector:"/nodes/"+i,
   provider:I.projection.pin,provider_selector:"/module_members/"+i,original_record_authority:I.projection.pin,
   original_record_selector:i<138?"/historical_original138_nodes/"+i+"/original_record":"/accepted_members/"+(i-138),
   complete_member_record:clone(member),trace_field_present:Object.hasOwn(a,"trace"),source_node_trace_field_present:Object.hasOwn(node,"trace"),
   route:{kind:"existing_archive_member",archive_id:P.archive.id,source_member:clone(member.source),object_member:clone(member.object)}};
  if(r.trace_field_present){ok(a.trace===null,"null trace");r.trace_field_value=null}
  if(r.source_node_trace_field_present){ok(node.trace===null,"null node trace");r.source_node_trace_field_value=null}
  for(const k of ["source","object"]){ok(["blob","bytes","sha256"].every(f=>Object.hasOwn(member[k],f)),"observed full identity");
   for(const f of ["blob","bytes","sha256"])if(Object.hasOwn(node[k],f))ok(node[k][f]===member[k][f],"historical identity "+m+" "+k+" "+f)}
  return r;
 });
 const missing=nodes.slice(0,147).filter(n=>!Object.hasOwn(n.object,"blob")&&!Object.hasOwn(n.object,"git_blob")).map(n=>n.module);
 ok(missing.length===4,"four historical Git absences");ok(rows.filter(r=>r.trace_field_present).length===127,"127 record null");ok(rows.filter(r=>r.source_node_trace_field_present).length===18,"18 node null");
 const routes=box(I.prefix+"original147-restoration-routes.json",{
  schema:"P196_C420_ORIGINAL147_SINGLE_ARCHIVE_RESTORATION_ROUTES_V1",author:"native_execution",status:"EXISTING_ORIGINAL_OBJECTS_RESTORATION_ONLY_NO_PAYLOAD_ACQUISITION",
  original_source_context:I.prior_context.pin,authority_projection:I.projection.pin,original_complete_recovery:I.recovery,context:cx.pin,
  original_count:147,original_order:clone(B.original_order),rows,archives:[clone(P.archive)],archive_member_counts:{[P.archive.id]:147},route_counts:{existing_archive_member:147},
  source_bytes:P.counts.source_bytes,object_bytes:P.counts.object_bytes,archive_wire_bytes:P.archive.bytes,special_carrier_bytes:0,
  historical_trace_null:127,historical_trace_absent:20,source_node_trace_null:18,source_node_trace_absent:129,historical_object_git_absent:missing,qualification:P.qualification,
  inherited_generic_cross_run_node_selector:"/nodes/132",extra_original5_node_selectors:[133,134,135,136,137].map(i=>"/nodes/"+i),
  opaque_payload_acquisitions:0,opaque_decodes:0,proof_processes:0
 });
 const bindings=box(I.prefix+"original147-transport-bindings.json",{
  schema:"P196_C420_ORIGINAL147_SINGLE_ARCHIVE_BINDINGS_V1",authority_projection:I.projection.pin,original_source_context:I.prior_context.pin,source_context:cx.pin,
  archive:clone(P.archive),rows:rows.map(r=>Object.fromEntries(["module","literal_context_selector","provider","provider_selector","original_record_authority","original_record_selector"].map(k=>[k,r[k]]))),
  count:147,source_object_identities:294,archive_original_count:147,special_original_count:0,archive_only:true,special_carriers_selected:false,raw_api_original_object_routes_selected:false,
  historical_object_git_absent:missing,historical_fieldsets_preserved:true,payloads_fetched:0,proof_processes:0
 });
 const peerBindings=targets.map(t=>{
  const prior=clone(S.source_peer_bindings.find(r=>r.modules.includes(t.module)));ok(prior,"prior peer");
  const r=repairs[t.module];if(!r)return prior;
  return {modules:[t.module],selected_sources:[clone(t.source)],source_peer_status:"CLOSED_DISTINCT_MEASURED_DELTA_PRIOR_WHOLE_SOURCE_REUSED",
   prior_authority:prior,author_handoff:r.author_handoff,independent_source_peer:r.peer,original_failed_source:clone(B.pending_slots.find(s=>s.module===t.module).prior_source),
   qualification:"Only the measured proof edits are newly peer-reviewed. The prior whole source/API review and actual failed compile remain literal authorities. Current selected source has not been invoked; no native acceptance is inferred."};
 });
 const unique=arr=>[...new Map(arr.filter(Boolean).map(p=>[p.blob+":"+p.path,p])).values()];
 const peers=unique(peerBindings.flatMap(r=>[r.independent_source_peer,r.current_audit_namespace_authority,r.prior_authority?.independent_source_peer]));
 const authorities=unique(peerBindings.flatMap(r=>[r.author_handoff,r.source_authority,r.historical_author_handoff,r.current_source_overlay,r.prior_authority?.author_handoff,r.prior_authority?.source_authority]));
 const sourcePlan=box(I.prefix+"source-dependency-plan.json",{
  schema:"P196_C420_RESIDUAL_NINETEEN_SOURCE_PLAN_V1",author:"native_execution",status:"CURRENT_SOURCE_PEERS_CLOSED_NATIVE_NOT_RUN",context:cx.pin,restoration:routes.pin,scope:counts,selected_targets:targets,
  target_order:clone(B.pending_order),original_order:clone(B.original_order),original_policy:"147 exact existing original source/object pairs are restored from the current single original archive. All completed stages remain consumed.",
  pending_dependency_rule:"Each selected pending project import requires a complete acceptance from this same new original run; a failure skips only actual dependents.",
  fresh_admission_rule:"Strict compile, same-object official replay, whole imported full-type and axiom audit, and original-provider postcheck are all required.",
  source_authorities:authorities,current_source_peers:peers,source_peer_bindings:peerBindings,peer_binding_policy:"Prior source review roles are retained; new measured delta peers grant no native acceptance.",
  original_completed_run:clone(P.source_run),actual_original147_projection:I.projection.pin,prior_complete_source_plan:I.prior_source_plan.pin,
  archive_only:true,special_carrier_selected:false,proof_processes:0,opaque_payload_acquisitions:0,ref_actions:0,p196:"UNRESOLVED"
 });
 return {context:cx,routes,bindings,source_plan:sourcePlan,rows,counts,selected_repairs:I.repairs.map(r=>({...r,raw:undefined})),missing_git:missing};
}