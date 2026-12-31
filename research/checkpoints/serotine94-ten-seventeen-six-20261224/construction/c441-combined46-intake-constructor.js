function constructCombined46(I,U){
const clone=x=>JSON.parse(JSON.stringify(x)), eq=(a,b,label)=>{if(!U.eq(a,b))throw Error(label);}, need=(x,label)=>{if(!x)throw Error(label);};
const identity=p=>({blob:p.blob||p.git_blob,bytes:p.bytes,sha256:p.sha256});
const rawPin=(raw,p,label)=>{need(U.git(raw)===(p.blob||p.git_blob)&&U.bytes(raw)===p.bytes&&U.sha256(raw)===p.sha256,label);};
const current=I.original254,old=I.catalog41,accepted=new Set(current.accepted_members.map(r=>r.module));
need(accepted.size===13&&current.provider_nodes.length===254,"actual13 and254");
const remaining=old.targets.filter(r=>!accepted.has(r.module));
need(remaining.length===28,"remaining28");
const olderName="P196.Direct196Nongrowth.COneNineTwoOneFourteenNineOlder";
const olderOld=remaining.find(r=>r.module===olderName);need(!!olderOld,"Older slot");
rawPin(I.olderSource.raw,I.olderSource.pin,"Older selected raw");
const older=clone(olderOld);
older.previous_native_selected_source=clone(olderOld.source);
older.previous_measured_repair_authority=clone(olderOld.measured_repair_authority);
older.source=clone(I.olderSource.pin);older.complete_source_raw=I.olderSource.raw;
older.measured_repair_authority={author:I.olderAuthor,peer:I.olderPeer,previous:clone(olderOld.measured_repair_authority),original_run:"52939978500",original_source:clone(olderOld.source),native:"NOT_RUN"};
older.source_peer={pin:I.olderPeer,scope:"Distinct measured R2 constant-division repair peer,29 checks plus3 assessments; previous full source and delta authorities retained.",previous_whole_source_peer:clone(olderOld.source_peer),reexecution:false};
older.endpoints=older.endpoints.map(e=>{
 const h=e.complete_header,start=older.complete_source_raw.indexOf(h);
 need(start>=0&&older.complete_source_raw.indexOf(h,start+1)<0,"Older exact public header "+e.qualified_name);
 return {...e,previous_selected_source_span:{source:olderOld.source,span:clone(e.source_span)},source_span:{start,end:start+h.length}};
});
const future=[...I.A0.selected_modules,...I.N0.selected_modules],futureMap=new Map(future.map(r=>[r.module,r]));
const futureOrder=[...I.A0.topological_order,...I.N0.topological_order];
need(future.length===18&&futureMap.size===18&&futureOrder.length===18&&new Set(futureOrder).size===18,"frozen18");
const peerMap={};
for(const a of I.futurePeerBindings){
 for(const module of a.modules){need(!peerMap[module],"unique new peer "+module);peerMap[module]=a;}
}
function normalizedFuture(r){
 rawPin(r.complete_source_raw,r.source,r.module+" source");
 rawPin(r.complete_audit_raw,r.audit,r.module+" audit");
 const p=peerMap[r.module];need(!!p,r.module+" peer binding");
 need(p.sourcePins.some(x=>U.eq(identity(x),identity(r.source))),r.module+" peer source");
 need(p.auditPins.some(x=>U.eq(identity(x),identity(r.audit))),r.module+" peer audit");
 const endpoints=r.endpoints.map(e=>{
  const header=e.complete_header||e.complete_statement;
  const start=r.complete_source_raw.indexOf(header);
  need(start>=0&&r.complete_source_raw.indexOf(header,start+1)<0,r.module+" exact header "+e.qualified_name);
  need(e.argument_names.length===e.full_explicit,r.module+" full contract");
  return {...clone(e),name:e.declaration,full_explicit_inputs:e.full_explicit,
    ordered_explicit_names:clone(e.argument_names),complete_header:header,source_span:{start,end:start+header.length}};
 });
 const q=[...r.complete_audit_raw.matchAll(/^#print axioms ([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
 need(q.length===endpoints.length&&q.every((x,i)=>[endpoints[i].qualified_name,endpoints[i].qualified_name.split(".").at(-1)].includes(x)),r.module+" actual query order");
 const examples=[...r.complete_audit_raw.matchAll(/^example\b/gm)].length;
 const checks=[...r.complete_audit_raw.matchAll(/^#check\b/gm)].length;
 return {...clone(r),endpoints,axiom_query_names:q,full_explicit_inputs:endpoints.reduce((s,e)=>s+e.full_explicit_inputs,0),
  audit_examples:examples,audit_checks:checks,theorem_examples:endpoints.length,audit_queries:examples+checks,
  source_peer:{pin:p.peer,scope:p.scope,source_api:p.api,reexecution:false},
  selection_authority:p.intake,status:"SOURCE_REVIEWED_ORIGINAL_NATIVE_NOT_RUN",
  cohort_partition:"FROZEN_FUTURE18_UNENTERED",original_future_intake_record:clone(r)};
}
const targets=remaining.map(r=>r.module===olderName?older:clone(r)).concat(futureOrder.map(m=>normalizedFuture(futureMap.get(m))));
const targetOrder=targets.map(r=>r.module),targetSet=new Set(targetOrder);
need(targetSet.size===46&&targetOrder.every(m=>!current.selected_original_order.includes(m)),"target46 disjoint");
for(let i=0;i<targets.length;i++)for(const dep of targets[i].imports)if(targetSet.has(dep))need(targetOrder.indexOf(dep)<i,"topological targets "+targets[i].module+" "+dep);
const extra=I.extra10.providers;need(extra.length===10,"extra10");
const globalNames=new Set(current.provider_nodes.map(n=>n.module));
const extraNodes=extra.map((r,i)=>{
 need(!globalNames.has(r.module),"new original not duplicated");globalNames.add(r.module);
 rawPin(r.complete_source_raw,r.source,"extra original source "+r.module);
 const record=r.original_acceptance.complete_original_gate||r.original_acceptance.complete_result;
 need(!!record&&!Object.prototype.hasOwnProperty.call(record,"trace"),"literal extra trace absent");
 return{module:r.module,source:clone(r.source),object:clone(r.object),imports:clone(r.imports),original_record:clone(record),
  complete_source_raw:r.complete_source_raw,status:"ORIGINAL_ACCEPTANCE_RESTORATION_ONLY",
  origin:{authority:I.extra10Pin,selector:"/providers/"+i,classification:r.classification,original_acceptance:clone(r.original_acceptance),original_transport:clone(r.original_transport)},
  qualification:I.extra10.qualification};
});
const globalNodes=current.provider_nodes.concat(extraNodes),globalMap=new Map(globalNodes.map(n=>[n.module,n]));
const extraMembers=extra.map(r=>({module:r.module,source:clone(r.source),object:clone(r.object),original_acceptance:clone(r.original_acceptance),original_transport:clone(r.original_transport),qualification:I.extra10.qualification}));
const globalMembers=current.module_members.concat(extraMembers);
const oldNodes=I.context250.nodes.map(n=>{
 if(accepted.has(n.module))return clone(globalMap.get(n.module));
 if(n.module===olderName)return{...clone(n),source:clone(older.source),complete_source_raw:older.complete_source_raw,
    previous_selected_measured_repair:clone(n.selected_measured_repair),selected_measured_repair:clone(older.measured_repair_authority),
    latest_original_failure:{source:clone(olderOld.source),run_id:"52939978500",status:"COMPILE_FAILED"}};
 return clone(n);
});
const futureNodes=futureOrder.map(m=>{const r=targets.find(x=>x.module===m);return{
 module:m,source:clone(r.source),audit:clone(r.audit),object:null,imports:clone(r.imports),
 complete_source_raw:r.complete_source_raw,complete_audit_raw:r.complete_audit_raw,
 status:"SOURCE_REVIEWED_ORIGINAL_NATIVE_NOT_RUN",source_peer:clone(r.source_peer),selection_authority:clone(r.selection_authority)};});
const preservedNodes=oldNodes.concat(extraNodes,futureNodes),nodeMap=new Map(preservedNodes.map(n=>[n.module,n]));
need(nodeMap.size===278,"preserved278");
function graph(roots){
 const done=new Set,active=new Set,order=[],edges=[],standard=[];
 function visit(m){
  if(done.has(m))return;need(nodeMap.has(m)&&!active.has(m),"missing/cyclic "+m);active.add(m);
  for(const dep of nodeMap.get(m).imports){
   if(nodeMap.has(dep)){visit(dep);edges.push([m,dep]);}
   else{need(["Init","Lean","Std"].includes(dep.split(".")[0]),"missing project "+dep);standard.push([m,dep]);}
  }
  active.delete(m);done.add(m);order.push(m);
 }
 roots.forEach(visit);
 return{nodes:order.length,originals:order.filter(m=>!targetSet.has(m)).length,pending:order.filter(m=>targetSet.has(m)).length,
 project_edges:edges.length,standard_import_edges:standard.length,roots:clone(roots),topological_order:order,edges,standard_edges:standard,external_modules:[...new Set(standard.map(e=>e[1]))].sort()};
}
const minimal=graph(targetOrder),whole=graph(preservedNodes.map(n=>n.module));
need(minimal.nodes===274&&minimal.originals===228&&minimal.pending===46&&minimal.project_edges===463&&minimal.standard_import_edges===86,"minimal274/228/46/463/86");
const reached=new Set(minimal.topological_order),nodes=preservedNodes.filter(n=>reached.has(n.module));
const originalOrder=minimal.topological_order.filter(m=>!targetSet.has(m));
const memberMap=new Map(globalMembers.map(r=>[r.module,r]));
const archiveSelected=originalOrder.filter(m=>memberMap.get(m).source.archive_id===current.archive.id);
need(archiveSelected.length===218&&originalOrder.filter(m=>!archiveSelected.includes(m)).length===10,"218 archive plus10 historical");
const omitted13=current.accepted_members.filter(r=>!originalOrder.includes(r.module)).map(r=>r.module);
need(omitted13.length===4,"current13 selected9 omitted4");
const counts={targets:46,endpoints:targets.reduce((s,r)=>s+r.endpoints.length,0),full_explicit_inputs:targets.reduce((s,r)=>s+r.full_explicit_inputs,0),
 audit_examples:targets.reduce((s,r)=>s+r.audit_examples,0),audit_checks:targets.reduce((s,r)=>s+r.audit_checks,0)};
counts.audit_elaborations=counts.audit_examples+counts.audit_checks;counts.axiom_queries=counts.endpoints;
counts.measured_source_revisions=1;counts.literal_zero_invocation_sources=27;counts.frozen_new_sources=18;
need(counts.endpoints===126&&counts.full_explicit_inputs===839,"126/full839");
const globalPool={schema:"P196_C441_ORIGINAL264_CURRENT254_PLUS10_V1",status:"ORIGINAL_ACCEPTANCES_ONLY_NO_PROOF_REEXECUTION",
 original254_authority:I.original254Pin,original254_utf8_parts:I.original254Parts,extra10_authority:I.extra10Pin,extra10_shape_peer:I.extra10Peer,
 provider_nodes:globalNodes,module_members:globalMembers,selected_original_order:globalNodes.map(n=>n.module),
 original254_prefix_count:254,original254_provider_order_literal:clone(current.selected_original_order),
 original254_module_members_literal:clone(current.module_members),extra10_complete_records_literal:clone(extra),
 current_original13_acceptances_literal:clone(current.original_acceptances),current_original13_members_literal:clone(current.accepted_members),
 archive:clone(current.archive),archives:clone(current.archives),original254_historical15_routes_literal:clone(current.current15_historical_routes_literal),
 qualification:current.qualification,historical_qualification:clone(current.historical_qualification),
 parent_historical_qualification:clone(current.parent_historical_qualification),previous_parent_historical_qualification:clone(current.previous_parent_historical_qualification),
 historical_identity_qualification:clone(current.historical_identity_qualification),
 extra10_qualification:clone(I.extra10.qualification),complete_original254_metadata_preservation:"The exact full original254 value remains retained by its compact whole and43 ordinary UTF8 parts. All first254 provider nodes and member records are literal; recursive history is referenced rather than duplicated.",
 counts:{global_originals:264,current254:254,extra_historical:10,selected_originals:228,selected_current_archive:218,selected_historical:10,unselected_originals:36},
 boundary:{proof_processes:0,accepted_source_rebuilds:0,accepted_object_replays:0,payload_acquisitions:0,canonical_active_integration:"BLOCKED_SEPARATE_GATE_REQUIRED"}};
const context={schema:"P196_C441_COMBINED46_SOURCE274_CONTEXT_V1",status:"PREPARED_SOURCE_ONLY_ORIGINAL_OBJECT_RESTORATION",
 previous_source250_context:I.context250Pin,current_original254_authority:I.original254Pin,current254_utf8_parts:I.original254Parts,extra10_authority:I.extra10Pin,
 original41_recovery:I.recoveryH,nodes,topological_order:minimal.topological_order,selected_original_order:originalOrder,pending_modules:targetOrder,target_order:targetOrder,
 project_edges:minimal.edges,standard_import_edges:minimal.standard_edges,holes:{},
 counts:{nodes:274,original_providers:228,pending_sources:46,project_edges:463,standard_import_edges:86,holes:0,source_object_identities:456,global_original_pool:264,new_original_acceptances:13,selected_current13:9},
 minimal_pending_closure:minimal,preserved_source_pool:whole,
 current13_selected_for_restoration:current.accepted_members.filter(r=>originalOrder.includes(r.module)).map(r=>r.module),
 current13_global_only:omitted13,source_repair_authority:clone(older.measured_repair_authority),
 original_provider_conservation:{current254_nodes_literal:true,previous_selected191_nodes_literal:true,extra10_original_records_literal:true,provider_rebuilds:0,provider_replays:0},
 boundary:"Exact remaining28 plus frozen future18 only. Four original13 acceptances are global-only; no accepted source is a pending target. The entire previous250 source pool remains separately conserved with its13 genuine admissions and one measured source successor."};
const catalog={schema:"P196_C441_COMBINED46_SOURCE_AUDIT_ORDER_V1",status:"SOURCE_REVIEWS_CLOSED_NATIVE_PENDING",
 previous_catalog41:I.catalog41Pin,actual_original_recovery:I.recoveryH,current_original254_authority:I.original254Pin,future_A0_eight:I.A0Pin,future_N0_ten:I.N0Pin,
 target_order:targetOrder,targets,counts,accepted13_excluded:[...accepted],current13_global_only:omitted13,
 source_peer_scope:"Primary and recursively retained whole-source/delta authorities are complete references; none is a native acceptance.",
 boundary:"One measured successor,27 exact prior uninvoked catalog rows,18 frozen source-reviewed additions. No following source additions."};
const preserved={schema:"P196_C441_PRESERVED_SOURCE278_POOL_V1",previous_source250_context:I.context250Pin,current_original254_authority:I.original254Pin,
 extra10_authority:I.extra10Pin,future_A0_eight:I.A0Pin,future_N0_ten:I.N0Pin,nodes:preservedNodes,graph:whole,
 minimal_selected274:minimal,excluded_from_minimal:preservedNodes.filter(n=>!reached.has(n.module)).map(n=>n.module),
 exact_old250_changes:{actual_admissions:[...accepted],measured_source_successor:olderName,all_other_nodes_literal:true},native_invocations:0};
return{globalPool,context,catalog,preserved,counts,minimal,whole,originalOrder,targets};
}
