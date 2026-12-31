function constructCombined61(I,U){
 const clone=x=>JSON.parse(JSON.stringify(x)),need=(x,m)=>{if(!x)throw Error(m);};
 const rawPin=(raw,p,label)=>need(typeof raw==="string"&&U.git(raw)===(p.blob||p.git_blob)&&U.bytes(raw)===p.bytes&&U.sha256(raw)===p.sha256,label);
 const current=I.current264,old=I.catalog46,future=I.frozen15;
 need(current.provider_nodes.length===264&&current.module_members.length===264&&current.accepted_members.length===0&&Object.keys(current.original_acceptances).length===0,"actual0/global264");
 need(I.stage.accepted_members.length===0&&I.stage.outcomes.length===46,"actual46");
 const failures=I.stage.outcomes.filter(o=>o.status==="FAILED"),skips=I.stage.outcomes.filter(o=>o.status==="SKIPPED_PENDING_DEPENDENCY");
 need(failures.length===7&&skips.length===39,"actual7/39");
 need(old.targets.length===46&&future.targets.length===15&&future.counts.endpoints===52&&future.counts.full_explicit_inputs===351,"frozen46+15");
 const baseline=[...old.targets,...future.targets],baselineMap=new Map(baseline.map(r=>[r.module,r]));
 const revisions=new Map(I.revisions.map(r=>[r.module,r]));need(revisions.size===I.revisions.length,"unique source revisions");
 const failedSet=new Set(failures.map(r=>r.module)),skipSet=new Set(skips.map(r=>r.module));
 const targets=baseline.map((original,index)=>{
  const r=clone(original),change=revisions.get(r.module);
  rawPin(r.complete_source_raw,r.source,"baseline source "+r.module);rawPin(r.complete_audit_raw,r.audit,"baseline audit "+r.module);
  if(change){
   need(change.source.blob!==r.source.blob,"new immutable source "+r.module);rawPin(change.raw,change.source,"selected source "+r.module);
   need(U.eq(change.audit,r.audit),"literal audit "+r.module);
   const imports=[...change.raw.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);need(U.eq(imports,r.imports),"literal imports "+r.module);
   need(change.kind==="MEASURED_REPAIR"?failedSet.has(r.module):change.kind==="UNINVOKED_SOURCE_PROPAGATION"&&!failedSet.has(r.module),"truthful revision classification "+r.module);
   r.previous_selected_source=r.source;r.previous_complete_source_raw=r.complete_source_raw;r.previous_source_input_bindings=clone(r.source_input_bindings||[]);
   r.source=clone(change.source);r.complete_source_raw=change.raw;
   r.source_input_bindings=[{authority:change.author,selector:change.source_selector,pin:change.source,raw_source:change.source}];
   r.previous_source_api_metadata_scope="Historical source owners retained literally; current raw source and complete public headers are bound separately.";
   r.selected_source_revision={kind:change.kind,author:change.author,peer:change.peer,previous_source:original.source,selected_source:change.source,complete_revision:change.complete_revision||null,original_run:failedSet.has(r.module)?I.source_run:null,native:"NOT_RUN"};
   r.source_peer={pin:change.peer,scope:change.kind==="MEASURED_REPAIR"?"Distinct measured source-repair peer; complete prior authorities retained.":"Distinct preventive delta; original source uninvoked, no compiler failure claimed.",previous_whole_source_peer:clone(original.source_peer),author:change.author,reexecution:false};
   r.endpoints=r.endpoints.map(e=>{const h=e.complete_header,start=r.complete_source_raw.indexOf(h);need(start>=0&&r.complete_source_raw.indexOf(h,start+1)<0,"literal complete public header "+e.qualified_name);return{...e,previous_selected_source_span:{source:original.source,span:clone(e.source_span)},source_span:{start,end:start+h.length}};});
   r.status=change.kind==="MEASURED_REPAIR"?"MEASURED_SUCCESSOR_NATIVE_NOT_RUN":"PREVENTIVE_SUCCESSOR_NATIVE_NOT_RUN";
  }
  if(failedSet.has(r.module))need(change?.kind==="MEASURED_REPAIR","every actual failure corrected "+r.module);
  if(skipSet.has(r.module))r.original_zero_invocation_outcome=clone(skips.find(o=>o.module===r.module));
  if(failedSet.has(r.module))r.consumed_original_failure=clone(failures.find(o=>o.module===r.module));
  r.current_target_index=index;r.pending_dependencies=[];return r;
 });
 need([...revisions.keys()].every(m=>baselineMap.has(m)),"no revisions outside61");
 const targetOrder=targets.map(r=>r.module),targetSet=new Set(targetOrder);need(targetOrder.length===61&&targetSet.size===61,"unique61");
 const originalNodes=current.provider_nodes,originalMap=new Map(originalNodes.map(n=>[n.module,n]));need(targetOrder.every(m=>!originalMap.has(m)),"accepted providers excluded");
 for(let i=0;i<targets.length;i++){const r=targets[i];r.pending_dependencies=r.imports.filter(m=>targetSet.has(m));need(r.pending_dependencies.every(d=>targetOrder.indexOf(d)<i),"target topology "+r.module);need(!/^\s*by_contra\b/m.test(r.complete_source_raw),"known unsupported tactic removed "+r.module);need(r.endpoints.reduce((n,e)=>n+e.full_explicit_inputs,0)===r.full_explicit_inputs,"full contracts "+r.module);}
 const targetMap=new Map(targets.map(r=>[r.module,r])),oldNodeMap=new Map(I.context274.nodes.map(n=>[n.module,n]));
 const pendingNodes=targets.map(r=>{
  const oldNode=oldNodeMap.get(r.module),node=oldNode?clone(oldNode):{module:r.module,object:null};
  if(oldNode&&r.source.blob!==oldNode.source.blob)node.previous_selected_source=clone(oldNode.source);
  Object.assign(node,{source:clone(r.source),audit:clone(r.audit),imports:clone(r.imports),complete_source_raw:r.complete_source_raw,complete_audit_raw:r.complete_audit_raw,object:null,status:r.status,source_peer:clone(r.source_peer)});
  if(r.selected_source_revision)node.selected_source_revision=clone(r.selected_source_revision);
  if(r.consumed_original_failure)node.latest_original_failure=clone(r.consumed_original_failure);
  if(r.original_zero_invocation_outcome)node.latest_original_zero_invocation=clone(r.original_zero_invocation_outcome);
  return node;
 });
 const nodesByModule=new Map([...originalNodes,...pendingNodes].map(n=>[n.module,n]));
 function graph(roots){const done=new Set(),active=new Set(),order=[],edges=[],standard=[];
  function visit(m){if(done.has(m))return;need(nodesByModule.has(m)&&!active.has(m),"missing/cyclic "+m);active.add(m);
   for(const d of nodesByModule.get(m).imports){if(nodesByModule.has(d)){visit(d);edges.push([m,d]);}else{need(["Lean","Init","Std"].includes(d.split(".")[0]),"missing project "+m+" -> "+d);standard.push([m,d]);}}
   active.delete(m);done.add(m);order.push(m);
  }
  roots.forEach(visit);return{nodes:order.length,originals:order.filter(m=>!targetSet.has(m)).length,pending:order.filter(m=>targetSet.has(m)).length,project_edges:edges.length,standard_import_edges:standard.length,roots:clone(roots),topological_order:order,edges,standard_edges:standard};
 }
 const minimal=graph(targetOrder),originalOrder=minimal.topological_order.filter(m=>!targetSet.has(m));
 need(minimal.nodes===289&&minimal.originals===228&&minimal.pending===61&&minimal.project_edges===495&&minimal.standard_import_edges===95,"exact289/228/61/495/95");
 need(U.eq(originalOrder,I.context274.selected_original_order)&&U.eq(originalOrder,current.current_restored_original_order),"same original228 order");
 const reached=new Set(minimal.topological_order),oldPreserved=I.preserved278.nodes;
 const preservedNodes=oldPreserved.map(n=>targetMap.has(n.module)?pendingNodes.find(x=>x.module===n.module):clone(originalMap.get(n.module))).concat(pendingNodes.filter(n=>!oldPreserved.some(x=>x.module===n.module)));
 need(preservedNodes.length===293&&new Set(preservedNodes.map(n=>n.module)).size===293,"preserved293");
 const whole=graph(preservedNodes.map(n=>n.module)),nodes=preservedNodes.filter(n=>reached.has(n.module));
 const memberMap=new Map(current.module_members.map(r=>[r.module,r]));
 need(originalOrder.every(m=>memberMap.get(m).source.archive_id===current.archive.id&&memberMap.get(m).object.archive_id===current.archive.id),"all228 current original archive");
 const counts={targets:61,endpoints:targets.reduce((n,r)=>n+r.endpoints.length,0),full_explicit_inputs:targets.reduce((n,r)=>n+r.full_explicit_inputs,0),audit_examples:targets.reduce((n,r)=>n+r.audit_examples,0),audit_checks:targets.reduce((n,r)=>n+r.audit_checks,0),measured_source_revisions:I.revisions.filter(r=>r.kind==="MEASURED_REPAIR").length,preventive_source_revisions:I.revisions.filter(r=>r.kind==="UNINVOKED_SOURCE_PROPAGATION").length,literal_original_zero_invocation_sources:skips.filter(o=>!revisions.has(o.module)).length,frozen_new_sources:15};
 counts.audit_elaborations=counts.audit_examples+counts.audit_checks;counts.axiom_queries=counts.endpoints;
 need(counts.endpoints===178&&counts.full_explicit_inputs===1190&&counts.audit_examples===225&&counts.audit_checks===88&&counts.measured_source_revisions===7,"combined61 scope");
 const context={schema:"P196_C442_COMBINED61_SOURCE289_CONTEXT_V1",status:"PREPARED_SOURCE_ONLY_ORIGINAL_OBJECT_RESTORATION",previous_source274_context:I.context274Pin,original46_recovery:I.recoveryH,current_original264_authority:I.current264Pin,current264_utf8_parts:I.current264Parts,earlier_original254_authority:current.earlier_original254_authority_literal,earlier_extra10_authority:current.inherited_original_acceptance_authorities.extra10,nodes,topological_order:minimal.topological_order,selected_original_order:originalOrder,pending_modules:targetOrder,target_order:targetOrder,project_edges:minimal.edges,standard_import_edges:minimal.standard_edges,holes:{},counts:{nodes:289,original_providers:228,pending_sources:61,project_edges:495,standard_import_edges:95,holes:0,source_object_identities:456,global_original_pool:264,new_original_acceptances:0},minimal_pending_closure:minimal,preserved_source_pool:whole,previous13_selected_for_restoration:I.context274.current13_selected_for_restoration,previous13_global_only:I.context274.current13_global_only,selected_source_revisions:I.revisions.map(({raw,...r})=>r),original_provider_conservation:{all264_provider_nodes_literal:true,selected228_nodes_literal:true,previous36_unselected_routes_literal:true,provider_rebuilds:0,provider_replays:0},boundary:"Actual remaining46 plus frozen15. Seven measured source repairs and separately classified preventive successors; no new admissions or later-source expansion."};
 const catalog={schema:"P196_C442_COMBINED61_SOURCE_AUDIT_ORDER_V1",status:"SOURCE_REVIEWED_SUCCESSORS_NATIVE_PENDING",previous_catalog46:I.catalog46Pin,actual_original_recovery:I.recoveryH,current_original264_authority:I.current264Pin,frozen15_baseline:I.frozen15Pin,target_order:targetOrder,targets,counts,actual_original_outcomes:{accepted:[],failed:failures.map(o=>o.module),skipped:skips.map(o=>o.module)},selected_revisions:I.revisions.map(({raw,...r})=>r),source_peer_scope:"Every primary and recursively retained source peer is covered by the operative exact union; none is a native acceptance.",boundary:"Complete headers, full arguments and audits retained; revisions remain distinct from actual source outcomes."};
 const preserved={schema:"P196_C442_PRESERVED_SOURCE293_POOL_V1",previous_source278_pool:I.preserved278Pin,current_original264_authority:I.current264Pin,frozen15_baseline:I.frozen15Pin,nodes:preservedNodes,graph:whole,minimal_selected289:minimal,excluded_from_minimal:preservedNodes.filter(n=>!reached.has(n.module)).map(n=>n.module),native_invocations:0};
 return{context,catalog,preserved,counts,minimal,whole,targets,originalOrder};
}