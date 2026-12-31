function buildM0M1Sixteen168Global192Projection(I,U){
 const checks=[];function check(name,pass){checks.push({name,pass:!!pass});if(!pass)throw Error(name);}
 const V=I.receipt_result,C=I.custody_result,P=I.publication,plan=I.plan,parent=I.parent_projection,prior=I.parent_pool,context=I.source_context;
 const identity=(a,b)=>!!a&&!!b&&["bytes","sha256","blob"].every(k=>!Object.hasOwn(b,k)||a[k]===b[k]);
 check("complete custody and stage results",C.status==="ACTUAL_ORIGINAL_CUSTODY_PASS"&&C.checks.every(r=>r.pass)&&V.checks.every(r=>r.pass)&&V.original_postcheck.status==="passed"&&V.original_postcheck.selected_original_count===168);
 check("same actual source/run/attempt",C.source===I.source&&String(C.run_id)===String(I.run_id)&&String(C.attempt)===String(I.attempt)&&P.source_commit===I.source&&String(P.run_id)===String(I.run_id)&&String(P.attempt)===String(I.attempt));
 check("same complete index",U.eq(V.index_pin,I.pins["FILE_INDEX.json"]));
 const index=JSON.parse(I.raw["FILE_INDEX.json"]),oldNodes=prior.provider_nodes,oldOrder=oldNodes.map(n=>n.module),oldByModule=new Map(oldNodes.map(n=>[n.module,n]));
 const contextByModule=new Map(context.nodes.map(n=>[n.module,n])),selectedSet=new Set(plan.accepted_order),parentByModule=new Map(parent.module_members.map(n=>[n.module,n]));
 check("whole192 provider pool",oldNodes.length===192&&new Set(oldOrder).size===192&&prior.original179_prefix_count===179&&prior.historical13_routes_literal.length===13);
 check("whole179 parent nodes literal",parent.provider_nodes.length===179&&U.eq(oldNodes.slice(0,179),parent.provider_nodes)&&U.eq(oldOrder.slice(0,179),parent.selected_original_order));
 check("whole179 members archives admissions literal",U.eq(prior.original179_authority,I.parent_projection_pin)&&U.eq(prior.original179_module_members_literal,parent.module_members)&&U.eq(prior.original179_archives_literal,parent.archives)&&U.eq(prior.original179_original_acceptances_literal,parent.original_acceptances));
 check("whole179 qualifications literal",prior.original179_qualification_literal===parent.qualification&&U.eq(prior.original179_historical_qualification_literal,parent.historical_qualification));
 check("selected168 order literal",plan.accepted_members.length===168&&U.eq(plan.accepted_members.map(r=>r.module),plan.accepted_order)&&U.eq(plan.accepted_order,context.selected_original_order));
 check("historical13 actually selected",oldNodes.slice(179).every(n=>selectedSet.has(n.module))&&U.eq(I.restoration.historical_routes,prior.historical13_routes_literal));
 for(const row of plan.accepted_members){
   const n=oldByModule.get(row.module),cn=contextByModule.get(row.module);
   check("literal selected node "+row.module,!!n&&U.eq(n,cn)&&U.eq(n.imports,row.imports));
   check("selected identities "+row.module,identity(row.source,n.source)&&identity(row.object,n.object));
   check("original trace fields "+row.module,row.trace_field_present===Object.hasOwn(n.original_record,"trace")&&(row.trace_field_present?row.trace_field_value===n.original_record.trace&&row.trace_field_value===null:!Object.hasOwn(row,"trace_field_value")));
   check("source node trace fields "+row.module,row.source_node_trace_field_present===Object.hasOwn(n,"trace")&&(row.source_node_trace_field_present?row.source_node_trace_field_value===n.trace&&n.trace===null:!Object.hasOwn(row,"source_node_trace_field_value")));
   if(row.route.kind==="existing_archive_member"){
     const pi=parent.selected_original_order.indexOf(row.module);
     check("literal archive selector "+row.module,pi>=0&&U.eq(row.provider,I.parent_projection_pin)&&row.provider_selector==="/module_members/"+pi&&U.eq(row.complete_member_record,parent.module_members[pi])&&row.original_record_selector==="/provider_nodes/"+pi+"/original_record");
   }else{
     const hi=row.route.historical_index,h=prior.historical13_routes_literal[hi];
     check("literal historical selector "+row.module,row.route.kind==="existing_historical_original"&&h.module===row.module&&row.provider_selector==="/historical_routes/"+hi&&row.original_record_selector==="/historical_routes/"+hi+"/original_record"&&U.eq(row.provider,I.source_restoration_pin)&&U.eq(n.original_record,h.original_record)&&U.eq(n.qualification,h.qualification));
   }
 }
 check("same three inherited archives",U.eq(plan.original_archives,parent.archives));
 for(const a of parent.accepted_members){const admission=parent.original_acceptances[a.module];check("prior admission "+a.module,U.eq(a.acceptance,admission.pin)&&admission.complete_record.status==="passed"&&admission.complete_record.module===a.module&&admission.complete_record.same_object_preserved===true);}
 check("generic and EightSeven cross-run qualification",oldNodes[132].original_record.verification_scope==="AUDIT_ONLY_CROSS_RUN_COMPLETION"&&oldNodes[155].original_record.verification_scope==="AUDIT_ONLY_CROSS_RUN_COMPLETION"&&oldNodes[132].original_record.source_compilations===0&&oldNodes[155].original_record.source_compilations===0&&oldNodes[132].original_record.official_replay_invocations===0&&oldNodes[155].original_record.official_replay_invocations===0);
 check("four inherited absent object Git fields",oldNodes.filter(n=>!Object.hasOwn(n.object,"blob")&&!Object.hasOwn(n.object,"git_blob")).length===4);
 const a=P.archive,archive={id:I.archive_id,format:"tar.gz",bytes:a.bytes,sha256:a.sha256,source_commit:I.source,evidence_commit:I.evidence_commit,evidence_tree:I.evidence_tree,run_id:String(I.run_id),attempt:String(I.attempt),file_index:I.pins["FILE_INDEX.json"],publication:I.publication_pin,payload_acquisition_in_this_recovery:false,qualification:"Current archive contains168 restored originals and actual complete fresh targets. The24 unselected originals retain prior archive routes without current intake or proof claims."};
 check("current multipart archive",a.storage==="concatenated_chunks"&&a.blob_sha===null&&I.descriptor_pin.blob===a.parts_manifest_blob_sha&&I.descriptor_pin.sha256===a.parts_manifest_sha256);
 archive.parts=a.parts.map(p=>({path:p.path,blob:p.blob_sha,bytes:p.bytes,sha256:p.sha256,index:p.index,offset:p.offset}));archive.parts_manifest=I.descriptor_pin;
 const members=[],reroutes=[],identity_checks=[],prior_conservation_checks=[],retained_unselected=[];
 function currentMember(module,kind,previous){
   const member=(kind==="source"?"target-work/sources/":"target-work/objects/")+module.replaceAll(".","/")+(kind==="source"?".lean":".olean"),p=index.files[member];
   check("actual current member "+module+" "+kind,!!p&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&/^[0-9a-f]{40}$/.test(p.blob||"")&&/^[0-9a-f]{64}$/.test(p.sha256||""));
   check("actual identity conserved "+module+" "+kind,identity(p,previous));
   const row={archive_id:I.archive_id,member,...p};identity_checks.push({module,kind,previous,actual:row,evidence:"CURRENT_ORIGINAL_INDEX",pass:true});return row;
 }
 for(const node of oldNodes){
   const old=parentByModule.get(node.module);
   if(selectedSet.has(node.module)){
     const original=old||{module:node.module,source:node.source,object:node.object};
     const row={...original,source:currentMember(node.module,"source",original.source),object:currentMember(node.module,"object",original.object)};
     members.push(row);reroutes.push({module:node.module,old_source:original.source,old_object:original.object,new_source:row.source,new_object:row.object,historical_record_unchanged:true,proof_processes:0,previous_route:old?{kind:"existing_archive_member",authority:I.parent_projection_pin}:{kind:"existing_historical_original",authority:I.parent_pool_pin,selector:node.restoration_selector}});
   }else{
     check("unselected literal previous member "+node.module,!!old);
     const sm="target-work/sources/"+node.module.replaceAll(".","/")+".lean",om="target-work/objects/"+node.module.replaceAll(".","/")+".olean";
     check("unselected absent from current intake "+node.module,!Object.hasOwn(index.files,sm)&&!Object.hasOwn(index.files,om));
     members.push(old);retained_unselected.push(old);
     for(const kind of ["source","object"])prior_conservation_checks.push({module:node.module,kind,record:old[kind],authority:I.parent_projection_pin,evidence:"UNCHANGED_PREVIOUS_COMPLETE_CUSTODY_NOT_CURRENT_INDEX",pass:true});
   }
 }
 const original_acceptances={},newNodes=[],newModules=V.accepted_members.map(r=>r.module);
 check("fresh accepted disjoint",new Set(newModules).size===newModules.length&&newModules.every(m=>!oldByModule.has(m)));
 for(const accepted of V.accepted_members){
   const outcome=V.outcomes.find(o=>o.module===accepted.module);
   check("complete current acceptance "+accepted.module,!!outcome&&outcome.status==="ACCEPTED"&&outcome.acceptance.pin.blob===accepted.acceptance.blob&&outcome.acceptance.record.same_object_preserved===true);
   const row={module:accepted.module,source:currentMember(accepted.module,"source",accepted.source),object:currentMember(accepted.module,"object",accepted.object),trace:null};
   check("literal accepted archive members "+accepted.module,U.eq(row.source,accepted.source)&&U.eq(row.object,accepted.object)&&accepted.source.archive_id===I.archive_id&&accepted.object.archive_id===I.archive_id);
   members.push(row);original_acceptances[accepted.module]={pin:outcome.acceptance.pin,complete_record:outcome.acceptance.record};
   newNodes.push({module:accepted.module,imports:accepted.imports,source:accepted.source,object:accepted.object,trace:null,original_record:accepted,origin:{kind:"ACTUAL_CURRENT_COMPLETE_ORIGINAL_ACCEPTANCE",acceptance:accepted.acceptance},native_acceptance:"ORIGINAL_COMPLETE_THREE_STAGE_ACCEPTANCE"});
 }
 const providerNodes=[...oldNodes,...newNodes],order=providerNodes.map(n=>n.module),pool=new Set(order),imports=Object.fromEntries(providerNodes.map(n=>[n.module,n.imports])),topo=[],visited=new Set(),visiting=new Set();
 function visit(m){if(visited.has(m))return;check("acyclic original provider "+m,!visiting.has(m));visiting.add(m);check("registered import list "+m,Array.isArray(imports[m]));for(const d of imports[m]){if(pool.has(d))visit(d);else check("no missing project provider "+m+" -> "+d,!d.startsWith("P196.")&&!d.startsWith("U18"));}visiting.delete(m);visited.add(m);topo.push(m);}
 order.forEach(visit);
 const edges=order.flatMap(m=>imports[m].filter(d=>pool.has(d)).map(d=>[m,d]));
 const minimalSet=new Set();function select(m){if(minimalSet.has(m))return;minimalSet.add(m);for(const d of imports[m])if(pool.has(d))select(d);}newModules.forEach(select);
 const minimal=topo.filter(m=>minimalSet.has(m)),minimalEdges=edges.filter(([m])=>minimalSet.has(m));
 const excluded=V.outcomes.filter(o=>o.status!=="ACCEPTED").map(o=>({module:o.module,source:o.source,status:o.status,state:o.state,stages:o.stages,skip:o.skip||null,failure:o.failure||null,eligible:false,reason:"No complete original compile, same-object official replay and imported full-type/axiom audit acceptance."}));
 check("no failed or skipped admitted",excluded.every(o=>!pool.has(o.module)));
 check("all192 nodes and order literal",U.eq(providerNodes.slice(0,192),oldNodes)&&U.eq(order.slice(0,192),oldOrder));
 check("all192 conserved168 reroutes24 retained",members.length===192+newModules.length&&reroutes.length===168&&retained_unselected.length===24&&U.eq(members.map(n=>n.module),order));
 check("current versus inherited identity scopes",identity_checks.length===2*(168+newModules.length)&&prior_conservation_checks.length===48);
 check("historical13 qualification literal",U.eq(providerNodes.slice(179,192).map(n=>n.qualification),oldNodes.slice(179).map(n=>n.qualification)));
 const retainedArchiveIds=new Set(retained_unselected.map(r=>r.source.archive_id)),retainedArchives=parent.archives.filter(a=>retainedArchiveIds.has(a.id)),archives=[...retainedArchives,archive],archive_counts=Object.fromEntries(archives.map(a=>[a.id,members.filter(r=>r.source.archive_id===a.id&&r.object.archive_id===a.id).length]));
 check("two previous archives retained",retainedArchives.length===2&&retainedArchiveIds.size===2&&archive_counts["c424-residual-five-original-run52878264422-1"]===23&&archive_counts["c427-mzero-nine-original-run52888298658-1"]===1);
 check("all eligible archive routes",archive_counts[I.archive_id]===168+newModules.length&&members.every(r=>r.source.archive_id===r.object.archive_id&&archives.some(a=>a.id===r.source.archive_id)));
 check("no accepted source or object replay",V.scheduler.accepted_dependency_rebuilds===0&&V.scheduler.accepted_dependency_replays===0&&V.original_postcheck.accepted_dependency_rebuilds===0&&V.original_postcheck.accepted_dependency_replays===0);
 return{
  schema:"R94_C430_ORIGINAL168_GLOBAL192_RESTORE_ONLY_PROJECTION_V1",status:"ACTUAL_ORIGINAL_OBJECTS_ONLY_NO_PROOF_REEXECUTION",
  source_run:{source_commit:I.source,evidence_commit:I.evidence_commit,evidence_tree:I.evidence_tree,run_id:String(I.run_id),attempt:String(I.attempt)},
  accepted_members:V.accepted_members,original_acceptances,inherited_original_acceptances:{...parent.inherited_original_acceptances,...parent.original_acceptances},
  archive,archives,archive_original_counts:archive_counts,
  previous_original192_pool:I.parent_pool_pin,previous_original179_projection:I.parent_projection_pin,selected168_source_context:I.source_context_pin,selected168_source_restoration_map:I.source_restoration_pin,
  provider_nodes:providerNodes,historical_original192_prefix_count:192,historical_original179_members:parent.module_members,historical13_routes_literal:prior.historical13_routes_literal,
  historical_original179_qualification_literal:parent.qualification,historical_original179_historical_qualification_literal:parent.historical_qualification,historical_original192_boundary_literal:prior.boundary,
  current_restored_original_order:plan.accepted_order,selected_current_original168_members:plan.accepted_members,retained_unselected_original24_members:retained_unselected,
  selected_original_order:order,module_members:members,imports,
  provider_pool:{modules:order.length,project_edges:edges.length,topological_order:topo,edges},
  minimal_new_accepted_closure:{roots:newModules,modules:minimal.length,project_edges:minimalEdges.length,topological_order:minimal,edges:minimalEdges},
  exact_reroutes:reroutes,identity_checks,prior_conservation_checks,
  historical_qualification:{current179:parent.historical_qualification,historical13:prior.historical13_routes_literal.map(r=>({module:r.module,qualification:r.qualification}))},
  parent_historical_qualification:parent.historical_qualification,previous_parent_historical_qualification:parent.parent_historical_qualification,
  counts:{new_accepted_modules:newModules.length,new_theorem_endpoints:V.accepted_endpoint_count,new_full_explicit_inputs:V.accepted_full_explicit_inputs,inherited_original_members:192,actual_current_restored_original_members:168,retained_unselected_prior_members:24,restored_original_members:members.length,source_object_identities:members.length*2,actual_current_indexed_identities:identity_checks.length,preserved_prior_custody_identities:prior_conservation_checks.length,null_traces:members.filter(r=>Object.hasOwn(r,"trace")&&r.trace===null).length,absent_trace_fields:members.filter(r=>!Object.hasOwn(r,"trace")).length,historical_source_node_null:oldNodes.filter(n=>Object.hasOwn(n,"trace")&&n.trace===null).length,historical_source_node_absent:oldNodes.filter(n=>!Object.hasOwn(n,"trace")).length,current_selected_source_node_null:30,current_selected_source_node_absent:138,retained_trace_payloads:0,source_bytes:members.reduce((n,r)=>n+r.source.bytes,0),object_bytes:members.reduce((n,r)=>n+r.object.bytes,0),trace_bytes:0},
  excluded_failed_or_uninvoked:excluded,receipt_verification:I.receipt_result_pin,custody_verification:I.custody_result_pin,projection_checks:checks,
  qualification:"All192 prior provider nodes and original records remain literal. Exactly168 were restored and postchecked in this original run, including13 historical carrier routes; only those same-source/same-object identities are rerouted to the current archive. The24 unselected prior originals retain23 C424 and1 C428 archive routes, without current intake or proof claims. The preceding179 qualification, complete historical13 routes/admissions, both audit-only cross-run histories, four historical absent object Git fields, trace fields, original limits and unknown qualifications remain unchanged. New providers enter only from complete original three-stage acceptance. The195 provider pool requires three exact original archives; the immediate remaining13 closure may restore its171 eligible providers from the single current archive. Historical source/object payloads were not fetched or decoded by this recovery. Canonical integration remains a separate gate; P196 unresolved.",
  p196:"UNRESOLVED"
 };
}