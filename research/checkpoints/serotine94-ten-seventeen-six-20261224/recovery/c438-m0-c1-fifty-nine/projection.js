function buildM0C1FiftyNine191Global223Projection(I,U){
 const checks=[];function check(name,pass){checks.push({name,pass:!!pass});if(!pass)throw Error(name);}
 const V=I.receipt_result,C=I.custody_result,P=I.publication,plan=I.plan,parent=I.parent_projection,prior=I.parent_pool,context=I.source_context;
 const identity=(a,b)=>!!a&&!!b&&["bytes","sha256","blob"].every(k=>!Object.hasOwn(b,k)||a[k]===b[k]);
 check("complete original custody and stages",C.status==="ACTUAL_ORIGINAL_CUSTODY_PASS"&&C.checks.every(r=>r.pass)&&V.checks.every(r=>r.pass)&&V.original_postcheck.status==="passed"&&V.original_postcheck.selected_original_count===191);
 check("same actual source run attempt",C.source===I.source&&String(C.run_id)===String(I.run_id)&&String(C.attempt)===String(I.attempt)&&P.source_commit===I.source&&String(P.run_id)===String(I.run_id)&&String(P.attempt)===String(I.attempt));
 check("same complete original index",U.eq(V.index_pin,I.pins["FILE_INDEX.json"]));
 const index=JSON.parse(I.raw["FILE_INDEX.json"]),oldNodes=prior.provider_nodes,oldOrder=oldNodes.map(n=>n.module),oldByModule=new Map(oldNodes.map(n=>[n.module,n]));
 const contextByModule=new Map(context.nodes.map(n=>[n.module,n])),selectedSet=new Set(plan.accepted_order),selectedByModule=new Map(plan.accepted_members.map(r=>[r.module,r]));
 const parentOrder=parent.selected_original_order,parentByModule=new Map(parent.module_members.map(n=>[n.module,n])),parentNodeByModule=new Map(parent.provider_nodes.map(n=>[n.module,n]));
 check("whole mixed223 pool and literal order",oldNodes.length===223&&new Set(oldOrder).size===223&&U.eq(oldOrder,prior.provider_node_order));
 check("complete separate208 current authority",parentOrder.length===208&&parent.module_members.length===208&&parent.provider_nodes.length===208&&U.eq(parent.provider_nodes.map(n=>n.module),parentOrder)&&U.eq(parent.module_members.map(n=>n.module),parentOrder)&&U.eq(prior.current208_owner_order,parentOrder)&&U.eq(prior.current_original208_authority,I.parent_projection_pin));
 check("208 literal operational archive members",U.eq(prior.original208_module_members_literal,parent.module_members)&&U.eq(prior.original208_archives_literal,parent.archives)&&U.eq(prior.original208_original_acceptances_literal,parent.original_acceptances)&&U.eq(prior.original208_inherited_original_acceptances_literal,parent.inherited_original_acceptances));
 for(let i=0;i<parentOrder.length;i++){const m=parentOrder[i];check("whole current208 node and owner index "+m,U.eq(oldByModule.get(m),parent.provider_nodes[i])&&prior.current208_owner_indices[m]===i);}
 const extraNodes=oldNodes.filter(n=>!parentNodeByModule.has(n.module)),historical=I.restoration.historical_routes,historicalByModule=new Map(historical.map(h=>[h.module,h]));
 check("exact15 additional historical originals",extraNodes.length===15&&historical.length===15&&new Set(historical.map(h=>h.module)).size===15&&extraNodes.every(n=>historicalByModule.has(n.module)&&selectedSet.has(n.module)));
 check("selected191 exact order",plan.accepted_members.length===191&&new Set(plan.accepted_order).size===191&&U.eq(plan.accepted_members.map(r=>r.module),plan.accepted_order)&&U.eq(plan.accepted_order,context.selected_original_order));
 check("archive176 plus historical15 selection",plan.accepted_members.filter(r=>r.route.kind==="existing_archive_member").length===176&&plan.accepted_members.filter(r=>r.route.kind==="existing_historical_original").length===15);
 for(const row of plan.accepted_members){
   const n=oldByModule.get(row.module),cn=contextByModule.get(row.module);
   check("literal selected original node "+row.module,!!n&&U.eq(n,cn)&&U.eq(n.imports,row.imports));
   check("selected original identities "+row.module,identity(row.source,n.source)&&identity(row.object,n.object));
   check("original record trace field "+row.module,row.trace_field_present===Object.hasOwn(n.original_record,"trace")&&(row.trace_field_present?row.trace_field_value===n.original_record.trace&&n.original_record.trace===null:!Object.hasOwn(row,"trace_field_value")));
   check("source node trace field "+row.module,row.source_node_trace_field_present===Object.hasOwn(n,"trace")&&(row.source_node_trace_field_present?row.source_node_trace_field_value===n.trace&&n.trace===null:!Object.hasOwn(row,"source_node_trace_field_value")));
   if(row.route.kind==="existing_archive_member"){
     const pi=prior.current208_owner_indices[row.module],member=parent.module_members[pi];
     check("actual208 archive owner selector "+row.module,Number.isInteger(pi)&&member.module===row.module&&U.eq(row.provider,I.parent_projection_pin)&&row.provider_selector==="/module_members/"+pi&&U.eq(row.complete_member_record,member)&&row.original_record_selector==="/provider_nodes/"+pi+"/original_record"&&row.route.original_owner_index===pi);
     check("literal current208 archive member identity "+row.module,U.eq(row.source,member.source)&&U.eq(row.object,member.object)&&plan.original_archives.some(a=>a.id===row.route.archive_id));
   }else{
     const hi=row.route.historical_index,h=historical[hi];
     check("literal historical15 owner selector "+row.module,row.route.kind==="existing_historical_original"&&h.module===row.module&&row.provider_selector==="/historical_routes/"+hi&&row.original_record_selector==="/historical_routes/"+hi+"/original_record"&&U.eq(row.provider,I.source_restoration_pin)&&U.eq(n.original_record,h.original_record)&&U.eq(n.qualification,h.qualification));
   }
 }
 check("three selected original archive descriptors literal",plan.original_archives.length===3&&plan.original_archives.every(a=>parent.archives.some(p=>U.eq(a,p))));
 for(const a of parent.accepted_members){const admission=parent.original_acceptances[a.module];check("previous four admissions retained outside selection "+a.module,!selectedSet.has(a.module)&&U.eq(a.acceptance,admission.pin)&&admission.complete_record.status==="passed"&&admission.complete_record.module===a.module&&admission.complete_record.same_object_preserved===true);}
 const crossRun=oldNodes.filter(n=>n.original_record.verification_scope==="AUDIT_ONLY_CROSS_RUN_COMPLETION");
 check("both inherited audit-only histories literal",crossRun.length===2&&crossRun.every(n=>n.original_record.source_compilations===0&&n.original_record.official_replay_invocations===0&&U.eq(n,parentNodeByModule.get(n.module))));
 const missingGit=oldNodes.filter(n=>!Object.hasOwn(n.object,"blob")&&!Object.hasOwn(n.object,"git_blob")).map(n=>n.module);
 check("four frozen-node object Git absences preserved",U.eq(missingGit,["P196.Direct196Nongrowth.Earlier000SecondColumn","P196.Direct196Nongrowth.Earlier000TenNineThirdScalar","P196.Direct196Nongrowth.Earlier000TenNineThirdColumn","P196.Direct196Nongrowth.Earlier000TenNineActual196"]));
 const tail=historicalByModule.get("P196.Direct196Nongrowth.GrowingZeroLowNineTail");
 check("tail encoded qualification and raw identity preserved",!!tail&&tail.object_route.encoded_sha256_present===false&&!Object.hasOwn(tail.object_route.carrier,"sha256")&&U.eq(tail.object_route.encoded_identity_fieldset,["blob","bytes"])&&tail.object.blob==="c88d071f199abd152769a0180f6a1d0d943b3bbd"&&tail.object.bytes===319344&&tail.object.sha256==="8ff7be75dec14a719942f86994e070791972e39e1ddc65488e288662d0fa5ee6");
 const a=P.archive,archive={id:I.archive_id,format:"tar.gz",bytes:a.bytes,sha256:a.sha256,source_commit:I.source,evidence_commit:I.evidence_commit,evidence_tree:I.evidence_tree,run_id:String(I.run_id),attempt:String(I.attempt),file_index:I.pins["FILE_INDEX.json"],publication:I.publication_pin,payload_acquisition_in_this_recovery:false,qualification:"Current archive contains191 restored original providers and actual complete fresh targets. The32 unselected originals retain prior archive routes. All historical admission, missing-field and codec qualifications remain literal."};
 check("actual multipart current archive",a.storage==="concatenated_chunks"&&a.blob_sha===null&&I.descriptor_pin.blob===a.parts_manifest_blob_sha&&I.descriptor_pin.sha256===a.parts_manifest_sha256);
 archive.parts=a.parts.map(p=>({path:p.path,blob:p.blob_sha,bytes:p.bytes,sha256:p.sha256,index:p.index,offset:p.offset}));archive.parts_manifest=I.descriptor_pin;
 const members=[],reroutes=[],identity_checks=[],prior_conservation_checks=[],retained_unselected=[];
 function currentMember(module,kind,previous){
   const member=(kind==="source"?"target-work/sources/":"target-work/objects/")+module.replaceAll(".","/")+(kind==="source"?".lean":".olean"),p=index.files[member];
   check("actual original indexed member "+module+" "+kind,!!p&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&/^[0-9a-f]{40}$/.test(p.blob||"")&&/^[0-9a-f]{64}$/.test(p.sha256||""));
   check("same original identity "+module+" "+kind,identity(p,previous));
   const row={archive_id:I.archive_id,member,...p};identity_checks.push({module,kind,previous,actual:row,evidence:"CURRENT_ORIGINAL_INDEX",pass:true});return row;
 }
 for(const node of oldNodes){
   const old=parentByModule.get(node.module),selected=selectedByModule.get(node.module);
   if(selected){
     let original=old;
     if(!original){original={module:node.module,source:node.source,object:node.object,trace_field_present:Object.hasOwn(node.original_record,"trace"),source_node_trace_field_present:Object.hasOwn(node,"trace")};if(Object.hasOwn(node.original_record,"trace"))original.trace=node.original_record.trace;}
     const row={...original,source:currentMember(node.module,"source",original.source),object:currentMember(node.module,"object",original.object)};
     members.push(row);
     reroutes.push({module:node.module,old_source:original.source,old_object:original.object,new_source:row.source,new_object:row.object,historical_record_unchanged:true,proof_processes:0,previous_route:{kind:selected.route.kind,authority:selected.provider,selector:selected.provider_selector,complete_route_literal:selected.route}});
   }else{
     check("unselected existing208 archive member "+node.module,!!old);
     const sm="target-work/sources/"+node.module.replaceAll(".","/")+".lean",om="target-work/objects/"+node.module.replaceAll(".","/")+".olean";
     check("unselected not materialized in current original "+node.module,!Object.hasOwn(index.files,sm)&&!Object.hasOwn(index.files,om));
     members.push(old);retained_unselected.push(old);
     for(const kind of ["source","object"])prior_conservation_checks.push({module:node.module,kind,record:old[kind],authority:I.parent_projection_pin,evidence:"UNCHANGED_PREVIOUS_COMPLETE_CUSTODY_NOT_CURRENT_INDEX",pass:true});
   }
 }
 const original_acceptances={},newNodes=[],newModules=V.accepted_members.map(r=>r.module);
 check("fresh complete admissions disjoint",new Set(newModules).size===newModules.length&&newModules.every(m=>!oldByModule.has(m)&&plan.targets.some(t=>t.module===m)));
 for(const accepted of V.accepted_members){
   const outcome=V.outcomes.find(o=>o.module===accepted.module);
   check("complete original target acceptance "+accepted.module,!!outcome&&outcome.status==="ACCEPTED"&&outcome.acceptance.pin.blob===accepted.acceptance.blob&&outcome.acceptance.record.same_object_preserved===true);
   const row={module:accepted.module,source:currentMember(accepted.module,"source",accepted.source),object:currentMember(accepted.module,"object",accepted.object),trace:null};
   check("literal fresh accepted archive members "+accepted.module,U.eq(row.source,accepted.source)&&U.eq(row.object,accepted.object)&&accepted.source.archive_id===I.archive_id&&accepted.object.archive_id===I.archive_id);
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
 check("no incomplete or uninvoked target admitted",excluded.every(o=>!pool.has(o.module)));
 check("whole223 provider node prefix and order literal",U.eq(providerNodes.slice(0,223),oldNodes)&&U.eq(order.slice(0,223),oldOrder));
 check("191 reroutes and32 unselected preserved",members.length===223+newModules.length&&reroutes.length===191&&retained_unselected.length===32&&U.eq(members.map(n=>n.module),order));
 check("separate current and previous custody scopes",identity_checks.length===2*(191+newModules.length)&&prior_conservation_checks.length===64);
 check("15 historical qualifications literal",extraNodes.every(n=>U.eq(providerNodes.find(p=>p.module===n.module),n)));
 const retainedArchiveIds=new Set(retained_unselected.map(r=>r.source.archive_id)),retainedArchives=parent.archives.filter(a=>retainedArchiveIds.has(a.id)),archives=[...retainedArchives,archive],archive_counts=Object.fromEntries(archives.map(a=>[a.id,members.filter(r=>r.source.archive_id===a.id&&r.object.archive_id===a.id).length]));
 check("three unselected archive routes retained exactly",retainedArchives.length===3&&retainedArchiveIds.size===3&&archive_counts["c436-m1-four-original-run52919300949-1"]===21&&archive_counts["c424-residual-five-original-run52878264422-1"]===10&&archive_counts["c427-mzero-nine-original-run52888298658-1"]===1);
 check("all current eligible archive routes",archive_counts[I.archive_id]===191+newModules.length&&members.every(r=>r.source.archive_id===r.object.archive_id&&archives.some(a=>a.id===r.source.archive_id)));
 check("no accepted source or object replay",V.scheduler.accepted_dependency_rebuilds===0&&V.scheduler.accepted_dependency_replays===0&&V.original_postcheck.accepted_dependency_rebuilds===0&&V.original_postcheck.accepted_dependency_replays===0);
 const priorMetadata={...prior};delete priorMetadata.provider_nodes;
 return {
   schema:"R94_C438_ORIGINAL191_MIXED_GLOBAL223_RESTORE_ONLY_PROJECTION_V1",status:"ACTUAL_ORIGINAL_OBJECTS_ONLY_NO_PROOF_REEXECUTION",
   source_run:{source_commit:I.source,evidence_commit:I.evidence_commit,evidence_tree:I.evidence_tree,run_id:String(I.run_id),attempt:String(I.attempt)},
   accepted_members:V.accepted_members,original_acceptances,inherited_original_acceptances:{...parent.inherited_original_acceptances,...parent.original_acceptances},
   archive,archives,archive_original_counts:archive_counts,
   previous_original208_projection:I.parent_projection_pin,previous_mixed_original223_pool:I.parent_pool_pin,
   selected191_source_context:I.source_context_pin,selected191_source_restoration_map:I.source_restoration_pin,
   provider_nodes:providerNodes,original223_prefix_count:223,original223_provider_order_literal:oldOrder,
   original223_pool_metadata_literal:priorMetadata,
   original208_module_members_literal:parent.module_members,original208_archives_literal:parent.archives,
   original208_node_order_literal:parentOrder,current208_owner_indices_literal:prior.current208_owner_indices,
   historical13_routes_literal:prior.historical13_routes_literal,historical14_additional_routes_literal:prior.historical14_additional_routes_literal,
   additional_tail_original_route_literal:prior.additional_tail_original_route_literal,
   current15_historical_routes_literal:historical,
   historical_original_admissions_literal:historical.map(h=>({module:h.module,acceptance_metadata:h.acceptance_metadata,qualification:h.qualification,original_record:h.original_record})),
   historical_original179_members:parent.historical_original179_members,
   historical_original179_qualification_literal:parent.historical_original179_qualification_literal,
   historical_original179_historical_qualification_literal:parent.historical_original179_historical_qualification_literal,
   historical_original192_boundary_literal:parent.historical_original192_boundary_literal,
   current_restored_original_order:plan.accepted_order,selected_current_original191_members:plan.accepted_members,
   retained_unselected_original32_members:retained_unselected,previous_retained_unselected_original46_members_literal:parent.retained_unselected_original46_members,
   selected_original_order:order,module_members:members,imports,
   provider_pool:{modules:order.length,project_edges:edges.length,topological_order:topo,edges},
   minimal_new_accepted_closure:{roots:newModules,modules:minimal.length,project_edges:minimalEdges.length,topological_order:minimal,edges:minimalEdges},
   exact_reroutes:reroutes,identity_checks,prior_conservation_checks,
   historical_qualification:parent.historical_qualification,parent_historical_qualification:parent.parent_historical_qualification,previous_parent_historical_qualification:parent.previous_parent_historical_qualification,
   historical_identity_qualification:{source_node_object_git_absent:missingGit,source_node_identity_fields_preserved:true,current_selected_object_identities_complete:true,tail_encoded_sha256_absence_preserved:true,current191_acquisition_claim:"Bound only to original current helper receipt and postcheck; no proof stage replay and no payload acquired by this recovery."},
   counts:{new_accepted_modules:newModules.length,new_theorem_endpoints:V.accepted_endpoint_count,new_full_explicit_inputs:V.accepted_full_explicit_inputs,inherited_original_members:223,current208_archive_originals:208,additional_historical_originals:15,actual_current_restored_original_members:191,actual_current_archive_original_members:176,actual_current_historical_original_members:15,retained_unselected_prior_members:32,restored_original_members:members.length,source_object_identities:members.length*2,actual_current_indexed_identities:identity_checks.length,preserved_prior_custody_identities:prior_conservation_checks.length,null_traces:members.filter(r=>Object.hasOwn(r,"trace")&&r.trace===null).length,absent_trace_fields:members.filter(r=>!Object.hasOwn(r,"trace")).length,historical_source_node_null:oldNodes.filter(n=>Object.hasOwn(n,"trace")&&n.trace===null).length,historical_source_node_absent:oldNodes.filter(n=>!Object.hasOwn(n,"trace")).length,current_selected_source_node_null:38,current_selected_source_node_absent:153,retained_trace_payloads:0,source_bytes:members.reduce((n,r)=>n+r.source.bytes,0),object_bytes:members.reduce((n,r)=>n+r.object.bytes,0),trace_bytes:0},
   excluded_failed_or_uninvoked:excluded,receipt_verification:I.receipt_result_pin,custody_verification:I.custody_result_pin,projection_checks:checks,
   qualification:"All223 mixed prior provider nodes and original records remain literal. The208 current archive originals are mapped through their separate owner indices, not a contiguous pool prefix. Exactly191 originals were restored and postchecked, including15 existing historical objects; only these same-source/same-object identities are rerouted to the current archive. The32 unselected originals retain21 C436,10 C424 and1 C428 routes. Complete historical15 admissions and carrier qualifications, historical13 routes, both cross-run audit-only histories, four frozen object Git absences, trace fields, original limits and unknowns remain unchanged. Only complete original three-stage target acceptances add providers. The tail's original plan labels, missing encoded SHA and historical codec qualification remain literal despite successful current restoration. No payload was acquired or decoded by this recovery. Canonical integration remains separate; P196 unresolved.",
   p196:"UNRESOLVED"
 };
}
