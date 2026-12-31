function buildCombinedSixtyOne228Global264Projection(I,U){
 const checks=[];function check(name,pass){checks.push({name,pass:!!pass});if(!pass)throw Error(name);}
 const V=I.receipt_result,C=I.custody_result,P=I.publication,plan=I.plan,parent=I.parent_projection,context=I.source_context;
 const baseline=parent.original264_projection_metadata_literal;
 const normalized=p=>{if(!p)return null;const q={bytes:p.bytes,sha256:p.sha256};if(Object.hasOwn(p,"blob"))q.blob=p.blob;if(Object.hasOwn(p,"git_blob")){check("consistent historical Git aliases",!Object.hasOwn(q,"blob")||q.blob===p.git_blob);q.blob=p.git_blob;}return q;};
 const identity=(a,b)=>{const x=normalized(a),y=normalized(b);return !!x&&!!y&&["bytes","sha256","blob"].every(k=>!Object.hasOwn(y,k)||x[k]===y[k]);};
 check("complete original custody and stages",C.status==="ACTUAL_ORIGINAL_CUSTODY_PASS"&&C.checks.every(r=>r.pass)&&V.checks.every(r=>r.pass)&&V.original_postcheck.status==="passed"&&V.original_postcheck.selected_original_count===228);
 check("same actual source run attempt",C.source===I.source&&String(C.run_id)===String(I.run_id)&&String(C.attempt)===String(I.attempt)&&P.source_commit===I.source&&String(P.run_id)===String(I.run_id)&&String(P.attempt)===String(I.attempt));
 check("same complete original index",U.eq(V.index_pin,I.pins["FILE_INDEX.json"]));
 const index=JSON.parse(I.raw["FILE_INDEX.json"]),oldNodes=parent.provider_nodes,oldOrder=oldNodes.map(n=>n.module),oldByModule=new Map(oldNodes.map(n=>[n.module,n]));
 const contextByModule=new Map(context.nodes.map(n=>[n.module,n])),selectedSet=new Set(plan.accepted_order),selectedByModule=new Map(plan.accepted_members.map(r=>[r.module,r]));
 const parentOrder=parent.selected_original_order,parentByModule=new Map(parent.module_members.map(n=>[n.module,n])),parentNodeByModule=new Map(parent.provider_nodes.map(n=>[n.module,n]));
 const ownerIndices=Object.fromEntries(parentOrder.map((m,i)=>[m,i]));
 check("whole original264 order and members",oldNodes.length===264&&parent.module_members.length===264&&new Set(oldOrder).size===264&&U.eq(oldOrder,parentOrder)&&U.eq(parent.module_members.map(n=>n.module),parentOrder));
 check("current complete264 parent preserved",parent.original264_prefix_count===264&&U.eq(oldOrder,parent.original264_provider_order_literal)&&U.eq(parent.current_restored_original_order,plan.accepted_order)&&parent.accepted_members.length===0&&Object.keys(parent.original_acceptances).length===0&&parent.counts.new_accepted_modules===0);
 check("historical original254 prefix preserved",baseline.original254_prefix_count===254&&U.eq(oldOrder.slice(0,254),baseline.original254_provider_order_literal)&&U.eq(parent.original264_module_members_literal.slice(0,254),baseline.original254_module_members_literal));
 const historical=parent.current15_historical_routes_literal,historicalByModule=new Map(historical.map(h=>[h.module,h])),extra=parent.additional10_original_records_literal;
 check("all fifteen previous historical routes retained",historical.length===15&&new Set(historical.map(h=>h.module)).size===15&&U.eq(I.complete_source_restoration_map.historical15_qualifications_and_routes_literal,historical));
 check("all ten additional original records retained",extra.length===10&&U.eq(oldOrder.slice(254),extra.map(r=>r.module))&&U.eq(extra,I.complete_source_restoration_map.extra10_complete_records_literal));
 check("selected228 exact order",plan.accepted_members.length===228&&new Set(plan.accepted_order).size===228&&U.eq(plan.accepted_members.map(r=>r.module),plan.accepted_order)&&U.eq(plan.accepted_order,context.selected_original_order));
 check("all228 originals selected from one current archive",plan.original_archives.length===1&&U.eq(plan.original_archives[0],parent.archive)&&plan.accepted_members.filter(r=>r.route.kind==="existing_archive_member").length===228&&plan.accepted_members.filter(r=>r.route.kind==="existing_historical_original").length===0);
 check("ten historical records are restored from current archive",U.eq(plan.accepted_members.filter(r=>r.route.original_owner_index>=254).map(r=>r.module),extra.map(r=>r.module))&&parent.additional10_selected_routes_literal.length===10);
 for(const row of plan.accepted_members){
   const n=oldByModule.get(row.module),cn=contextByModule.get(row.module),pi=ownerIndices[row.module],member=parent.module_members[pi];
   check("literal selected original node "+row.module,!!n&&U.eq(n,cn)&&U.eq(n.imports,row.imports));
   check("selected original identities "+row.module,identity(row.source,n.source)&&identity(row.object,n.object));
   check("original record trace field "+row.module,row.trace_field_present===Object.hasOwn(n.original_record,"trace")&&(row.trace_field_present?row.trace_field_value===n.original_record.trace&&n.original_record.trace===null:!Object.hasOwn(row,"trace_field_value")));
   check("source node trace field "+row.module,row.source_node_trace_field_present===Object.hasOwn(n,"trace")&&(row.source_node_trace_field_present?row.source_node_trace_field_value===n.trace&&n.trace===null:!Object.hasOwn(row,"source_node_trace_field_value")));
   check("actual264 original owner selector "+row.module,Number.isInteger(pi)&&member.module===row.module&&U.eq(row.provider,I.parent_projection_pin)&&row.provider_selector==="/module_members/"+pi&&U.eq(row.original_record_authority,I.parent_projection_pin)&&row.original_record_selector==="/provider_nodes/"+pi+"/original_record"&&row.route.original_owner_index===pi);
   check("literal selected complete original member "+row.module,U.eq(row.complete_member_record,member)&&identity(row.source,member.source)&&identity(row.object,member.object));
   check("literal selected archive pin "+row.module,row.route.kind==="existing_archive_member"&&U.eq(row.source,member.source)&&U.eq(row.object,member.object)&&row.route.archive_id===parent.archive.id);
   if(pi>=254){const e=extra[pi-254];check("literal historical authority with current archive route "+row.module,!!e&&e.module===row.module&&U.eq(row.extra_acceptance_literal,e.original_acceptance)&&U.eq(row.extra_transport_literal,e.original_transport)&&U.eq(row.qualification,parent.extra10_qualification_literal));}
 }
 check("selected trace counts retained",plan.accepted_members.filter(r=>r.trace_field_present).length===174&&plan.accepted_members.filter(r=>!r.trace_field_present).length===54&&plan.accepted_members.filter(r=>r.source_node_trace_field_present).length===65&&plan.accepted_members.filter(r=>!r.source_node_trace_field_present).length===163);
 const previousAccepted=parent.previous13_members_literal,previousAdmissions=parent.previous13_original_acceptances_literal;
 check("all thirteen previous admissions restoration-only",previousAccepted.length===13&&Object.keys(previousAdmissions).length===13&&previousAccepted.every(a=>!plan.target_order.includes(a.module)));
 check("nine selected and four global-only previous admissions",U.eq(previousAccepted.filter(a=>selectedSet.has(a.module)).map(a=>a.module),context.previous13_selected_for_restoration)&&context.previous13_selected_for_restoration.length===9&&U.eq(previousAccepted.filter(a=>!selectedSet.has(a.module)).map(a=>a.module),context.previous13_global_only)&&context.previous13_global_only.length===4);
 for(const a of previousAccepted){const admission=previousAdmissions[a.module],member=parentByModule.get(a.module);check("previous complete admission retained "+a.module,U.eq(a.acceptance,admission.pin)&&admission.complete_record.status==="passed"&&admission.complete_record.module===a.module&&admission.complete_record.same_object_preserved===true&&identity(a.source,member.source)&&identity(a.object,member.object));}
 const crossRun=oldNodes.filter(n=>n.original_record.verification_scope==="AUDIT_ONLY_CROSS_RUN_COMPLETION");
 check("both inherited audit-only histories literal",crossRun.length===2&&crossRun.every(n=>n.original_record.source_compilations===0&&n.original_record.official_replay_invocations===0&&U.eq(n,parentNodeByModule.get(n.module))));
 const missingGit=oldNodes.filter(n=>!Object.hasOwn(n.object,"blob")&&!Object.hasOwn(n.object,"git_blob")).map(n=>n.module);
 check("four frozen-node object Git absences preserved",U.eq(missingGit,["P196.Direct196Nongrowth.Earlier000SecondColumn","P196.Direct196Nongrowth.Earlier000TenNineThirdScalar","P196.Direct196Nongrowth.Earlier000TenNineThirdColumn","P196.Direct196Nongrowth.Earlier000TenNineActual196"]));
 const tail=historicalByModule.get("P196.Direct196Nongrowth.GrowingZeroLowNineTail");
 check("tail encoded qualification and raw identity preserved",!!tail&&tail.object_route.encoded_sha256_present===false&&!Object.hasOwn(tail.object_route.carrier,"sha256")&&U.eq(tail.object_route.encoded_identity_fieldset,["blob","bytes"])&&tail.object.blob==="c88d071f199abd152769a0180f6a1d0d943b3bbd"&&tail.object.bytes===319344&&tail.object.sha256==="8ff7be75dec14a719942f86994e070791972e39e1ddc65488e288662d0fa5ee6");
 const a=P.archive,archive={id:I.archive_id,format:"tar.gz",bytes:a.bytes,sha256:a.sha256,source_commit:I.source,evidence_commit:I.evidence_commit,evidence_tree:I.evidence_tree,run_id:String(I.run_id),attempt:String(I.attempt),file_index:I.pins["FILE_INDEX.json"],publication:I.publication_pin,payload_acquisition_in_this_recovery:false,qualification:"Current archive contains228 restored original providers and actual complete fresh targets. The36 unselected originals retain prior archive routes. All historical admission, missing-field and codec qualifications remain literal."};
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
     check("complete previous264 member "+node.module,!!original);
     const row={...original,source:currentMember(node.module,"source",original.source),object:currentMember(node.module,"object",original.object)};
     members.push(row);
     reroutes.push({module:node.module,old_source:original.source,old_object:original.object,new_source:row.source,new_object:row.object,historical_record_unchanged:true,proof_processes:0,previous_route:{kind:selected.route.kind,authority:selected.provider,selector:selected.provider_selector,complete_route_literal:selected.route}});
   }else{
     check("unselected existing264 archive member "+node.module,!!old);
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
 check("whole264 provider node prefix and order literal",U.eq(providerNodes.slice(0,264),oldNodes)&&U.eq(order.slice(0,264),oldOrder));
 check("228 reroutes and36 unselected preserved",members.length===264+newModules.length&&reroutes.length===228&&retained_unselected.length===36&&U.eq(members.map(n=>n.module),order));
 check("separate current and previous custody scopes",identity_checks.length===2*(228+newModules.length)&&prior_conservation_checks.length===72);
 check("15 earlier historical provider nodes literal",historical.every(h=>U.eq(providerNodes.find(n=>n.module===h.module),oldByModule.get(h.module))));
 check("ten added historical provider nodes literal",extra.every(h=>U.eq(providerNodes.find(n=>n.module===h.module),oldByModule.get(h.module))));
 const retainedArchiveIds=new Set(retained_unselected.map(r=>r.source.archive_id)),retainedArchives=parent.archives.filter(a=>retainedArchiveIds.has(a.id)),archives=[...retainedArchives,archive],archive_counts=Object.fromEntries(archives.map(a=>[a.id,members.filter(r=>r.source.archive_id===a.id&&r.object.archive_id===a.id).length]));
 check("four unselected archive routes retained exactly",retainedArchives.length===4&&retainedArchiveIds.size===4&&archive_counts["c436-m1-four-original-run52919300949-1"]===21&&archive_counts["c424-residual-five-original-run52878264422-1"]===10&&archive_counts["c427-mzero-nine-original-run52888298658-1"]===1&&archive_counts["c439-c1-m0-remaining-forty-one-original-run52939978500-1"]===4);
 check("all current eligible archive routes",archive_counts[I.archive_id]===228+newModules.length&&members.every(r=>r.source.archive_id===r.object.archive_id&&archives.some(a=>a.id===r.source.archive_id)));
 check("no accepted source or object replay",V.scheduler.accepted_dependency_rebuilds===0&&V.scheduler.accepted_dependency_replays===0&&V.original_postcheck.accepted_dependency_rebuilds===0&&V.original_postcheck.accepted_dependency_replays===0);
 const priorMetadata={...parent};delete priorMetadata.provider_nodes;delete priorMetadata.module_members;
 return {
   schema:"R94_C442_ORIGINAL228_GLOBAL264_RESTORE_ONLY_PROJECTION_V1",status:"ACTUAL_ORIGINAL_OBJECTS_ONLY_NO_PROOF_REEXECUTION",
   source_run:{source_commit:I.source,evidence_commit:I.evidence_commit,evidence_tree:I.evidence_tree,run_id:String(I.run_id),attempt:String(I.attempt)},
   accepted_members:V.accepted_members,original_acceptances,
   inherited_original_acceptance_authorities:{complete_parent264:I.parent_projection_pin,previous264:parent.previous_original264_projection,previous254:parent.earlier_original254_authority_literal,previous254_utf8_parts:parent.earlier_original254_utf8_manifest_literal,extra10:parent.inherited_original_acceptance_authorities.extra10},
   previous13_original_acceptances_literal:previousAdmissions,previous13_members_literal:previousAccepted,
   archive,archives,archive_original_counts:archive_counts,
   previous_original264_projection:I.parent_projection_pin,
   selected228_source_context:I.source_context_pin,selected228_source_restoration_map:I.source_restoration_pin,
   provider_nodes:providerNodes,original264_prefix_count:264,original264_provider_order_literal:oldOrder,
   original264_projection_metadata_literal:priorMetadata,
   original264_module_members_literal:parent.module_members,original264_archives_literal:parent.archives,
   original264_node_order_literal:parentOrder,current264_owner_indices_literal:ownerIndices,
   current15_historical_routes_literal:historical,
   additional10_original_records_literal:extra,additional10_selected_routes_literal:parent.additional10_selected_routes_literal,
   earlier_original254_authority_literal:parent.earlier_original254_authority_literal,earlier_original254_utf8_manifest_literal:parent.earlier_original254_utf8_manifest_literal,
   extra10_qualification_literal:parent.extra10_qualification_literal,extra10_shape_peer_literal:parent.extra10_shape_peer_literal,
   current_restored_original_order:plan.accepted_order,selected_current_original228_members:plan.accepted_members,
   retained_unselected_original36_members:retained_unselected,
   selected_original_order:order,module_members:members,imports,
   provider_pool:{modules:order.length,project_edges:edges.length,topological_order:topo,edges},
   minimal_new_accepted_closure:{roots:newModules,modules:minimal.length,project_edges:minimalEdges.length,topological_order:minimal,edges:minimalEdges},
   exact_reroutes:reroutes,identity_checks,prior_conservation_checks,
   historical_qualification:parent.historical_qualification,parent_historical_qualification:parent.parent_historical_qualification,previous_parent_historical_qualification:parent.previous_parent_historical_qualification,
   previous_historical_identity_qualification_literal:parent.historical_identity_qualification,
   historical_identity_qualification:{source_node_object_git_absent:missingGit,source_node_identity_fields_preserved:true,current_selected_object_identities_complete:true,tail_encoded_sha256_absence_preserved:true,current228_acquisition_claim:"Bound only to original current helper receipt and postcheck; no proof stage replay and no payload acquired by this recovery."},
   counts:{new_accepted_modules:newModules.length,new_theorem_endpoints:V.accepted_endpoint_count,new_full_explicit_inputs:V.accepted_full_explicit_inputs,inherited_original_members:264,previous_archive_original_members:264,additional_historical_original_providers:10,historical_qualified_provider_records:25,actual_current_restored_original_members:228,actual_current_archive_original_members:228,actual_current_historical_original_members:0,retained_unselected_prior_members:36,restored_original_members:members.length,source_object_identities:members.length*2,actual_current_indexed_identities:identity_checks.length,preserved_prior_custody_identities:prior_conservation_checks.length,null_traces:members.filter(r=>Object.hasOwn(r,"trace")&&r.trace===null).length,absent_trace_fields:members.filter(r=>!Object.hasOwn(r,"trace")).length,historical_source_node_null:oldNodes.filter(n=>Object.hasOwn(n,"trace")&&n.trace===null).length,historical_source_node_absent:oldNodes.filter(n=>!Object.hasOwn(n,"trace")).length,current_selected_source_node_null:65,current_selected_source_node_absent:163,retained_trace_payloads:0,source_bytes:members.reduce((n,r)=>n+r.source.bytes,0),object_bytes:members.reduce((n,r)=>n+r.object.bytes,0),trace_bytes:0},
   excluded_failed_or_uninvoked:excluded,receipt_verification:I.receipt_result_pin,custody_verification:I.custody_result_pin,projection_checks:checks,
   parent_qualification_literal:parent.qualification,
   qualification:"All264 prior provider nodes and original records remain literal. Exactly228 originals were restored and postchecked from the existing current archive, with zero historical-carrier acquisitions. Only their same-source and same-object identities are rerouted to the current archive. The36 unselected originals retain21 C436,10 C424,1 C427 and4 C439 routes. All13 previous admissions remain accepted, with9 selected for restoration and4 global-only. Complete earlier15 and additional10 historical admissions and carrier qualifications, both cross-run audit-only histories, four frozen object Git absences, Git alias fields, trace fields, original limits and unknowns remain unchanged. The tail missing encoded SHA and HDescendant original git recipe plus separate verified raw-log route remain literal. Only complete original three-stage target acceptances add providers. No payload was acquired or decoded by this recovery. Canonical integration remains separate; P196 unresolved.",
   p196:"UNRESOLVED"
 };
}
