function buildRemainingFive123Global174Projection(I,U){
 const checks=[];function check(name,pass){checks.push({name,pass:!!pass});if(!pass)throw Error(name);}
 const V=I.receipt_result,C=I.custody_result,P=I.publication,plan=I.plan,parent=I.parent_projection,context=I.source_context;
 check("actual completed custody",C.status==="ACTUAL_ORIGINAL_CUSTODY_PASS"&&C.checks.length>0&&C.checks.every(r=>r.pass));
 check("actual complete receipt checks",V.checks.length>0&&V.checks.every(r=>r.pass)&&V.original_postcheck.status==="passed"&&V.original_postcheck.selected_original_count===123);
 check("exact source and attempt joins",C.source===I.source&&String(C.run_id)===String(I.run_id)&&String(C.attempt)===String(I.attempt)&&P.source_commit===I.source&&String(P.run_id)===String(I.run_id)&&String(P.attempt)===String(I.attempt));
 check("same original actual index",U.eq(V.index_pin,I.pins["FILE_INDEX.json"]));
 const index=JSON.parse(I.raw["FILE_INDEX.json"]);
 check("exact selected123 order",plan.accepted_members.length===123&&U.eq(plan.accepted_order,plan.accepted_members.map(r=>r.module))&&U.eq(plan.accepted_order,context.original_order));
 check("complete global174 authority",parent.module_members.length===174&&parent.selected_original_order.length===174&&parent.provider_nodes.length===174&&parent.accepted_members.length===6);
 const byModule=new Map(context.nodes.map(n=>[n.module,n])),selectedSet=new Set(plan.accepted_order),parentMembers=new Map(parent.module_members.map(n=>[n.module,n]));
 const oldNodes=parent.provider_nodes,oldByModule=new Map(oldNodes.map(n=>[n.module,n]));
 check("all inherited174 source nodes and identities literal",oldNodes.length===174&&new Set(oldNodes.map(n=>n.module)).size===174&&U.eq(oldNodes.map(n=>n.module),parent.selected_original_order)&&oldNodes.every(n=>n.original_record&&n.object&&U.eq(n.imports,parent.imports[n.module])));
 check("all168 preceding nodes literal",U.eq(oldNodes.slice(0,168),parent.historical_original168_nodes));
 check("literal165 historical nodes",U.eq(oldNodes.slice(0,165),parent.historical_original165_nodes));
 for(const a of parent.accepted_members){const admission=parent.original_acceptances[a.module];check("parent original admission "+a.module,U.eq(a.acceptance,admission.pin)&&admission.complete_record.status==="passed"&&admission.complete_record.module===a.module&&admission.complete_record.same_object_preserved===true);}
 const ownerIndices=new Set();
 for(const old of plan.accepted_members){
   const n=byModule.get(old.module),oi=old.original_owner_index,authority=n.original_record;
   check("literal subset owner "+old.module,Number.isInteger(oi)&&oi>=0&&oi<174&&!ownerIndices.has(oi)&&parent.selected_original_order[oi]===old.module&&U.eq(n,oldNodes[oi])&&old.provider_selector==="/module_members/"+oi&&old.original_record_selector==="/provider_nodes/"+oi+"/original_record"&&U.eq(old.provider,I.parent_projection_pin)&&U.eq(old.original_record_authority,I.parent_projection_pin)&&U.eq(old.complete_member_record,parent.module_members[oi]));ownerIndices.add(oi);
   check("literal subset source object "+old.module,["source","object"].every(k=>["blob","bytes","sha256"].every(f=>!Object.hasOwn(n[k],f)||old[k][f]===n[k][f])));
   check("literal historical trace presence "+old.module,old.trace_field_present===Object.hasOwn(authority,"trace")&&(old.trace_field_present?old.trace_field_value===authority.trace&&authority.trace===null:!Object.hasOwn(old,"trace_field_value")));
   check("literal source-node trace presence "+old.module,old.source_node_trace_field_present===Object.hasOwn(n,"trace")&&(old.source_node_trace_field_present?old.source_node_trace_field_value===n.trace&&n.trace===null:!Object.hasOwn(old,"source_node_trace_field_value")));
 }
 check("one exact preceding archive for subset123",plan.original_archives.length===1&&U.eq(plan.original_archives,[parent.archive]));
 check("current174 qualification literal",context.current_original174_qualification===parent.qualification&&U.eq(context.current_original174_parent_historical_qualification,parent.parent_historical_qualification)&&U.eq(context.current_original174_previous_parent_historical_qualification,parent.previous_parent_historical_qualification)&&U.eq(context.current_original174_historical_qualification,parent.historical_qualification));
 check("plan historical qualification literal",U.eq(plan.original_historical_qualification,context.historical_qualification)&&U.eq(plan.original_historical_qualification,parent.historical_qualification));
 const generic=oldNodes[132],eightSeven=oldNodes[155],eightAdmission=parent.inherited_original_acceptances[eightSeven.module];
 check("generic audit-only history retained",U.eq(generic,parent.historical_original165_nodes[132]));
 check("EightSeven original cross-run history retained",U.eq(eightSeven,parent.historical_original165_nodes[155])&&U.eq(eightSeven.original_record.acceptance,eightAdmission.pin)&&eightSeven.original_record.verification_scope==="AUDIT_ONLY_CROSS_RUN_COMPLETION");
 check("EightSeven stage counts not strengthened",eightSeven.original_record.source_compilations===0&&eightSeven.original_record.official_replay_invocations===0&&eightSeven.original_record.new_audit_invocations===1);
 const twoHigh=oldNodes[167],twoAdmission=parent.inherited_original_acceptances[twoHigh.module];
 check("TwoHigh preceding complete original retained",twoHigh.module==="P196.Direct196Nongrowth.COneNineFiveFourteenElevenTwoHigh"&&selectedSet.has(twoHigh.module)&&U.eq(twoHigh.origin.acceptance,twoAdmission.pin)&&twoHigh.native_acceptance==="ORIGINAL_COMPLETE_THREE_STAGE_ACCEPTANCE"&&twoAdmission.complete_record.same_object_preserved===true);
 check("four historical absent object Git fields retained",oldNodes.filter(n=>!Object.hasOwn(n.object,"blob")&&!Object.hasOwn(n.object,"git_blob")).length===4);
 const modes=oldByModule.get("P196.Actual196FourteenSourceEighteenOneGrowingModes");
 check("Modes historical qualification retained",U.eq(context.historical_qualification.modes,modes.original_record.qualifications));
 check("all actual accepted outcomes complete",V.accepted_members.length===V.outcomes.filter(o=>o.status==="ACCEPTED").length&&V.accepted_members.every(r=>V.outcomes.some(o=>o.module===r.module&&o.status==="ACCEPTED"&&o.acceptance?.pin.blob===r.acceptance.blob)));
 const retainedArchiveIds=new Set(parent.module_members.filter(r=>!selectedSet.has(r.module)).map(r=>r.source.archive_id));
 const retainedArchives=parent.archives.filter(a=>retainedArchiveIds.has(a.id));
 check("two exact prior archives retain51 unselected providers",retainedArchiveIds.size===2&&retainedArchives.length===2&&U.eq(retainedArchives,parent.archives)&&retainedArchives[0].id==="c424-residual-five-original-run52878264422-1"&&retainedArchives[1].id==="c427-mzero-nine-original-run52888298658-1");
 const a=P.archive,archive={id:I.archive_id,format:"tar.gz",bytes:a.bytes,sha256:a.sha256,source_commit:I.source,evidence_commit:I.evidence_commit,evidence_tree:I.evidence_tree,run_id:String(I.run_id),attempt:String(I.attempt),file_index:I.pins["FILE_INDEX.json"],publication:I.publication_pin,payload_acquisition_in_this_recovery:false,qualification:"Current original archive contains the selected123 originals plus actual target outputs. The unselected51 prior originals keep their exact two preceding archive routes (48 C424 and3 C428); no availability in this new archive is inferred."};
 if(a.storage==="concatenated_chunks"){
  check("actual archive descriptor bound",I.descriptor_pin.blob===a.parts_manifest_blob_sha&&I.descriptor_pin.sha256===a.parts_manifest_sha256);
  archive.parts=a.parts.map(p=>({path:p.path,blob:p.blob_sha,bytes:p.bytes,sha256:p.sha256,index:p.index,offset:p.offset}));archive.parts_manifest=I.descriptor_pin;
 }else{
  check("actual single original archive",a.storage==="single_blob"&&typeof a.blob_sha==="string");
  archive.blob={path:a.path,blob:a.blob_sha,bytes:a.bytes,sha256:a.sha256};
 }
 const newModules=V.accepted_members.map(r=>r.module),order=[...parent.selected_original_order,...newModules],pool=new Set(order),imports={...parent.imports,...Object.fromEntries(V.accepted_members.map(r=>[r.module,r.imports]))};
 check("new modules disjoint from all174 originals",new Set(order).size===order.length&&newModules.every(m=>!parent.selected_original_order.includes(m)));
 const members=[],reroutes=[],identity_checks=[],prior_conservation_checks=[],retained_unselected=[];
 function currentMember(module,kind,previous){
   const member=(kind==="source"?"target-work/sources/":"target-work/objects/")+module.replaceAll(".","/")+(kind==="source"?".lean":".olean"),p=index.files[member];
   check("actual current "+module+" "+kind,!!p&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&/^[0-9a-f]{40}$/.test(p.blob||"")&&/^[0-9a-f]{64}$/.test(p.sha256||""));
   check("current identity literal "+module+" "+kind,["bytes","sha256","blob"].every(k=>!Object.hasOwn(previous,k)||previous[k]===p[k]));
   const row={archive_id:I.archive_id,member,...p};identity_checks.push({module,kind,previous,actual:row,evidence:"CURRENT_ORIGINAL_INDEX",pass:true});return row;
 }
 for(const old of parent.module_members){
   if(selectedSet.has(old.module)){
     const row={...old,source:currentMember(old.module,"source",old.source),object:currentMember(old.module,"object",old.object)};
     members.push(row);reroutes.push({module:old.module,old_source:old.source,old_object:old.object,new_source:row.source,new_object:row.object,historical_record_unchanged:true,proof_processes:0});
   }else{
     check("unselected prior original absent from current proof intake "+old.module,!Object.hasOwn(index.files,"target-work/objects/"+old.module.replaceAll(".","/")+".olean")&&!Object.hasOwn(index.files,"target-work/sources/"+old.module.replaceAll(".","/")+".lean"));
     check("unselected exact original archive retained "+old.module,retainedArchiveIds.has(old.source.archive_id)&&old.source.archive_id===old.object.archive_id);
     members.push(old);retained_unselected.push(old);
     for(const kind of ["source","object"])prior_conservation_checks.push({module:old.module,kind,record:old[kind],authority:I.parent_projection_pin,evidence:"UNCHANGED_PREVIOUS_COMPLETE_CUSTODY_NOT_CURRENT_INDEX",pass:true});
   }
 }
 const original_acceptances={},newNodes=[];
 for(const accepted of V.accepted_members){
   check("new acceptance archive id literal "+accepted.module,accepted.source.archive_id===I.archive_id&&accepted.object.archive_id===I.archive_id);
   const outcome=V.outcomes.find(o=>o.module===accepted.module),row={module:accepted.module,source:currentMember(accepted.module,"source",accepted.source),object:currentMember(accepted.module,"object",accepted.object),trace:null};
   check("new complete acceptance literal member "+accepted.module,U.eq(row.source,accepted.source)&&U.eq(row.object,accepted.object));
   members.push(row);original_acceptances[accepted.module]={pin:outcome.acceptance.pin,complete_record:outcome.acceptance.record};
   newNodes.push({module:accepted.module,imports:accepted.imports,source:accepted.source,object:accepted.object,trace:null,original_record:accepted,origin:{kind:"ACTUAL_CURRENT_COMPLETE_ORIGINAL_ACCEPTANCE",acceptance:accepted.acceptance},native_acceptance:"ORIGINAL_COMPLETE_THREE_STAGE_ACCEPTANCE"});
 }
 for(let i=0;i<order.length;i++){const m=order[i];check("exact global closed import list "+m,Array.isArray(imports[m])&&imports[m].filter(d=>d.startsWith("P196.")).every(d=>pool.has(d)&&order.indexOf(d)<i));}
 const minimalSet=new Set();function visit(m){if(minimalSet.has(m))return;check("accepted dependency exists "+m,pool.has(m));minimalSet.add(m);for(const d of imports[m])if(d.startsWith("P196."))visit(d);}newModules.forEach(visit);
 const minimal=order.filter(m=>minimalSet.has(m)),edges=order.flatMap(m=>imports[m].filter(d=>d.startsWith("P196.")).map(d=>[m,d])),minimalEdges=edges.filter(([m])=>minimalSet.has(m));
 const excluded=V.outcomes.filter(o=>o.status!=="ACCEPTED").map(o=>({module:o.module,source:o.source,status:o.status,state:o.state,stages:o.stages,skip:o.skip||null,failure:o.failure||null,eligible:false,reason:"No complete original compile, same-object official replay and imported full-type/axiom audit acceptance."}));
 check("no failed or uninvoked target in global pool",excluded.every(o=>!pool.has(o.module)));
 check("all174 originals conserved",members.length===174+newModules.length&&retained_unselected.length===51&&reroutes.length===123);
 check("actual versus inherited identity scopes distinct",identity_checks.length===2*(123+newModules.length)&&prior_conservation_checks.length===102);
 check("global order member agreement",U.eq(members.map(m=>m.module),order));
 check("no accepted proof stages repeated",V.scheduler.accepted_dependency_rebuilds===0&&V.scheduler.accepted_dependency_replays===0&&V.original_postcheck.accepted_dependency_rebuilds===0&&V.original_postcheck.accepted_dependency_replays===0);
 const archives=[...retainedArchives,archive],archive_counts=Object.fromEntries(archives.map(a=>[a.id,members.filter(r=>r.source.archive_id===a.id&&r.object.archive_id===a.id).length]));
 check("exact three immutable archive route populations",archive_counts[retainedArchives[0].id]===48&&archive_counts[retainedArchives[1].id]===3&&archive_counts[archive.id]===123+newModules.length&&members.every(r=>archives.some(a=>a.id===r.source.archive_id&&a.id===r.object.archive_id)));
 const inherited={...parent.inherited_original_acceptances,...parent.original_acceptances};
 const providerNodes=[...oldNodes,...newNodes];
 return{
   schema:"R94_C428_MINIMAL123_GLOBAL174_MULTIARCHIVE_RESTORE_ONLY_PROJECTION_V1",
   status:"ACTUAL_ORIGINAL_OBJECTS_ONLY_NO_PROOF_REEXECUTION",
   source_run:{source_commit:I.source,evidence_commit:I.evidence_commit,evidence_tree:I.evidence_tree,run_id:String(I.run_id),attempt:String(I.attempt)},
   accepted_members:V.accepted_members,original_acceptances,archive,archives,archive_original_counts:archive_counts,
   selected123_source_context:I.source_context_pin,previous_original174_projection:I.parent_projection_pin,
   historical_original174_members:parent.module_members,historical_original174_nodes:oldNodes,
   historical_original168_members:parent.historical_original168_members,historical_original168_nodes:parent.historical_original168_nodes,
   historical_original167_members:parent.historical_original167_members,historical_original167_nodes:parent.historical_original167_nodes,
   historical_original165_nodes:parent.historical_original165_nodes,
   derived_parent_acceptance_nodes:parent.derived_parent_acceptance_nodes,
   selected_current_original123_members:plan.accepted_members,selected_current_original123_nodes:plan.accepted_order.map(m=>byModule.get(m)),
   retained_unselected_original51_members:retained_unselected,
   inherited_original_acceptances:inherited,historical_qualification:plan.original_historical_qualification,
   parent_historical_qualification:parent.historical_qualification,previous_parent_historical_qualification:parent.parent_historical_qualification,
   selected_original_order:order,current_restored_original_order:plan.accepted_order,module_members:members,provider_nodes:providerNodes,imports,
   provider_pool:{modules:order.length,project_edges:edges.length,topological_order:order,edges},
   minimal_new_accepted_closure:{roots:newModules,modules:minimal.length,project_edges:minimalEdges.length,topological_order:minimal,edges:minimalEdges},
   exact_reroutes:reroutes,identity_checks,prior_conservation_checks,
   counts:{new_accepted_modules:newModules.length,new_theorem_endpoints:V.accepted_endpoint_count,new_full_explicit_inputs:V.accepted_full_explicit_inputs,
     inherited_original_members:174,actual_current_restored_original_members:123,retained_unselected_prior_members:51,
     restored_original_members:members.length,source_object_identities:members.length*2,actual_current_indexed_identities:identity_checks.length,
     preserved_prior_custody_identities:prior_conservation_checks.length,
     null_traces:members.filter(r=>Object.hasOwn(r,"trace")&&r.trace===null).length,absent_trace_fields:members.filter(r=>!Object.hasOwn(r,"trace")).length,
     historical_source_node_null:oldNodes.filter(n=>Object.hasOwn(n,"trace")&&n.trace===null).length,
     historical_source_node_absent:oldNodes.filter(n=>!Object.hasOwn(n,"trace")).length,
     current_selected_source_node_null:8,current_selected_source_node_absent:115,retained_trace_payloads:0,
     source_bytes:members.reduce((n,r)=>n+r.source.bytes,0),object_bytes:members.reduce((n,r)=>n+r.object.bytes,0),trace_bytes:0},
   excluded_failed_or_uninvoked:excluded,receipt_verification:I.receipt_result_pin,custody_verification:I.custody_result_pin,projection_checks:checks,
   qualification:"The complete preceding174 provider pool and its original records are conserved literally. Exactly123 providers were restored and postchecked in this original run; their same source/object bytes are rerouted to its current archive. The other51 providers retain their exact preceding routes:48 in the C424 archive and3 in the C428 archive. They were neither imported nor executed, and no current-index evidence is claimed for them. The Generic and EightSeven cross-run stages, preceding TwoHigh and all six C428 original admissions, four historical missing object Git fields, trace presence and Modes qualifications are preserved without strengthening. New modules enter only after all three original strict stages pass. Three exact original archives are required for this global pool. A later target may choose its exact minimal closure. Canonical active integration is separate; P196 remains unresolved.",
   p196:"UNRESOLVED"
 };
}
