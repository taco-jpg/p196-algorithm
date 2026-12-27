function reviewFreeBit55After362Continuation(I,U){
 const checks=[];const need=(v,m)=>{if(!v)throw Error("FreeBit55Continuation: "+m);checks.push(m);};
 const eq=(a,b,m)=>need(U.equalLosslessValues(a,b),m);
 const pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
 const identity=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
 const match=(a,b,m)=>{U.assertIdentity(pin(a),pin(b),m);checks.push(m);};
 const body=(v,m)=>{need(v&&typeof v.body==="string",m+" complete body");match(identity(v.body),v.record,m+" exact identity");return v.body;};
 const parsed=(v,m)=>JSON.parse(body(v,m));
 need(I.schema==="p196-freebit55-after362-complete-source-input-v1","Exact continuation input schema");
 need(I.external_current_execution===null,"No invented current execution");
 body(I.utility,"Saved raw-byte utility");
 for(const[k,v]of Object.entries(I.selected))body(v,"Selected "+k);
 for(const[k,v]of Object.entries(I.historical))body(v,"Existing "+k);
 const S=I.selected,H=I.historical,M=JSON.parse(S.manifest.body),C=JSON.parse(S.closure.body),V=JSON.parse(S.overlays.body),T=JSON.parse(S.transfer.body),A=JSON.parse(S.audit_inverse.body);
 const O=JSON.parse(H.original_input.body),D=JSON.parse(H.admission362.body);
 need(H.original_index.record.computed_git_blob==="0eff94719ea1b4fd85bdd51f3268e5d298aca0f1","Use existing fixed55 source packet");
 need(H.original_peer83_index.record.computed_git_blob==="da7c34008f464021fe569ab5ca5d3e87e66e3372","Reuse existing source83 review without replay");
 need(H.admission362.record.computed_git_blob==="ba64e5dc0c7196fb483fede1bbab1b03849e79e3","Reuse exact362 native admission");
 const fileMap=new Map(O.files.map(x=>[x.role,x]));
 for(const f of O.files)match(identity(f.body),pin(f),"Original packet whole file "+f.role);
 const API=JSON.parse(fileMap.get("api").body);
 match(M.original_packet,H.original_index.record,"Manifest original packet");
 match(M.original_source_peer.index,H.original_peer83_index.record,"Manifest original independent83");
 match(M.admitted_parent.record,H.admission362.record,"Manifest accepted362 parent");
 need(M.admitted_parent.objects===34&&M.admitted_parent.files===89&&D.accepted_context.objects===34&&D.accepted_context.files===89,"Existing34 objects89 files retained");
 need(M.admitted_parent.canonical_key===null&&M.admitted_parent.ledger_entry_added===false,"No invented parent canonical key");
 need(A.counts.pairs===4&&A.counts.changed===1&&A.counts.literal===3&&A.counts.stages===2&&A.counts.positions===2,"Exact bounded two-open correction");
 for(const[g,v]of Object.entries(A.source_pool)){body(v,"Inverse pool "+g);need(v.record.computed_git_blob===g,"Inverse pool exact key "+g);}
 for(const pair of A.pairs){
   let current=A.source_pool[pair.before.computed_git_blob].body;match(identity(current),pair.before,"Inverse before "+pair.role);
   for(const stage of pair.stages){
     match(identity(current),stage.before_record,"Stage before "+stage.label);
     need(stage.positions.length===1,"One exact occurrence "+stage.label);
     const p=stage.positions[0];
     need(current.slice(p.utf16_start,p.utf16_end)===p.before&&p.utf16_end-p.utf16_start===p.before.length,"Literal correction position "+stage.label);
     need(U.utf8Encode(current.slice(0,p.utf16_start),U.LIMITS.logical_record_bytes).length===p.utf8_start,"Literal UTF8 correction offset "+stage.label);
     need(/^open ZeroGapGrowingNine(?:CorridorFirstDeparture|MirrorTailForcesHighCut)\n$/.test(p.before),"Only known global opens corrected");
     need(p.after==="open P196.Actual196NongrowthAdjacency."+p.before.slice(5),"Exact namespace qualification");
     const after=current.slice(0,p.utf16_start)+p.after+current.slice(p.utf16_end);
     match(identity(after),stage.after_record,"Stage after "+stage.label);
     need(after.slice(0,p.utf16_start)+p.before+after.slice(p.utf16_start+p.after.length)===current,"Complete reverse correction "+stage.label);
     current=after;
   }
   match(identity(current),pair.after,"Inverse final "+pair.role);
   need(current===A.source_pool[pair.after.computed_git_blob].body,"Exact saved final body "+pair.role);
   if(pair.role!=="actual_full18_imported_audit"){need(pair.stages.length===0,"Theorem source is literal "+pair.role);need(current===fileMap.get(pair.role).body,"Theorem unchanged from reviewed packet "+pair.role);}
 }
 match(M.namespace_correction.selected_execution_audit,S.audit.record,"Corrected selected audit");
 match(M.namespace_correction.inverse,S.audit_inverse.record,"Complete audit correction inverse");
 need(M.namespace_correction.source_bytes_changed===0&&M.namespace_correction.public_statement_bytes_changed===0&&M.namespace_correction.caller_bytes_changed===0,"No theorem/header/caller edit");
 need(S.audit.body===A.source_pool["443f08c1e4ced18bd2dd7fa05768bfdf12b4c937"].body,"One selected corrected actual audit");
 const overlays=new Map(V.pairs.map(x=>[x.module,x]));
 need(V.count===5&&overlays.size===5&&V.new_proof_edits===0&&V.source_rebuilds===0,"Five prior accepted source selections only");
 const imports=s=>[...s.matchAll(/^import[ \t]+([A-Za-z0-9_. \t]+)[ \t]*$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 const rows=new Map(C.rows.map(x=>[x.module,x])),effective=new Map();
 need(C.nodes===41&&C.rows.length===41&&rows.size===41&&C.project_edges===58&&C.edges.length===58,"Exact41 node58 edge dependency graph");
 need(C.topological_modules.length===41&&new Set(C.topological_modules).size===41,"Complete topological order");
 const positions=new Map(C.topological_modules.map((x,i)=>[x,i]));const rebuiltEdges=[];
 for(const row of C.rows){
   const original=O.sources[row.module];need(typeof original==="string","Existing complete original source "+row.module);
   match(identity(original),row.original,"Original source identity "+row.module);
   const overlay=overlays.get(row.module);const selected=overlay?body(overlay.after,"Accepted overlay "+row.module):original;
   if(overlay){
     body(overlay.before,"Historical overlay source "+row.module);
     need(overlay.before.body===original,"Overlay preserves original source "+row.module);
     eq(imports(original),overlay.imports_before,"Original overlay imports "+row.module);
     eq(imports(selected),overlay.imports_after,"Selected overlay imports "+row.module);
     eq(overlay.imports_before,overlay.imports_after,"Prior source change preserves imports "+row.module);
   }
   effective.set(row.module,selected);match(identity(selected),row.effective,"Effective source identity "+row.module);
   eq(imports(selected),row.imports,"Complete import list "+row.module);
   need(row.selected_overlay===!!overlay,"Overlay selection flag "+row.module);
   need(row.canonical_source_path==="lean/"+row.module.replaceAll(".","/")+".lean","Exact source module path "+row.module);
   for(const dep of row.imports){if(dep==="Std")continue;need(rows.has(dep),"Every project import supplied "+row.module+" -> "+dep);need(positions.get(dep)<positions.get(row.module),"No cyclic or forward dependency "+row.module+" -> "+dep);rebuiltEdges.push({from:row.module,to:dep});}
   if(row.status.startsWith("ADMITTED362_")){
     const p=row.module.replaceAll(".","/");const src=D.accepted_context_records[p+".lean"],obj=D.accepted_context_records[p+".olean"];
     need(!!src&&!!obj,"Accepted source/object pair exists "+row.module);match(row.effective,src,"Effective source equals native-admitted362 bytes "+row.module);
     if(overlay)match(overlay.accepted_object,obj,"Overlay exact accepted object "+row.module);
   }
 }
 eq([...rebuiltEdges].sort((a,b)=>(a.from+a.to).localeCompare(b.from+b.to)),[...C.edges].sort((a,b)=>(a.from+a.to).localeCompare(b.from+b.to)),"All58 import edges reproduced");
 eq(C.external_imports,["Std"],"Sole external import");
 const statuses={};for(const r of C.rows)statuses[r.status]=(statuses[r.status]||0)+1;
 eq(statuses,{ADMITTED362_EXACT:29,ADMITTED362_SOURCE_OVERLAY:5,ACCEPTED_HISTORICAL239_COPIED341_R95_TRANSFER_PENDING:1,UPSTREAM_SOURCE_REVIEWED_NATIVE_PENDING:2,ACCEPTED_RUNTIME36_N1_R95_TRANSFER_PENDING:1,FIXED_FREEBIT55_SOURCE_REVIEWED_NATIVE_PENDING:3},"Honest34accepted/2transfer/2upstream/3fixed partition");
 eq(M.fixed_scope,{modules:3,endpoints:3,explicit_arguments:55,arities:[18,19,18],native_stages_if_activated:9},"Fixed55 remains three endpoints");
 need(M.fixed_endpoints.length===3&&API.endpoints.length===3,"Three original public endpoints");
 for(let i=0;i<3;i++){
   const e=M.fixed_endpoints[i],old=API.endpoints[i],source=effective.get(e.module);
   for(const key of Object.keys(old))eq(e[key],old[key],"Original API field "+i+"/"+key);
   need(e.arity===e.arguments.length&&e.proof_source_changed===false&&e.audit_statement_changed===false&&e.native_acceptance===null,"Unchanged full caller and no native claim "+e.module);
   match(identity(source),e.source,"Fixed source exact "+e.module);
   need(source.includes(e.full_header),"Whole public type retained "+e.module);
   const audit=i===2?S.audit.body:fileMap.get(i===0?"root_audit":"generic_audit").body;
   match(identity(audit),e.execution_audit,"Selected full imported audit "+e.module);
   need(audit.includes(e.full_example_header),"Whole imported example retained "+e.module);
   need(!/\b(sorry|admit|native_decide|sorryAx)\b/.test(source)&&!/^\s*(?:unsafe\s+)?axiom\b/m.test(source),"No proof gaps or new axiom declarations "+e.module);
 }
 for(const k of["profile_definition","profiles","actual_fourth_terms"])eq(M.unchanged_support_definitions[k],API[k],"Existing support definition "+k);
 need(API.scope.actual_witnesses===14&&API.scope.actual_old_terms===168&&API.scope.actual_new_terms===173&&API.scope.profile_arms===6,"Existing14 witnesses/168-to173 terms/six profiles retained");
 const actual=effective.get(M.fixed_endpoints[2].module);
 need(actual.includes("free_bit_seventh_nine_six_predecessor_profiles\n      (columnSum u U) (columnSum v V) U V a b"),"Actual lift uses SAME predecessor u and output v");
 need(M.physical_row_distinction.head_belongs_to==="v = orbit (t - 21)"&&M.physical_row_distinction.classified_predecessor==="u = orbit (t - 22)"&&M.physical_row_distinction.same_witnesses_reused===true&&M.physical_row_distinction.independent_reclassification_of_u_using_v_head===false,"Distinct physical rows preserved");
 need(T.suppliers.length===2&&T.new_mathematical_endpoint_credit===0&&T.new_ledger_entries===0&&T.automatic_rebuild===false,"Existing supplier transfers grant no new proof credit");
 for(const supplier of T.suppliers){
   match(supplier.source,rows.get(supplier.module).effective,"Exact external supplier source "+supplier.module);
   need(supplier.current_transfer_acceptance===null&&supplier.source_compile===false,"No fictitious R95 transfer or supplier rebuild "+supplier.module);
 }
 match(T.suppliers[0].prior_authority,H.copy341_review.record,"Historical239 saved copy authority");
 match(T.suppliers[1].prior_authority,H.n1_admission.record,"Runtime36 N1 admission authority");
 need(T.suppliers[1].source_foundation_same===true&&T.suppliers[1].object_foundation_same===false&&T.suppliers[1].lean_executable_sha_matches_r95===true&&T.suppliers[1].checker_executable_sha_matches_r95===true,"N1 source/executable match does not conceal different Foundation object");
 need(T.suppliers[0].install_historical_ledger_as_current===false,"No historical ledger relabeled current");
 for(const u of M.upstream_pending){match(u.source,rows.get(u.module).effective,"Upstream source "+u.module);need(u.native_acceptance===null,"Upstream native still pending "+u.module);}
 need(M.upstream_pending.length===2&&M.upstream_pending[0].arity===15&&M.upstream_pending[1].arity===16,"Two prior supplier endpoint arities preserved");
 eq(M.fresh_source_obligations_total.modules,5,"Total five new source obligations");
 eq(M.fresh_source_obligations_total.arguments,86,"Total86arguments across separate upstream and55 cohorts");
 eq(M.fresh_source_obligations_total.native_stages,15,"Total15planned native stages");
 for(const[k,v]of Object.entries(M.future_authority))need(v===null,"Future authority remains unbound "+k);
 for(const[k,v]of Object.entries(M.operations))need(v===0,"No prior suite or current execution operation "+k);
 for(const excluded of C.excluded_owner_modules)need(!rows.has(excluded),"No other-owner source included "+excluded);
 return{schema:"p196-root179-freebit55-after362-source-review-v1",status:"PASS_SOURCE_CONTINUATION_ONLY_NATIVE_AND_TRANSFER_PENDING",check_count:checks.length,checks,original_packet:H.original_index.record,original_source_peer:H.original_peer83_index.record,admitted_parent:H.admission362.record,selected: Object.fromEntries(Object.entries(S).map(([k,v])=>[k,v.record])),counts:{source_nodes:41,project_edges:58,accepted362:34,accepted_source_overlays:5,accepted_supplier_transfers_pending:2,upstream_native_pending:2,fixed_modules:3,fixed_endpoints:3,fixed_arguments:55,all_new_source_obligations:5,all_new_arguments:86},audit_changes:2,theorem_source_changes:0,first_three_original55_endpoints_preserved:true,physical_rows_distinct:true,current_native_acceptance:false,new_mathematical_endpoint_credit:0,old_source_or_proof_suite_replays:0,provider_requests:0,native_processes:0,current_execution:null,qualification:"Focused source/custody/dependency continuation review. Existing643/83 mathematics reused without replay. Neither supplier R95 transfer nor five pending Lean modules is admitted by this review."};
}
