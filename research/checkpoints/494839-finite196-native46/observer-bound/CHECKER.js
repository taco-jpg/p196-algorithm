function checkFinite196Native46BoundObserver(I,H){
 const D=I.documents,checks=[],findings=[],v={},json=x=>JSON.stringify(x,null,2)+"\n",copy=x=>JSON.parse(JSON.stringify(x));
 const check=(pass,name)=>{checks.push({name,pass:!!pass});if(!pass)findings.push(name);},exact=(a,b,n)=>check(H.equal(a,b),n);
 for(const k of Object.keys(D).sort()){const w=D[k];exact(H.textPin(w.raw),w.pin,"whole wrapper "+k);if(!["unbound_source","source","publisher","builder"].includes(k))v[k]=JSON.parse(w.raw);}
 const p=v.plan,u=v.unbound_plan,si=v.source_inverse,pi=v.plan_inverse,input=v.input;
 exact(si.before,D.unbound_source.pin,"source inverse before");exact(si.after,D.source.pin,"source inverse after");exact(si.only_expected_plan_changed,true,"one literal source binding");
 exact(si.before_text,"const EXPECTED_PLAN="+JSON.stringify(D.unbound_plan.pin)+";","old expected-plan literal");exact(si.after_text,"const EXPECTED_PLAN="+JSON.stringify(D.plan.pin)+";","new expected-plan literal");
 const a=D.unbound_source.raw,b=D.source.raw,at=si.offset_utf16;
 exact(a.slice(at,at+si.before_text.length),si.before_text,"source old region");exact(b.slice(at,at+si.after_text.length),si.after_text,"source new region");
 exact(a.slice(0,at)+si.after_text+a.slice(at+si.before_text.length),b,"whole source forward");exact(b.slice(0,at)+si.before_text+b.slice(at+si.after_text.length),a,"whole source reverse");
 exact(pi.before,D.unbound_plan.pin,"plan inverse before");exact(pi.after,D.plan.pin,"plan inverse after");exact(pi.before_key_order,Object.keys(u),"old plan key order");exact(pi.after_key_order,Object.keys(p),"new plan key order");
 const forward=copy(u),reverse=copy(p),changed=new Set();
 for(const r of pi.fields){check(!changed.has(r.key),"unique changed plan field "+r.key);changed.add(r.key);exact(Object.hasOwn(u,r.key),r.before_present,"old field presence "+r.key);exact(Object.hasOwn(p,r.key),r.after_present,"new field presence "+r.key);exact(r.before,r.before_present?u[r.key]:null,"complete old field "+r.key);exact(r.after,r.after_present?p[r.key]:null,"complete new field "+r.key);if(r.after_present)forward[r.key]=copy(r.after);else delete forward[r.key];if(r.before_present)reverse[r.key]=copy(r.before);else delete reverse[r.key];}
 const ordered=(o,ks)=>Object.fromEntries(ks.map(k=>[k,o[k]]));
 exact(json(ordered(forward,pi.after_key_order)),D.plan.raw,"whole plan forward");exact(json(ordered(reverse,pi.before_key_order)),D.unbound_plan.raw,"whole plan reverse");
 for(const k of [...new Set([...Object.keys(u),...Object.keys(p)])].sort())if(!changed.has(k))exact(p[k],u[k],"literal untouched plan field "+k);
 exact(pi.fields.length,15,"exact fifteen current binding fields");
 exact([u.status,p.status],["UNBOUND_PENDING_ACTUAL_NATIVE_ORIGIN_AND_ORIGINAL_CUSTODY","BOUND_ORIGINAL_CURRENT_EVIDENCE_PENDING_ROOT_OBSERVER_ENTRY"],"unbound provenance and bound status");
 exact(p.historical_native46_unbound_observer_preparation,{source:D.unbound_source.pin,plan:D.unbound_plan.pin,interface:D.unbound_interface.pin,status:u.status,execution:u.execution,actual_evidence_unbound:true},"whole genuine unbound provenance");
 exact([p.counts.new_sources,p.counts.public_types,p.counts.ordered_audits,p.excluded_source_count],[9,29,29,1177],"fixed current selection and ledger");
 exact([p.expected_restore.providers.length,p.expected_restore.object_bytes],[225,128749088],"frozen225 complete copied-object authority");
 exact(input.schema,"P196_FINITE196_NATIVE46_OBSERVER_INPUT_V1","actual input schema");exact(Object.keys(input.documents).sort(),["activation","custody","inventory","jobs","result","run"],"six actual original roles");
 const refs={},n={};for(const k of Object.keys(input.documents).sort()){const w=input.documents[k];exact(H.textPin(w.raw),w.pin,"whole nested original "+k);refs[k]=w.pin;n[k]=JSON.parse(w.raw);}
 const c=n.custody,inv=n.inventory,rb=v.member_readback,pr=v.physical_readback;
 exact([n.run.id,n.jobs.jobs.length,n.jobs.jobs[0].id,n.run.head_sha,n.run.status,n.jobs.jobs[0].status],[53320676886,1,165128483469,"b9d5730a985c02c8d3a0acd4db21a72348d78b5d","completed","completed"],"actual terminal origin");
 exact([p.expected_run.id,p.expected_run.job_id,p.expected_run.head,p.expected_run.stage],[c.origin.run_id,c.origin.job_id,c.origin.head,c.origin.stage],"bound exact custody origin");
 exact(c.origin,p.current_origin_binding.origin,"whole actual origin");exact(refs,p.current_origin_binding.documents,"all six bound original pins");
 exact(D.input.pin,p.current_origin_binding.input,"whole input pin");exact(n.activation,p.original_activation,"whole published activation");
 exact([c.schema,c.status,c.findings],["P196_ROOT_NATIVE46_ORIGINAL_CUSTODY_V1","COMPLETE_MIXED_PARTITION_ORIGINAL_CUSTODY_CLOSED_OBSERVER_PENDING",[]],"whole original custody status");
 exact(c,p.current_original_evidence.custody_record,"whole direct custody preserved");for(const k of ["run","jobs","result","inventory"])exact(c[k],refs[k],"direct custody role "+k);
 exact([c.activation_published,c.activation_values_equal],[refs.activation,true],"published activation equality");
 exact(c.activation_saved,inv.files.find(r=>r.path==="ACTIVATE.json")?.pin,"saved original activation bytes");
 exact([c.member_readback,c.physical_readback],[D.member_readback.pin,D.physical_readback.pin],"whole member and physical custody pins");
 exact([c.current_members,c.current_bytes,c.original_log_requests,c.prior_provider_compiler_invocations],[inv.file_count,inv.total_bytes,1,0],"actual custody cardinality and no prior compiler");
 exact([inv.file_count,inv.files.length,inv.unique_blob_count,inv.total_bytes],[81,81,72,4316107],"whole original inventory dimensions");
 exact(n.result.inventory,refs.inventory,"result exact inventory");exact(n.result.raw_tree,inv.raw_tree,"result complete original tree");
 exact([rb.schema,rb.status,rb.findings],["P196_ROOT_NATIVE46_WHOLE_MEMBER_READBACK_V1","ALL_ORIGINAL_MEMBER_BYTES_VERIFIED",[]],"whole byte readback status");
 exact([rb.file_count,rb.checks.length,rb.unique_blob_count,rb.total_bytes,rb.binary_members],[81,81,72,4316107,8],"whole body readback dimensions");
 exact([rb.inventory,rb.physical_checkpoint,rb.physical_readback],[refs.inventory,c.physical_checkpoint.commit,D.physical_readback.pin],"whole readback exact records");
 exact([rb.original_endpoint_requests,rb.source_invocations,rb.type_invocations],[0,0,0],"whole readback did not replay");
 const members=new Map(inv.files.map(r=>[r.path,r.pin])),seen=new Set();
 exact(members.size,81,"unique original member paths");
 for(const row of rb.checks){check(!seen.has(row.path)&&members.has(row.path),"one exact readback member "+row.path);seen.add(row.path);exact(row.pin,members.get(row.path),"whole readback member identity "+row.path);exact([row.byte_verified,row.encoding],[true,row.path.endsWith(".olean")?"base64":"utf-8"],"whole byte readback presentation "+row.path);}
 exact(seen.size,81,"all current whole members covered");exact(rb.checks.filter(r=>r.path.endsWith(".olean")).length,8,"all eight binaries covered");
 exact([pr.schema,pr.status,pr.mismatches,pr.paths,pr.checks.length],["P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1","ALL_PATHS_MATCH",0,200,200],"physical200 path readback");
 exact([pr.commit,pr.tree,pr.parent],[c.physical_checkpoint.commit,c.physical_checkpoint.tree,c.physical_checkpoint.parent],"actual physical checkpoint");
 const paths=new Map(pr.checks.map(r=>[r.path,r.sha]));exact(paths.size,pr.paths,"all physical paths unique");check(pr.checks.every(r=>r.matched===true),"all physical paths matched");
 for(const row of inv.files)exact(paths.get(c.physical_checkpoint.prefix+"/"+row.path),row.pin.git_blob,"physical current member "+row.path);
 const pub=v.publisher_result,pe=v.publisher_entry,release=v.release,peer=v.control_peer,history=p.current_publication_history;
 exact([pub.parent,pub.commit,pub.activation,pub.checks,pub.ref.success],[c.origin.stage,c.origin.head,refs.activation,6,true],"actual publication result");
 exact([pe.stage.commit,v.stage_readback.commit],[history.prepared_checkpoint.commit,history.prepared_checkpoint.commit],"prepared checkpoint exact");
 exact(history.actual_parent_equals_prepared_checkpoint,pub.parent===pe.stage.commit,"prepared and actual parent distinction");
 exact(history.separate_publisher_receipt,null,"no invented separate publication receipt");
 exact([peer.status,peer.findings,release.status],["CLOSED_COMPACT_FINITE196_NATIVE46_CONTROL",[],"ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH"],"exact consumer tokens");
 for(const k of ["controller","manifest","workflow"])exact([peer.subject[k],release[k],pe[k]],[p.frozen[k],p.frozen[k],p.frozen[k]],"exact released control "+k);
 exact([p.frozen.control_peer,p.frozen.release,p.frozen.activation],[D.control_peer.pin,D.release.pin,D.activation.pin],"frozen actual control bindings");
 const gate=v.gate_result,gr=v.gate_receipt,g=gate.cases[0];
 exact([gate.status,gate.findings,g.require_evaluations,g.validate_inputs_distinct_require_sites,g.validate_inputs_unvisited_require_sites,g.require_failures,g.api_adapter_attempts],["PASS_COMPLETE_PINNED_VALIDATION",[],8405,2959,[],[],[]],"actual complete gate coverage");
 exact(g.inputs_verified,p.expected_inputs_verified,"whole current gate output");exact([gr.original_result,gr.original_envelope],[D.gate_result.pin,D.gate_envelope.pin],"actual gate receipt chain");
 exact([p.complete_validation_preflight.complete_controller_AST_parse,p.complete_validation_preflight.selected_function_compile_without_module_execution,p.complete_validation_preflight.complete_controller_compile_by_this_data_gate],[true,true,false],"truthful data gate compile scope");
 const m=v.binding_input_map;
 for(const k of Object.keys(m.documents).sort())exact(D[k].pin,m.documents[k],"whole exact binder input "+k);
 for(const k of ["source","plan","source_inverse","plan_inverse"])exact(D[k].pin,m.output[k],"exact binder output "+k);
 exact(m.builder,D.builder.pin,"pure binder identity");exact([m.actual_observer_invocations,m.original_endpoint_requests],[0,0],"pure binding scope");
 exact([v.unbound_checks.comparisons,v.unbound_checks.findings],[814,[]],"retained unbound preparation checks");
 return{schema:"P196_NATIVE46_BOUND_OBSERVER_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"CLOSED_EXACT_BOUND_OBSERVER_PREPARATION",subject:{source:D.source.pin,plan:D.plan.pin,input:D.input.pin},comparisons:checks.length,checks,findings,whole_documents:Object.keys(D).length,whole_document_bytes:Object.values(D).reduce((n,w)=>n+w.pin.bytes,0),execution:{observer:0,adopter:0,native:0,source:0,type:0,original_endpoints:0},qualification:"Pure whole-identity and inverse/current-metadata checks only. Original member bytes are Root-custodied; the sole actual observer has not been invoked by this checker."};
}
