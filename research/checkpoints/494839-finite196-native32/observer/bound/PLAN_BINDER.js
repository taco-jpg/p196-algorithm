/* Pure binding of Root-supplied immutable publication records. No observer, publisher or native entry is invoked. */
function bindNative32ObserverPlan(d,H){
 const clone=x=>JSON.parse(JSON.stringify(x)),require=(ok,m)=>{if(!ok)throw Error(m);};
 for(const key of ["unbound_plan","control_peer","release","activation","activation_receipt","publisher_entry","stage_readback","publisher"]){const w=d[key];require(w&&H.equal(H.textPin(w.raw),w.pin),"Whole binding record "+key);if(w.data!==undefined)require(H.equal(JSON.parse(w.raw),w.data),"Whole JSON binding record "+key);}
 const p=clone(d.unbound_plan.data),r=d.activation_receipt.data,o=d.origin,s=r.result,e=d.publisher_entry.data;
 require(p.status==="PREPARATORY_EXACT_CONTROLS_ACTUAL_ORIGIN_UNASSIGNED","Exact preparatory predecessor");
 require(d.control_peer.data.status==="CLOSED_COMPACT_FINITE196_NATIVE32_CONTROL"&&d.control_peer.data.findings.length===0,"Closed distinct control peer");
 require(d.release.data.status==="ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH","Root flat release");
 for(const key of ["controller","manifest","workflow"]){
  require(H.equal(d.control_peer.data.subject[key],p.frozen[key]),"Peer "+key);
  require(H.equal(d.release.data[key],p.frozen[key]),"Flat release "+key);
  require(H.equal(d.activation.data[key],p.frozen[key]),"Actual activation controls "+key);
 }
 require(H.equal(d.release.data.publisher,d.publisher.pin)&&H.equal(e.publisher,d.publisher.pin),"Exact unchanged publisher");
 require(H.equal(d.release.data.peer,d.control_peer.pin)&&H.equal(d.activation.data.peer,d.control_peer.pin)&&H.equal(d.activation.data.release,d.release.pin)&&H.equal(s.activation,d.activation.pin),"Exact peer/release/activation binding");
 require(H.equal(d.release.data.counts,p.counts)&&H.equal(d.control_peer.data.counts,p.counts),"Exact actual fixed scope");
 require(r.schema==="P196_NATIVE32_ACTUAL_PUBLISHER_RECEIPT_V1"&&r.publisher_invocations===1&&r.successful===true&&H.equal(r.entry,d.publisher_entry.pin),"Exact actual single-call publication receipt");
 require(e.schema==="P196_NATIVE32_ACTUAL_PUBLISHER_ENTRY_V1"&&e.status==="ENTERED_ONCE"&&e.automatic_retry_allowed===false&&H.equal(e.peer,d.control_peer.pin)&&H.equal(e.release,d.release.pin),"Exact actual publisher entry and no automatic retry");
 require(H.equal(e.current_authority,{providers:p.baseline.actual189,current:p.baseline.current1119,adoption:p.baseline.native31_adoption,ratification:p.baseline.native31_ratification}),"Actual publisher entry preserves current189 authority");
 require(o&&/^[0-9a-f]{40}$/.test(o.head)&&/^[0-9a-f]{40}$/.test(o.stage)&&o.attempt===1&&o.run_number===1,"Exact Root-supplied activation origin");
 require(s.parent===o.stage&&s.commit===o.head&&r.actual_parent===s.parent&&r.actual_commit===s.commit&&H.equal(r.activation,s.activation)&&s.ref.success===true&&s.checks===6,"Successful sole native activation");
 require(d.stage_readback.data.status==="ALL_PATHS_MATCH"&&d.stage_readback.data.commit===r.stage_checkpoint.commit&&d.stage_readback.data.tree===r.stage_checkpoint.tree&&d.stage_readback.data.parent===r.stage_checkpoint.parent&&d.stage_readback.data.paths===r.stage_checkpoint.paths&&d.stage_readback.data.mismatches===0&&H.equal(e.stage,r.stage_checkpoint)&&H.equal(e.readback,d.stage_readback.pin),"Exact initial checkpoint readback");
 const required=[["controller",p.checkpoint_root+"/CONTROLLER.py",p.frozen.controller],["manifest",p.checkpoint_root+"/MANIFEST.json",p.frozen.manifest],["workflow",p.workflow_path,p.frozen.workflow],["peer",p.checkpoint_root+"/PEER.json",d.control_peer.pin],["release",p.checkpoint_root+"/ROOT_RELEASE.json",d.release.pin]];
 require(H.equal(r.parent_checks,[...required.map(([name,path,pin])=>({name,path,pin})),{activation_absent:true}]),"All exact actual parent checks and absence marker preserved");
 for(const[name,path,pin]of required)require(d.stage_readback.data.checks.some(x=>x.path===path&&x.sha===pin.git_blob&&x.matched===true),"Initial physical canonical file "+name);
 require(d.publisher.raw.includes('const checks=reads.map(r=>{if(r.status!=="fulfilled")throw r.reason;return r.value;});')&&d.publisher.raw.includes('checks:checks.length')&&d.publisher.raw.includes('return{activation_absent:true};')&&d.publisher.raw.includes('throw Error("native32 actual-parent mismatch "+name)')&&d.publisher.raw.includes('force:false'),"Reviewed publisher requires every current-parent hash, absent activation and compare-and-swap before success");
 p.frozen.control_peer=d.control_peer.pin;p.frozen.release=d.release.pin;p.frozen.activation=d.activation.pin;
 p.original_activation.stage_commit=o.stage;p.original_activation.peer=d.control_peer.pin;p.original_activation.release=d.release.pin;
 require(H.equal(p.original_activation,d.activation.data),"Complete actual activation object");
 p.expected_run.head=o.head;p.expected_run.stage=o.stage;
 const registered=Number.isSafeInteger(o.id)&&o.id>0&&Number.isSafeInteger(o.job_id)&&o.job_id>0;
 require(registered||(o.id===null&&o.job_id===null),"Run and job identities must both be exact or explicitly pending");
 p.expected_run.id=o.id;p.expected_run.job_id=o.job_id;
 p.status=registered?"FROZEN_CURRENT_NATIVE32_ORIGINAL_IDENTITIES_COMPLETE_TERMINAL_EVIDENCE_PENDING":"FROZEN_CURRENT_NATIVE32_PUBLICATION_IDENTITIES_EXACT_RUN_JOB_PENDING";
 p.unbound_fields=registered?[]:["expected_run.id","expected_run.job_id"];
 p.root_stage_readback=d.stage_readback.pin;
 p.current_publication_history={
  publisher_invocations:r.publisher_invocations,actual_native_activations:1,activation_receipt:d.activation_receipt.pin,publisher_entry:d.publisher_entry.pin,actual_receipt_schema:r.schema,
  publication_result:{record:d.activation_receipt.pin,path:["result"]},
  initial_stage_checkpoint:r.stage_checkpoint.commit,initial_stage_readback:d.stage_readback.pin,
  actual_activation_parent:s.parent,actual_activation_head:s.commit,
  successful_publisher_checks:s.checks,automatic_retry:e.automatic_retry_allowed,
  parent_preflight_basis:{publisher:d.publisher.pin,returned_result:{record:d.activation_receipt.pin,path:["result"]},successful_checks:6,required_files:required.map(([name,path,pin])=>({name,path,pin})),activation_absent_required:true},
  origin_basis:"Root-supplied original registration; the actual observer independently compares complete original run/jobs bytes to the fixed expected identities.",
  qualification:"Root's exact publisher receipt records invocation 1 and one successful activation. Its embedded result preserves actual parent/head/activation and six completed publisher checks. The exact reviewed publisher checks five immutable canonical files, flat release bindings and absence of ACTIVATE at the actual parent before a non-forced compare-and-swap. CP747 and the actual activation parent remain explicitly identified by their exact records. No publication failure, retry or second publisher call is inferred."
 };
 p.qualification="The exact actual Native32 activation head/stage and six frozen source/type tuples are bound to Root's saved publication receipt. Run/job identities are "+(registered?"the exact Root-supplied registered identities":"explicitly pending")+"; complete current terminal evidence, source/type outcomes, observer result and admission remain unasserted. All actual189/current1119 authority, complete provider projections, source/type/object/runtime/axiom gates and prior execution histories remain literal from the reviewed preparation. Root alone acquires original terminal records and invokes the awaited observer.";
 return p;
}
