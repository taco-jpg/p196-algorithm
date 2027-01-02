/* Pure binding of Root-supplied immutable publication records. No observer, publisher or native entry is invoked. */
function bindNative34ObserverPlan(d,H){
 const clone=x=>JSON.parse(JSON.stringify(x)),require=(ok,m)=>{if(!ok)throw Error(m);};
 for(const key of ["unbound_plan","control_peer","release","activation","activation_receipt","publisher_entry","publisher_result","stage_readback","publisher"]){const w=d[key];require(w&&H.equal(H.textPin(w.raw),w.pin),"Whole binding record "+key);if(w.data!==undefined)require(H.equal(JSON.parse(w.raw),w.data),"Whole JSON binding record "+key);}
 const p=clone(d.unbound_plan.data),r=d.activation_receipt.data,o=d.origin,s=d.publisher_result.data,e=d.publisher_entry.data;
 require(p.status==="PREPARATORY_EXACT_CONTROLS_ACTUAL_ORIGIN_UNASSIGNED","Exact preparatory predecessor");
 require(d.control_peer.data.status==="CLOSED_COMPACT_FINITE196_NATIVE34_CONTROL"&&d.control_peer.data.findings.length===0,"Closed distinct control peer");
 require(d.release.data.status==="ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH","Root flat release");
 for(const key of ["controller","manifest","workflow"]){
  require(H.equal(d.control_peer.data.subject[key],p.frozen[key]),"Peer "+key);
  require(H.equal(d.release.data[key],p.frozen[key]),"Flat release "+key);
  require(H.equal(d.activation.data[key],p.frozen[key]),"Actual activation controls "+key);
 }
 require(H.equal(d.release.data.publisher,d.publisher.pin)&&H.equal(e.publisher,d.publisher.pin),"Exact unchanged publisher");
 require(H.equal(d.release.data.peer,d.control_peer.pin)&&H.equal(d.activation.data.peer,d.control_peer.pin)&&H.equal(d.activation.data.release,d.release.pin)&&H.equal(s.activation,d.activation.pin),"Exact peer/release/activation binding");
 require(H.equal(d.control_peer.data.counts,p.counts),"Exact actual fixed scope");
 require(d.release.data.source_count===p.counts.new_sources&&d.release.data.full_public_type_count===p.counts.public_types&&d.release.data.ordered_audit_count===p.counts.ordered_audits&&H.equal(d.release.data.exact_source_ids,p.targets.map(t=>t.source.git_blob)),"Exact flat release scope and selected identities");
 require(r.schema==="P196_NATIVE34_ACTUAL_PUBLISHER_RECEIPT_V1"&&r.status==="ACTIVATION_PUBLISHED"&&r.publisher_actual_invocations===1&&H.equal(r.entry,d.publisher_entry.pin)&&H.equal(r.result,d.publisher_result.pin)&&r.automatic_retry_allowed===false,"Exact actual single-call publication receipt and external result pin");
 require(e.schema==="P196_NATIVE34_ACTUAL_PUBLISHER_ENTRY_V1"&&e.status==="ENTERING_EXACT_PUBLISHER_ONCE"&&e.automatic_retry_allowed===false&&H.equal(e.peer,d.control_peer.pin)&&H.equal(e.release,d.release.pin),"Exact actual publisher entry and no automatic retry");
 const authority={providers:p.baseline.actual192,current:p.baseline.current1125,adoption:p.baseline.native32_adoption,ratification:p.baseline.native32_ratification,object_bytes:p.counts.copied_object_bytes,provider_count:p.counts.copied_providers,source_identity_count:p.excluded_source_count};
 require(H.equal(d.release.data.current_authority,authority)&&H.equal(d.control_peer.data.authority,authority),"Actual Root release and peer preserve complete current192 authority");
 require(H.equal(d.control_peer.data.zero_native33_history,p.prior_actual_authority.native33_zero_entry_history.closure)&&H.equal(d.release.data.closed_native33_zero_entry,p.prior_actual_authority.native33_zero_entry_history.closure),"Separate exact Root-closed Native33 zero-entry history");
 require(o&&/^[0-9a-f]{40}$/.test(o.head)&&/^[0-9a-f]{40}$/.test(o.stage)&&o.attempt===1&&o.run_number===1,"Exact Root-supplied activation origin");
 require(s.parent===o.stage&&s.commit===o.head&&r.stage===s.parent&&r.head===s.commit&&r.candidate===s.commit&&H.equal(r.activation,s.activation)&&s.ref.success===true&&s.checks===6,"Successful sole native activation");
 require(d.stage_readback.data.status==="ALL_PATHS_MATCH"&&d.stage_readback.data.commit===e.stage_commit&&d.stage_readback.data.mismatches===0&&H.equal(e.stage_readback,d.stage_readback.pin),"Exact initial checkpoint readback; actual activation parent is independently bound by the successful publisher result");
 const required=[["controller",p.checkpoint_root+"/CONTROLLER.py",p.frozen.controller],["manifest",p.checkpoint_root+"/MANIFEST.json",p.frozen.manifest],["workflow",p.workflow_path,p.frozen.workflow],["peer",p.checkpoint_root+"/PEER.json",d.control_peer.pin],["release",p.checkpoint_root+"/ROOT_RELEASE.json",d.release.pin]];
 for(const[name,path,pin]of required)require(d.stage_readback.data.checks.some(x=>x.path===path&&x.sha===pin.git_blob&&x.matched===true),"Initial physical canonical file "+name);
 require(d.publisher.raw.includes('const checks=reads.map(r=>{if(r.status!=="fulfilled")throw r.reason;return r.value;});')&&d.publisher.raw.includes('checks:checks.length')&&d.publisher.raw.includes('return{activation_absent:true};')&&d.publisher.raw.includes('throw Error("native34 actual-parent mismatch "+name)')&&d.publisher.raw.includes('force:false'),"Reviewed publisher requires every current-parent hash, absent activation and compare-and-swap before success");
 p.frozen.control_peer=d.control_peer.pin;p.frozen.release=d.release.pin;p.frozen.activation=d.activation.pin;
 p.original_activation.stage_commit=o.stage;p.original_activation.peer=d.control_peer.pin;p.original_activation.release=d.release.pin;
 require(H.equal(p.original_activation,d.activation.data),"Complete actual activation object");
 p.expected_run.head=o.head;p.expected_run.stage=o.stage;
 const registered=Number.isSafeInteger(o.id)&&o.id>0&&Number.isSafeInteger(o.job_id)&&o.job_id>0;
 require(registered,"Run and job identities must both be exact");
 p.expected_run.id=o.id;p.expected_run.job_id=o.job_id;
 p.status="FROZEN_CURRENT_NATIVE34_ORIGINAL_IDENTITIES_COMPLETE_TERMINAL_EVIDENCE_PENDING";
 p.unbound_fields=[];
 p.root_stage_readback=d.stage_readback.pin;
 p.current_publication_history={
  publisher_invocations:r.publisher_actual_invocations,actual_native_activations:1,activation_receipt:d.activation_receipt.pin,publisher_entry:d.publisher_entry.pin,actual_receipt_schema:r.schema,
  publication_result:{record:d.publisher_result.pin,path:[]},publication_result_reference:{record:d.activation_receipt.pin,path:["result"]},
  initial_stage_checkpoint:e.stage_commit,initial_stage_readback:d.stage_readback.pin,
  actual_activation_parent:s.parent,actual_activation_head:s.commit,
  successful_publisher_checks:s.checks,automatic_retry:e.automatic_retry_allowed,
  parent_preflight_basis:{publisher:d.publisher.pin,returned_result:{record:d.publisher_result.pin,path:[]},successful_checks:6,required_files:required.map(([name,path,pin])=>({name,path,pin})),activation_absent_required:true,raw_parent_check_rows_retained:false},
  origin_basis:"Root-supplied original registration; the actual observer independently compares complete original run/jobs bytes to the fixed expected identities.",
  qualification:"Root's exact publication receipt records one publisher invocation and one successful activation. Its result is a separately saved immutable record, joined by the full pin in receipt.result. That full result preserves actual parent, head, activation and six completed checks. The exact reviewed publisher requires five immutable canonical files, flat release bindings and absent ACTIVATE at the actual parent before a non-forced compare-and-swap. All five files are also present in the whole initial staged checkpoint readback. The initial staging commit and the later actual activation parent are retained as distinct exact identities; the successful publisher performed the same five complete immutable-file checks and the absent-activation check at its actual parent. This receipt does not retain individual parent-check rows; none are fabricated. No failure, retry or second publisher call is inferred."
 };
 p.qualification="The exact actual Native34 activation, run, job, head and actual-parent identities are bound to Root's immutable publication records, separately from its initial staging checkpoint. Complete current terminal evidence, source/type outcomes, observer result and admission remain unasserted. All actual192/current1125 authority, complete provider projections, five source/type tuples, source/type/object/runtime/axiom gates and prior execution histories remain literal from the reviewed preparation. Native32 retains both complete observer outcomes and only its one valid result. The complete Root-closed Native33 pre-runtime zero-entry history remains separate, with no source consumption, observation or adoption. Root alone acquires original terminal records and invokes the awaited observer.";
 return p;
}
