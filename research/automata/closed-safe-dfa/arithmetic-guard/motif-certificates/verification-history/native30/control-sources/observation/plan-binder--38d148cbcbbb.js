/* Pure binding of Root-supplied immutable origin records. No observer, publisher or native entry is invoked. */
function bindNative30ObserverPlan(d,H){
 const clone=x=>JSON.parse(JSON.stringify(x)),require=(ok,m)=>{if(!ok)throw Error(m);};
 for(const key of ["unbound_plan","control_peer","release","activation","activation_receipt","publication_failure","publication_success","stage_readback","publisher"]){const w=d[key];require(w&&H.equal(H.textPin(w.raw),w.pin),"Whole binding record "+key);if(w.data!==undefined)require(H.equal(JSON.parse(w.raw),w.data),"Whole JSON binding record "+key);}
 const p=clone(d.unbound_plan.data),r=d.activation_receipt.data,o=d.origin,f=d.publication_failure.data,s=d.publication_success.data;
 require(p.status==="PREPARATORY_EXACT_CONTROLS_ACTUAL_ORIGIN_UNASSIGNED","Exact preparatory predecessor");
 require(d.control_peer.data.status==="CLOSED_COMPACT_FINITE196_NATIVE30_CONTROL"&&d.control_peer.data.findings.length===0,"Closed distinct control peer");
 require(d.release.data.status==="ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH","Root flat release");
 for(const key of ["controller","manifest","workflow"]){
  require(H.equal(d.control_peer.data.subject[key],p.frozen[key]),"Peer "+key);
  require(H.equal(d.release.data[key],p.frozen[key]),"Flat release "+key);
  require(H.equal(r.controls[key],p.frozen[key]),"Actual receipt controls "+key);
 }
 require(H.equal(d.release.data.publisher,d.publisher.pin)&&H.equal(r.publisher,d.publisher.pin)&&H.equal(r.controls.publisher,d.publisher.pin),"Exact unchanged publisher");
 require(H.equal(d.release.data.peer,d.control_peer.pin)&&H.equal(r.peer,d.control_peer.pin)&&H.equal(r.release,d.release.pin)&&H.equal(r.activation,d.activation.pin),"Exact peer/release/activation binding");
 for(const[key,v]of Object.entries({run_id:o.id,job_id:o.job_id,head:o.head,stage:o.stage,attempt:1,run_number:1}))require(r.origin[key]===v,"Actual origin "+key);
 require(H.equal(r.counts,p.counts),"Exact actual fixed scope");
 require(r.status==="ONE_ORIGINAL_NATIVE_ACTIVATION_REGISTERED"&&r.actual_native_activations===1&&r.publisher_invocations===2,"Truthful publication accounting");
 require(H.equal(r.first_publisher_preentry_failure,d.publication_failure.pin)&&H.equal(r.second_publisher_result,d.publication_success.pin),"Both immutable publication records");
 require(r.first_publisher_activation_creations===0&&r.first_publisher_ref_actions===0,"Receipt first call created nothing");
 require(f.status==="READ_ONLY_CONTENT_FETCH_FAILED_BEFORE_ACTIVATION_CREATION"&&f.activation_blob_created===false&&f.tree_created===false&&f.commit_created===false&&f.ref_action===false&&f.actual_native_activations===0,"Read-only first publication failure");
 require(H.equal(f.publisher,d.publisher.pin)&&f.publisher_invocation===1&&f.failed_read_index===0&&f.failed_path===p.checkpoint_root+"/CONTROLLER.py","Exact first read-only publisher scope");
 require(s.parent===o.stage&&s.commit===o.head&&s.ref.success===true&&s.checks===6&&H.equal(s.activation,d.activation.pin),"Successful sole native activation");
 require(d.stage_readback.data.status==="ALL_PATHS_MATCH"&&d.stage_readback.data.commit===r.stage_checkpoint&&d.stage_readback.data.mismatches===0&&H.equal(r.stage_readback,d.stage_readback.pin),"Exact initial checkpoint readback");
 const required=[["controller",p.checkpoint_root+"/CONTROLLER.py",p.frozen.controller],["manifest",p.checkpoint_root+"/MANIFEST.json",p.frozen.manifest],["workflow",p.workflow_path,p.frozen.workflow],["peer",p.checkpoint_root+"/PEER.json",d.control_peer.pin],["release",p.checkpoint_root+"/ROOT_RELEASE.json",d.release.pin]];
 require(r.actual_parent_checks.length===6&&r.actual_parent_checks.filter(x=>x.activation_absent===true).length===1,"Complete actual-parent preflight with absent activation");
 require(f.independent_same_parent_readback.length===5,"Complete first-parent independent readback");
 for(const[name,path,pin]of required){
  require(r.actual_parent_checks.filter(x=>x.name===name&&x.path===path&&H.equal(x.pin,pin)).length===1,"Exact actual-parent file "+name);
  require(f.independent_same_parent_readback.filter(x=>x.name===name&&x.path===path&&H.equal(x.pin,pin)&&x.matched===true).length===1,"Exact first-parent readback file "+name);
  require(d.stage_readback.data.checks.some(x=>x.path===path&&x.sha===pin.git_blob&&x.matched===true),"Initial physical canonical file "+name);
 }
 p.status="FROZEN_CURRENT_NATIVE30_ORIGINAL_IDENTITIES_COMPLETE_TERMINAL_EVIDENCE_PENDING";
 p.frozen.control_peer=d.control_peer.pin;p.frozen.release=d.release.pin;p.frozen.activation=d.activation.pin;
 p.original_activation.stage_commit=o.stage;p.original_activation.peer=d.control_peer.pin;p.original_activation.release=d.release.pin;
 require(H.equal(p.original_activation,d.activation.data),"Complete actual activation object");
 p.expected_run.id=o.id;p.expected_run.job_id=o.job_id;p.expected_run.head=o.head;p.expected_run.stage=o.stage;
 p.unbound_fields=[];p.root_stage_readback=d.stage_readback.pin;
 p.current_publication_history={publisher_invocations:r.publisher_invocations,actual_native_activations:r.actual_native_activations,first_publisher_preentry_failure:d.publication_failure.pin,first_publisher_activation_creations:r.first_publisher_activation_creations,first_publisher_ref_actions:r.first_publisher_ref_actions,second_publisher_result:d.publication_success.pin,activation_receipt:d.activation_receipt.pin,initial_stage_checkpoint:r.stage_checkpoint,initial_stage_readback:d.stage_readback.pin,first_failure_actual_parent:f.actual_parent,actual_activation_parent:o.stage,actual_parent_checks:clone(r.actual_parent_checks),qualification:"The first publisher call stopped at a read-only controller content fetch before any activation, tree, commit or ref creation. Root then read and hash-matched all five immutable files at that same first parent. The unchanged second publisher checked the five exact controls and absent activation at the later actual parent, then created the sole original native activation. Initial checkpoint and actual activation parent remain separately identified; no compiler replay occurred."};
 p.qualification="Exact actual Native30 run/job/head/stage and six frozen source/type tuples are bound to Root's saved activation records. Complete current terminal evidence, source/type outcomes, observer result and admission remain unasserted. Root's two publisher calls and sole native activation are retained with both actual parents and the initial checkpoint readback distinguished. All actual180/current1108 authority, complete provider projections, source/type/object/runtime/axiom gates and prior execution histories remain literal from the reviewed preparation. Root alone acquires original terminal records and invokes the awaited observer.";
 return p;
}
