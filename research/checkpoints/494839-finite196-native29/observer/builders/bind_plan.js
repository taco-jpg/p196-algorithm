/* Pure binding of Root-supplied immutable origin records; no observer or publisher is invoked. */
function bindNative29ObserverPlan(d,H){
 const clone=x=>JSON.parse(JSON.stringify(x)),require=(ok,m)=>{if(!ok)throw Error(m);};
 for(const key of ["unbound_plan","control_peer","release","activation","activation_receipt","publication_failure","publication_success","stage_readback"]){const w=d[key];require(w&&H.equal(H.textPin(w.raw),w.pin)&&H.equal(JSON.parse(w.raw),w.data),"Whole binding record "+key);}
 const p=clone(d.unbound_plan.data),r=d.activation_receipt.data,o=d.origin;
 require(p.status==="PREPARATORY_EXACT_CONTROLS_ACTUAL_ORIGIN_UNASSIGNED","Exact preparatory predecessor");
 require(d.control_peer.data.status==="CLOSED_COMPACT_FINITE196_NATIVE29_CONTROL"&&d.control_peer.data.findings.length===0,"Closed distinct control peer");
 require(d.release.data.status==="ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH","Root flat release");
 for(const key of ["controller","manifest","workflow"]){require(H.equal(d.control_peer.data.subject[key],p.frozen[key]),"Peer "+key);require(H.equal(d.release.data[key],p.frozen[key]),"Flat release "+key);require(H.equal(r[key],p.frozen[key]),"Actual receipt "+key);}
 require(H.equal(d.release.data.peer,d.control_peer.pin)&&H.equal(r.peer,d.control_peer.pin)&&H.equal(r.release,d.release.pin)&&H.equal(r.activation,d.activation.pin),"Exact peer/release/activation binding");
 for(const[key,v]of Object.entries({run_id:o.id,job_id:o.job_id,head:o.head,stage:o.stage,attempt:1,run_number:1}))require(r[key]===v,"Actual origin "+key);
 require(r.status==="ONE_ORIGINAL_NATIVE_ACTIVATION_REGISTERED"&&r.actual_native_activations===1&&r.publisher_invocations===2,"Truthful publication accounting");
 require(H.equal(r.first_publisher_preentry_failure,d.publication_failure.pin)&&H.equal(r.second_publisher_result,d.publication_success.pin),"Both immutable publication records");
 require(d.publication_failure.data.status==="READ_ONLY_PARENT_CHECK_FAILED_BEFORE_ACTIVATION_CREATION"&&d.publication_failure.data.actual_activation_created===false&&d.publication_failure.data.actual_activation_tree_created===false&&d.publication_failure.data.actual_activation_commit_created===false&&d.publication_failure.data.publisher_ref_actions===0&&d.publication_failure.data.native_invocations===0,"Read-only first publication failure");
 require(d.publication_success.data.parent===o.stage&&d.publication_success.data.commit===o.head&&d.publication_success.data.ref.success===true&&H.equal(d.publication_success.data.activation,d.activation.pin),"Successful sole native activation");
 require(d.stage_readback.data.status==="ALL_PATHS_MATCH"&&d.stage_readback.data.commit===o.stage&&d.stage_readback.data.mismatches===0,"Exact actual parent readback");
 require(d.stage_readback.data.checks.some(x=>x.path===p.checkpoint_root+"/CONTROLLER.py"&&x.sha===p.frozen.controller.git_blob&&x.matched===true),"Canonical exact controller placement");
 p.status="FROZEN_CURRENT_NATIVE29_ORIGINAL_IDENTITIES_COMPLETE_TERMINAL_EVIDENCE_PENDING";
 p.frozen.control_peer=d.control_peer.pin;p.frozen.release=d.release.pin;p.frozen.activation=d.activation.pin;
 p.original_activation.stage_commit=o.stage;p.original_activation.peer=d.control_peer.pin;p.original_activation.release=d.release.pin;
 require(H.equal(p.original_activation,d.activation.data),"Complete actual activation object");
 p.expected_run.id=o.id;p.expected_run.job_id=o.job_id;p.expected_run.head=o.head;p.expected_run.stage=o.stage;
 p.unbound_fields=[];p.root_stage_readback=d.stage_readback.pin;
 p.current_publication_history={publisher_invocations:2,actual_native_activations:1,first_publisher_preentry_failure:d.publication_failure.pin,first_publisher_activation_creations:0,first_publisher_ref_actions:0,second_publisher_result:d.publication_success.pin,activation_receipt:d.activation_receipt.pin,canonical_path_readback:d.stage_readback.pin,qualification:"The first call failed on a read-only uppercase-path lookup before activation creation. Root added the identical controller blob at the already-required uppercase path. The second publisher call created the sole original native activation; no compiler replay occurred."};
 p.qualification="Exact actual Native29 run/job/head/stage and frozen ten source/type tuples are bound to Root's saved activation records. The current terminal evidence, source/type outcomes, observer result and admission remain unasserted. Root's publication history is two publisher calls, one native activation; the first call stopped on a read-only canonical-path lookup before any activation creation or ref action. All actual173/current1099 authority, complete provider projections, source/type/object/runtime/axiom gates and previous execution histories remain literal from the reviewed preparation. Root alone acquires the original terminal records and invokes the awaited observer.";
 return p;
}
