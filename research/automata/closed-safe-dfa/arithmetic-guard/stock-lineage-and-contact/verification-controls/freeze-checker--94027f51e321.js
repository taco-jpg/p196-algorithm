function checkGuard36ExactFreeze(input,readText,H){
 const rows=[],ok=(name,pass)=>rows.push({name,pass:!!pass}),same=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256,eq=(a,b)=>H.canonical(a)===H.canonical(b),raw=p=>readText(p.git_blob),doc=p=>JSON.parse(raw(p)),R=input.references;
 for(const[k,p]of Object.entries(R))ok("Whole freeze input identity: "+k,same(H.textPin(raw(p)),p));
 const F=doc(R.freeze),I=doc(R.interface),DA=doc(R.disabled_authority),A=doc(R.authority),C=raw(R.controller),W=raw(R.workflow);
 ok("Exactly prescribed five fields",F.permitted_fields.length===5&&eq(F.permitted_fields.map(x=>({file:x.file,field:x.path?x.path.join("."):x.constant})),[{file:"authority",field:"status"},{file:"authority",field:"execution_authorized"},{file:"controller",field:"PLAN_STATUS"},{file:"controller",field:"AUTHORITY_PIN"},{file:"workflow",field:"CONTROLLER_PIN"}]));
 ok("Root frozen authority only two authorized fields",eq(A,{...DA,status:"ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE",execution_authorized:true}));
 const expectedC=raw(R.disabled_controller).replace('PLAN_STATUS="DISABLED_REVIEW_REQUIRED"','PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"').replace("AUTHORITY_PIN="+JSON.stringify(R.disabled_authority),"AUTHORITY_PIN="+JSON.stringify(R.authority));
 ok("Frozen controller only status and authority pin",C===expectedC);
 ok("Frozen workflow only controller pin",W===raw(R.disabled_workflow).replace("CONTROLLER_PIN="+JSON.stringify(R.disabled_controller),"CONTROLLER_PIN="+JSON.stringify(R.controller)));
 ok("Exactly three complete freeze documents",F.files.length===3);
 const look={authority:[R.disabled_authority,R.authority],controller:[R.disabled_controller,R.controller],workflow:[R.disabled_workflow,R.workflow]};
 for(const d of F.files){
  const pair=look[d.name];ok(d.name+" exact complete original/current pins",!!pair&&same(d.before,pair[0])&&same(d.after,pair[1]));
  ok(d.name+" complete before/after text",d.whole_before===raw(pair[0])&&d.whole_after===raw(pair[1]));
  let x=d.whole_before;
  for(let n=0;n<d.edits.length;n++){const[a,b]=d.edits[n];ok(d.name+" unique forward substitution "+n,x.split(a).length===2);x=x.replace(a,b);}
  ok(d.name+" exact whole forward",x===d.whole_after);
  for(let n=d.edits.length-1;n>=0;n--){const[a,b]=d.edits[n];ok(d.name+" unique reverse substitution "+n,x.split(b).length===2);x=x.replace(b,a);}
  ok(d.name+" exact whole inverse",x===d.whole_before);
 }
 for(const[k,p]of Object.entries({interface:R.interface,current_owner:R.root_owner,current_targets:R.root_targets,current_graph:R.root_graph,current960:R.current960,manifest:R.manifest,selection:R.selection,historical35_zero_entry:R.zero_entry35,measured_map_correction:R.measured_inverse,prior_executed_freeze:R.prior35_freeze}))ok("Root freeze current field: "+k,same(F[k],p));
 ok("Source totals unchanged by freeze",F.checks.source_total===232310&&F.checks.source_count===19&&F.checks.driver_bytes===99038&&F.checks.public_types===75&&F.checks.ordered_audits===61);
 ok("Freeze preserves stage/observer/control holds without activation",F.activation===false&&F.native_execution===0&&F.holds.length===3&&F.status==="ROOT_FROZEN_DISTINCT_WHOLE_CONTROL_PEER_REQUIRED_NOT_ACTIVATED");
 ok("Current controller still embeds reviewed complete validator",C.split(raw(R.validate)).length===2);
 ok("Current manifest and selection pins exact",same(A.manifest,R.manifest)&&same(A.selection,R.selection));
 ok("Frozen authority retains latest zero-entry history",same(A.guard35_pre_entry_snapshot.closure,R.zero_entry35)&&same(A.guard35_pre_entry_snapshot.controller_failure,R.failure35));
 const P=doc(R.publisher_inverse);
 ok("Publisher exact prior/current pin and full bytes",same(P.before,R.parent_publisher)&&same(P.after,R.publisher)&&P.whole_before===raw(R.parent_publisher)&&P.whole_after===raw(R.publisher));
 const expectedEdits=[["g35_","g36_"],["Guard35","Guard36"],["guard35","guard36"],["cp623_","cp625_"],["checkpoint623","checkpoint625"]];
 ok("Publisher exactly generation and stage key edits",eq(P.edits,expectedEdits));
 let pub=P.whole_before;for(const[a,b]of expectedEdits)pub=pub.replaceAll(a,b);
 ok("Publisher full forward replacement exact",pub===raw(R.publisher));
 for(const[a,b]of expectedEdits.slice().reverse())pub=pub.replaceAll(b,a);
 ok("Publisher full inverse exact",pub===raw(R.parent_publisher));
 ok("Publisher remains uninvoked",P.invoked===false);
 const ps=raw(R.publisher);
 ok("Publisher requires held flags, final peer and full CP625 readback",ps.includes('load("g36_freeze_held")')&&ps.includes('load("g36_control_peer_required")')&&ps.includes('!load("g36_final_control_peer_pin")')&&ps.includes('load("cp625_stage_verification")?.status!=="ALL_PATHS_MATCH"'));
 ok("Publisher retains actual parent five-file hashes and absent activation",ps.includes('const expected=[["controller",root+"/CONTROLLER.py"')&&ps.includes('H.textPin(r.structuredContent.content)')&&ps.includes('if(!H.equal(got,pin))')&&ps.includes('dir.some(f=>f.name==="ACTIVATE.json")'));
 ok("Publisher only creates one ACTIVATE leaf",ps.includes('const e=[{path:root+"/ACTIVATE.json",mode:"100644",type:"blob",sha:ap.git_blob}]'));
 ok("Publisher keeps expected-head nonforced publication",ps.includes('expected_sha:head,sha:cm.structuredContent.sha,force:false'));
 ok("Publisher retains unknown-publication reconciliation",ps.includes('if(head===load("g36_activation_candidate_commit"))')&&ps.includes('prior_publication_confirmed')&&ps.includes('unpublished_commit:load("g36_activation_candidate_commit")'));
 ok("Fresh temp filename and uppercase stage path remain bound",C.includes('original-guard36-ACTIVATE.json')&&W.includes('original-guard36-ACTIVATE.json')&&I.primary_paths.controller==="research/checkpoints/494839-original-guard36/CONTROLLER.py");
 return{schema:"P196_GUARD36_EXACT_FREEZE_PUBLISHER_DISTINCT_CHECKS_V1",comparisons:rows.length,findings:rows.filter(x=>!x.pass),rows,execution:{publisher:0,controller:0,native:0,original_endpoints:0,refs:0,activation:0}};
}
