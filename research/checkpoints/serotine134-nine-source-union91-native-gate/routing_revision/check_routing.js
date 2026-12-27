function checkRouting(B,E,O,H){
 const checks=[],J=x=>JSON.stringify(x),eq=(a,b)=>J(a)===J(b),P=s=>JSON.parse(s);
 const add=(name,pass,detail=null)=>checks.push({name,pass:!!pass,...(detail===null?{}:{detail})});
 const read=n=>Object.hasOwn(O,n)?O[n]:B[n],prefix=E.prefix+"/";
 add("actual inactive base metadata",E.base_metadata.sha===E.base&&E.base_metadata.tree.sha==="9dce08541a5574906eb87e1ce1a5a66272b7d5c1");
 add("owned branch snapshot is expected retired head",E.owned_ref_snapshot.object.sha===E.expected_owned_head&&E.owned_ref_snapshot.ref==="refs/heads/"+E.new_branch);
 add("new branch and old branch are distinct",E.new_branch!==E.old_branch);
 add("source-only authorization excludes native and ref",E.authorization.native_ref_original_operations_authorized===false);
 const expectedChain=[E.base,"794bd5a6772ffe589526e994d7a9c5fc7a1e7b0d","41433a17b36b93584b7648e5e4e8839cfc0013d3",E.old_author_final,E.old_binding,E.old_core];
 for(let i=0;i<expectedChain.length-1;i++){const c=i===0?E.base_metadata:E.prior_ancestry[expectedChain[i]];add("actual historical parent edge "+expectedChain[i],c?.parents.some(p=>p.sha===expectedChain[i+1]));}
 add("no installed NINE workflow in the actual inactive base",!E.workflow_binding.tree.tree.some(e=>e.path==="research-serotine134-nine-source-union91.yml"));
 add("complete immutable baseline text list",E.baseline_text_references.length===103&&Object.keys(B).length===103);
 for(const r of E.baseline_text_references){
  const h=H(B[r.relative_path]),e=E.base_gate_entries.find(v=>v.path===r.relative_path);
  add("baseline body and actual tree "+r.relative_path,r.commit===E.base&&r.path===prefix+r.relative_path&&eq(h,{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob})&&e?.sha===h.git_blob&&e?.size===h.bytes&&e?.type==="blob");
 }
 const runtime=["prepare_nine_union91_gate.py","scope.json","research-serotine134-nine-source-union91.yml.txt"],delta=P(O["CONTROL_DELTA.json"]);
 add("exactly three full behavioral frames",delta.frames.length===3&&delta.behavioral_change_count===3&&eq(delta.frames.map(f=>f.path),runtime.map(n=>prefix+n)));
 for(const n of runtime){
  const f=delta.frames.find(f=>f.path===prefix+n);
  add("full forward and inverse frame "+n,f.before===B[n]&&f.after===O[n]&&f.before.split(f.before_token).length===2&&f.after.split(f.after_token).length===2&&f.before.replace(f.before_token,f.after_token)===f.after&&f.after.replace(f.after_token,f.before_token)===f.before&&eq(f.before_pin,H(f.before))&&eq(f.after_pin,H(f.after)));
 }
 const before=P(B["scope.json"]),after=P(O["scope.json"]),unroute={...after,activation_branch:before.activation_branch};
 add("scope has one changed JSON leaf",eq(before,unroute)&&after.activation_branch===E.new_branch);
 add("scope remains PREPARED_INACTIVE",after.status==="PREPARED_INACTIVE");
 for(const n of ["source_commit","activation_base","root_control_review","independent_control_review"])add("scope unbound field "+n,after[n]===null);
 for(const [n,v] of Object.entries({new_module_count:9,new_endpoint_count:9,old_module_count:91,new_native_stages:27,provider_union_count:91,legacy_module_count:6,legacy_graft_count:111,receiver_original_requests_in_this_gate:0,old_builds:0,old_replays:0,new_tool_builds:0,new_trace_files:0,new_ledger_entries:0}))add("fixed scope "+n,after[n]===v);
 add("whole target descriptors preserved",eq(before.targets,after.targets)&&after.targets.length===9);
 add("nine endpoint cardinality preserved",after.targets.flatMap(t=>t.endpoints).length===9);
 const a=routingBlocks(B[runtime[0]]),b=routingBlocks(O[runtime[0]]),fb=P(O["FUNCTION_BINDINGS.json"]);
 add("all 27 callable names preserved",eq(Object.keys(a),Object.keys(b))&&Object.keys(a).length===27);
 for(const n of Object.keys(a))add("whole unchanged controller block "+n,a[n]===b[n]&&fb.old_callables.some(v=>v.name===n&&v.unchanged&&eq(v.baseline,H(a[n]))&&eq(v.current,H(b[n]))));
 add("strict native stage entire enclosing class preserved",a.NativeGate===b.NativeGate&&fb.strict_stage_body_equal);
 add("all global bytes except BRANCH preserved",O[runtime[0]].replace('BRANCH="'+E.new_branch+'"','BRANCH="'+E.old_branch+'"')===B[runtime[0]]);
 add("workflow complete inverse preserves permissions and resources",O[runtime[2]].replace("branches: ["+E.new_branch+"]","branches: ["+E.old_branch+"]")===B[runtime[2]]);
 for(const n of ["restore_union91.py","original_provider.py","restore_original_members.py","PROVIDER_UNION.json","FULL_TYPE_INVENTORY.json","PROJECT_CLOSURE.json","RECEIVING_BINDING.json","RECEIVED_1912.json","RECEIVER_EXPECTED_PLAN.json","NATIVE_1912_EXPECTED.json","CARRIER85_MANIFEST.json","CARRIER85_INVENTORY.json","CARRIER85_NATIVE_ACCEPTANCES.json","INTAKE.json","ORIGINAL_GIT_BINDINGS.json","ADDITIONAL_ORIGINAL_IMPORTS.json","minimal-dependency-closure.json"])add("whole runtime or provider input preserved "+n,read(n)===B[n]&&!Object.hasOwn(O,n));
 const sourcePaths=Object.keys(B).filter(n=>n.startsWith("sources/")),reviewPaths=Object.keys(B).filter(n=>n.startsWith("reviews/"));
 add("all 18 source/audit files and nine genuine reports present",sourcePaths.length===18&&reviewPaths.length===9);
 for(const n of [...sourcePaths,...reviewPaths])add("unchanged source/API approval body "+n,read(n)===B[n]&&!Object.hasOwn(O,n));
 const contract=P(O["CONTROL_REVIEW_CONTRACT.json"]),oldContract=P(B["CONTROL_REVIEW_CONTRACT.json"]);
 add("same 17 required roles",Object.keys(contract.roles).length===17&&eq(Object.keys(contract.roles),Object.keys(oldContract.roles)));
 for(const [role,p] of Object.entries(contract.roles)){
  const name=p.path.slice(prefix.length),pin=H(read(name));
  add("current role bytes and hash "+role,p.path===oldContract.roles[role].path&&eq({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob},pin));
  if(!["controller","workflow"].includes(role))add("unchanged required role "+role,eq(p,oldContract.roles[role]));
 }
 for(const k of ["schema","required_report_schema","required_status","new_module_count","new_endpoint_count","old_module_count","new_native_stages","legacy_module_count","legacy_graft_count","target_descriptor_sha256","required_literals","required_positive_fields","required_nonempty_fields","freeze_fields","controls_required","distinct_reviewer_strings_required"])add("verification requirement preserved "+k,eq(contract[k],oldContract[k]));
 add("all five inherited review requirements retained",oldContract.review_requirements.every(x=>contract.review_requirements.includes(x)));
 add("current core and control reports remain pending",contract.reviewed_commit===null&&contract.source_identity_binding_pending&&contract.current_approval===false);
 const ready=P(O["READINESS.json"]);
 add("fresh READINESS awaits both controls",ready.status==="SOURCE_PREPARED_CONTROL_REVIEWS_PENDING"&&ready.source_commit===null&&ready.activation_base===null&&ready.root_control_review===null&&ready.independent_control_review===null&&!ready.activation_authorized);
 add("no Python or native execution claim",ready.python_executed===false&&ready.python_syntax_checked===false&&ready.production_intake_executed===false&&ready.native_executed===false);
 const publication=P(O["SOURCE_PUBLICATION.json"]);
 add("new prepared publication has no fictional identity",publication.actual_core===null&&publication.actual_tree===null&&publication.actual_parents===null&&publication.primary_parent===E.base&&publication.additional_parent_plan.length===0);
 const sup=P(O["ROUTING_SUPERSESSION.json"]);
 add("both old controls explicitly historical",sup.historical_controls.length===2&&sup.historical_controls.every(x=>x.current_routing_approval===false)&&sup.current_control_approval===false);
 add("old author measurement explicitly historical",sup.historical_author_checks.checks_passed===986&&sup.historical_author_checks.current_routing_approval===false);
 add("both fresh reviewers required",sup.root_review_required&&sup.independent_review_required);
 add("old new-branch activation explicitly superseded",sup.superseded_unapplied_activation.commit==="bbe7a170355dac8c407f4f51f4d903ef70caedac"&&sup.superseded_unapplied_activation.actual_new_ref_created===false);
 add("no operations performed by routing preparation",Object.values(sup.operations).every(v=>v===0));
 const allowedModified=new Set([...runtime,"CONTROL_DELTA.json","FUNCTION_BINDINGS.json","CONTROL_REVIEW_CONTRACT.json","READINESS.json","SOURCE_PUBLICATION.json","CORE_READBACK_RECEIPT.json","PUBLICATION_READBACK.json","CHECKPOINT.md","AUTHOR_CHECKS.json","CURRENT_FILE_PINS.json"]);
 for(const n of Object.keys(B).filter(n=>!allowedModified.has(n)))add("all other inherited text unchanged "+n,read(n)===B[n]);
 const grafts=P(B["CURRENT_FILE_PINS.json"]).legacy_grafts;
 add("all 111 legacy graft identities retained",grafts.length===111);
 for(const g of grafts){
  const n=g.path.startsWith(prefix)?g.path.slice(prefix.length):g.path,e=E.base_gate_entries.find(x=>x.path===n);
  add("legacy graft metadata preserved "+n,!!e&&e.sha===g.git_blob&&e.size===g.bytes&&(!Object.hasOwn(O,n)||H(O[n]).git_blob===g.git_blob));
 }
 return {schema:"p196-nine-owned-routing-author-checks-v1",status:checks.every(c=>c.pass)?"SOURCE_ROUTING_PREPARATION_PASS":"BLOCKED",checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks,scope:"Fresh static routing/source-control checks only; the old 986/586/1515+42 results are historical and are not included in this counter.",python_syntax_checked:false,python_executed:false,native_executed:false,accepted_proof_processes:0,activation_authorized:false,original196_status:"UNDECIDED"};
}
