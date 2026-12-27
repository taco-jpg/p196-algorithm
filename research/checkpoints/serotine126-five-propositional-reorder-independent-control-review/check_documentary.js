function reviewReorderedFiveDocumentary(J,H) {
 const checks=[],check=(name,pass,details)=>checks.push({name,pass:!!pass,...(details===undefined?{}:{details})});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(s,x)=>{const h=H(s);return ["bytes","sha256","git_blob"].every(k=>h[k]===x[k]);};
 const diff=(a,b,path=[])=>{
  if(same(a,b))return [];
  if(a!==null&&b!==null&&typeof a==="object"&&typeof b==="object"&&!Array.isArray(a)&&!Array.isArray(b)){
   return [...new Set([...Object.keys(a),...Object.keys(b)])].flatMap(k=>diff(a[k],b[k],[...path,k]));
  } return [{path,before:a,after:b}];
 };
 const core=J.identity.current_control_core,final=J.identity.current_final,gate=J.identity.gate;
 const F=J.after,B=J.before,D=JSON.parse(F["FINAL_BINDING_DELTA.json"]),Q=JSON.parse(F["FIVE_PROPOSITIONAL_REORDER_PUBLICATION_QUALIFICATION.json"]);
 const C=JSON.parse(F["CORE_READBACK_RECEIPT.json"]),R=JSON.parse(F["PUBLICATION_READBACK.json"]),T=JSON.parse(F["CONTROL_REVIEW_CONTRACT.json"]),S=JSON.parse(F["scope.json"]),M=JSON.parse(F["PREPARATION_MANIFEST.json"]),Y=JSON.parse(F["READINESS.json"]);
 const names=["CONTROL_REVIEW_CONTRACT.json","CORE_READBACK_RECEIPT.json","FINAL_BINDING_DELTA.json","FIVE_PROPOSITIONAL_REORDER_PUBLICATION_QUALIFICATION.json","PREPARATION_MANIFEST.json","PUBLICATION_READBACK.json","READINESS.json","scope.json"];
 check("actual joint final has exact SHA/tree and sole actual executable-core parent",J.metadata.sha===final&&J.metadata.tree.sha===J.identity.current_final_tree&&same(J.metadata.parents.map(x=>x.sha),[core]));
 check("complete actual final delta is exactly eight documentary paths",same(J.delta.map(x=>x.path.slice(gate.length+1)).sort(),names));
 check("actual final delta is seven modifications and one qualification addition",J.delta.filter(x=>x.status==="modified").length===7&&J.delta.filter(x=>x.status==="added").length===1&&J.delta.find(x=>x.status==="added").path===gate+"/FIVE_PROPOSITIONAL_REORDER_PUBLICATION_QUALIFICATION.json");
 check("all eight complete after texts and seven before texts retained",same(Object.keys(F).sort(),names)&&Object.values(B).filter(x=>typeof x==="string").length===7&&B["FIVE_PROPOSITIONAL_REORDER_PUBLICATION_QUALIFICATION.json"]===null);
 for(const x of J.delta){
  const n=x.path.slice(gate.length+1),h=H(F[n]);
  check(n+": actual receiving tree-bound whole after bytes",h.git_blob===x.after.sha&&h.bytes===x.after.size);
  if(x.before){const b=H(B[n]);check(n+": whole historical before bytes preserved",b.git_blob===x.before.sha&&b.bytes===x.before.size);}
 }
 check("four complete primary frames and exact designated paths",D.frames.length===4&&same(D.frames.map(x=>x.path),["scope.json","CONTROL_REVIEW_CONTRACT.json","READINESS.json","PREPARATION_MANIFEST.json"]));
 const actualLeaves=[];
 for(const f of D.frames){
  check(f.path+": full before and after equal actual immutable versions",f.complete_before===B[f.path]&&f.complete_after===F[f.path]);
  check(f.path+": both complete frame digests exact",pin(f.complete_before,f.before_pin)&&pin(f.complete_after,f.after_pin));
  const changes=diff(JSON.parse(f.complete_before),JSON.parse(f.complete_after));
  check(f.path+": complete structural change list exact",same(changes,f.changes));
  actualLeaves.push(...changes.map(x=>({file:f.path,...x})));
  const restored=JSON.parse(f.complete_after);
  for(const c of changes){let o=restored;for(const k of c.path.slice(0,-1))o=o[k];o[c.path.at(-1)]=c.before;}
  check(f.path+": full semantic inverse restores original document",same(restored,JSON.parse(f.complete_before)));
 }
 check("exact six leaves bind null to the required executable core",actualLeaves.length===6&&actualLeaves.every(x=>x.before===null&&x.after===core)&&same(actualLeaves,D.changed_json_leaves)&&same(actualLeaves,Q.binding_semantics.changed_json_leaves));
 check("both inherited receipt bodies retained exactly in both receiving records",D.inherited_receipt_replacements.length===2&&same(D.inherited_receipt_replacements,C.inherited_receipt_replacements)&&D.inherited_receipt_replacements.every(x=>x.complete_before===B[x.path]&&pin(x.complete_before,x.before_pin)&&x.prior_origin.git_blob===x.before_pin.git_blob));
 check("previous publication receipt whole body retained exactly",Q.replaced_inherited_publication_receipt.complete_before===B["PUBLICATION_READBACK.json"]&&pin(B["PUBLICATION_READBACK.json"],Q.replaced_inherited_publication_receipt));
 const coreByName=Object.fromEntries(J.core_pins.map(x=>[x.path.startsWith(gate+"/")?x.path.slice(gate.length+1):x.path,x]));
 const matches=(rows)=>rows.length===139&&rows.every(x=>{const n=x.name||x.path.slice(gate.length+1),p=coreByName[n];return p&&x.commit===core&&["bytes","git_blob","sha256"].every(k=>x[k]===p[k]);});
 check("139 core receipt references equal independently authenticated actual core pins",matches(C.complete_readbacks)&&C.complete_readbacks.every(x=>x.read_completely===true));
 check("139 final publication references equal independently authenticated actual core pins",matches(R.complete_core_reads)&&R.complete_core_reads.every(x=>x.complete===true));
 check("core tree and actual ordered parents remain exact in all documentary records",[C.actual_core,D.actual_core,Q.actual_core,R.actual_core].every(x=>x.sha===core&&x.tree===J.core_metadata.tree.sha&&same(x.parents,J.core_metadata.parents.map(y=>y.sha))));
 check("full stated core delta equals independently read actual 118-path delta",R.exact_core_delta.length===118&&same(R.exact_core_delta.map(x=>[x.path,x.status,x.before,x.after]).sort(),J.core_delta.map(x=>[x.path,x.status,x.before?.sha||null,x.after?.sha||null]).sort()));
 check("core delta counts remain 92 additions 26 modifications no removal",C.exact_immutable_delta.added===92&&C.exact_immutable_delta.modified===26&&C.exact_immutable_delta.removed===0&&C.exact_immutable_delta.outside_gate===0);
 const six=Object.keys(Q.unchanged_six_binding_files);
 check("six prepared binding whole-byte pins survive unchanged in joint final",six.length===6&&six.every(n=>pin(F[n],Q.unchanged_six_binding_files[n])));
 check("six prepared delta identities are actual subset of joint delta",Q.exact_prepared_six_path_delta.length===6&&Q.exact_prepared_six_path_delta.every(x=>{const d=J.delta.find(y=>y.path===gate+"/"+x.path);return d&&d.status===x.status&&d.before.sha===x.before&&d.after.sha===x.after;}));
 check("all six prior prepared read references match current immutable bodies",R.complete_prepared_binding_reads.length===6&&R.complete_prepared_binding_reads.every(x=>x.commit===null&&x.commit_pending===true&&x.complete===true&&pin(F[x.name],x)));
 check("no standalone binding or separate receipt-only commit is fabricated",J.identity.current_binding===null&&Q.standalone_binding_commit===null&&R.binding_publication.standalone_binding_commit===null&&Q.revised_publication_plan.separate_binding_sha_claimed===false);
 check("both explicit failed standalone requests preserved as no-SHA errors",Q.failed_standalone_plan.submissions.length===2&&Q.failed_standalone_plan.submissions.every(x=>x.request.parent_sha===core&&x.request.tree_sha===Q.failed_standalone_plan.prepared_tree&&x.response.isError===true&&x.response.structuredContent.error_code==="NOT_FOUND"&&!x.response.structuredContent.sha));
 check("revised substantive receiving plan names actual parent and exact eight paths",Q.revised_publication_plan.parent_sha===core&&same(Q.revised_publication_plan.expected_changed_paths,names));
 check("old separate-publication sentence is explicitly qualified",Q.historical_text_qualification.file==="FINAL_BINDING_DELTA.json"&&Q.historical_text_qualification.unchanged_literal===D.qualification&&/no separate binding commit or receipt-only final is claimed/.test(Q.historical_text_qualification.current_authoritative_plan));
 check("preparer initial 37/1 selector finding remains visible",Q.preparer_checker_qualification.initial.checks_passed===37&&Q.preparer_checker_qualification.initial.checks_failed===1);
 check("preparer current documentary result is separately 38/0",Q.current_binding_verifier.result.checks_passed===38&&Q.current_binding_verifier.result.checks_failed===0&&same(Q.current_binding_verifier.result,R.binding_checks));
 check("preparer checker correction changes no candidate bytes",JSON.stringify(Q.preparer_checker_qualification.correction).includes("inherited")&&Q.unchanged_runtime.controller===true&&Q.unchanged_runtime.workflow===true&&Q.unchanged_runtime.sources===true&&Q.unchanged_runtime.audits===true);
 check("returned author reproduction remains separately 395/0 and 83 exact outputs",R.returned_core_text_reproduction.checks_passed===395&&R.returned_core_text_reproduction.checks_failed===0&&R.returned_core_text_reproduction.all83_generated_files_byte_exact===true&&same(R.returned_core_text_reproduction,C.returned_text_reproduction));
 check("scope target array is unchanged by documentary binding",same(S.targets,JSON.parse(B["scope.json"]).targets)&&same(S.targets,J.expected_selection.targets));
 check("scope stays unfrozen with current source core and no current approvals",S.status==="UNFROZEN"&&S.source_commit===core&&S.activation_base===null&&S.root_control_review===null&&S.independent_control_review===null);
 check("scope fixed 5/full5/15/old6 and no old builds/replays",S.new_module_count===5&&S.new_endpoint_count===5&&S.new_native_stages===15&&S.old_module_count===6&&S.old_builds===0&&S.old_replays===0);
 check("bound preparation and readiness keep current identities and descriptor",M.source_commit===core&&M.reviewed_commit===core&&Y.source_commit===core&&M.target_descriptor_sha256===J.identity.reported_descriptor&&Y.target_descriptor_sha256===J.identity.reported_descriptor);
 check("55 accepted exclusions and old111 stay unchanged",M.known_accepted_targets_excluded.length===55&&same(M.known_accepted_targets_excluded,JSON.parse(B["PREPARATION_MANIFEST.json"]).known_accepted_targets_excluded)&&M.old_grafts===111&&Y.measured_accepted_targets_excluded===55&&R.original_grafts.count===111&&R.original_grafts.unchanged_subtree==="62b1b5611cee8407d8cb129424e0f6cb4cfefdfc"&&R.original_grafts.payload_reads===0);
 check("both measured failures retain zero accepted and four unattempted",same(M.prior_failed_runs,[52048545179,52054649266])&&M.actual_prior_accepted_modules===0&&M.actual_prior_accepted_endpoints===0&&M.actual_prior_failed.length===1&&M.actual_prior_unattempted.length===4);
 check("no native action permitted by preparer readiness",Y.activation_allowed===false&&M.activation_allowed===false&&Y.activation_base===null&&M.expected_native_head===null&&R.activation_base===null&&R.current_root_control_review===null&&R.current_independent_control_review===null);
 check("source review final ancestry requirements retain all five exact origins",same(Y.required_source_review_ancestors,M.current_source_review_final_ancestors)&&Y.current_control_reviews_must_be_activation_ancestors===true&&M.actual_control_ancestry_required_before_activation===true);
 check("final contract native schema/status and required core exact",T.required_schema==="p196-r95-affine-nine-consumers-control-review-v1"&&T.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&T.reviewed_commit===core&&T.source_snapshot===core);
 check("final contract cardinality descriptor and source equality flags exact",T.new_module_count===5&&T.new_endpoint_count===5&&T.new_native_stages===15&&T.old_module_count===6&&T.target_descriptor_sha256===J.identity.reported_descriptor&&T.source_api_reviews_preserved===true&&T.source_audit_changed===false&&T.blockers.length===0);
 check("all eight native contract role paths and pins equal independently checked current roles",Object.keys(T.roles).length===8&&same(T.roles,J.core_roles));
 check("all documentary authority counters remain zero",Object.values(R.operations).every(x=>x===0)&&Object.values(Q.operations).every(x=>x===0)&&Object.values(C.operations).every(x=>x===0)&&Object.values(M.operations).every(x=>x===0));
 check("actual receiving change touches no runtime source audit peer or original member",J.delta.every(x=>names.includes(x.path.slice(gate.length+1))));
 return{schema:"p196-r126-reordered-five-documentary-checks-v1",reviewed_core:core,joint_final:final,standalone_binding_commit:null,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,failed_checks:checks.filter(x=>!x.pass),roles:T.roles};
}
