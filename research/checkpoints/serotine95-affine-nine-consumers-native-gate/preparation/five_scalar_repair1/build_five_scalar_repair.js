function buildFiveScalarRepair(I,H,parse,PY,U){
 const B=I.baseline,files={},checks=[],C=(name,pass)=>checks.push({name,pass:!!pass});
 const clone=x=>JSON.parse(JSON.stringify(x)),json=x=>JSON.stringify(x,null,2)+"\n";
 const pin=r=>({commit:r.commit,path:r.path,bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob});
 const outPin=(name,text)=>({path:I.prefix+"/"+name,...H(text)});
 const baselineDir="five-even-upper-clock-scalar-repair1-baseline",prep="preparation/five_scalar_repair1";
 const file=(name,value)=>files[name]=typeof value==="string"?value:json(value);
 const same=U.same;
 const normalize=raw=>({bytes:raw.bytes,sha256:raw.sha256,git_blob:raw.git_blob||raw.git_blob_sha1||raw.git_blob_sha});
 const peerPin=(r,role,actual)=>{const p=normalize(r[role]);return p.bytes===actual.bytes&&p.sha256===actual.sha256&&p.git_blob===actual.git_blob;};
 const counts={new_modules:5,new_endpoints:5,new_stages:15,old_imports:6};
 const operations={native_actions:0,original_endpoint_actions:0,binary_reads:0,intake_invocations:0,archive_validator_invocations:0,accepted_proof_reexecutions:0,scalar_census_invocations:0,original_transcript_parser_invocations:0,ref_mutations:0};
 for(const [name,r] of Object.entries(B)){
  const hp=H(r.content);C("baseline complete pin "+name,same(hp,{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));
  const pieces=name.split("/"),tree=pieces.length===1?I.trees.baseline_gate:I.trees[pieces[0]],leaf=pieces.length===1?name:pieces.slice(1).join("/"),en=tree.tree.find(x=>x.path===leaf);
  C("actual baseline tree member "+name,!!en&&en.type==="blob"&&en.sha===hp.git_blob&&en.size===hp.bytes);
 }
 for(const [name,r]of Object.entries(I.actual_base_documents)){
  const hp=H(r.content),en=I.trees.base_gate.tree.find(x=>x.path===name);
  C("actual inherited document "+name,same(hp,{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob})&&en?.sha===hp.git_blob&&en.size===hp.bytes);
 }
 for(const name of ["new_source","new_audit","new_api","source_delta","source_publication","source_receipt","current_source_peer","current_source_peer_receipt","saved_failure","saved_latch","saved_exclusions"]){
  const r=I[name];C("complete current input "+name,same(H(r.content),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob})&&r.complete===true);
 }
 const meta=new Map(I.metadata.map(x=>[x.sha,x]));
 const authenticPath=p=>Array.isArray(p)&&p.length>0&&p.every((sha,n)=>n===p.length-1||meta.get(sha)?.parents.includes(p[n+1]));
 C("exact authorized base and planned parents",I.base==="327cdb7ca64714f1d178cb2449f91ab475c5b4ad"&&same(I.planned_core_parents,[I.base,I.current_source_peer_final])&&meta.get(I.base)?.tree===I.base_tree);
 C("actual repair review final ancestry",same(meta.get(I.current_source_peer_final)?.parents,[I.current_source_peer.commit])&&same(meta.get(I.current_source_peer.commit)?.parents,[I.base]));
 for(const r of I.required_source_ancestors)C("actual selected ancestry "+r.role+" "+r.module,authenticPath(r.path_from_planned_parent)&&I.planned_core_parents.includes(r.path_from_planned_parent[0])&&r.path_from_planned_parent.at(-1)===r.sha);
 C("all source roles have complete actual paths",I.required_source_ancestors.length===25);
 C("actual retired failure is source-pair ancestor",same(meta.get(I.new_source.commit)?.parents,[I.failed_retirement])&&same(meta.get(I.failed_retirement)?.parents,["a9eb44f27d221ec24c8c201b8f590f5f209f9fc2"]));
 C("native workflow absent from actual preparation base",!I.trees.base_workflows.truncated&&!I.trees.base_workflows.tree.some(x=>x.path==="research-serotine95-affine-nine-consumers.yml"));
 const oldScope=JSON.parse(B["scope.json"].content),scope=clone(oldScope),oldApi=JSON.parse(B["SOURCE_API_BINDINGS.json"].content),api=clone(oldApi),peer=JSON.parse(I.current_source_peer.content);
 const oldController=B["prepare_affine_nine_consumers_gate.py"].content,oldWorkflow=B["research-serotine95-affine-nine-consumers.yml.txt"].content;
 const oldDescriptor=H(U.stable(oldScope.targets)).sha256;
 C("baseline descriptor exact",oldDescriptor==="8a744f99fafc45ddd16b13325634f4b99ae7f8360663ea86304f4b40143eb303"&&U.assignment(oldController,"TARGET_DESCRIPTOR_SHA")===oldDescriptor);
 const currentReview={...pin(I.current_source_peer),local_file:scope.targets[0].original_source_review.local_file};
 const t=scope.targets[0];
 Object.assign(t,{source_origin_commit:I.new_source.commit,source_origin_path:I.new_source.path,source_bytes:I.new_source.bytes,source_sha256:I.new_source.sha256,source_git_blob:I.new_source.git_blob,audit_origin_commit:I.new_audit.commit,audit_origin_path:I.new_audit.path,audit_bytes:I.new_audit.bytes,audit_sha256:I.new_audit.sha256,audit_git_blob:I.new_audit.git_blob,original_source_review:currentReview});
 scope.source_commit=null;scope.activation_base=null;scope.root_control_review=null;scope.independent_control_review=null;scope.status="UNFROZEN";
 Object.assign(api.targets[0],{source_origin:pin(I.new_source),audit_origin:pin(I.new_audit),source_review:currentReview,author_final:I.base,genuine_source_review_final:I.current_source_peer_final,peer_raw_public_types:peer.raw_public_types,peer_raw_expanded_types:peer.raw_expanded_types});
 const descriptor=H(U.stable(scope.targets)).sha256;
 const replacement={reason:"Only bind the measured private-proof repair and its current independent source review.",before:'TARGET_DESCRIPTOR_SHA="'+oldDescriptor+'"',after:'TARGET_DESCRIPTOR_SHA="'+descriptor+'"'};
 const controller=U.forward(oldController,[replacement]);
 C("exact single controller descriptor substitution",oldDescriptor!==descriptor&&controller===oldController.replace(replacement.before,replacement.after)&&U.forward(controller,[replacement],true)===oldController);
 C("descriptor is canonical current selected array",U.assignment(controller,"TARGET_DESCRIPTOR_SHA")===descriptor&&scope.targets.length===5&&scope.targets.reduce((n,x)=>n+x.endpoints.length,0)===5);
 C("all five target identities and order unchanged",same(scope.targets.map(x=>({module:x.module,endpoints:x.endpoints})),oldScope.targets.map(x=>({module:x.module,endpoints:x.endpoints}))));
 C("four other complete target records unchanged",same(scope.targets.slice(1),oldScope.targets.slice(1))&&same(api.targets.slice(1),oldApi.targets.slice(1)));
 C("current source pair and audit paired",I.new_source.commit===I.new_audit.commit&&I.new_source.commit==="35f51dda271bb2ffc265c6923d092ae7b5137aaa");
 const oldSource=B["sources/FourElevenEvenThirdIncomingProfile.lean.txt"].content,oldAudit=B["sources/ImportedAudit1.lean.txt"].content,sd=JSON.parse(I.source_delta.content),frame={before:sd.exact_change.old,after:sd.exact_change.new};
 C("exact whole-source forward inverse",U.forward(oldSource,[frame])===I.new_source.content&&U.forward(I.new_source.content,[frame],true)===oldSource);
 C("measured source change only284 bytes",H(I.new_source.content).bytes-H(oldSource).bytes===284);
 C("entire paired audit remains byte exact",oldAudit===I.new_audit.content);
 const od=parse(oldSource),nd=parse(I.new_source.content);
 C("seventeen complete declaration identities",od.length===17&&nd.length===17&&same(od.map(x=>({name:x.name,private:x.private})),nd.map(x=>({name:x.name,private:x.private}))));
 C("every declaration full type unchanged",same(od.map(x=>x.raw_type),nd.map(x=>x.raw_type)));
 C("one private body changed and sixteen whole declarations unchanged",od.filter((x,n)=>x.text!==nd[n].text).length===1&&od.find((x,n)=>x.text!==nd[n].text)?.name==="growing_four_even_third"&&nd.find(x=>x.name==="growing_four_even_third")?.private===true);
 C("whole public declaration unchanged",same(od.filter(x=>!x.private),nd.filter(x=>!x.private)));
 C("repair genuine current source pass",peer.schema==="p196-independent-source-api-review-v1"&&peer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&peer.reviewed_commit===I.new_source.commit&&peer.checks_passed===110&&peer.checks_failed===0&&peer.blockers.length===0&&peer.source_corrections_requested.length===0&&peer.native_acceptance===false);
 C("repair genuine paired complete source and audit pins",peer.source.commit===I.new_source.commit&&peer.audit.commit===I.new_audit.commit&&peer.source.path===I.new_source.path&&peer.audit.path===I.new_audit.path&&peerPin(peer,"source",I.new_source)&&peerPin(peer,"audit",I.new_audit));
 C("repair genuine complete native-format API equality",peer.full_expanded_audit_matches_public_type_byte_for_byte===true&&same(peer.full_public_types,oldApi.targets[0].full_public_types)&&same(peer.full_expanded_types,oldApi.targets[0].full_expanded_types)&&same(peer.raw_public_types,oldApi.targets[0].raw_public_types)&&same(peer.raw_expanded_types,oldApi.targets[0].raw_expanded_types));
 const keep=["original_provider.py","restore_original_members.py","ORIGINAL_GIT_BINDINGS.json","INTAKE.json","ADDITIONAL_ORIGINAL_IMPORTS.json","RESTORATION_CONTRACT.json","RESTORATION_DELTA.json","minimal-dependency-closure.json","FULL_TYPE_INVENTORY.json","PROJECT_CLOSURE.json","SOURCE_REVIEW_PUBLICATION_QUALIFICATIONS.json","BLOCKED_PREPARATION_HISTORY.json","AUDIT_SCOPE_REPAIR_BINDINGS.json","AUDIT_REPAIR_CONTROL_DELTA.json"];
 for(const name of keep)file(name,B[name].content);
 file("prepare_affine_nine_consumers_gate.py",controller);file("research-serotine95-affine-nine-consumers.yml.txt",oldWorkflow);file("scope.json",scope);file("SOURCE_API_BINDINGS.json",api);
 const auditPredicates=[];
 for(let n=0;n<5;n++){
  const x=scope.targets[n],short=x.module.split(".").at(-1),sn="sources/"+short+".lean.txt",an="sources/ImportedAudit"+(n+1)+".lean.txt",rn=x.original_source_review.local_file;
  file(sn,n===0?I.new_source.content:B[sn].content);file(an,n===0?I.new_audit.content:B[an].content);file(rn,n===0?I.current_source_peer.content:B[rn].content);
  const s=files[sn],a=files[an],q=JSON.parse(files[rn]),apiRow=api.targets[n],full=U.fullAudit(s,a,x.module,parse),sp=H(s),ap=H(a);
  C("selected complete source/audit pins "+n,sp.bytes===x.source_bytes&&sp.sha256===x.source_sha256&&sp.git_blob===x.source_git_blob&&ap.bytes===x.audit_bytes&&ap.sha256===x.audit_sha256&&ap.git_blob===x.audit_git_blob);
  C("selected paired source origin "+n,x.source_origin_commit===x.audit_origin_commit&&q.reviewed_commit===x.source_origin_commit&&q.source.commit===x.source_origin_commit&&q.audit.commit===x.audit_origin_commit);
  C("selected genuine whole report pin "+n,same(H(files[rn]),{bytes:x.original_source_review.bytes,sha256:x.original_source_review.sha256,git_blob:x.original_source_review.git_blob}));
  C("selected source/API native review contract "+n,q.schema==="p196-independent-source-api-review-v1"&&q.status==="SOURCE_API_PASS_NATIVE_PENDING"&&q.checks_failed===0&&q.blockers.length===0&&q.native_acceptance===false&&q.full_expanded_audit_matches_public_type_byte_for_byte===true&&peerPin(q,"source",sp)&&peerPin(q,"audit",ap));
  C("selected exact source imports "+n,same((s.match(/^import .+$/gm)||[]).map(z=>z.slice(7)),x.imports));
  C("selected literal standalone audit import "+n,same(a.match(/^import .+$/gm),["import "+x.module]));
  const open="open DecimalDigits FoldedDecimal Lychrel196",ix=a.indexOf("example"),oi=a.indexOf(open);
  const pred={module:x.module,one_namespace_open:(a.match(/^open DecimalDigits FoldedDecimal Lychrel196$/gm)||[]).length===1,open_after_import_before_example:oi>a.indexOf("import ")&&oi<ix,autoImplicit_false_before_example:a.indexOf("set_option autoImplicit false")>0&&a.indexOf("set_option autoImplicit false")<ix,Elab_async_false_before_example:a.indexOf("set_option Elab.async false")>0&&a.indexOf("set_option Elab.async false")<ix,controller_warning_as_error:controller.includes('"-DwarningAsError=true"')};
  auditPredicates.push(pred);C("standalone audit open and strict options "+n,Object.entries(pred).filter(([k])=>k!=="module").every(([,v])=>v===true));
  C("one complete literal endpoint "+n,full.length===1&&full[0].endpoint===x.endpoints[0]&&full[0].raw_public_type===full[0].raw_audit_type);
  const z=full[0],ep=z.endpoint;
  C("full caller order and literal application "+n,z.arguments.length===[13,13,9,5,9][n]&&same(z.arguments,apiRow.caller_arguments[ep])&&z.application===ep+" "+z.arguments.join(" "));
  C("raw and trimmed source audit type bindings "+n,apiRow.raw_public_types[ep]===z.raw_public_type&&apiRow.raw_expanded_types[ep]===z.raw_audit_type&&apiRow.full_public_types[ep]===z.raw_public_type.trim()&&apiRow.full_expanded_types[ep]===z.raw_audit_type.trim()&&H(z.raw_public_type).bytes===[2911,2818,209,105,833][n]);
  C("full genuine public audit maps "+n,q.full_public_types[ep]===z.raw_public_type.trim()&&q.full_expanded_types[ep]===z.raw_audit_type.trim()&&q.raw_public_types[ep]===z.raw_public_type&&q.raw_expanded_types[ep]===z.raw_audit_type);
  if(n>0)C("other selected source audit and peer copied exactly "+n,s===B[sn].content&&a===B[an].content&&files[rn]===B[rn].content);
 }
 file("STANDALONE_AUDIT_SCOPE_CHECKS.json",{schema:"p196-five-standalone-audit-scope-checks-v1",exact_predicates:auditPredicates,warning_as_error_unchanged:true,heartbeat_and_recursion_options_not_required_per_audit:true,lean_invocations:0});
 const regions=PY(oldController),nowRegions=PY(controller),regionRows=regions.map((r,n)=>({name:r.name,kind:r.kind,before:H(r.body),after:H(nowRegions[n]?.body||""),unchanged:r.name===nowRegions[n]?.name&&r.kind===nowRegions[n]?.kind&&r.body===nowRegions[n]?.body}));
 for(const r of regionRows)C("whole controller region unchanged "+r.name,r.unchanged);
 const nested=r=>["NativeGate.stage.kill_group","NativeGate.stage.interrupt"].includes(r.name);
 C("exact35 regions32 callables2closures",regions.length===35&&regions.filter(r=>r.kind==="def"&&!nested(r)).length===32&&regions.filter(nested).length===2);
 C("zero workflow-body changes",files["research-serotine95-affine-nine-consumers.yml.txt"]===oldWorkflow);
 const grafts=JSON.parse(B["ORIGINAL_GIT_BINDINGS.json"].content).grafts;
 const originalTree=I.trees.original_members;
 C("unchanged actual original subtree",I.trees.baseline_gate.tree.find(x=>x.path==="original-members")?.sha===originalTree.sha&&I.trees.base_gate.tree.find(x=>x.path==="original-members")?.sha===originalTree.sha&&I.trees.retirement_gate.tree.find(x=>x.path==="original-members")?.sha===originalTree.sha&&!originalTree.truncated);
 for(const g of grafts){const path=g.path.startsWith(I.prefix+"/")?g.path.slice(I.prefix.length+1):g.path,en=path.startsWith("original-members/")?originalTree.tree.find(x=>x.path===path.slice(17)):I.trees.base_gate.tree.find(x=>x.path===path);C("actual unchanged original graft "+g.path,en?.sha===g.git_blob);}
 C("exact111 original graft metadata entries",grafts.length===111);
 const failure=JSON.parse(I.saved_failure.content),latch=JSON.parse(I.saved_latch.content),ex=JSON.parse(I.saved_exclusions.content),known=ex.accepted_modules_excluded_from_future_native_reexecution;
 C("actual saved failed native identity",same(failure.identity,{head:"a9eb44f27d221ec24c8c201b8f590f5f209f9fc2",run_id:52048545179,job_id:160933830881,run_attempt:1})&&same(latch.identity,failure.identity));
 C("actual97 checks and zero accepted preserved",failure.status==="TRANSCRIPT_VALID_NO_ACCEPTED_MODULE"&&failure.checks_passed===97&&failure.checks_failed===0&&failure.accepted.length===0&&failure.accepted_module_count===0&&failure.accepted_endpoint_count===0);
 C("exact failed target and other4unattempted",same(failure.partition.failed,[scope.targets[0].module])&&same(failure.partition.unattempted,scope.targets.slice(1).map(x=>x.module))&&failure.partition.incomplete_unaccepted.length===0);
 C("original and parser latches closed1 with binary unread",latch.original_terminal_requests===1&&latch.original_parser_invocations===1&&latch.terminal_state==="CLOSED1_BODY_SAVED"&&latch.parser_state==="CLOSED1_RESULT_SAVED"&&latch.artifacts_payload_state==="UNREAD0");
 C("unchanged55 established exclusions",ex.accepted_exclusion_count===55&&known.length===55&&same(known,JSON.parse(B["PREPARATION_MANIFEST.json"].content).known_accepted_targets_excluded)&&scope.targets.every(x=>!known.includes(x.module)));
 const pc=JSON.parse(B["PROJECT_CLOSURE.json"].content),imports=JSON.parse(B["INTAKE.json"].content);
 C("old6 and fixed5/full5/15 project unchanged",pc.old_module_count===6&&pc.new_module_count===5&&pc.new_endpoint_count===5&&pc.new_native_stages===15&&pc.unselected_dependencies.length===0&&pc.native_reexecution_of_old===0);
 const contract=JSON.parse(B["CONTROL_REVIEW_CONTRACT.json"].content);
 for(const [role,p]of Object.entries(contract.roles)){
  const rel=p.path.slice(I.prefix.length+1);
  C("baseline exact eight-role pin "+role,same(H(B[rel].content),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));
 }
 C("exact eight role names unchanged",Object.keys(contract.roles).length===8);
 for(const [role,r]of Object.entries(I.baseline_control_reports)){
  const q=JSON.parse(r.content);
  C("actual genuine baseline control "+role,q.schema===contract.required_schema&&q.status===contract.required_status&&q.reviewed_commit===I.baseline_core&&q.source_snapshot===I.baseline_core&&q.checks_failed===0&&q.blockers.length===0&&q.target_descriptor_sha256===oldDescriptor);
  C("actual baseline eight-role report equality "+role,Object.entries(contract.roles).every(([k,v])=>same(q[k],v)));
 }
 contract.reviewed_commit=null;contract.source_snapshot=null;contract.target_descriptor_sha256=descriptor;
 contract.roles.controller=outPin("prepare_affine_nine_consumers_gate.py",controller);
 file("CONTROL_REVIEW_CONTRACT.json",contract);
 file("FUNCTION_BINDINGS.json",{schema:"p196-five-private-proof-repair-function-bindings-v1",controller:{before:pin(B["prepare_affine_nine_consumers_gate.py"]),after:outPin("prepare_affine_nine_consumers_gate.py",controller),regions:regionRows,total_regions:35,unchanged_regions:35,whole_callables:32,unchanged_whole_callables:32,nested_closures:2,unchanged_nested_closures:2},same_batch_dependency_guard_unchanged:true,restoration_routines_unchanged:true,original_provider_unchanged:true});
 const baseline={core:I.baseline_core,final:I.baseline_final,genuine_independent:pin(I.baseline_control_reports.independent),genuine_root:pin(I.baseline_control_reports.root),genuine_independent_final:I.baseline_control_finals.independent,genuine_root_final:I.baseline_control_finals.root,actual_failed_evidence:pin(I.saved_failure),original_latch:pin(I.saved_latch)};
 file("CONTROL_DELTA.json",{schema:"p196-five-private-proof-repair-control-delta-v1",baseline,controller:{before:pin(B["prepare_affine_nine_consumers_gate.py"]),after:outPin("prepare_affine_nine_consumers_gate.py",controller),patches:[replacement],complete_before:oldController,complete_after:controller,inverse_recovers_complete_baseline:true},workflow:{before:pin(B["research-serotine95-affine-nine-consumers.yml.txt"]),after:outPin("research-serotine95-affine-nine-consumers.yml.txt",oldWorkflow),patches:[],complete_before:oldWorkflow,complete_after:oldWorkflow,inverse_recovers_complete_baseline:true},restorer:{before:pin(B["restore_original_members.py"]),after:outPin("restore_original_members.py",files["restore_original_members.py"]),changed:false,substitutions:0},counts:{before:counts,after:counts},source_edits_by_preparer:0});
 file("SOURCE_PROOF_REPAIR_BINDINGS.json",{schema:"p196-five-private-proof-repair-source-bindings-v1",historical_failed_pair:oldScope.targets[0].source_origin_commit,current_pair:I.new_source.commit,current_author_final:I.base,current_genuine_source_review:pin(I.current_source_peer),current_genuine_source_review_final:I.current_source_peer_final,source_before:pin(B["sources/FourElevenEvenThirdIncomingProfile.lean.txt"]),source_after:pin(I.new_source),complete_source_before:oldSource,complete_source_after:I.new_source.content,private_body_frame:frame,exact_complete_forward_and_inverse:true,bytes_added:284,all17_full_headers_unchanged:true,other16_declarations_unchanged:true,public_declaration_unchanged:true,audit_before:pin(B["sources/ImportedAudit1.lean.txt"]),audit_after:pin(I.new_audit),entire_audit_unchanged:true,source_api_contract_unchanged:true,source_author:"Root95",source_reviewer:"R134 /root/verification_access",preparation_author:"Incoming /root/incoming_repair_gate",mathematical_proofs_or_scalar_diagnostics_rerun:false});
 const finals=api.targets.map(x=>x.genuine_source_review_final);
 const roleDisclosure=clone(JSON.parse(B["PREPARATION_MANIFEST.json"].content).source_authorship);
 roleDisclosure.source_roles[0].genuine_report=pin(I.current_source_peer);
 roleDisclosure.disclosure+=" This revision copies Root's measured +284-byte private-proof repair and R134's fresh 110+36 source/API approval; the prior current controls are a differential baseline, not current approval.";
 const readiness=JSON.parse(B["READINESS.json"].content);
 Object.assign(readiness,{status:"SOURCE_AND_ORIGINAL_CUSTODY_BOUND_CONTROLS_PENDING",source_commit:null,target_descriptor_sha256:descriptor,root_control_review:null,independent_control_review:null,activation_base:null,activation_allowed:false,new_native_calls:0,required_source_review_ancestors:finals});
 file("READINESS.json",readiness);
 file("BASELINE_BINDINGS.json",{schema:"p196-five-private-proof-repair-baseline-v1",reviewed_core:I.baseline_core,documentary_final:I.baseline_final,genuine_control:pin(I.baseline_control_reports.independent),genuine_root_control:pin(I.baseline_control_reports.root),genuine_control_final:I.baseline_control_finals.independent,genuine_root_control_final:I.baseline_control_finals.root,actual_base:I.base,actual_base_tree:I.base_tree,actual_retired_native_head:I.failed_retirement,baseline_native_outcome:failure.status,saved_original_result:pin(I.saved_failure),saved_original_latch:pin(I.saved_latch),established_exclusion_latch:pin(I.saved_exclusions),original_member_subtree_unchanged:originalTree.sha,unchanged_grafts:111,actual_accepted_exclusions:known,acceptance_count_is_measured_not_predicted:true,current_source_reviews:scope.targets.map(x=>x.original_source_review),baseline_only_approval:true});
 file("NATIVE_ATTEMPT_LINEAGE.json",{schema:"p196-five-private-proof-repair-native-lineage-v1",prior:{...pin(I.saved_failure),identity:failure.identity,status:failure.status,checks_passed:failure.checks_passed,checks_failed:failure.checks_failed,partition:failure.partition,accepted_module_count:0,accepted_endpoint_count:0,latch:pin(I.saved_latch),latch_states:latch,retired_native_head:I.failed_retirement,old_source_pair:oldScope.targets[0].source_origin_commit},known_accepted_targets_excluded:known,successor:{counts,selected_modules:scope.targets.map(x=>x.module),replacement_pair:I.new_source.commit,replacement_genuine:pin(I.current_source_peer),new_original_objects_required:0,current_native_acceptance:false,same_batch_provider_imports:[]},accepted_proof_reexecutions:0,original_requests:0,native_actions:0,original_transcript_reparsed:false});
 file("REACHABILITY_REQUIREMENTS.json",{schema:"p196-five-private-proof-repair-reachability-v1",planned_core_parents:I.planned_core_parents,selected_source_and_report_paths:I.required_source_ancestors,metadata_paths_authenticate_existing_ancestors_only:true,core_publication_metadata_must_authenticate_actual_parent_vector:true,required_current_source_review_finals:finals,current_control_review_commits_pending:true,activation_policy:"Root must make both actual current control reports/finals and every selected source/audit/review commit reachable from the activation branch before running the unchanged preflight. No unadvertised commit is substituted.",baseline_custody_amendment_preserved:true,source_and_control_edits_after_core:false,ref_actions:0});
 file("SCOPE_AUTHORIZATION.json",{schema:"p196-five-private-proof-repair-authorization-v1",authorized_by:"Root /root",actual_current_retirement:I.failed_retirement,source_author_final_base:I.base,planned_core_parents:I.planned_core_parents,exact_scope_unchanged:true,new_fixed_module_count:5,new_fixed_full_types:5,new_fixed_stages:15,new_selection:scope.targets.map(x=>({module:x.module,pair:x.source_origin_commit,source_review:x.original_source_review})),old_imports:6,original_grafts:111,measured_accepted_exclusions:55,changed_target_index:0,changed_source_private_body_only:true,all_public_types_and_audits_unchanged:true,other_four_complete_packets_unchanged:true,no_current_activation_authority_delegated:true,blocked_unactivated_9093_retained:true});
 const previous=["prepare_affine_nine_consumers_gate.py","research-serotine95-affine-nine-consumers.yml.txt","scope.json","CONTROL_REVIEW_CONTRACT.json","CONTROL_DELTA.json","AUDIT_REPAIR_CONTROL_DELTA.json","FUNCTION_BINDINGS.json","BASELINE_BINDINGS.json","READINESS.json","PREPARATION_MANIFEST.json","NATIVE_ATTEMPT_LINEAGE.json","REACHABILITY_REQUIREMENTS.json","SCOPE_AUTHORIZATION.json","SOURCE_API_BINDINGS.json"];
 for(const n of previous)file(baselineDir+"/"+n,B[n].content);
 file(baselineDir+"/prior_FourEleven_source.lean.txt",oldSource);
 file(baselineDir+"/prior_FourEleven_genuine.json",B["reviews/FourElevenEvenThirdIncomingProfile.COMBINED_REVIEW.json"].content);
 file(baselineDir+"/ROOT_CONTROL_REVIEW.json",I.baseline_control_reports.root.content);
 file(baselineDir+"/INDEPENDENT_CONTROL_REVIEW.json",I.baseline_control_reports.independent.content);
 file(baselineDir+"/FAILED_ORIGINAL_RESULT.json",I.saved_failure.content);
 file(baselineDir+"/FAILED_ORIGINAL_LATCH.json",I.saved_latch.content);
 file(baselineDir+"/ESTABLISHED_EXCLUSIONS.json",I.saved_exclusions.content);
 file(baselineDir+"/ACTUAL_FROZEN_SCOPE.json",I.actual_base_documents["scope.json"].content);
 file(baselineDir+"/ACTUAL_CORE_READBACK_RECEIPT.json",I.actual_base_documents["CORE_READBACK_RECEIPT.json"].content);
 file(baselineDir+"/ACTUAL_PUBLICATION_READBACK.json",I.actual_base_documents["PUBLICATION_READBACK.json"].content);
 file("preparation/five_scalar_repair1/CURRENT_SOURCE_REPAIR_REVIEW_READBACK.json",I.current_source_peer_receipt.content);
 file("preparation/five_scalar_repair1/SOURCE_REPAIR_AUTHOR_DELTA.json",I.source_delta.content);
 file("preparation/five_scalar_repair1/SOURCE_REPAIR_AUTHOR_API.json",I.new_api.content);
 file("preparation/five_scalar_repair1/SOURCE_REPAIR_AUTHOR_PUBLICATION.json",I.source_publication.content);
 file("preparation/five_scalar_repair1/SOURCE_REPAIR_AUTHOR_RECEIPT.json",I.source_receipt.content);
 file("preparation/five_scalar_repair1/ACTUAL_ANCESTRY_INPUTS.json",{schema:"p196-actual-git-ancestry-inputs-v1",records:I.metadata,selected_source_paths:I.required_source_ancestors,planned_core_parents:I.planned_core_parents,all_are_read_metadata:true});
 file("preparation/five_scalar_repair1/QUALIFICATIONS.json",{schema:"p196-five-private-proof-repair-qualifications-v1",read_qualifications:I.read_qualifications,old9093:"BLOCKED_UNACTIVATED; its old audit defects and subsequent genuine audit corrections remain unchanged in the inherited evidence.",actual_failed806:"The separately executed reviewed806 baseline had zero accepted modules. Only target1 strict compile failed; later targets were unattempted.",old_preparation_programs:"Inherited preparation/ files and old baseline directories remain historical. The only current deterministic entry point is preparation/five_scalar_repair1/build_five_scalar_repair.js.",current_source_maths:"No mathematical proof or scalar enumeration is rerun here. The exact genuine source review110+36 is preserved, not added to these control preparation checks.",publication:"The current immutable core has no approval until separately reviewed by Root and R126. Documentary binding later records its actual identity."});
 const summary={checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length};
 if(summary.checks_failed) return {files,checks,...summary,descriptor,counts};
 const manifest={schema:"p196-five-private-proof-repair-preparation-v1",status:"UNFROZEN_CURRENT_CONTROLS_PENDING",source_commit:null,reviewed_commit:null,counts,target_descriptor_sha256:descriptor,baseline_core:I.baseline_core,baseline_final:I.baseline_final,preparation_evidence_base:I.base,preparation_evidence_tree:I.base_tree,actual_retired_native_head:I.failed_retirement,publication_parent:I.planned_core_parents[0],additional_ancestry:I.planned_core_parents.slice(1),known_accepted_targets_excluded:known,actual_prior_accepted_modules:0,actual_prior_accepted_endpoints:0,actual_prior_failed:failure.partition.failed,actual_prior_unattempted:failure.partition.unattempted,controller_substitutions:1,workflow_substitutions:0,total_regions:35,unchanged_regions:35,whole_callables:32,unchanged_callables:32,nested_closures:2,unchanged_nested_closures:2,old_imports:6,old_grafts:111,source_review_count:5,genuine_source_reports:scope.targets.map(x=>x.original_source_review),current_source_review_final_ancestors:finals,actual_control_ancestry_required_before_activation:true,current_controls:{root:null,independent:null},activation_allowed:false,expected_native_head:null,operations,author_checks:summary,serialized_reproduction:prep+"/REPRODUCTION.json",generated_file_pins:prep+"/GENERATED_FILE_PINS.json",input_manifest:prep+"/INPUTS_MANIFEST.json",source_authorship:roleDisclosure,selected_imports_only_existing_old_closure:true,prior_publication_receipts_remain_in_baseline_ancestry:true,inherited_current_named_receipts_are_historical_until_binding:true,current_readback_receipts_published_after_core:true,blocked_unactivated_predecessor:"9093f9df732218b877df58b87b0ce38856af7d6f",historical_audit_scope_repair_bindings_preserved:true,all_selected_audit_namespaces_checked:true,original196_status:"UNDECIDED"};
 file("PREPARATION_MANIFEST.json",manifest);
 file("CHECKPOINT.md","# Same five modules: private-proof repair preparation\n\nThe preceding original run 52048545179 failed in the first module and accepted no module. The following four modules were unattempted. The current source pair 35f51 copies Root's +284-byte private proof repair and the unchanged full imported audit. R134's genuine source/API report fc5fe21 and final954ec are bound exactly.\n\nThe selection remains five modules, five complete endpoints and fifteen native stages. All 55 established accepted modules remain excluded. Six original import-only modules and 111 original Git grafts retain their exact bindings. The controller has one descriptor literal replacement. The workflow, all35 regions, all32 whole callables and both nested closures remain unchanged. Full before/after frames and whole inverses are supplied. Every standalone imported audit has the required namespace opens and strict autoImplicit/Elab.async options before its example.\n\nThis is an inactive source/control preparation. Both current control approvals and all activation fields remain null. Root alone owns activation, original acquisition, parser, native execution and refs. No binary, proof, scalar census, intake or original operation was performed. The blocked9093 preparation and separately observed failed806 execution are preserved as distinct history. P196 remains UNDECIDED.\n");
 const metadataFrames=[];
 for(const [name,after]of Object.entries(files)){
  if(!name.endsWith(".json")||name.startsWith(baselineDir+"/")||name.startsWith(prep+"/")||!B[name])continue;
  const before=(I.actual_base_documents[name]||B[name]).content;
  if(before===after)continue;
  const b=JSON.parse(before),a=JSON.parse(after);
  metadataFrames.push({path:name,before_origin:pin(I.actual_base_documents[name]||B[name]),before_pin:H(before),after_pin:H(after),complete_before:before,complete_after:after,changed_json_leaves:U.semanticChanges(b,a)});
 }
 file("METADATA_DELTA.json",{schema:"p196-five-private-proof-repair-metadata-delta-v1",actual_base:I.base,executable_core_pending:true,frames:metadataFrames,complete_frames:true,metadata_only:true,old_named_receipts_not_current_acceptance:true});
 file(prep+"/AUTHOR_CHECKS.json",{schema:"p196-five-private-proof-repair-preparation-checks-v1",...summary,checks,operations,original196_status:"UNDECIDED"});
 return {files,checks,...summary,descriptor,counts,generated_file_count:Object.keys(files).length};
}
