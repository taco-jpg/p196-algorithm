function buildFivePropositionalReorder(I,H,parse,PY,U){
 if(!I.current_source_peer?.commit||!I.current_source_peer_final||!I.base||!I.source_receipt?.commit)throw Error("Actual sealed source review and author final are required before producing a current candidate.");
 const B=I.baseline,files={},checks=[],C=(name,pass)=>checks.push({name,pass:!!pass});
 const clone=x=>JSON.parse(JSON.stringify(x)),json=x=>JSON.stringify(x,null,2)+"\n";
 const pin=r=>({commit:r.commit,path:r.path,bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob});
 const outPin=(name,text)=>({path:I.prefix+"/"+name,...H(text)});
 const baselineDir="five-propositional-reorder-baseline",prep="preparation/five_propositional_reorder";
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
 for(const name of ["new_source","new_audit","new_api","source_delta","source_publication","source_receipt","current_source_peer","current_source_peer_receipt","saved_failure","saved_latch","saved_exclusions","prior_failure","prior_latch"]){
  const r=I[name];C("complete current input "+name,same(H(r.content),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob})&&r.complete===true);
 }
 const meta=new Map(I.metadata.map(x=>[x.sha,x]));
 const authenticPath=p=>Array.isArray(p)&&p.length>0&&p.every((sha,n)=>n===p.length-1||meta.get(sha)?.parents.includes(p[n+1]));
 C("exact authorized base and planned parents",same(I.planned_core_parents,[I.base,I.current_source_peer_final])&&meta.get(I.base)?.tree===I.base_tree);
 C("actual repair review final ancestry",authenticPath(I.current_peer_final_path)&&I.current_peer_final_path[0]===I.current_source_peer_final&&I.current_peer_final_path.includes(I.current_source_peer.commit)&&I.current_peer_final_path.at(-1)===I.base);
 for(const r of I.required_source_ancestors)C("actual selected ancestry "+r.role+" "+r.module,authenticPath(r.path_from_planned_parent)&&I.planned_core_parents.includes(r.path_from_planned_parent[0])&&r.path_from_planned_parent.at(-1)===r.sha);
 C("all source roles have complete actual paths",I.required_source_ancestors.length===25);
 C("actual retired failure is source-pair ancestor",meta.get(I.new_source.commit)?.parents.includes(I.failed_retirement)&&same(meta.get(I.failed_retirement)?.parents,["4d109e84a384e302a7537f3eacdabe0fb40bc592"]));
 C("native workflow absent from actual preparation base",!I.trees.base_workflows.truncated&&!I.trees.base_workflows.tree.some(x=>x.path==="research-serotine95-affine-nine-consumers.yml"));
 const oldScope=JSON.parse(B["scope.json"].content),scope=clone(oldScope),oldApi=JSON.parse(B["SOURCE_API_BINDINGS.json"].content),api=clone(oldApi),peer=JSON.parse(I.current_source_peer.content);
 const oldController=B["prepare_affine_nine_consumers_gate.py"].content,oldWorkflow=B["research-serotine95-affine-nine-consumers.yml.txt"].content;
 const oldDescriptor=H(U.stable(oldScope.targets)).sha256;
 C("baseline descriptor exact",oldDescriptor==="154aa007a04f92a62de529019e8dfb45d7db2314ac78f21ce0edba1da64c6fdc"&&U.assignment(oldController,"TARGET_DESCRIPTOR_SHA")===oldDescriptor);
 const currentReview={...pin(I.current_source_peer),local_file:scope.targets[0].original_source_review.local_file};
 const t=scope.targets[0];
 Object.assign(t,{source_origin_commit:I.new_source.commit,source_origin_path:I.new_source.path,source_bytes:I.new_source.bytes,source_sha256:I.new_source.sha256,source_git_blob:I.new_source.git_blob,audit_origin_commit:I.new_audit.commit,audit_origin_path:I.new_audit.path,audit_bytes:I.new_audit.bytes,audit_sha256:I.new_audit.sha256,audit_git_blob:I.new_audit.git_blob,original_source_review:currentReview});
 scope.source_commit=null;scope.activation_base=null;scope.root_control_review=null;scope.independent_control_review=null;scope.status="UNFROZEN";
 Object.assign(api.targets[0],{source_origin:pin(I.new_source),audit_origin:pin(I.new_audit),source_review:currentReview,author_final:I.base,author_checkpoint_kind:"SOURCE_IDENTITY_BINDING_WITH_CORE_READBACK",standalone_pair_commit:null,author_final_qualification:"This is the actual identity-bound source/author checkpoint. No separate two-file pair or receipt-only author final is claimed.",genuine_source_review_final:I.current_source_peer_final,peer_raw_public_types:peer.raw_public_types,peer_raw_expanded_types:peer.raw_expanded_types});
 const order=[3,2,4,1,0];
 scope.targets=order.map(i=>scope.targets[i]);
 api.targets=order.map(i=>api.targets[i]);
 api.authorship.source_roles[0].genuine_report=pin(I.current_source_peer);
 api.authorship.source_roles=order.map(i=>api.authorship.source_roles[i]);
 api.authorship.disclosure+=" Current ordering places the four unattempted modules before FourEven. Root authored its13-byte repair following R126\'s narrow propositional-normalization feedback; R134\'s actual current source review is retained separately. Historical source approvals are not substituted for that current review.";
 scope.targets.forEach((x,n)=>{x.audit_path=I.prefix+"/sources/ImportedAudit"+(n+1)+".lean.txt";});
 const inventory=JSON.parse(B["FULL_TYPE_INVENTORY.json"].content);
 inventory.modules=order.map(i=>inventory.modules[i]);
 const project=JSON.parse(B["PROJECT_CLOSURE.json"].content);
 project.new_modules=order.map(i=>project.new_modules[i]);
 project.project_order=project.old_modules.map(x=>x.module).concat(scope.targets.map(x=>x.module));
 project.project_edges=Object.fromEntries(project.project_order.map(m=>[m,project.project_edges[m]]));
 const inventoryText=json(inventory),projectText=json(project);
 const descriptor=H(U.stable(scope.targets)).sha256;
 const patches=[];
 const block=(name,value)=>{
  const re=new RegExp("^"+name+"=(?:\\[[\\s\\S]*?^\\]|\\{[\\s\\S]*?^\\}|\\\"[^\\\"]*\\\")","m");
  const m=oldController.match(re);if(!m)throw Error("constant block "+name);
  const before=m[0],after=name+"="+JSON.stringify(value,null,1);
  if(before!==after)patches.push({reason:"Bind the authorized reordered source packet: "+name,before,after});
 };
 block("EXPECTED_MODULES",scope.targets.map(x=>x.module));
 block("EXPECTED_ENDPOINTS",scope.targets.flatMap(x=>x.endpoints));
 block("TARGET_DESCRIPTOR_SHA",descriptor);
 const inputPins=U.assignment(oldController,"INPUT_PINS");
 inputPins["PROJECT_CLOSURE.json"]={bytes:H(projectText).bytes,sha256:H(projectText).sha256};
 inputPins["FULL_TYPE_INVENTORY.json"]={bytes:H(inventoryText).bytes,sha256:H(inventoryText).sha256};
 block("INPUT_PINS",inputPins);
 const controller=U.forward(oldController,patches);
 C("exact four top-level controller substitutions and whole inverse",patches.length===4&&oldDescriptor!==descriptor&&U.forward(controller,patches,true)===oldController);
 C("actual fixed order is Clock TwoSix Eleven TwoFive Four",same(scope.targets.map(x=>x.module.split(".").at(-1)),["Actual196WidthPositiveClock","TwoSixteenElevenObstruction","ElevenThreeNineIncomingProfile","TwoFiveUpperEvenIncomingProfile","FourElevenEvenThirdIncomingProfile"]));
 C("controller module endpoint order exact",same(U.assignment(controller,"EXPECTED_MODULES"),scope.targets.map(x=>x.module))&&same(U.assignment(controller,"EXPECTED_ENDPOINTS"),scope.targets.flatMap(x=>x.endpoints)));
 C("project and complete type inventories exact reordered originals",same(project.new_modules.map(x=>x.module),scope.targets.map(x=>x.module))&&same(inventory.modules.map(x=>x.module),scope.targets.map(x=>x.module))&&same(project.old_modules,JSON.parse(B["PROJECT_CLOSURE.json"].content).old_modules));
 C("only two order-dependent input pins changed",Object.entries(inputPins).every(([name,pin])=>["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json"].includes(name)||same(pin,U.assignment(oldController,"INPUT_PINS")[name])));
 C("descriptor is canonical current selected array",U.assignment(controller,"TARGET_DESCRIPTOR_SHA")===descriptor&&scope.targets.length===5&&scope.targets.reduce((n,x)=>n+x.endpoints.length,0)===5);
 C("same five target identities and public endpoints",same(scope.targets.map(x=>({module:x.module,endpoints:x.endpoints})),order.map(i=>({module:oldScope.targets[i].module,endpoints:oldScope.targets[i].endpoints}))));
 C("four other target identities unchanged apart from declared local audit numbering",scope.targets.slice(0,4).every((x,n)=>{const old=clone(oldScope.targets[order[n]]);old.audit_path=x.audit_path;return same(x,old);})&&same(api.targets.slice(0,4),order.slice(0,4).map(i=>oldApi.targets[i])));
 C("current source pair and audit paired",I.new_source.commit===I.new_audit.commit&&I.new_source.commit==="bbad34dfec19bf87b4f8af99692924d4365a01be");
 const oldSource=B["sources/FourElevenEvenThirdIncomingProfile.lean.txt"].content,oldAudit=B["sources/ImportedAudit1.lean.txt"].content,sd=JSON.parse(I.source_delta.content),frame={before:sd.complete_before,after:sd.complete_after};
 C("exact whole-source forward inverse",U.forward(oldSource,[frame])===I.new_source.content&&U.forward(I.new_source.content,[frame],true)===oldSource);
 C("measured source change only13 bytes",H(I.new_source.content).bytes-H(oldSource).bytes===13&&sd.bytes_added===13&&sd.after_line===sd.before_line.replace("<;> omega","<;> simp_all <;> omega"));
 C("entire paired audit remains byte exact",oldAudit===I.new_audit.content);
 const od=parse(oldSource),nd=parse(I.new_source.content);
 C("seventeen complete declaration identities",od.length===17&&nd.length===17&&same(od.map(x=>({name:x.name,private:x.private})),nd.map(x=>({name:x.name,private:x.private}))));
 C("every declaration full type unchanged",same(od.map(x=>x.raw_type),nd.map(x=>x.raw_type)));
 C("one private body changed and sixteen whole declarations unchanged",od.filter((x,n)=>x.text!==nd[n].text).length===1&&od.find((x,n)=>x.text!==nd[n].text)?.name==="growing_four_even_third"&&nd.find(x=>x.name==="growing_four_even_third")?.private===true);
 C("whole public declaration unchanged",same(od.filter(x=>!x.private),nd.filter(x=>!x.private)));
 C("repair genuine current source pass",peer.schema==="p196-independent-source-api-review-v1"&&peer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&peer.reviewed_commit===I.new_source.commit&&peer.checks_passed>0&&peer.checks_failed===0&&peer.blockers.length===0&&peer.source_corrections_requested.length===0&&peer.native_acceptance===false);
 C("repair genuine paired complete source and audit pins",peer.source.commit===I.new_source.commit&&peer.audit.commit===I.new_audit.commit&&peer.source.path===I.new_source.path&&peer.audit.path===I.new_audit.path&&peerPin(peer,"source",I.new_source)&&peerPin(peer,"audit",I.new_audit));
 C("repair genuine complete native-format API equality",peer.full_expanded_audit_matches_public_type_byte_for_byte===true&&same(peer.full_public_types,oldApi.targets[0].full_public_types)&&same(peer.full_expanded_types,oldApi.targets[0].full_expanded_types)&&same(peer.raw_public_types,oldApi.targets[0].raw_public_types)&&same(peer.raw_expanded_types,oldApi.targets[0].raw_expanded_types));
 const keep=["original_provider.py","restore_original_members.py","ORIGINAL_GIT_BINDINGS.json","INTAKE.json","ADDITIONAL_ORIGINAL_IMPORTS.json","RESTORATION_CONTRACT.json","RESTORATION_DELTA.json","minimal-dependency-closure.json","FULL_TYPE_INVENTORY.json","PROJECT_CLOSURE.json","SOURCE_REVIEW_PUBLICATION_QUALIFICATIONS.json","BLOCKED_PREPARATION_HISTORY.json","AUDIT_SCOPE_REPAIR_BINDINGS.json","AUDIT_REPAIR_CONTROL_DELTA.json"];
 for(const name of keep)file(name,B[name].content);
 file("FULL_TYPE_INVENTORY.json",inventoryText);file("PROJECT_CLOSURE.json",projectText);
 file("prepare_affine_nine_consumers_gate.py",controller);file("research-serotine95-affine-nine-consumers.yml.txt",oldWorkflow);file("scope.json",scope);file("SOURCE_API_BINDINGS.json",api);
 const auditPredicates=[];
 for(let n=0;n<5;n++){
  const x=scope.targets[n],short=x.module.split(".").at(-1),sn="sources/"+short+".lean.txt",an="sources/ImportedAudit"+(n+1)+".lean.txt",oldAn="sources/ImportedAudit"+(order[n]+1)+".lean.txt",rn=x.original_source_review.local_file;
  file(sn,n===4?I.new_source.content:B[sn].content);file(an,n===4?I.new_audit.content:B[oldAn].content);file(rn,n===4?I.current_source_peer.content:B[rn].content);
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
  C("full caller order and literal application "+n,z.arguments.length===[5,9,9,13,13][n]&&same(z.arguments,apiRow.caller_arguments[ep])&&z.application===ep+" "+z.arguments.join(" "));
  C("raw and trimmed source audit type bindings "+n,apiRow.raw_public_types[ep]===z.raw_public_type&&apiRow.raw_expanded_types[ep]===z.raw_audit_type&&apiRow.full_public_types[ep]===z.raw_public_type.trim()&&apiRow.full_expanded_types[ep]===z.raw_audit_type.trim()&&H(z.raw_public_type).bytes===[105,209,833,2818,2911][n]);
  C("full genuine public audit maps "+n,q.full_public_types[ep]===z.raw_public_type.trim()&&q.full_expanded_types[ep]===z.raw_audit_type.trim()&&q.raw_public_types[ep]===z.raw_public_type&&q.raw_expanded_types[ep]===z.raw_audit_type);
  if(n<4)C("other selected source audit and peer copied exactly "+n,s===B[sn].content&&a===B[oldAn].content&&files[rn]===B[rn].content);
 }
 file("STANDALONE_AUDIT_SCOPE_CHECKS.json",{schema:"p196-five-standalone-audit-scope-checks-v1",exact_predicates:auditPredicates,warning_as_error_unchanged:true,heartbeat_and_recursion_options_not_required_per_audit:true,lean_invocations:0});
 const auditFrames=scope.targets.map((x,n)=>{
  const path="sources/ImportedAudit"+(n+1)+".lean.txt",before=B[path].content,after=files[path];
  return{path,previous_module:oldScope.targets[n].module,current_module:x.module,previous_index_for_current_module:order[n],before_pin:H(before),after_pin:H(after),complete_before:before,complete_after:after,per_module_bytes_equal:after===B["sources/ImportedAudit"+(order[n]+1)+".lean.txt"].content};
 });
 C("five complete standalone audit permutation frames",auditFrames.length===5&&auditFrames.every(x=>x.per_module_bytes_equal));
 C("audit permutation whole inverse",oldScope.targets.every((x,n)=>files["sources/ImportedAudit"+(order.indexOf(n)+1)+".lean.txt"]===B["sources/ImportedAudit"+(n+1)+".lean.txt"].content));
 file("ORDER_AND_AUDIT_PERMUTATION.json",{schema:"p196-five-source-order-and-audit-permutation-v1",before_modules:oldScope.targets.map(x=>x.module),after_modules:scope.targets.map(x=>x.module),old_index_for_each_new_index:order,reason:"Four modules were unattempted in both observed runs and are now scheduled before the separately repaired FourEven module.",audit_frames:auditFrames,all_per_module_full_audit_bytes_unchanged:true,whole_permutation_inverse_verified:true,controller_literal_frame_count:patches.length,workflow_body_unchanged:true,scope_cardinalities_unchanged:counts});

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
 const failure=JSON.parse(I.saved_failure.content),latch=JSON.parse(I.saved_latch.content),earlierFailure=JSON.parse(I.prior_failure.content),earlierLatch=JSON.parse(I.prior_latch.content),ex=JSON.parse(I.saved_exclusions.content),known=ex.accepted_modules_excluded_from_future_native_reexecution;
 C("first failure history unchanged",earlierFailure.identity.run_id===52048545179&&earlierFailure.accepted_module_count===0&&earlierFailure.checks_passed===97&&earlierFailure.checks_failed===0&&same(earlierLatch.identity,earlierFailure.identity));
 C("both failures accepted none and preserve the same failed/unattempted partition",same(earlierFailure.partition,failure.partition)&&earlierLatch.original_terminal_requests===1&&earlierLatch.original_parser_invocations===1);
 C("reordered four unattempted modules precede the failed module",same(scope.targets.slice(0,4).map(x=>x.module).sort(),failure.partition.unattempted.slice().sort())&&scope.targets[4].module===failure.partition.failed[0]);
 C("actual saved failed native identity",same(failure.identity,{head:"4d109e84a384e302a7537f3eacdabe0fb40bc592",run_id:52054649266,job_id:160953487646,run_attempt:1})&&same(latch.identity,failure.identity));
 C("actual97 checks and zero accepted preserved",failure.status==="TRANSCRIPT_VALID_NO_ACCEPTED_MODULE"&&failure.checks_passed===97&&failure.checks_failed===0&&failure.accepted.length===0&&failure.accepted_module_count===0&&failure.accepted_endpoint_count===0);
 C("exact failed target and other4unattempted",same(failure.partition.failed,[oldScope.targets[0].module])&&same(failure.partition.unattempted,oldScope.targets.slice(1).map(x=>x.module))&&failure.partition.incomplete_unaccepted.length===0);
 C("original and parser latches closed1 with binary unread",latch.original_terminal_requests===1&&latch.original_parser_invocations===1&&latch.terminal_state==="CLOSED1_BODY_SAVED"&&latch.parser_state==="CLOSED1_RESULT_SAVED"&&latch.artifacts_payload_state==="UNREAD0");
 C("unchanged55 established exclusions",ex.accepted_exclusion_count===55&&known.length===55&&same(known,JSON.parse(B["PREPARATION_MANIFEST.json"].content).known_accepted_targets_excluded)&&scope.targets.every(x=>!known.includes(x.module)));
 const pc=project,imports=JSON.parse(B["INTAKE.json"].content);
 C("old6 and fixed5/full5/15 project unchanged",pc.old_module_count===6&&pc.new_module_count===5&&pc.new_endpoint_count===5&&pc.new_native_stages===15&&pc.unselected_dependencies.length===0&&pc.native_reexecution_of_old===0);
 const contract=JSON.parse(B["CONTROL_REVIEW_CONTRACT.json"].content);
 for(const [role,p]of Object.entries(contract.roles)){
  const rel=p.path.slice(I.prefix.length+1);
  C("baseline exact eight-role pin "+role,same(H(B[rel].content),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));
 }
 C("exact eight role names unchanged",Object.keys(contract.roles).length===8);
 for(const [role,r]of Object.entries(I.baseline_control_receipts)){
  C("baseline actual final receipt complete "+role,same(H(r.content),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob})&&r.commit===I.baseline_control_finals[role]);
  C("baseline actual final is report child "+role,same(meta.get(r.commit)?.parents,[I.baseline_control_reports[role].commit]));
 }

 for(const [role,r]of Object.entries(I.baseline_control_reports)){
  const q=JSON.parse(r.content);
  C("actual genuine baseline control "+role,q.schema===contract.required_schema&&q.status===contract.required_status&&q.reviewed_commit===I.baseline_core&&q.source_snapshot===I.baseline_core&&q.checks_failed===0&&q.blockers.length===0&&q.target_descriptor_sha256===oldDescriptor);
  C("actual baseline eight-role report equality "+role,Object.entries(contract.roles).every(([k,v])=>same(q[k],v)));
 }
 contract.reviewed_commit=null;contract.source_snapshot=null;contract.target_descriptor_sha256=descriptor;
 contract.roles.controller=outPin("prepare_affine_nine_consumers_gate.py",controller);
 contract.roles.project_closure=outPin("PROJECT_CLOSURE.json",projectText);
 file("CONTROL_REVIEW_CONTRACT.json",contract);
 file("FUNCTION_BINDINGS.json",{schema:"p196-five-propositional-reorder-function-bindings-v1",controller:{before:pin(B["prepare_affine_nine_consumers_gate.py"]),after:outPin("prepare_affine_nine_consumers_gate.py",controller),regions:regionRows,total_regions:35,unchanged_regions:35,whole_callables:32,unchanged_whole_callables:32,nested_closures:2,unchanged_nested_closures:2},same_batch_dependency_guard_unchanged:true,restoration_routines_unchanged:true,original_provider_unchanged:true});
 const baseline={core:I.baseline_core,final:I.baseline_final,genuine_independent:pin(I.baseline_control_reports.independent),genuine_root:pin(I.baseline_control_reports.root),genuine_independent_final:I.baseline_control_finals.independent,genuine_root_final:I.baseline_control_finals.root,actual_failed_evidence:pin(I.saved_failure),original_latch:pin(I.saved_latch)};
 file("CONTROL_DELTA.json",{schema:"p196-five-propositional-reorder-control-delta-v1",baseline,controller:{before:pin(B["prepare_affine_nine_consumers_gate.py"]),after:outPin("prepare_affine_nine_consumers_gate.py",controller),patches,complete_before:oldController,complete_after:controller,inverse_recovers_complete_baseline:true},workflow:{before:pin(B["research-serotine95-affine-nine-consumers.yml.txt"]),after:outPin("research-serotine95-affine-nine-consumers.yml.txt",oldWorkflow),patches:[],complete_before:oldWorkflow,complete_after:oldWorkflow,inverse_recovers_complete_baseline:true},restorer:{before:pin(B["restore_original_members.py"]),after:outPin("restore_original_members.py",files["restore_original_members.py"]),changed:false,substitutions:0},counts:{before:counts,after:counts},source_edits_by_preparer:0});
 file("SOURCE_PROOF_REPAIR_BINDINGS.json",{schema:"p196-five-propositional-reorder-source-bindings-v1",historical_failed_pair:oldScope.targets[0].source_origin_commit,current_pair:I.new_source.commit,source_publication_kind:"COMBINED_SOURCE_AUTHOR_CORE",standalone_pair_commit:null,current_author_final:I.base,current_author_checkpoint_kind:"SOURCE_IDENTITY_BINDING_WITH_CORE_READBACK",current_genuine_source_review:pin(I.current_source_peer),current_genuine_source_review_final:I.current_source_peer_final,source_before:pin(B["sources/FourElevenEvenThirdIncomingProfile.lean.txt"]),source_after:pin(I.new_source),complete_source_before:oldSource,complete_source_after:I.new_source.content,private_body_frame:frame,exact_complete_forward_and_inverse:true,bytes_added:13,all17_full_headers_unchanged:true,other16_declarations_unchanged:true,public_declaration_unchanged:true,audit_before:pin(B["sources/ImportedAudit1.lean.txt"]),audit_after:pin(I.new_audit),entire_audit_unchanged:true,source_api_contract_unchanged:true,source_author:"Root95",source_reviewer:"R134 /root/verification_access",preparation_author:"Incoming /root/incoming_repair_gate",mathematical_proofs_or_scalar_diagnostics_rerun:false});
 const finals=api.targets.map(x=>x.genuine_source_review_final);
 const roleDisclosure=clone(JSON.parse(B["PREPARATION_MANIFEST.json"].content).source_authorship);
 roleDisclosure.source_roles[0].genuine_report=pin(I.current_source_peer);
 roleDisclosure.source_roles=order.map(i=>roleDisclosure.source_roles[i]);
 roleDisclosure.disclosure+=" This revision copies Root\'s measured +13-byte propositional normalization repair, R126\'s narrow tactic suggestion, and R134\'s separately sealed current source/API review. Source/control preparation is Incoming\'s work. The selected order is explicitly revised, and prior controls remain a differential baseline, not current approval.";
 const readiness=JSON.parse(B["READINESS.json"].content);
 Object.assign(readiness,{status:"SOURCE_AND_ORIGINAL_CUSTODY_BOUND_CONTROLS_PENDING",source_commit:null,target_descriptor_sha256:descriptor,root_control_review:null,independent_control_review:null,activation_base:null,activation_allowed:false,new_native_calls:0,required_source_review_ancestors:finals});
 file("READINESS.json",readiness);
 file("BASELINE_BINDINGS.json",{schema:"p196-five-propositional-reorder-baseline-v1",reviewed_core:I.baseline_core,documentary_final:I.baseline_final,genuine_control:pin(I.baseline_control_reports.independent),genuine_root_control:pin(I.baseline_control_reports.root),genuine_control_final:I.baseline_control_finals.independent,genuine_root_control_final:I.baseline_control_finals.root,actual_base:I.base,actual_base_tree:I.base_tree,actual_retired_native_head:I.failed_retirement,baseline_native_outcome:failure.status,saved_original_result:pin(I.saved_failure),saved_original_latch:pin(I.saved_latch),established_exclusion_latch:pin(I.saved_exclusions),original_member_subtree_unchanged:originalTree.sha,unchanged_grafts:111,actual_accepted_exclusions:known,acceptance_count_is_measured_not_predicted:true,current_source_reviews:scope.targets.map(x=>x.original_source_review),baseline_only_approval:true});
 file("NATIVE_ATTEMPT_LINEAGE.json",{schema:"p196-five-propositional-reorder-native-lineage-v1",prior:{...pin(I.saved_failure),identity:failure.identity,status:failure.status,checks_passed:failure.checks_passed,checks_failed:failure.checks_failed,partition:failure.partition,accepted_module_count:0,accepted_endpoint_count:0,latch:pin(I.saved_latch),latch_states:latch,retired_native_head:I.failed_retirement,old_source_pair:oldScope.targets[0].source_origin_commit},failure_history:[{result:pin(I.prior_failure),latch:pin(I.prior_latch),identity:earlierFailure.identity,partition:earlierFailure.partition,accepted_module_count:0,checks_passed:97},{result:pin(I.saved_failure),latch:pin(I.saved_latch),identity:failure.identity,partition:failure.partition,accepted_module_count:0,checks_passed:97}],known_accepted_targets_excluded:known,successor:{counts,selected_modules:scope.targets.map(x=>x.module),replacement_pair:I.new_source.commit,replacement_genuine:pin(I.current_source_peer),new_original_objects_required:0,current_native_acceptance:false,same_batch_provider_imports:[]},accepted_proof_reexecutions:0,original_requests:0,native_actions:0,original_transcript_reparsed:false});
 file("REACHABILITY_REQUIREMENTS.json",{schema:"p196-five-propositional-reorder-reachability-v1",planned_core_parents:I.planned_core_parents,selected_source_and_report_paths:I.required_source_ancestors,metadata_paths_authenticate_existing_ancestors_only:true,core_publication_metadata_must_authenticate_actual_parent_vector:true,required_current_source_review_finals:finals,current_control_review_commits_pending:true,activation_policy:"Root must make both actual current control reports/finals and every selected source/audit/review commit reachable from the activation branch before running the unchanged preflight. No unadvertised commit is substituted.",baseline_custody_amendment_preserved:true,source_and_control_edits_after_core:false,ref_actions:0});
 file("SCOPE_AUTHORIZATION.json",{schema:"p196-five-propositional-reorder-authorization-v1",authorized_by:"Root /root",actual_current_retirement:I.failed_retirement,source_author_final_base:I.base,planned_core_parents:I.planned_core_parents,same_selected_module_set:true,explicit_order_changed:true,new_fixed_module_count:5,new_fixed_full_types:5,new_fixed_stages:15,new_selection:scope.targets.map(x=>({module:x.module,pair:x.source_origin_commit,source_review:x.original_source_review})),old_imports:6,original_grafts:111,measured_accepted_exclusions:55,changed_target_index:4,prior_target_index:0,new_order_permutation:order,changed_source_private_body_only:true,all_public_types_and_audits_unchanged:true,other_four_complete_packets_unchanged:true,no_current_activation_authority_delegated:true,blocked_unactivated_9093_retained:true});
 const previous=["prepare_affine_nine_consumers_gate.py","research-serotine95-affine-nine-consumers.yml.txt","scope.json","CONTROL_REVIEW_CONTRACT.json","CONTROL_DELTA.json","AUDIT_REPAIR_CONTROL_DELTA.json","FUNCTION_BINDINGS.json","BASELINE_BINDINGS.json","READINESS.json","PREPARATION_MANIFEST.json","NATIVE_ATTEMPT_LINEAGE.json","REACHABILITY_REQUIREMENTS.json","SCOPE_AUTHORIZATION.json","SOURCE_API_BINDINGS.json"];
 for(const n of previous)file(baselineDir+"/"+n,B[n].content);
 file(baselineDir+"/prior_FourEleven_source.lean.txt",oldSource);
 file(baselineDir+"/prior_FourEleven_genuine.json",B["reviews/FourElevenEvenThirdIncomingProfile.COMBINED_REVIEW.json"].content);
 file(baselineDir+"/ROOT_CONTROL_REVIEW.json",I.baseline_control_reports.root.content);
 file(baselineDir+"/INDEPENDENT_CONTROL_REVIEW.json",I.baseline_control_reports.independent.content);
 file(baselineDir+"/ROOT_CONTROL_READBACK.json",I.baseline_control_receipts.root.content);
 file(baselineDir+"/INDEPENDENT_CONTROL_READBACK.json",I.baseline_control_receipts.independent.content);
 file(baselineDir+"/FAILED_ORIGINAL_RESULT.json",I.saved_failure.content);
 file(baselineDir+"/FAILED_ORIGINAL_LATCH.json",I.saved_latch.content);
 file(baselineDir+"/EARLIER_FAILED_ORIGINAL_RESULT.json",I.prior_failure.content);
 file(baselineDir+"/EARLIER_FAILED_ORIGINAL_LATCH.json",I.prior_latch.content);
 file(baselineDir+"/ESTABLISHED_EXCLUSIONS.json",I.saved_exclusions.content);
 file(baselineDir+"/ACTUAL_FROZEN_SCOPE.json",I.actual_base_documents["scope.json"].content);
 file(baselineDir+"/ACTUAL_CORE_READBACK_RECEIPT.json",I.actual_base_documents["CORE_READBACK_RECEIPT.json"].content);
 file(baselineDir+"/ACTUAL_PUBLICATION_READBACK.json",I.actual_base_documents["PUBLICATION_READBACK.json"].content);
 file("preparation/five_propositional_reorder/CURRENT_SOURCE_REPAIR_REVIEW_READBACK.json",I.current_source_peer_receipt.content);
 file("preparation/five_propositional_reorder/SOURCE_REPAIR_AUTHOR_DELTA.json",I.source_delta.content);
 file("preparation/five_propositional_reorder/SOURCE_REPAIR_AUTHOR_API.json",I.new_api.content);
 file("preparation/five_propositional_reorder/SOURCE_REPAIR_AUTHOR_PUBLICATION.json",I.source_publication.content);
 file("preparation/five_propositional_reorder/SOURCE_REPAIR_AUTHOR_RECEIPT.json",I.source_receipt.content);
 file("preparation/five_propositional_reorder/ACTUAL_ANCESTRY_INPUTS.json",{schema:"p196-actual-git-ancestry-inputs-v1",records:I.metadata,selected_source_paths:I.required_source_ancestors,planned_core_parents:I.planned_core_parents,all_are_read_metadata:true});
 file("preparation/five_propositional_reorder/QUALIFICATIONS.json",{schema:"p196-five-propositional-reorder-qualifications-v1",read_qualifications:I.read_qualifications,old9093:"BLOCKED_UNACTIVATED; its old audit defects and subsequent genuine audit corrections remain unchanged in the inherited evidence.",actual_failed_runs:"Runs52048545179 and52054649266 each accepted no module; FourEven failed first and the other four modules were unattempted. The new explicit order moves those four modules first. The original results and once-only latches are preserved independently.",old_preparation_programs:"Inherited preparation/ files and old baseline directories remain historical. The only current deterministic entry point is preparation/five_propositional_reorder/build_five_scalar_repair.js.",current_source_maths:"No mathematical proof or scalar enumeration is rerun here. The actual current genuine source review is copied exactly and is not added to these control preparation checks.",publication:"The current immutable core has no approval until separately reviewed by Root and R126. Documentary binding later records its actual identity."});
 const summary={checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length};
 if(summary.checks_failed) return {files,checks,...summary,descriptor,counts};
 const manifest={schema:"p196-five-propositional-reorder-preparation-v1",status:"UNFROZEN_CURRENT_CONTROLS_PENDING",source_commit:null,reviewed_commit:null,counts,target_descriptor_sha256:descriptor,baseline_core:I.baseline_core,baseline_final:I.baseline_final,preparation_evidence_base:I.base,preparation_evidence_tree:I.base_tree,actual_retired_native_head:I.failed_retirement,publication_parent:I.planned_core_parents[0],additional_ancestry:I.planned_core_parents.slice(1),known_accepted_targets_excluded:known,actual_prior_accepted_modules:0,actual_prior_accepted_endpoints:0,actual_prior_failed:failure.partition.failed,actual_prior_unattempted:failure.partition.unattempted,controller_substitutions:4,workflow_substitutions:0,total_regions:35,unchanged_regions:35,whole_callables:32,unchanged_callables:32,nested_closures:2,unchanged_nested_closures:2,old_imports:6,old_grafts:111,source_review_count:5,genuine_source_reports:scope.targets.map(x=>x.original_source_review),current_source_review_final_ancestors:finals,actual_control_ancestry_required_before_activation:true,explicit_order_permutation:order,prior_failed_runs:[52048545179,52054649266],current_controls:{root:null,independent:null},activation_allowed:false,expected_native_head:null,operations,author_checks:summary,serialized_reproduction:prep+"/REPRODUCTION.json",generated_file_pins:prep+"/GENERATED_FILE_PINS.json",input_manifest:prep+"/INPUTS_MANIFEST.json",source_authorship:roleDisclosure,selected_imports_only_existing_old_closure:true,prior_publication_receipts_remain_in_baseline_ancestry:true,inherited_current_named_receipts_are_historical_until_binding:true,current_readback_receipts_published_after_core:true,blocked_unactivated_predecessor:"9093f9df732218b877df58b87b0ce38856af7d6f",historical_audit_scope_repair_bindings_preserved:true,all_selected_audit_namespaces_checked:true,original196_status:"UNDECIDED"};
 file("PREPARATION_MANIFEST.json",manifest);
 file("CHECKPOINT.md","# Same five modules: propositional repair and explicit order revision\n\nBoth preceding original runs52048545179 and52054649266 failed in FourEven and accepted no module. The other four modules were unattempted. The new order is Actual196WidthPositiveClock, TwoSixteenElevenObstruction, ElevenThreeNineIncomingProfile, TwoFiveUpperEvenIncomingProfile, then FourElevenEvenThirdIncomingProfile. Counts remain5 modules,5 complete endpoints,15 stages,6 original import-only modules and111 original Git grafts. All55 established accepted modules remain excluded.\n\nThe combined source/author origin bbad34 contains the measured13-byte simp_all insertion in one private proof. Its actual identity-binding checkpoint supplies the complete author readback; no separate two-file pair or receipt-only author final is claimed. Its entire public declaration and audit remain unchanged. Root authored the revision, R126 suggested the narrow tactic normalization, and the actual separately sealed R134 source/API report is bound. All other source/audit/review bytes are unchanged; imported-audit filenames are explicitly permuted with module order.\n\nFour complete controller constant substitutions bind the ordered modules, endpoints, descriptor and the two changed inventory pins. Both review-file lists remain byte-for-byte unchanged. Every controller function/class region, all32 whole callables, both nested closures, the workflow and restoration code are byte-exact against reviewed17f1. Full forward/inverse frames are supplied. All standalone audit opens and strict options are checked.\n\nCurrent source/control preparation is UNFROZEN and awaits Root plus a separate genuine control review. All activation fields are null. Root alone owns original acquisition, parser, native execution and refs. No proof, scalar census, binary, intake or original operation was performed here. Historical blocked9093 and both failed native attempts remain distinct. P196 remains UNDECIDED.\n");
 const metadataFrames=[];
 for(const [name,after]of Object.entries(files)){
  if(!name.endsWith(".json")||name.startsWith(baselineDir+"/")||name.startsWith(prep+"/")||!B[name])continue;
  const before=(I.actual_base_documents[name]||B[name]).content;
  if(before===after)continue;
  const b=JSON.parse(before),a=JSON.parse(after);
  metadataFrames.push({path:name,before_origin:pin(I.actual_base_documents[name]||B[name]),before_pin:H(before),after_pin:H(after),complete_before:before,complete_after:after,changed_json_leaves:U.semanticChanges(b,a)});
 }
 file("METADATA_DELTA.json",{schema:"p196-five-propositional-reorder-metadata-delta-v1",actual_base:I.base,executable_core_pending:true,frames:metadataFrames,complete_frames:true,metadata_only:true,old_named_receipts_not_current_acceptance:true});
 file(prep+"/AUTHOR_CHECKS.json",{schema:"p196-five-propositional-reorder-preparation-checks-v1",...summary,checks,operations,original196_status:"UNDECIDED"});
 return {files,checks,...summary,descriptor,counts,generated_file_count:Object.keys(files).length};
}
