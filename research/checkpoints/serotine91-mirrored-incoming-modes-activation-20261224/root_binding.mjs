function bindModesCandidate(X) {
 const sha256=eval(X.sha256Function),git=eval("("+X.gitFunction+")"),bytes=s=>unescape(encodeURIComponent(s)).length;
 const P=JSON.parse(X.proposal),R=JSON.parse(X.review),checks=[];
 function check(name,value){if(!value)throw Error(name);checks.push({name,passed:true});}
 function identity(raw,p){return bytes(raw)===p.bytes&&sha256(raw)===p.sha256&&git(raw)===p.git_blob;}
 check("Exact immutable controller",identity(X.proposal,{bytes:3771682,sha256:"322184bd78a32aeaf956e7985096048edfbd752bbe12bbce1b60e760169eabe8",git_blob:"e2c24723ced6fcd5836297df4d43b0883a7a7cf1"}));
 check("Exact independent controller review",identity(X.review,{bytes:437133,sha256:"790eade1898a6e019170fdd28441f7fde80a7a3f685ee3b6de0f03437560785b",git_blob:"b9038ac891ec5663cb1c5db10e769e9cc99d3d71"}));
 check("Exact independent review program",identity(X.reviewProgram,{bytes:51475,sha256:"775e3dbea808bbdd9116359271b003798d340ee35dff87da485817fd2db7cfba",git_blob:"3c0770a7a1ccb18152c6b989ff6d7edfb6503ed3"}));
 check("Independent1173 checks and22 findings",R.checks.length===1173&&R.checks_passed===1173&&R.checks.every(x=>x.passed===true)&&R.findings_count===22&&R.correction_requests.length===0);
 check("Independent review binds exact proposal",identity(X.proposal,R.packet));
 check("126 exact payload members",Object.keys(P.files).length===126&&R.payload_file_count===126);
 for(const path of Object.keys(P.files).sort()){const f=P.files[path],rp=R.payload_pins[path];check("Payload "+path,identity(f.content,f)&&!!rp&&f.bytes===rp.bytes&&f.sha256===rp.sha256&&f.git_blob===rp.git_blob);}
 check("Payload subtree",P.computed_payload_tree==="679049c896db40f807cfaff8f9d3af73767b7afa"&&R.payload_tree===P.computed_payload_tree);
 check("Prepared control pin",identity(P.expected_prepared_control.content,P.expected_prepared_control));
 check("Complete manifest pin",identity(P.files["payload_manifest.json"].content,P.manifest));
 check("Rendered workflow pin",identity(P.workflow.content,P.workflow));
 const C=JSON.parse(P.expected_prepared_control.content),M=C.modules[0];
 check("Exactly one new module",C.modules.length===1&&M.module==="P196.Direct196Nongrowth.ElevenFiveFourMirroredFourNineIncomingModes");
 check("Exactly one full endpoint",M.endpoints.length===1&&M.type_examples.length===1&&M.endpoints[0]==="P196.Direct196Nongrowth.ElevenFiveFourMirroredFourNineIncomingModes.physical_mirrored_four_nine_incoming_modes");
 check("Exact complete source",identity(P.files["sources/ElevenFiveFourMirroredFourNineIncomingModes.lean.txt"].content,{bytes:28083,sha256:"ae0ca8452035af5a028ab209bc5f4c3215ece37f3b6b5792f7fe9f928627d73d",git_blob:"9528d8b935f227f04e4ec0599f55fa9fbca5bfc7"}));
 check("Exact full imported audit",identity(P.files["audits/ElevenFiveFourMirroredFourNineIncomingModes.lean.txt"].content,{bytes:2853,sha256:"ecdd337aca03842aeabcff8344f1498204cb5539e8224848ea9165f40d597e69",git_blob:"b5f49a9e019826276cab2431fc1e263d13513772"}));
 check("Direct import is accepted Foundation only",JSON.stringify(M.imports)===JSON.stringify(["P196.Foundations.LychrelDigitSums"]));
 check("Exactly one accepted dependency",JSON.stringify(Object.keys(C.dependencies))===JSON.stringify(["P196.Foundations.LychrelDigitSums"]));
 check("No accepted dependency native execution",C.dependency_compilations===0&&C.dependency_replays===0&&P.scope.old_native_processes===0);
 check("Execution scope new1 full1 stages3 closure2",P.scope.new_module_count===1&&P.scope.new_endpoint_count===1&&P.scope.new_native_processes===3&&P.scope.old_module_count===1&&P.scope.project_import_closure_count===2);
 check("Current AGENTS unchanged",sha256(X.agents)==="183423111ab034891946a3fdf7341e303a36dc88c30ecb2d1d1fd6c9e9dd1b61");
 check("Actual accepted parent",X.parent.sha==="9cf2a98cac68c4a928e8e89676c23720f4f231b4"&&X.parent.tree.sha==="64cb9b4fe7024d249e7c1fd41ef2f6323f0bbfa3");
 check("Root source packet matches source authority",identity(X.sourcePacket,P.source_authorities.packet));
 check("Root independent source review matches exact authority",identity(X.sourceReview,P.source_authorities.review));
 check("Historical original acceptance byte-exact",P.files["history/D38_R1_ROOT_ACCEPTANCE.json"].content===X.acceptedBaseline);
 check("Original runtime identity retained",JSON.stringify(C.runtime)===JSON.stringify(JSON.parse(P.files["history/D38_R1_ACTUAL_PREPARED_CONTROL.json"].content).runtime));
 return {schema:"p196-root-modes-candidate-binding-v1",status:"PASS_PRE_CANDIDATE_EXACT_BINDING_NO_NATIVE",controller:R.packet,independent_review:{git_blob:git(X.review),bytes:bytes(X.review),sha256:sha256(X.review)},independent_program:{git_blob:git(X.reviewProgram),bytes:bytes(X.reviewProgram),sha256:sha256(X.reviewProgram)},scope:P.scope,payload:{count:126,tree:P.computed_payload_tree},prepared_control:P.expected_prepared_control,workflow:{path:P.workflow.path,bytes:P.workflow.bytes,sha256:P.workflow.sha256,git_blob:P.workflow.git_blob},parent:X.parent.sha,parent_tree:X.parent.tree.sha,additional_parent:X.canonical,branch:P.branch,current_agents:{bytes:bytes(X.agents),sha256:sha256(X.agents),git_blob:git(X.agents)},checks_passed:checks.length,checks,original_intake:{log:0,archive:0,owner:"Root/Serotine129"},native_status:"NOT_ACTIVATED",source_scope:"Nine actual mirrored incoming families; M E17/A9 keeps Aback0. No original196 entry or unconditional recurrence."};
}
