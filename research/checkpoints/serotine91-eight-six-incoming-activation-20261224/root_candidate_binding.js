function bindA6Candidate(X) {
 const sha256=eval(X.sha256Function), git=eval("("+X.gitFunction+")");
 const bytes=s=>unescape(encodeURIComponent(s)).length;
 const P=JSON.parse(X.proposal),R=JSON.parse(X.review),checks=[];
 function check(name,value){if(!value)throw Error(name);checks.push({name,passed:true});}
 function identity(raw,p){return bytes(raw)===p.bytes&&sha256(raw)===p.sha256&&git(raw)===p.git_blob;}
 check("Exact immutable controller",identity(X.proposal,{bytes:4417742,sha256:"39a7dc12224bcb2cc6a4b455da6c160482558c6712ef4a5e6e372aaa9523eb3e",git_blob:"9d21002361f7cec96d9f076310cf336e46ec4bc4"}));
 check("Exact independent controller review",identity(X.review,{bytes:410060,sha256:"4cda3bf4fec4d243a1d18bad00656e3e1b8d822dfb577d9283acb562feaf3f92",git_blob:"f3d32e1eeb89c0fe2f682a1a9e38d7f294630e1d"}));
 check("Exact independent review program",identity(X.reviewProgram,{bytes:49729,sha256:"2469c68253b71f7e255f595773091d4887ae30ad04c69f26a292a55736ddb0b1",git_blob:"c77c065ad3bb36e48f92c076ed6845356462c10c"}));
 check("Independent1184 checks and24 findings",R.checks.length===1184&&R.checks_passed===1184&&R.checks.every(x=>x.passed===true)&&R.findings_count===24&&R.correction_requested===null);
 check("Independent review binds exact proposal",identity(X.proposal,R.proposal));
 check("168 exact payload members",Object.keys(P.files).length===168&&R.payload.file_count===168);
 for(const path of Object.keys(P.files).sort()){const f=P.files[path],rp=R.payload.pins[path];check("Payload "+path,identity(f.content,f)&&!!rp&&f.bytes===rp.bytes&&f.sha256===rp.sha256&&f.git_blob===rp.git_blob);}
 check("Payload subtree",P.computed_payload_tree==="398a2d5c69208ee4fe9c3d7a7eae55be2c500fa7"&&R.payload.tree===P.computed_payload_tree);
 check("Prepared control pin",identity(P.files["EXPECTED_PREPARED_CONTROL.json"].content,P.expected_prepared_control));
 check("Complete manifest pin",identity(P.files["payload_manifest.json"].content,P.manifest));
 check("Rendered workflow pin",identity(P.workflow.content,P.workflow));
 const C=JSON.parse(P.files["EXPECTED_PREPARED_CONTROL.json"].content),M=C.modules[0];
 check("Exactly one new module",C.modules.length===1&&M.module==="P196.Direct196Nongrowth.ElevenFiveFourEightSixIncoming");
 check("Exactly one full endpoint",M.endpoints.length===1&&M.type_examples.length===1&&M.endpoints[0]==="P196.Direct196Nongrowth.ElevenFiveFourEightSixIncoming.physical_eight_six_incoming_following");
 check("Exact complete source",identity(P.files["sources/ElevenFiveFourEightSixIncoming.lean.txt"].content,{bytes:11560,sha256:"5dafe36ab745a33e236b48a2279ae9a85263322876e3e77dcb40fb5dbae11b54",git_blob:"8236345c980a1e210ab8285ae005ebac7cae9d34"}));
 check("Exact full imported audit",identity(P.files["audits/ElevenFiveFourEightSixIncoming.lean.txt"].content,{bytes:3243,sha256:"2b8c6b29108b52ff03ec2ebdcee9a1a3c4c5f16fa11063125fe5f45f2ed029a7",git_blob:"2411dd3c5bd11780644ac6927cd4336aa583f95c"}));
 check("Direct import is accepted Incoming only",JSON.stringify(M.imports)===JSON.stringify(["P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming"]));
 check("Exactly three accepted dependencies",JSON.stringify(Object.keys(C.dependencies).sort())===JSON.stringify(["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero","P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming"].sort()));
 check("No accepted dependency native execution",C.dependency_compilations===0&&C.dependency_replays===0&&P.scope.old_native_processes===0);
 check("Execution scope new1 full1 stages3 closure4",P.scope.new_module_count===1&&P.scope.new_endpoint_count===1&&P.scope.new_native_processes===3&&P.scope.old_module_count===3&&P.scope.project_import_closure_count===4);
 check("Current AGENTS unchanged",sha256(X.agents)==="183423111ab034891946a3fdf7341e303a36dc88c30ecb2d1d1fd6c9e9dd1b61");
 check("Actual accepted parent",X.parent.sha==="81b85846138668efacb0ff24eab918913b8ba334"&&X.parent.tree.sha==="b944f2a1b5d19fb440cb4cbf517036ebe1fd7ea0");
 check("Root source matches reviewed source authority",identity(X.sourcePacket,P.source_authorities.packet));
 check("Historical original acceptance byte-exact",P.files["history/F288_ROOT_ACCEPTANCE.json"].content===X.acceptedBaseline);
 check("Original runtime identity retained",JSON.stringify(C.runtime)===JSON.stringify(JSON.parse(P.files["history/F288_ORIGINAL_PREPARED_CONTROL.json"].content).runtime));
 check("Source review byte bound",identity(P.files["targets/ElevenFiveFourEightSixIncoming/support_source_review.json"].content,P.source_authorities.review));
 return {schema:"p196-root-a6-candidate-binding-v1",status:"PASS_PRE_CANDIDATE_EXACT_BINDING_NO_NATIVE",controller:R.proposal,independent_review:{git_blob:git(X.review),bytes:bytes(X.review),sha256:sha256(X.review)},independent_program:{git_blob:git(X.reviewProgram),bytes:bytes(X.reviewProgram),sha256:sha256(X.reviewProgram)},scope:P.scope,payload:{count:168,tree:P.computed_payload_tree},prepared_control:P.expected_prepared_control,workflow:{path:P.workflow.path,bytes:P.workflow.bytes,sha256:P.workflow.sha256,git_blob:P.workflow.git_blob},parent:X.parent.sha,parent_tree:X.parent.tree.sha,additional_parent:X.canonical,branch:P.branch,current_agents:{bytes:bytes(X.agents),sha256:sha256(X.agents),git_blob:git(X.agents)},checks_passed:checks.length,checks,original_intake:{log:0,archive:0,owner:"Root/Serotine129"},native_status:"NOT_ACTIVATED",source_scope:"Five actual A6 profiles retain E15 and both A9 boundaries; no new public premise or unconditional recurrence."};
}