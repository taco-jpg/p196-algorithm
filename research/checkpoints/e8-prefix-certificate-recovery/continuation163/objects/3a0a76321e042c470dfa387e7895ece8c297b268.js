function VerifyLeading716Actual(I,H,G){
 const C=[],ck=(name,pass)=>C.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const e=I.execution,t=I.target,s=I.summary,p=I.plan,m=I.inputMap,q=I.required,files=I.publication.files,by=new Map(files.map(x=>[x.path,x]));
 const module="P196.NeutralNineCap.EightBulkSevenSixteenSecondCover",prefix="reports/research/EightSevenSixteenCrop623Native02/52254485802/original_output/history/e8-native-fixed-crop623-seven_sixteen02-52254485802/";
 ck("actual native pass",e.status==="passed"&&e.proof_gate_status==="passed"&&e.execution_mode==="native"&&s.status==="passed"&&s.proof_gate_status==="passed");
 ck("one exact new module",eq(e.completed_targets,[module])&&eq(e.new_mathematical_modules_accepted,[module])&&eq(p.target_order,[module])&&Object.keys(e.targets).length===1);
 ck("two audited endpoints",e.new_endpoint_count===2&&eq(t.endpoints,I.scope.public_types.map(x=>x.name)));
 ck("actual target complete",t.status==="passed"&&t.stage==="complete"&&t.source_unchanged&&t.object_unchanged&&t.object_unchanged_after_replay&&t.strict_object_and_replayed_object_identical);
 ck("actual command receipts full equality",eq(t.build,I.strict)&&eq(t.replay,I.replay)&&eq(t.endpoint_audit,I.audit));
 for(const [name,a]of[["strict",I.strict],["replay",I.replay],["audit",I.audit]]){ck(name+" exit",a.exit_code===0&&a.status==="passed"&&!a.wall_timeout);ck(name+" one CPU",eq(a.cpu_affinity,[0])&&a.LEAN_NUM_THREADS==="1");ck(name+" exact common import root",a.LEAN_PATH===I.strict.LEAN_PATH);}
 ck("strict compilation",I.strict.command.includes("-DwarningAsError=true")&&I.strict.command.includes("-j1")&&I.strict.command.includes("-o")&&I.strict.command.includes(t.source)&&I.strict.command.includes(t.object));
 ck("official replay target",I.replay.command[0].endsWith("/bin/lean4checker")&&I.replay.command[1]===module);
 ck("full exact toolchain",e.compiler_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&e.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"&&e.compiler_version.startsWith("Lean (version 4.19.0,"));
 ck("same admitted LOCAL source tuple",e.source_commit==="3ae25b3d1f9c5745d065c2e8a12b41d10f86dc93"&&e.source_tree==="5a1640419049d674cfc4d9d01dc7b4b6dc8ecf1a"&&e.source_plan_sha256===I.planPin.sha256);
 ck("623 full accepted records",Object.keys(m).length===623&&eq(e.verified_import_bindings,m)&&e.reused_source_object_pairs===623);
 ck("no old proof replay",!e.existing_pairs_compilation&&!e.existing_pairs_replay&&e.source_and_object_inputs_unchanged);
 ck("single input digest",e.native_input_contract.modules_sha256===I.inputMapPin.sha256&&e.native_input_contract.intake_receipt_sha256===I.scope.accepted_input.receipt.sha256&&e.native_input_contract.source_plan_sha256===I.scope.accepted_input.plan.sha256&&e.native_input_contract.pairs===623);
 for(const [n,r]of Object.entries(q.records))ck("full current dependency "+n,eq(m[n],r));
 ck("101 current dependencies",q.count===101&&Object.keys(q.records).length===101);
 for(const [n,r]of Object.entries(m))for(const k of ["source","object"]){const f=by.get(prefix+"payload/"+r[k]);ck("actual reused "+k+" "+n,f?.sha256===r[k+"_sha256"]);}
 for(const [rel,digest]of Object.entries(I.artifactFiles)){const f=by.get(prefix+rel);ck("complete gate member "+rel,f?.sha256===digest);}

 const src=by.get(prefix+"payload/sources/P196/NeutralNineCap/EightBulkSevenSixteenSecondCover.lean"),obj=by.get(prefix+"payload/lib/P196/NeutralNineCap/EightBulkSevenSixteenSecondCover.olean");
 ck("exact reviewed source",eq(G.textPin(I.source),I.scope.source)&&src?.git_blob_sha===I.scope.source.git_blob&&src.sha256===t.source_sha256&&src.bytes===16552&&eq(e.new_source_bindings[module],p.modules[module]));
 ck("exact compiled object",obj?.git_blob_sha==="a863b91b5ec96c1f41385b80b9862db4980cf830"&&obj.bytes===1581072&&obj.sha256===t.object_sha256&&t.object_sha256===s.targets[0].object_sha256);
 for(const x of I.scope.public_types)ck("exact full public theorem "+x.name,I.source.includes(x.header)&&eq(G.textPin(x.header),x.pin));
 ck("import-only audit",I.auditSource==="import "+module+"\n"+t.endpoints.map(n=>"#print axioms "+n+"\n").join(""));
 ck("audit text bindings",H.sha256(I.auditSource)===t.audit_source_sha256&&H.sha256(I.auditLog)===I.audit.log_sha256&&I.strict.log_sha256===I.audit.log_sha256);
 const allowed=["propext","Classical.choice","Quot.sound"];const parsed={};const re=/'([^']+)' depends on axioms: \[([^\]]*)\]/g;let z;while((z=re.exec(I.auditLog)))parsed[z[1]]=z[2].split(",").map(x=>x.trim()).filter(Boolean);
 ck("complete imported axiom sets",eq(parsed,t.axioms)&&eq(t.axioms,t.build_axioms)&&eq(t.axioms,s.targets[0].axioms)&&Object.keys(parsed).length===2&&Object.values(parsed).every(a=>a.every(x=>allowed.includes(x))));
 ck("empty official checker log",I.replay.log_sha256==="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
 ck("source frozen context",eq(e.native_context,I.context)&&e.native_context_sha256===I.contextPin.sha256&&e.native_run_id==="e8-native-fixed-crop623-seven_sixteen02-52254485802");
 ck("actual packer evidence linkage",I.packer.original_master_status==="passed"&&I.packer.expected_execution_sha256===I.executionPin.sha256&&I.packer.expected_gate_manifest_sha256===I.artifactFilesPin.sha256&&eq(I.packer.reported_passed_target_order,[module])&&I.packer.original_gate_manifest_unchanged);
 ck("no successor map or global conjecture claim",e.p196_status==="UNDECIDED"&&!e.graph_query_invoked&&!e.normalization_export_invoked);
 const nm=I.nativeManifest,tr=I.transport,np=I.packer.native_source_packet;
 ck("actual native manifest exact tuple",nm.source_commit===e.source_commit&&nm.source_tree===e.source_tree&&nm.base_commit===I.context.source_bundle_base_commit&&nm.bundle.sha256===I.context.source_bundle_sha256);
 ck("actual manifest packet linkage",I.nativeManifestPin.sha256===np.manifest_sha256&&I.nativeManifestPin.bytes===np.manifest_bytes&&nm.bundle.sha256===np.bundle_sha256&&nm.bundle.bytes===np.bundle_bytes);
 ck("complete result transport exact inputs",tr.source_commit===e.source_commit&&tr.source_tree===e.source_tree&&tr.execution_sha256===I.executionPin.sha256&&tr.source_plan_sha256===I.planPin.sha256&&tr.native_context_sha256===I.contextPin.sha256&&tr.baseline_modules_sha256===I.inputMapPin.sha256&&tr.baseline_pair_count===623&&tr.accepted_pair_count===624);
 ck("result transport exact target",eq(tr.accepted_target_order,[module])&&tr.accepted_targets[module].source_sha256===t.source_sha256&&tr.accepted_targets[module].object_sha256===t.object_sha256&&tr.accepted_targets[module].receipt_sha256===I.targetPin.sha256);
 ck("result transport full gate",tr.gate_manifest_sha256===I.artifactFilesPin.sha256&&tr.gate_manifest_entries===Object.keys(I.artifactFiles).length&&eq(tr.native_source_packet,np));
 const nativeZip=files.find(x=>x.path.endsWith("/original_output/result_packet/native_result.zip"));
 ck("saved native ZIP identity metadata",nativeZip?.sha256===tr.sha256&&nativeZip.bytes===tr.bytes&&eq(I.packer.outer_zip,{bytes:tr.bytes,sha256:tr.sha256}));
 ck("original upload identity",I.upload.ACTUAL_ARTIFACT_ID==="18033143397"&&I.upload.ACTUAL_ARTIFACT_DIGEST==="dea2be52bde431937b77d7cf5d2d242ad8b410f711c71eda359ffdee24f29dd1"&&I.upload.GATE_OUTCOME==="success"&&I.upload.PACKAGE_OUTCOME==="success"&&I.upload.ARCHIVE_OUTCOME==="success");
 ck("source no proof placeholders or custom axioms",!/\b(?:sorry|admit|sorryAx)\b/.test(I.source)&&!/^\s*(?:axiom|constant)\s/m.test(I.source));
 return{schema:"p196.e8.leading716-native02-actual-semantic-checks.v1",status:C.every(x=>x.pass)?"PASS":"FAIL",checks:C,count:C.length,failures:C.filter(x=>!x.pass),source:I.scope.source,object:obj,public_types:I.scope.public_types,axioms:parsed,existing_pairs_reused:623,new_kernel_modules:1,new_endpoints:2,new_accepted_maps:0,compiler_repetitions:0,original_reacquisitions:0,P196_status:"UNDECIDED"};
}
