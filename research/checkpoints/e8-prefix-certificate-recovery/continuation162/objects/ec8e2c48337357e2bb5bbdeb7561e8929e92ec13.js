function VerifyFifthActual(I,H,G){
 const C=[],ck=(name,pass)=>C.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const e=I.execution,t=I.target,s=I.summary,p=I.plan,m=I.inputMap,q=I.required,files=I.publication.files,by=new Map(files.map(x=>[x.path,x]));
 const module="P196.NeutralNineCap.EightBulkPhaseNineFifthPredecessorBound",prefix="reports/research/EightPhaseNineFifthCarry624Native03/52250327590/original_output/history/e8-native-fixed-carry624-phase_nine_fifth-52250327590/";
 ck("actual native pass",e.status==="passed"&&e.proof_gate_status==="passed"&&e.execution_mode==="native"&&s.status==="passed"&&s.proof_gate_status==="passed");
 ck("one exact new module",eq(e.completed_targets,[module])&&eq(e.new_mathematical_modules_accepted,[module])&&eq(p.target_order,[module])&&Object.keys(e.targets).length===1);
 ck("two audited endpoints",e.new_endpoint_count===2&&eq(t.endpoints,I.scope.public_types.map(x=>x.name)));
 ck("actual target complete",t.status==="passed"&&t.stage==="complete"&&t.source_unchanged&&t.object_unchanged&&t.object_unchanged_after_replay&&t.strict_object_and_replayed_object_identical);
 ck("actual command receipts full equality",eq(t.build,I.strict)&&eq(t.replay,I.replay)&&eq(t.endpoint_audit,I.audit));
 for(const [name,a]of[["strict",I.strict],["replay",I.replay],["audit",I.audit]]){ck(name+" exit",a.exit_code===0&&a.status==="passed"&&!a.wall_timeout);ck(name+" one CPU",eq(a.cpu_affinity,[0])&&a.LEAN_NUM_THREADS==="1");ck(name+" exact common import root",a.LEAN_PATH===I.strict.LEAN_PATH);}
 ck("strict compilation",I.strict.command.includes("-DwarningAsError=true")&&I.strict.command.includes("-j1")&&I.strict.command.includes("-o")&&I.strict.command.includes(t.source)&&I.strict.command.includes(t.object));
 ck("official replay target",I.replay.command[0].endsWith("/bin/lean4checker")&&I.replay.command[1]===module);
 ck("full exact toolchain",e.compiler_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&e.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"&&e.compiler_version.startsWith("Lean (version 4.19.0,"));
 ck("same admitted LOCAL source tuple",e.source_commit==="6428242b7134ae9138d8f7e5ab6cb1695b6a089f"&&e.source_tree==="2a68427d7d7c4fd7e8ea9ee1252f2f146d39e1bf"&&e.source_plan_sha256===I.planPin.sha256);
 ck("624 full accepted records",Object.keys(m).length===624&&eq(e.verified_import_bindings,m)&&e.reused_source_object_pairs===624);
 ck("no old proof replay",!e.existing_pairs_compilation&&!e.existing_pairs_replay&&e.source_and_object_inputs_unchanged);
 ck("single input digest",e.native_input_contract.modules_sha256===I.inputMapPin.sha256&&e.native_input_contract.intake_receipt_sha256===I.scope.accepted_input.receipt.sha256&&e.native_input_contract.source_plan_sha256===I.scope.accepted_input.plan.sha256&&e.native_input_contract.pairs===624);
 for(const [n,r]of Object.entries(q.records))ck("full current dependency "+n,eq(m[n],r));
 ck("104 current dependencies",q.count===104&&Object.keys(q.records).length===104);
 for(const [n,r]of Object.entries(m))for(const k of ["source","object"]){const f=by.get(prefix+"payload/"+r[k]);ck("actual reused "+k+" "+n,f?.sha256===r[k+"_sha256"]);}
 for(const [rel,digest]of Object.entries(I.artifactFiles)){const f=by.get(prefix+rel);ck("complete gate member "+rel,f?.sha256===digest);}

 const src=by.get(prefix+"payload/sources/P196/NeutralNineCap/EightBulkPhaseNineFifthPredecessorBound.lean"),obj=by.get(prefix+"payload/lib/P196/NeutralNineCap/EightBulkPhaseNineFifthPredecessorBound.olean");
 ck("exact reviewed source",eq(G.textPin(I.source),I.scope.source)&&src?.git_blob_sha===I.scope.source.git_blob&&src.sha256===t.source_sha256&&src.bytes===18114&&eq(e.new_source_bindings[module],p.modules[module]));
 ck("exact compiled object",obj?.git_blob_sha==="0fbdee4b5211ef3d483b98aa80cf48d337bbe67b"&&obj.bytes===1985968&&obj.sha256===t.object_sha256&&t.object_sha256===s.targets[0].object_sha256);
 for(const x of I.scope.public_types)ck("exact full public theorem "+x.name,I.source.includes(x.header)&&eq(G.textPin(x.header),x.pin));
 ck("import-only audit",I.auditSource==="import "+module+"\n"+t.endpoints.map(n=>"#print axioms "+n+"\n").join(""));
 ck("audit text bindings",H.sha256(I.auditSource)===t.audit_source_sha256&&H.sha256(I.auditLog)===I.audit.log_sha256&&I.strict.log_sha256===I.audit.log_sha256);
 const allowed=["propext","Classical.choice","Quot.sound"];const parsed={};const re=/'([^']+)' depends on axioms: \[([^\]]*)\]/g;let z;while((z=re.exec(I.auditLog)))parsed[z[1]]=z[2].split(",").map(x=>x.trim()).filter(Boolean);
 ck("complete imported axiom sets",eq(parsed,t.axioms)&&eq(t.axioms,t.build_axioms)&&eq(t.axioms,s.targets[0].axioms)&&Object.keys(parsed).length===2&&Object.values(parsed).every(a=>a.every(x=>allowed.includes(x))));
 ck("empty official checker log",I.replay.log_sha256==="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
 ck("source frozen context",eq(e.native_context,I.context)&&e.native_context_sha256===I.contextPin.sha256&&e.native_run_id==="e8-native-fixed-carry624-phase_nine_fifth-52250327590");
 ck("actual packer evidence linkage",I.packer.original_master_status==="passed"&&I.packer.expected_execution_sha256===I.executionPin.sha256&&I.packer.expected_gate_manifest_sha256===I.artifactFilesPin.sha256&&eq(I.packer.reported_passed_target_order,[module])&&I.packer.original_gate_manifest_unchanged);
 ck("no successor map or global conjecture claim",e.p196_status==="UNDECIDED"&&!e.graph_query_invoked&&!e.normalization_export_invoked);
 return{schema:"p196.e8.fifth-native03-actual-semantic-checks.v1",status:C.every(x=>x.pass)?"PASS":"FAIL",checks:C,count:C.length,failures:C.filter(x=>!x.pass),source:I.scope.source,object:obj,public_types:I.scope.public_types,axioms:parsed,existing_pairs_reused:624,new_kernel_modules:1,new_endpoints:2,new_accepted_maps:0,compiler_repetitions:0,original_reacquisitions:0,P196_status:"UNDECIDED"};
}
