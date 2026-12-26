function verifyD4Original() {
 const H=eval(load("RootRecoveryUtilitiesSource")),k="D4Next033344Result01",m=load(k+"Master"),r=load(k+"Receipt"),plan=load("D4SourceCollector01File:freeze/next033344_split32_source_pins.json").value,inv=load(k+"TargetInventory"),input=load("Actual646Map"),bodies=load(k+"OriginalAuditBodies"),checks=[];
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),add=(check,ok)=>checks.push({check,ok:!!ok}),sha=t=>H.sha256(H.utf8(t));
 const names=plan.target_order,newset=new Set(names),prefix=load(k+"ReportPrefix")+"/original_output/history/"+m.native_run_id+"/",abs=m.native_history_root+"/"+m.native_run_id+"/",fm=new Map(r.files.map(x=>[x.path,x]));
 for(const x of r.large_original_members)fm.set(x.original_member_path,{sha256:x.original_member_sha256,bytes:x.original_member_bytes,git_blob_sha:x.original_member_git_blob_sha,large:true});
 const get=rel=>fm.get(prefix+rel);
 add("master-pass",m.status==="passed"&&m.proof_gate_status==="passed");
 add("native-run",m.native_run_id==="e8-native-depth4-partition-d4next033344split32_01-51971672558");
 add("source-freeze",m.source_commit==="8d5738747ad39002926fafd00803485521f8d42c"&&m.source_tree==="3b010ab2f4016ac7afe2404dcc474983ff579021");
 add("source-plan",m.source_plan_sha256==="d4fb0c80c4b9b75222e0524b62f8defcd2c3bab7402ecddb147209662e073615");
 add("context",m.native_context_sha256==="962a0e4cf6588b1e0c69b424d5a32d1c1918dcd8c420d3c79ca5276479968520");
 add("compiler",m.compiler_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&m.compiler_version.includes("4.19.0"));
 add("checker",m.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"&&m.checker_commit==="e11f65c651edd58d68ba260015d2bfde5102cd7f"&&m.checker_tree==="2153faeae5e2e0fd2a8bc04bde47f0c81174dc20");
 add("no-existing-proof-actions",m.existing_pairs_compilation===false&&m.existing_pairs_replay===false&&m.graph_query_invoked===false);
 add("all-original-inputs-unchanged",m.source_and_object_inputs_unchanged===true);
 add("original646-contract",m.reused_source_object_pairs===646&&m.native_input_contract.pairs===646&&m.native_input_contract.modules_sha256==="5d60b94a33f81531c879fd3e0064c3c47c2feb2ae2fe542a2ddad5143d7361d6"&&m.native_input_contract.source_plan_sha256==="6399ea4083e53d412c4637b24c0874afeb6237f0dcd262c5e324f7fbdccbdaad"&&m.native_input_contract.intake_receipt_sha256==="71728843deeea6730cc52bf78c18f64afef487a324ba2255389dd407eb267102");
 add("all646-original-record-keys",Object.keys(input).length===646&&eq(Object.keys(input).sort(),Object.keys(m.verified_import_bindings).sort()));
 for(const n of Object.keys(input))add("input-record:"+n,eq(input[n],m.verified_import_bindings[n]));
 add("160-target-order",names.length===160&&eq(names,m.completed_targets)&&eq(names,m.new_mathematical_modules_accepted)&&eq(Object.keys(m.targets),names));
 add("160-endpoints-and-480-actions",m.new_endpoint_count===160&&m.actions.length===480&&m.restoration_modules_accepted.length===0&&m.literal_data_modules_accepted.length===0);
 add("reviewed-new-source-map",eq(plan.modules,m.new_source_bindings));
 add("reviewed-inventory",eq(inv.targets,names.map(n=>plan.modules[n])));
 add("original-capture-identities",r.original_head==="26e3ced78d78e2b80fdb19c2538931e668d44d69"&&r.original_run===51971672558&&r.original_job===160687786416&&r.publisher_commit==="4b44d15f4ebb9e07e1c3311736c033f966c330ca"&&r.publisher_run===51975989522);
 add("exact-output-tree",load(k+"WholeOutputVerification").checks.every(x=>x.ok));
 add("original-body-readback",load(k+"OriginalAuditBodyVerification").files===321);
 add("original-target-serialization",load(k+"TargetSerializationChecks").length===160&&load(k+"TargetSerializationChecks").every(x=>x.exact===true));
 const manifest=load(k+"File:history/"+m.native_run_id+"/artifact_files.json").value;
 for(const [rel,hash]of Object.entries(manifest))add("manifest:"+rel,get(rel)?.sha256===hash);
 const standard=["propext","Classical.choice","Quot.sound"],accepted=[],unique=new Set();let edges=0,joins=0,children=0,facades=0;
 for(let i=0;i<names.length;i++){
  const n=names[i],t=m.targets[n],p=plan.modules[n],ep=p.endpoints[0],rel=n.replaceAll(".","/"),s=get("payload/sources/"+rel+".lean"),o=get("payload/lib/"+rel+".olean"),audit=get("AuditTarget"+i+".lean"),audittxt=bodies[audit?.git_blob_sha],wanted="import "+n+"\n#print axioms "+ep+"\n";
  add("target-pass:"+i,t.status==="passed"&&t.stage==="complete"&&t.module===n&&t.source_unchanged===true&&t.object_unchanged===true&&t.object_unchanged_after_replay===true&&t.strict_object_and_replayed_object_identical===true);
  add("new-target-not-recompiled-input:"+i,!Object.hasOwn(input,n));
  add("source-file:"+i,s?.sha256===p.sha256&&s?.bytes===p.bytes&&t.source_sha256===p.sha256&&t.source===abs+"payload/sources/"+rel+".lean");
  add("object-file:"+i,o?.sha256===t.object_sha256&&o?.bytes>0&&t.object===abs+"payload/lib/"+rel+".olean");
  add("endpoint-and-axioms:"+i,eq(t.endpoints,p.endpoints)&&p.endpoints.length===1&&eq(t.axioms,{[ep]:standard})&&eq(t.build_axioms,{[ep]:standard}));
  add("audit-source:"+i,audittxt===wanted&&sha(wanted)===t.audit_source_sha256&&audit?.sha256===t.audit_source_sha256);
  const preds=p.imports.filter(x=>newset.has(x)),predobj=Object.fromEntries(names.slice(0,i).map(x=>[x,m.targets[x].object_sha256]));
  add("ordered-predecessor-pairs:"+i,eq(names.slice(0,i),t.completed_predecessors)&&eq(predobj,t.predecessor_objects)&&preds.every(x=>names.indexOf(x)<i));
  edges+=preds.length;
  const valid="forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) "+p.range.start+" "+p.range.count;
  add("universal-public-type:"+i,p.public_parameter==="NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"&&p.expanded_public_type===valid&&p.range.depth===4);
  const c=p.range.count,start=p.range.start; add("exact-ranges:"+i,(c===32||c===128)&&start>=33344&&start+c<=37440&&(start-33344)%c===0);
  if(c===32){children++;for(let j=start;j<start+32;j++)unique.add(j);add("child-imports:"+i,preds.length===0);}
  else{facades++;joins+=3;add("facade-four-consecutive-children:"+i,preds.length===4&&preds.every((n,j)=>plan.modules[n].range.start===start+j*32&&plan.modules[n].range.count===32));}
  for(const [j,a]of [t.build,t.replay,t.endpoint_audit].entries()){
   const ar=get(a.name+".json"),lr=get(a.name+".log"),txt=bodies[lr?.git_blob_sha];
   add("action-record:"+i+":"+j,eq(m.actions[3*i+j],a)&&ar?.sha256===sha(JSON.stringify(a,null,2)+"\n"));
   add("action-success-limits:"+i+":"+j,a.status==="passed"&&a.exit_code===0&&a.wall_timeout===false&&a.cpu_limit_seconds===1200&&a.wall_limit_seconds===1210&&a.address_space_limit_bytes===8589934592&&eq(a.cpu_affinity,[0])&&a.LEAN_NUM_THREADS==="1"&&a.cwd===abs+"payload/sources"&&a.LEAN_PATH===abs+"payload/lib");
   add("action-original-log:"+i+":"+j,typeof txt==="string"&&lr?.sha256===a.log_sha256&&sha(txt)===a.log_sha256);
   if(j===1)add("empty-checker-output:"+i,txt==="");
   else{const match=typeof txt==="string"?txt.match(/^'([^']+)' depends on axioms: \[([\s\S]*?)\]\s*$/):null;add("only-standard-axioms-in-original-log:"+i+":"+j,match?.[1]===ep&&eq(match?.[2].split(",").map(x=>x.trim()),standard));}
  }
  const bin="/home/runner/work/_temp/e8-hosted-d4-next033344-split32-01/runtime/";
  add("strict-build-command:"+i,eq(t.build.command,[bin+"lean-4.19.0-linux/bin/lean","-j1","-DwarningAsError=true","-o",t.object,t.source]));
  add("same-object-checker-command:"+i,eq(t.replay.command,[bin+"bin/lean4checker",n]));
  add("endpoint-audit-command:"+i,eq(t.endpoint_audit.command,[bin+"lean-4.19.0-linux/bin/lean","-j1","-DwarningAsError=true",abs+"AuditTarget"+i+".lean"]));
  accepted.push({module:n,endpoint:ep,source_sha256:t.source_sha256,object_sha256:t.object_sha256,range:[start,start+c]});
 }
 add("exact-child-facade-cover",children===128&&facades===32&&edges===128&&joins===96&&unique.size===4096&&Math.min(...unique)===33344&&Math.max(...unique)===37439);
 const gw=load(k+"File:evidence/gate_wrapper.json").value,pk=load(k+"File:result_packet/PACKER_RECEIPT.json").value,transport=load(k+"File:result_packet/transport_artifact.json").value,restore=load(k+"File:evidence/restore.json").value;
 add("outer-gate-original-master",gw.status==="GATE_PASSED"&&gw.exit_code===0&&!gw.outer_wall_timeout&&gw.master_sha256===load(k+"MasterOriginalPin").sha256&&gw.native_context_sha256===m.native_context_sha256&&eq(gw.completed_targets,names));
 add("restoration-no-proof",restore.status==="EXACT_RUNTIME_SOURCE_AND_PARENT_RESTORED"&&restore.proof_actions===0&&restore.compiler_invocations===0&&restore.checker_invocations===0&&restore.original_receipts_rewritten===false);
 add("transport-not-intake",pk.status==="TRANSPORT_PREPARED_PENDING_INTAKE"&&pk.proofs_executed===0&&pk.compilers_executed===0&&pk.checkers_executed===0&&pk.intakes_executed===0&&pk.original_gate_manifest_unchanged===true);
 add("transport-original-boundary",transport.execution_sha256===load(k+"MasterOriginalPin").sha256&&transport.source_plan_sha256===m.source_plan_sha256&&transport.baseline_pair_count===646&&transport.accepted_pair_count===806&&eq(transport.accepted_target_order,names));
 const failed=checks.filter(x=>!x.ok),report={schema:"e8-original-d4-native160-root-verification-v1",status:failed.length?"FAILED":"ALL_ORIGINAL_NATIVE160_CHECKS_PASSED",checks,failed:failed.length,accepted_targets:accepted,children,facades,ordered_predecessor_edges:edges,typed_joins:joins,new_unique_indices:unique.size,source_interval:[33344,37440],new_root_compilation_or_replay:0};
 store(k+"Verification",report);return{status:report.status,checks:checks.length,failed:failed.slice(0,20),failedCount:failed.length,targets:accepted.length,children,facades,edges,joins,indices:unique.size};
}
