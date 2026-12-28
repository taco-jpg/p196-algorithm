function(X,H,G){
 const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));const ck=(name,v)=>{checks.push({name,pass:!!v});if(!v)throw Error(name);};
 const M="P196.NeutralNineCap.EightBulkPostSevenPrefixRestrictions",F="P196.NeutralNineCap.EightBulkFifteenPrefixExclusion",ep=["NeutralNineCap.EightBulkPostSevenPrefixRestrictions.returning_phase_eight_seven_seventeen_eighteen_pair_impossible","NeutralNineCap.EightBulkPostSevenPrefixRestrictions.returning_phase_eight_fifteen_prefix_late_profile"];
 const e=X.execution,t=X.target,p=X.plan,r=X.original,c=X.custody,a=X.source_admission,f=X.foundation,m=X.accepted_map,q=X.required;
 ck("original producer identity",r.original_run===52227803616&&r.original_job===161508380143&&r.original_attempt===1&&r.original_head==="4e60d45ef106be431875f70061acceff8db9ffb6");
 ck("first collector completed exact preservation",r.status==="IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF"&&r.publisher_commit==="2bace34ff9e19010df4d53f8542f3eb99c113356"&&r.publisher_source_sha256==="25575604487a66fc34f55c27958cf88e9403203d0578f52fedf8f432a9ffb364");
 ck("collector did not prove or admit",r.proof_calls===0&&r.intake_calls===0&&r.ref_writes===0&&r.commit_writes===0);
 ck("complete original graft custody",c.status==="COMPLETE_EXACT_GRAFT_VERIFIED"&&c.original_tree===r.output_tree&&c.original_files===1961&&c.all_full_file_metadata_equal&&c.all_tree_hashes_equal&&c.preserved_regular_zip_members===c.complete_regular_zip_members);
 ck("failed master permits only actual passed prefix",e.status==="failed"&&eq(e.completed_targets,[M])&&e.targets[F].status==="failed"&&eq(e.targets[M],t));
 ck("original two-target order retained",eq(p.target_order,[M,F])&&eq(a.target_order,[M,F]));
 ck("source plan actual exact",G.textPin(X.plan_text).sha256===e.source_plan_sha256&&e.source_plan_sha256===a.source_plan.sha256);
 ck("actual source commit and tree exact",e.source_commit===a.actual_freeze.source_commit&&e.source_tree===a.actual_freeze.source_tree);
 ck("native context exact",G.textPin(X.context_text).sha256===e.native_context_sha256&&eq(X.context,e.native_context)&&X.context.source_bundle_sha256===a.actual_freeze.bundle.sha256);
 ck("pinned Lean4.19 compiler",e.compiler_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&e.compiler_version.startsWith("Lean (version 4.19.0,"));
 ck("pinned independent checker",e.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
 ck("source exact previously reviewed",G.textPin(X.source_text).sha256===t.source_sha256&&t.source_sha256===p.modules[M].sha256&&eq(X.genuine.sources.find(x=>x.module===M).source,G.textPin(X.source_text)));
 ck("exact endpoints",t.module===M&&eq(t.endpoints,ep)&&eq(p.modules[M].endpoints,ep));
 ck("target fully passed",t.status==="passed"&&t.stage==="complete"&&t.source_unchanged&&t.object_unchanged&&t.object_unchanged_after_replay&&t.strict_object_and_replayed_object_identical);
 for(const [label,obj,receipt,log]of [["strict",t.build,X.strict,X.strict_log],["replay",t.replay,X.replay,X.replay_log],["audit",t.endpoint_audit,X.audit,X.audit_log]]){
  ck(label+" separate receipt exact",eq(obj,receipt));ck(label+" passed without timeout",obj.status==="passed"&&obj.exit_code===0&&obj.wall_timeout===false);ck(label+" complete exact log",G.textPin(log).sha256===obj.log_sha256);ck(label+" same library",obj.LEAN_PATH===t.build.LEAN_PATH&&obj.cwd===t.build.cwd);
 }
 ck("strict warnings are errors",t.build.command.includes("-DwarningAsError=true")&&t.build.command.includes(t.object)&&t.build.command.includes(t.source));
 ck("independent checker imported exact module",t.replay.command.length===2&&t.replay.command[0].endsWith("/bin/lean4checker")&&t.replay.command[1]===M);
 const expectedAudit="import "+M+"\n"+ep.map(n=>"#print axioms "+n).join("\n")+"\n";ck("audit imports only exact verified module",X.audit_source===expectedAudit&&G.textPin(X.audit_source).sha256===t.audit_source_sha256);
 const standard=new Set(["propext","Classical.choice","Quot.sound"]);for(const n of ep){ck("standard kernel axioms only "+n,Array.isArray(t.axioms[n])&&t.axioms[n].every(x=>standard.has(x))&&eq(t.axioms[n],t.build_axioms[n]));const re=new RegExp("'"+n.replace(/[.*+?^${}()|[\]\\]/g,"\\$&")+"' depends on axioms: \\[([^\\]]*)\\]");const hit=X.audit_log.match(re);ck("complete printed axiom match "+n,!!hit&&eq(hit[1].split(",").map(x=>x.trim()).filter(Boolean),t.axioms[n]));}
 ck("no sorry axiom in accepted logs",!/\bsorryAx\b/.test(X.strict_log+X.audit_log+X.replay_log));
 const hs=X.genuine.exact_public_types.filter(x=>x.module===M);ck("exact two public types",hs.length===2&&hs.every(x=>X.source_text.includes(x.header+" := by")&&G.textPin(x.header).sha256===x.header_pin.sha256));
 ck("same positive-return premises retained",hs.every(x=>x.header.includes("(hk : 0<k)")&&x.header.includes("ReturningRightCaps (304*k) R")&&x.header.includes("(hw : 4≤(R 0).length)")&&x.header.includes("(hc : cell (fullRow k R 8) 10=18)")&&x.header.includes("(hd : cell (fullRow k R 8) 11=18)")));
 ck("actual Foundation624 contract exact",eq(e.native_input_contract,{intake_receipt_sha256:f.actual.receipt.sha256,modules_sha256:f.actual.map.sha256,pairs:624,source_plan_sha256:f.actual.plan.sha256}));
 ck("all624 accepted records exactly preserved",Object.keys(m).length===624&&eq(e.verified_import_bindings,m)&&e.reused_source_object_pairs===624);
 ck("accepted proofs not recompiled or replayed",e.existing_pairs_compilation===false&&e.existing_pairs_replay===false);
 const hp=c.graft_path+"/original_output/history/"+e.native_run_id+"/",files=new Map(r.files.map(x=>[x.path,x]));
 for(const [mod,record]of Object.entries(m)){for(const k of ["source","object"]){const path=hp+"payload/"+record[k],z=files.get(path);ck("original accepted "+k+" bytes "+mod,!!z&&z.sha256===record[k+"_sha256"]);}}
 ck("required102 exact count",q.record_count===102&&Object.keys(q.records).length===102);for(const [mod,record]of Object.entries(q.records))ck("exact required prerequisite "+mod,eq(record,m[mod]));
 const ob=files.get(hp+"payload/lib/"+M.replaceAll(".","/")+".olean"),so=files.get(hp+"payload/sources/"+M.replaceAll(".","/")+".lean");ck("actual source object bound to original bytes",!!ob&&!!so&&ob.sha256===t.object_sha256&&so.sha256===t.source_sha256&&so.git_blob_sha===G.textPin(X.source_text).git_blob);
 ck("artifact file manifest matches source object",X.artifact_files["payload/lib/"+M.replaceAll(".","/")+".olean"]===ob.sha256&&X.artifact_files["payload/sources/"+M.replaceAll(".","/")+".lean"]===so.sha256);
 ck("failed Late has no accepted object",!files.has(hp+"payload/lib/"+F.replaceAll(".","/")+".olean"));
 return{schema:"p196.postseven-passed-prefix-native-verification.v1",status:"PASS_ONE_MODULE_TWO_ENDPOINTS",checks,check_count:checks.length,failed:0,module:M,endpoints:ep,source:G.textPin(X.source_text),object:{git_blob:ob.git_blob_sha,sha256:ob.sha256,bytes:ob.bytes,path:ob.path},exact_public_types:hs,standard_axioms:t.axioms,strict_seconds:t.build.seconds,replay_seconds:t.replay.seconds,audit_seconds:t.endpoint_audit.seconds,accepted_inputs:624,required_records:102,new_accepted_modules:1,new_accepted_endpoints:2,failed_Late_excluded:true,new_derived_input_map:null,P196_status:"UNDECIDED",original_reacquisitions:0,new_compiler_calls:0,new_checker_calls:0,opaque_body_reads:0};
}
