function verifyOneColumn24SavedReview(files,H) {
 const rows=[];const check=(name,pass,actual=null)=>rows.push({name,pass:!!pass,actual});
 const need=p=>{if(typeof files[p]!=="string")throw Error("Missing complete text: "+p);return files[p];},J=p=>JSON.parse(need(p)),eq=(a,b)=>H.canon(a)===H.canon(b);
 const recipe=J("INPUT_RECIPE.json");
 for(const r of recipe.inputs){const a=H.fingerprint(need(r.path));for(const k of ["bytes","sha256","git_blob_sha1","mode"])check("whole-input:"+r.path+":"+k,a[k]===r[k],a[k]);}
 const S=need("candidate/SeventeenOneColumn24Scalar.lean"),A=need("candidate/SeventeenOneColumn24ScalarAudit.lean"),F=need("candidate/failed_attempt1/SeventeenOneColumn24Scalar.lean");
 const R=J("candidate/LEAN_VERIFICATION.json"),P=J("candidate/failed_replay_environment/LEAN_VERIFICATION.json"),PF=J("candidate/failed_attempt1/LEAN_VERIFICATION.json"),scope=J("candidate/RESULT_AND_SCOPE.json"),D=J("PROOF_DELTA.json"),B=J("SAVED_OBJECT_DATA.json"),G=J("CANDIDATE_GIT_BINDINGS.json"),C=J("CARRIER_GIT_READBACK.json");
 function decl(t,n){const m=new RegExp("^(?:private )?theorem "+n+"\\b","m").exec(t);if(!m)throw Error(n);const a=t.slice(m.index),e=/\n(?:(?:private )?theorem |#print axioms|end )/.exec(a);return a.slice(0,e?e.index:a.length).trimEnd();}
 const names=["one_future24_filter","one_correlated24_rows","one_low25_ports"],types={};
 const examples=[...A.matchAll(/^example([\s\S]*?) :=\n/gm)].map(x=>x[1]);
 check("three-public-two-private",S.match(/^theorem /gm).length===3&&S.match(/^private theorem /gm).length===2);
 check("three-literal-audits",examples.length===3);
 for(let i=0;i<names.length;i++){const n=names[i],d=decl(S,n),old=decl(F,n),type=d.slice(d.indexOf("\n"),d.indexOf(" := by"));types[n]=type;check("complete-literal-type:"+n,type===examples[i]);check("original-header-unchanged:"+n,d.slice(0,d.indexOf(" := by"))===old.slice(0,old.indexOf(" := by")));check("exact-literal-application:"+n,A.includes("\n  "+n+" "));}
 for(const n of ["bit_cases","predecessor_cases",...names.slice(0,2)])check("unchanged-whole-declaration:"+n,decl(S,n)===decl(F,n));
 check("unique-source-delta-preimage",F.split(D.before).length===2);
 check("unique-source-delta-image",S.split(D.after).length===2);
 check("complete-forward-source-inverse",F.replace(D.before,D.after)===S&&S.replace(D.after,D.before)===F);
 check("audit-byte-unchanged",A===need("candidate/failed_attempt1/SeventeenOneColumn24ScalarAudit.lean"));
 check("same-standard-options",["autoImplicit false","Elab.async false","maxRecDepth 1024","maxHeartbeats 8000000"].every(x=>S.includes("set_option "+x)));
 check("sole-Foundation-import",eq(S.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]));
 check("audit-imports-compiled-module",A.startsWith("import SeventeenOneColumn24Scalar\n"));
 check("no-source-proof-escape",!/\b(sorry|admit|axiom|unsafe|native_decide|run_tac|sorryAx)\b/.test(S.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
 check("source-binding",eq(H.fingerprint(S),R.source));
 check("audit-binding",eq(H.fingerprint(A),R.audit));
 check("current-pass",R.status==="PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT");
 check("exact-three-stage-order",eq(R.stages.map(x=>x.stage),["compile","official_replay","imported_audit"]));
 check("no-pool-or-full-consumer-claim",R.full_project_endpoint_compiled===false&&R.accepted_global_pool_change===0&&R.P196==="UNDECIDED"&&scope.global_pool_change===0);
 const limits={memory_bytes:8589934592,cpu_seconds:60,wall_seconds:60,cpus:1,stack_bytes:67108864};
 check("exact-declared-resource-bounds",eq(R.limits,limits));
 const rt="/workspace/scratch/p196-manager365-native-recovery/runtime36",flags=["-j1","-s65536","-DElab.async=false","-DwarningAsError=true","-DautoImplicit=false"];
 const commands=[[rt+"/lean4/bin/lean",...flags,"-o","SeventeenOneColumn24Scalar.olean","SeventeenOneColumn24Scalar.lean"],[rt+"/checker/.lake/build/bin/lean4checker","SeventeenOneColumn24Scalar"],[rt+"/lean4/bin/lean",...flags,"SeventeenOneColumn24ScalarAudit.lean"]];
 for(let i=0;i<3;i++){const x=R.stages[i];check("saved-stage-pass:"+x.stage,x.returncode===0&&!x.timed_out);check("saved-stage-command:"+x.stage,eq(x.command,commands[i]));check("saved-stage-object:"+x.stage,eq(x.object,R.object));check("saved-stage-log:"+x.stage,H.fingerprint(need("candidate/"+x.log)).sha256===x.log_sha256);check("saved-stage-time:"+x.stage,x.seconds>0&&x.seconds<60);check("saved-stage-Foundation:"+x.stage,x.foundation_sha256_after==="a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4");}
 const logs=names.map(n=>"'P196.Research.SeventeenOneColumn24."+n+"'");
 for(const p of ["compile.log","imported_audit.log"]){const t=need("candidate/"+p),lines=t.trimEnd().split("\n");check("exact-three-axiom-lines:"+p,lines.length===3&&lines.every((x,i)=>x.startsWith(logs[i]+" depends on axioms: [")&&x.endsWith("]")));check("standard-axioms-only:"+p,lines.every(x=>x.slice(x.indexOf("[")+1,-1).split(", ").every(y=>["propext","Classical.choice","Quot.sound"].includes(y)))&&!t.includes("sorryAx"));}
 check("current-replay-log-empty",need("candidate/official_replay_path_fixed.log")==="");
 check("retained-failed-replay-log",need("candidate/official_replay.log")==="uncaught exception: process 'lean' exited with code 255\n"&&need("candidate/failed_replay_environment/official_replay.log")===need("candidate/official_replay.log"));
 check("original-compile-receipt-retained",eq(R.stages[0],P.stages[0]));
 check("failed-replay-receipt-retained",eq(R.failed_prior_replay,P.stages[1])&&P.stages[1].returncode===1);
 check("same-object-across-recovery",eq(P.object,R.object)&&eq(P.stages[0].object,R.object)&&eq(P.stages[1].object,R.object));
 check("same-source-audit-across-recovery",eq(P.source,R.source)&&eq(P.audit,R.audit));
 check("PATH-only-recovery-flags",R.environment_repair.source_changed===false&&R.environment_repair.compile_repeated===false&&R.environment_repair.PATH_prefix===rt+"/lean4/bin");
 const resume=need("candidate/resume_replay_and_audit.py"),runner=need("candidate/verify_three_stages.py");
 check("recovery-has-no-compile-command",resume.includes("commands=[('official_replay'")&&!resume.includes("('compile',"));
 check("recovery-pins-existing-object",resume.includes("assert binding(obj)==prior['object']"));
 check("recovery-pins-source-audit",resume.includes("assert binding(root/(module+'.lean'))==prior['source'] and binding(root/(module+'Audit.lean'))==prior['audit']"));
 check("recovery-prefixes-pinned-compiler",resume.includes("env['PATH'] = str(runtime/'lean4/bin') + os.pathsep + env.get('PATH','')"));
 check("fresh-output-log-guards",runner.includes("assert not obj.exists()")&&runner.includes("path.open('xb')")&&resume.includes("assert not path.exists()")&&resume.includes("path.open('xb')"));
 for(const [label,t]of [["original",runner],["recovery",resume]]){check("affinity-and-memory-guards:"+label,t.includes("os.sched_setaffinity(0,{cpu})")&&t.includes("resource.RLIMIT_AS"));check("CPU-stack-wall-guards:"+label,t.includes("resource.RLIMIT_CPU,(60,60)")&&t.includes("resource.RLIMIT_STACK")&&t.includes("process.wait(timeout=60)"));check("kill-process-group-on-timeout:"+label,t.includes("os.killpg(process.pid,signal.SIGKILL)"));check("exact-Foundation-guard:"+label,t.includes("a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4"));}
 check("original-failed-compile",PF.status==="FAILED"&&PF.stages.length===1&&PF.stages[0].returncode===1&&!PF.stages[0].timed_out&&!PF.object);
 check("failed-source-and-log-bindings",eq(H.fingerprint(F),PF.source)&&H.fingerprint(need("candidate/failed_attempt1/compile.log")).sha256===PF.stages[0].log_sha256);
 check("failed-proof-diagnostic-retained",need("candidate/failed_attempt1/compile.log").includes("one_low25_ports' depends on axioms: [sorryAx]"));
 check("failed-object-not-accepted",scope.failed_attempts[0].accepted_object===false);
 check("exact-five-process-history",scope.native_processes===5&&scope.failed_attempts.length===2&&eq(scope.successful_stages,R.stages));
 const total=PF.stages[0].seconds+P.stages[1].seconds+R.stages.reduce((a,x)=>a+x.seconds,0);
 check("all-process-costs-retained",Math.abs(total-scope.total_process_seconds)<1e-9,total);
 check("compiler-runtime-pin",R.runtime.compiler.sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023");
 check("official-checker-pin",R.runtime.checker.sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
 check("exact-object-encoding",eq(J("candidate/OBJECT_ENCODING.json").original,R.object)&&eq(J("candidate/OBJECT_ENCODING.json").compressed,B.compressed));
 check("complete-carrier-git-readback",C.complete_saved_git_read===true&&C.bytes===B.compressed.bytes&&C.sha256===B.compressed.sha256&&C.git_blob_sha1===B.compressed.git_blob_sha1);
 check("raw-object-reconstruction",B.status==="PASS_SAVED_CARRIER_AND_RAW_OBJECT_IDENTITY"&&eq(B.raw,R.object)&&B.local_raw_object_bytes_exact===true);
 check("physical-object-regular-modes",B.regular_files===true&&B.permission_modes.carrier==="0644"&&B.permission_modes.raw==="0644");
 check("DATA-only-reconstruction",B.execution.gzip_data_decompression===1&&Object.entries(B.execution).filter(([k])=>k!=="gzip_data_decompression").every(([,v])=>v===0));
 check("candidate-raw-parent-tree",G.raw_commit.sha===G.candidate.commit&&G.raw_commit.tree.sha===G.candidate.tree&&G.raw_commit.parents.length===1&&G.raw_commit.parents[0].sha===G.candidate.parent);
 check("candidate-exact-21-additions",G.delta.files.length===21&&G.delta.files.every(x=>x.status==="added"&&x.filename.startsWith(G.candidate.root+"/")));
 check("candidate-packet-complete",G.packet.truncated===false&&G.packet.tree.filter(x=>x.type==="blob").length===21);
 for(const r of G.expected_rows){const a=G.packet.tree.find(x=>x.path===r.path&&x.type==="blob");check("physical-mode:"+r.path,!!a&&a.mode===r.mode);check("physical-size:"+r.path,!!a&&a.size===r.bytes);check("physical-blob:"+r.path,!!a&&a.sha===r.git_blob_sha1);}
 const E=J("candidate/NEW_ENUMERATION.json");
 check("saved-three-row-projection",eq(E.correlated_projections,[[7,17,14,9,9,0,0,1],[8,18,16,14,8,0,1,0],[8,18,16,14,9,0,1,1]]));
 check("enumeration-not-substituted-for-proof",E.mathematical_proof==="separate Lean verification required");
 const failed=rows.filter(x=>!x.pass);
 return {schema:"P196.Audit.SeventeenOne.SourceAndSavedOutputData.v1",status:failed.length?"FAIL":"PASS_ISOLATED_SOURCE_AND_SAVED_OUTPUT_DATA",check_count:rows.length,failed:failed.length,records:rows,complete_types:types,source:H.fingerprint(S),audit:H.fingerprint(A),object:R.object,execution:{lean:0,official_replay:0,imported_audit:0,controller:0,compact_decoder:0,original_provider:0,enumeration_rerun:0,historical_suites:0},qualification:"Saved actual stages are reviewed, not rerun. Raw object reconstruction is a separate DATA-only gzip check. These three scalar statements do not construct or compile a full original196 history consumer."};
}