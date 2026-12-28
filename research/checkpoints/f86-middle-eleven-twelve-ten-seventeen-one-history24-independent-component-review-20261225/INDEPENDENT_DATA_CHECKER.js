function verifyOneHistory24SavedReview(files,H){
 const checks=[],check=(name,pass,actual=null)=>checks.push({name,pass:!!pass,actual}),read=p=>{if(typeof files[p]!=="string")throw Error("Missing full text "+p);return files[p];},J=p=>JSON.parse(read(p)),eq=(a,b)=>H.canon(a)===H.canon(b);
 const recipe=J("INPUT_RECIPE.json");for(const r of recipe.inputs){const a=H.fingerprint(read(r.path));for(const k of ["bytes","sha256","git_blob_sha1","mode"])check("whole:"+r.path+":"+k,a[k]===r[k]);}
 const cp="candidate/",S=read(cp+"SeventeenOneHistory24.lean"),A=read(cp+"SeventeenOneHistory24Audit.lean"),oldS=read(cp+"failed_attempt1/SeventeenOneHistory24.lean"),oldA=read(cp+"failed_attempt1/SeventeenOneHistory24Audit.lean");
 const V=J(cp+"LEAN_VERIFICATION.json"),F=J(cp+"failed_attempt1/LEAN_VERIFICATION.json"),R=J(cp+"RESULT_AND_SCOPE.json"),E=J(cp+"OBJECT_ENCODING.json"),G=J("CANDIDATE_GIT_BINDINGS.json"),D=J("REPAIR_DELTA.json"),O=J("SAVED_OBJECT_DATA.json"),C=J("CARRIER_GIT_READBACK.json"),SB=J("SOURCE_BINDINGS.json");
 const decl=(t,n)=>{const m=new RegExp("^(?:private )?theorem "+n+"\\b","m").exec(t);if(!m)throw Error(n);const a=t.slice(m.index),e=/\n(?:(?:private )?theorem |#print axioms|end )/.exec(a);return a.slice(0,e?e.index:a.length).trimEnd();};
 const typ=d=>d.slice(d.indexOf("\n"),d.indexOf(" := by")),audits=t=>[...t.matchAll(/^example([\s\S]*?) :=\n/gm)].map(m=>m[1]);
 check("source-pin",eq(H.fingerprint(S),V.source));check("audit-pin",eq(H.fingerprint(A),V.audit));
 check("two-public-theorems",(S.match(/^theorem /gm)||[]).length===2);check("eleven-private-copies",(S.match(/^private theorem /gm)||[]).length===11);
 check("two-exact-imports",eq(S.match(/^import .+$/gm),["import SeventeenOneColumn24Scalar","import SeventeenOneFuture24"]));
 check("audit-import-current",A.startsWith("import SeventeenOneHistory24\n"));
 for(let i=0;i<2;i++){const p=SB.public_theorems[i],t=typ(decl(S,p.name));check(p.name+":source-full-type",t===p.type);check(p.name+":literal-full-type",t===audits(A)[i]);check(p.name+":failed-source-type-unchanged",t===typ(decl(oldS,p.name)));check(p.name+":audit-statement-unchanged",audits(oldA)[i]===audits(A)[i]);}
 for(const n of ["sorry","admit","sorryAx","axiom","unsafe","native_decide"])check("forbidden-current-token:"+n,!new RegExp("\\b"+n+"\\b").test(S+A));
 for(const p of ["SeventeenOneHistory24.lean","SeventeenOneHistory24Audit.lean","verify_three_stages.py"]){let t=read(cp+"failed_attempt1/"+p);for(const op of D.operations.filter(x=>x.file===p)){check("unique-before:"+p+":"+D.operations.indexOf(op),t.split(op.before).length===2);t=t.replace(op.before,op.after);}check("whole-forward:"+p,t===read(cp+p));let b=read(cp+p);for(const op of D.operations.filter(x=>x.file===p).reverse())b=b.replace(op.after,op.before);check("whole-inverse:"+p,b===read(cp+"failed_attempt1/"+p));}
 check("two-proof-normalizations",D.source_normalizations===2&&D.operations.filter(x=>x.file==="SeventeenOneHistory24.lean").length===2);
 check("two-audit-argument-repairs",D.audit_argument_list_corrections===2);
 for(const x of SB.declarations){const d=decl(S,x.name),origin=read("reference/"+x.origin+".lean");check("exact-private-copy:"+x.name,d===decl(origin,x.name));check("private-pin:"+x.name,eq(H.fingerprint(d),x.binding));}
 const group=S.slice(S.indexOf("private theorem row_bit"),S.indexOf("\nprivate theorem row_ng")).trimEnd()+"\n";
 check("whole-helper-group",eq(H.fingerprint(group),SB.group.binding)&&read("reference/Ancestor.lean").includes(group));
 check("whole-row-ng",eq(H.fingerprint(decl(S,"row_ng")+"\n"),SB.row_ng.binding)&&read("reference/SameHistory.lean").includes(decl(S,"row_ng")+"\n"));
 check("SAME-linked-predecessors",SB.public_theorems.every(x=>x.type.includes("(hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)")&&x.type.includes("(hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)")));
 check("same-width-equations",SB.public_theorems.every(x=>x.type.includes("(hWV : W = V + 1) (hLW : L = W + 1)")));
 check("same-ancestor-frame",S.includes("same_matched_A23 A P V hA hV hGrowA hAP"));
 check("existing-matched-width-argument",decl(S,"same_matched_A23").includes("have hVne : V ≠ 24"));
 check("new-width-conclusion",SB.public_theorems.every(x=>x.type.includes("25 ≤ V ∧ 27 ≤ L ∧")));
 check("P24-range-and-U24",SB.public_theorems[0].type.includes("5 ≤ P 24 ∧ P 24 ≤ 9 ∧\n    U 24 = (P 24 + 1) % 10 + 9"));
 check("future-exact-argument-map",S.includes("hQ hB (by omega) hcQ hB0 hC0 hsmall hQ18 hQ19 hQ20 hQ21 hQ22 hQ23"));
 check("scalar-same-row-map",S.includes("one_correlated24_rows (P 24) (U 24) (T U L 24) (R U L 24) (Q U L 24)")&&S.includes("hU24 eu et etb er erb eq hB24eq hB24lo"));
 const scalarV=J("reference/SCALAR_VERIFICATION.json"),futureV=J("reference/FUTURE_VERIFICATION.json");
 check("scalar-current-source",eq(H.fingerprint(read("reference/SCALAR_SOURCE.lean")),scalarV.source));
 check("future-current-source",eq(H.fingerprint(read("reference/FUTURE_SOURCE.lean")),futureV.source));
 check("scalar-object-authority",R.dependency_sources.scalar.object_sha256===scalarV.object.sha256);
 check("future-object-authority",R.dependency_sources.future.object_sha256===futureV.object.sha256);
 const runner=read(cp+"verify_three_stages.py");
 for(const hash of [scalarV.object.sha256,futureV.object.sha256])check("exact-import-object-in-runner:"+hash,runner.includes(hash));
 check("dependency-precheck",runner.includes("for path, expected in dependency_objects.items(): assert binding(path)['sha256'] == expected"));
 check("dependency-postcheck",runner.includes("row['dependency_objects_unchanged'] = all(binding(path)['sha256'] == expected for path, expected in dependency_objects.items())")&&runner.includes("assert row['dependency_objects_unchanged']"));
 const lean="/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/bin/lean",cc="/workspace/scratch/p196-manager365-native-recovery/runtime36/checker/.lake/build/bin/lean4checker",flags=["-j1","-s65536","-DElab.async=false","-DwarningAsError=true","-DautoImplicit=false"];
 const cmds=[[lean,...flags,"-o","SeventeenOneHistory24.olean","SeventeenOneHistory24.lean"],[cc,"SeventeenOneHistory24"],[lean,...flags,"SeventeenOneHistory24Audit.lean"]];
 check("PASS-stage-status",V.status==="PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT");check("stage-order",eq(V.stages.map(x=>x.stage),["compile","official_replay","imported_audit"]));
 const log=SB.public_theorems.map(x=>"'P196.Research.SeventeenOneHistory24."+x.name+"' depends on axioms: [propext, Classical.choice, Quot.sound]\n").join("");
 for(let i=0;i<3;i++){const x=V.stages[i],txt=read(cp+x.log);check(x.stage+":return0",x.returncode===0&&x.timed_out===false);check(x.stage+":time-bound",x.seconds>0&&x.seconds<60,x.seconds);check(x.stage+":command",eq(x.command,cmds[i]));check(x.stage+":whole-log",H.fingerprint(txt).sha256===x.log_sha256);check(x.stage+":exact-log",txt===(i===1?"":log));check(x.stage+":same-object",eq(x.object,V.object));check(x.stage+":dependency-stability",x.dependency_objects_unchanged===true);check(x.stage+":Foundation-stability",x.foundation_sha256_after===V.foundation.sha256);}
 check("runtime-Lean",V.runtime.compiler.sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023");
 check("runtime-checker",V.runtime.checker.sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
 check("Foundation",V.foundation.sha256==="a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4");
 check("resource-limits",eq(V.limits,{memory_bytes:8589934592,cpu_seconds:60,wall_seconds:60,cpus:1,stack_bytes:67108864}));check("standard-three-axioms",eq(V.axioms,["Classical.choice","Quot.sound","propext"]));
 check("failed-compile-retained",F.status==="FAILED"&&F.stages.length===1&&F.stages[0].stage==="compile"&&F.stages[0].returncode===1&&!F.stages[0].timed_out);
 check("failed-source-pin",eq(F.source,H.fingerprint(oldS)));check("failed-audit-pin",eq(F.audit,H.fingerprint(oldA)));check("failed-whole-log",F.stages[0].log_sha256===H.fingerprint(read(cp+"failed_attempt1/compile.log")).sha256);
 check("failed-source-errors-retained",read(cp+"failed_attempt1/compile.log").includes(":179:4: error:")&&read(cp+"failed_attempt1/compile.log").includes(":190:65: error:")&&read(cp+"failed_attempt1/compile.log").includes("sorryAx"));
 check("no-failed-replay-or-audit",!("object" in F)&&F.stages.length===1);check("audit-correction-precedes-first-audit",F.stages.every(x=>x.stage==="compile")&&V.stages[2].returncode===0);
 check("result-success-copy",eq(R.successful_stages,V.stages));check("result-failure-copy",eq(R.failed_compile_retained,F));
 const total=F.stages[0].seconds+V.stages.reduce((a,x)=>a+x.seconds,0);
 check("four-actual-processes",R.actual_native_processes===4);check("complete-cost",Math.abs(total-R.total_native_seconds)<1e-9,total);
 check("no-full-original196-claim",R.full_original196_consumer_compiled===false&&V.full_project_endpoint_compiled===false);
 check("no-pool-increment",R.accepted_global_pool_change===0&&V.accepted_global_pool_change===0&&R.P196==="UNDECIDED");
 check("compressed-Git-binding",eq(C.compressed,E.compressed));check("raw-object-binding",eq(E.object,V.object)&&eq(O.raw_object,V.object));
 check("DATA-only-gzip-reconstruction",O.decompression_count===1&&O.decoded_bytes_equal_existing_raw_object&&eq(O.compressed,C.compressed));
 check("regular-saved-objects",O.gzip_permission===420&&O.raw_object_permission===420);
 check("reviewer-zero-native-and-originals",O.reviewer_native_invocations===0&&O.reviewer_original_requests===0&&O.reviewer_compact_decoder_invocations===0&&O.reviewer_original_verifier_invocations===0);
 for(const r of O.text_files)check("local-full-file:"+r.path,eq(r.binding,H.fingerprint(read(cp+r.path)))&&r.regular_file);
 check("actual17-leaves",G.rows.length===17);for(const r of G.rows){const b=r.path.endsWith(".gz")?C.compressed:H.fingerprint(read(cp+r.path));check("Git-leaf:"+r.path,r.mode===b.mode&&r.size===b.bytes&&r.sha===b.git_blob_sha1);}
 check("actual-packet-hash",H.buildGitTree(G.rows.map(r=>({path:r.path,mode:r.mode,bytes:r.size,git_blob_sha1:r.sha})),H).sha===G.packet_tree);
 check("raw-sole-parent",eq(G.raw.parents.map(x=>x.sha),["a83deb5cb546ab9429a82eeb2cd63235027041a8"]));
 check("exact17-additions",G.delta.files.length===17&&G.delta.files.every(x=>x.status==="added"&&G.rows.some(r=>G.root+"/"+r.path===x.filename)));
 const failed=checks.filter(r=>!r.pass);
 return{schema:1,status:failed.length?"FAIL_ONE_HISTORY24_REVIEW":"PASS_INDEPENDENT_ONE_HISTORY24_SOURCE_AND_SAVED_OUTPUT_REVIEW",check_count:checks.length,failed:failed.length,checks,reviewer_native_invocations:0,reviewer_original_requests:0,reviewer_compact_decoder_invocations:0,reviewer_original_verifier_invocations:0,historical_suites_rerun:0};
}