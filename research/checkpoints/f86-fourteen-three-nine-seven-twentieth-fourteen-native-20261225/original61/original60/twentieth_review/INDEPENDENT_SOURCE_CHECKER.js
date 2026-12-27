function verifyTwentiethLowCarryRepair(F,M,H){
 const C=[],ck=(name,pass)=>C.push({name,pass:!!pass}),eq=(a,b)=>H.canon(a)===H.canon(b),fp=H.fingerprint,count=(s,x)=>s.split(x).length-1,J=k=>JSON.parse(F[M.paths[k]]);
 const current=F[M.paths.source],old=F[M.paths.original],audit=F[M.paths.audit],oldAudit=F[M.paths.original_audit],caseSource=F[M.paths.case_source],d=J("delta"),T=J("types"),prior=J("prior_review"),log=F[M.paths.compile_log],run=J("run"),caseAdmission=J("case_admission");
 ck("current source whole exact",fp(current).bytes===68294&&fp(current).sha256==="ff303be5544132dcfad4c4790f727fcf390584402a8f8d2ac2c93ee8c1cb7e8f");
 ck("failed baseline whole exact",fp(old).bytes===67892&&fp(old).sha256==="834f7f840292b49e5ec0869c22446f6956491c5765291241a15907d1e3f2574b");
 ck("literal audit whole unchanged",audit===oldAudit&&fp(audit).bytes===14176&&fp(audit).sha256==="d1c5a147b608a85e424a5db154395d82575ce002f9496a282ad2c07627179f6e");
 ck("five and only five scoped operations",d.operations.length===5);
 let f=old,b=current;for(const [i,o]of d.operations.entries()){ck("unique old proof term "+i,count(f,o.before)===1);ck("before descriptor "+i,fp(o.before).sha256===o.before_pin.sha256&&fp(o.before).bytes===o.before_pin.bytes);ck("after descriptor "+i,fp(o.after).sha256===o.after_pin.sha256&&fp(o.after).bytes===o.after_pin.bytes);f=f.replace(o.before,o.after);}
 for(const [i,o]of [...d.operations].reverse().entries()){ck("unique new inverse term "+i,count(b,o.after)===1);b=b.replace(o.after,o.before);}
 ck("whole forward source exact",f===current);ck("whole inverse source exact",b===old);
 const declarations=s=>{const hits=[...s.matchAll(/^(?:private )?(?:theorem|def|abbrev)\s+([A-Za-z0-9_']+)/gm)];return hits.map((m,i)=>{const body=s.slice(m.index,i+1<hits.length?hits[i+1].index:s.length);return{name:m[1],start:m.index,body,header:body.slice(0,body.indexOf(":= by")+5)};});};
 const ds=declarations(current),os=declarations(old),name="grand_predecessor_nineteen_frame",changed=ds.find(x=>x.name===name),oldChanged=os.find(x=>x.name===name);
 ck("same35 declaration identities",ds.length===35&&os.length===35&&eq(ds.map(x=>x.name),os.map(x=>x.name)));
 for(let i=0;i<ds.length;i++){ck("unchanged declaration header "+ds[i].name,ds[i].header===os[i].header);if(ds[i].name!==name)ck("unchanged whole declaration "+ds[i].name,ds[i].body===os[i].body);}
 ck("all five edits stay in the one private frame",d.operations.every(o=>count(oldChanged.body,o.before)===1&&count(changed.body,o.after)===1));
 const oldLines=old.split("\n");
 ck("exact five old line joins",eq(d.operations.map(o=>o.original_line),[1036,1040,1055,1070,1087])&&d.operations.every(o=>oldLines[o.original_line-1]+"\n"===o.before));
 ck("source byte growth is exactly402",fp(current).bytes-fp(old).bytes===402&&d.operations.reduce((n,o)=>n+fp(o.after).bytes-fp(o.before).bytes,0)===402);
 ck("five exact accepted Case38 terms reused",fp(caseSource).sha256==="6ea453186d294b648bf0af7395016574d6a90fc1c126f2f55c3c9daf3e5001f3"&&d.operations.every(o=>count(caseSource,o.after)===1));
 ck("accepted Case38 source join is genuine",caseAdmission.native_acceptance===true&&caseAdmission.status==="ROOT_ACCEPTED_EXACT_EIGHTEENTH_CASE_DECLARATION38_LOW_CARRY_NATIVE_ORIGINAL"&&caseAdmission.source.sha256===fp(caseSource).sha256);
 ck("first carry uses exact existing equality chain",d.operations[0].after==="  have hAl13 : carry A 13 = 0 := hLow13.trans hAh12\n");
 ck("matched carry return has the needed same A and V indices",current.includes("e i=c+9*carry e (E-i) ∧ carry e (i+1)=carry e (E-i) := by")&&changed.body.includes("matched_e_step A V 12 2 3")&&changed.body.indexOf("obtain ⟨hA12, hLow13⟩")<changed.body.indexOf(d.operations[0].after));
 ck("zero reflected carry precedes equality chain",changed.body.indexOf("have hAh12 : carry A (V - 12) = 0")<changed.body.indexOf(d.operations[0].after));
 ck("row_low is the exact definitional recurrence",current.includes("private theorem row_low (X : Nat → Nat) (i : Nat) :\n    carry X (i + 1) = (X i + carry X i) / 10 := rfl"));
 for(let j=1;j<5;j++){const i=12+j,o=d.operations[j],q=i===16?1:0,value=i===16?18:9;const expected="  have hAl"+(i+1)+" : carry A "+(i+1)+" = "+q+" := by\n    calc\n      carry A "+(i+1)+" = (A "+i+" + carry A "+i+") / 10 := row_low A "+i+"\n      _ = "+q+" := by rw [hA"+i+", hAl"+i+"]\n";ck("literal recurrence and quotient target "+i,o.after===expected);ck("established column equality precedes recurrence "+i,changed.body.includes("have hA"+i+" : A "+i+" = "+value+" := by")&&changed.body.indexOf("have hA"+i+" : A "+i+" = "+value)<changed.body.indexOf(o.after));}
 ck("hW16 lines remain exact",eq(current.split("\n").filter(x=>x.includes("hW16")),old.split("\n").filter(x=>x.includes("hW16"))));
 ck("imports remain exact",eq(current.split("\n").filter(x=>x.startsWith("import ")),old.split("\n").filter(x=>x.startsWith("import "))));
 ck("no new options or axiom escape in five replacements",d.operations.every(o=>!/\b(?:sorry|admit|axiom|unsafe|set_option|native_decide)\b/.test(o.after)));
 const endpoint=T.endpoint.split(".").at(-1),sourceMarker="theorem "+endpoint,start=current.indexOf(sourceMarker)+sourceMarker.length,end=current.indexOf(" := by",start),auditStart=audit.indexOf("example")+"example".length,auditEnd=audit.indexOf(" := by",auditStart);
 ck("full literal public source type extracted exactly",current.slice(start,end)===T.complete_source_type);
 ck("full literal imported audit type extracted exactly",audit.slice(auditStart,auditEnd)===T.complete_literal_audit_type);
 ck("source and audit complete aliases exact",T.full_type===T.complete_source_type&&T.full_literal_type===T.complete_literal_audit_type);
 ck("prior genuine complete source and audit types retained",T.complete_source_type===prior.complete_source_type&&T.complete_literal_audit_type===prior.complete_literal_audit_type);
 ck("string telescope and original17 14 five retained",typeof T.public_telescope==="string"&&T.public_telescope===prior.public_telescope&&T.original_binders===17&&T.original_premises===14&&T.original_conclusion_implications===5&&T.additional_public_premises===0&&eq(T.new_public_premises,[]));
 ck("entire public proof remains byte exact",ds.at(-1).name===endpoint&&ds.at(-1).body===os.at(-1).body);
 ck("preserved actual compile log exact",fp(log).sha256==="fdf8c2c1c8e9db765c24e3ce26351d6e887672a0a97e4faaccbbac5ed565ce64");
 const errors=[...log.matchAll(/\.lean:(\d+):36: error: omega could not prove the goal:/g)].map(m=>Number(m[1]));
 ck("actual five omega diagnostics match replaced lines",eq(errors,[1036,1040,1055,1070,1087]));
 ck("actual run failed once at compile return1",run.source_commit==="5270d66f6eff80d7a895d0bab94c5832825275ec"&&run.status==="failed"&&run.stages.length===1&&run.stages[0].stage==="compile"&&run.stages[0].returncode===1&&run.native_processes_started===1&&run.stages[0].log_sha256===fp(log).sha256);
 ck("failed run has no admitted target object",run.targets.length===0&&eq(run.stages[0].postcheck.new_object_hashes,{})&&run.old_source_compilations===0&&run.old_replays===0);
 ck("failed-elaboration sorryAx remains failure evidence only",log.includes("sorryAx")&&!/\bsorryAx\b/.test(current));
 const failed=C.filter(x=>!x.pass);return{schema:1,status:failed.length?"FAIL_TWENTIETH_FIVE_CARRY_SOURCE_REVIEW":"PASS_TWENTIETH_FIVE_CARRY_SOURCE_REVIEW_UNCOMPILED",check_count:C.length,failed_count:failed.length,failed,checks:C,old_suites_reexecuted:false,source_Lean_native_controller_verifier_decoder_original_execution:0};
}
function verifyTwentiethLowCarryBindings(F,M,H){
 const C=[],ck=(name,pass)=>C.push({name,pass:!!pass}),eq=(a,b)=>H.canon(a)===H.canon(b),J=p=>JSON.parse(F[p]);
 ck("final candidate exact commit tree parent",M.raw.sha==="e54a0b4a7d4ab2b846338f778a0f498834d14552"&&M.raw.tree.sha==="4ad293d7a8609cce6de2067393f3d5f7677521e0"&&M.raw.parents.length===1&&M.raw.parents[0].sha==="fccd3b6a4140d7764cef4704cea89b7bf4bd9453");
 ck("early source parent is the actual compile failure",M.early_raw.parents.length===1&&M.early_raw.parents[0].sha==="846710532f9f142df31677aa6d4803ac4ec3befe");
 ck("complete current31 actual packet rows",M.rows.length===31&&M.packet.truncated===false&&H.buildGitTree(M.rows,H).sha==="c232ae10124d2b7516bc9466b73c3116703f3087");
 for(const r of M.rows){const p=H.fingerprint(F[r.path]);ck("final complete body "+r.path,p.bytes===r.bytes&&p.git_blob_sha1===r.git_blob_sha1&&p.mode===r.mode);}
 const root="research/checkpoints/f86-twentieth60-low-carry-source-20261225";
 ck("all six early source paths remain exact current identities",M.early_delta.files.length===6&&M.early_delta.files.every(x=>x.status==="added"&&M.rows.some(r=>root+"/"+r.path===x.filename&&r.git_blob_sha1===x.sha)));
 ck("final provenance has exactly25 additions and no source change",M.delta.files.length===25&&M.delta.files.every(x=>x.status==="added"&&M.rows.some(r=>root+"/"+r.path===x.filename&&r.git_blob_sha1===x.sha)));
 const union=[...M.early_delta.files,...M.delta.files].map(x=>x.filename.slice(root.length+1)).sort();
 ck("complete early and final additions account for31 actual paths",eq(union,M.rows.map(x=>x.path).sort()));
 const closure=J("EXACT_SOURCE_CLOSURE.json"),admitted=JSON.parse(M.accepted60_manifest),types=J("PUBLIC_TYPES.json"),graph=closure.graph;
 ck("actual accepted60 manifest unchanged external authority",H.fingerprint(M.accepted60_manifest).sha256==="37db1036ac54b326c0eb734526ad2396460379621c0666f2da95d027391a2b50"&&admitted.imports.length===60);
 ck("current accepted graph equals exact previously approved60 manifest",eq(closure.accepted_graph,Object.fromEntries(admitted.imports.map(x=>[x.module,x.imports]))));
 ck("target imports only genuinely admitted Case38",eq(closure.target_graph[types.module],["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport"])&&closure.actual_case_admission==="a739c3bc775f8c56609afad0bc7386a444a0d348");
 let project=0,std=0;const unknown=[];for(const edges of Object.values(graph))for(const x of edges){if(Object.hasOwn(graph,x))project++;else if(x==="Std")std++;else unknown.push(x);}const seen=new Set();function visit(n){if(seen.has(n)||!Object.hasOwn(graph,n))return;seen.add(n);for(const x of graph[n])visit(x);}visit(types.module);
 ck("all61 nodes reachable with98 project and5 Std edges",Object.keys(graph).length===61&&seen.size===61&&project===98&&std===5&&unknown.length===0);
 ck("complete author294 report reproduced byte exactly once",M.author.passed===294&&M.author.failed===0&&JSON.stringify(M.author,null,2)+"\n"===F["AUTHOR_DATA_REPORT.json"]);
 const scope=J("REPAIR_BOUNDARY.json");ck("literal source boundary retains no compiled or control claim",scope.compiled===false&&scope.native_acceptance===false&&scope.control_approval===false&&scope.new_object===null&&scope.target_still_unaccepted===true);
 ck("full original interface and entire public proof preserved",scope.public_statement_unchanged===true&&scope.public_proof_changed===false&&scope.entire_public_suffix_unchanged===true&&scope.original_binders===17&&scope.original_premises===14&&scope.original_conclusion_implications===5);
 ck("source and audit descriptors are exact full type carriers",H.fingerprint(F["draft/OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethSupport.lean.txt"]).sha256===types.source.sha256&&H.fingerprint(F["draft/FullTypeAudit.lean.txt"]).sha256===types.audit.sha256);
 ck("complete prior genuine source review unchanged",H.fingerprint(F["reference/PRIOR_INDEPENDENT_SOURCE_REVIEW.json"]).sha256==="11b6d6e2e1224eb5c169bc34c646faf88a4f5523f6a5c043359aea9a4fc60ac6");
 ck("complete prior Root source authentication unchanged",H.fingerprint(F["reference/PRIOR_ROOT_SOURCE_AUTHENTICATION.json"]).sha256==="e890a5e6742fde800c346d44b76534e824c24973589aeaddd98599642d145384");
 const oldAudit=M.failure_delta.files.find(x=>x.filename.endsWith("/lean/Audits/OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethSupport.lean"));
 ck("actual failed imported audit equals unchanged current audit",oldAudit.sha===H.fingerprint(F["draft/FullTypeAudit.lean.txt"]).git_blob_sha1);
 const oldSource=M.failure_delta.files.find(x=>x.filename.endsWith("/lean/P196/Actual196NongrowthAdjacency/OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethSupport.lean"));
 ck("actual failed source equals exact reconstructed baseline",oldSource.sha===H.fingerprint(F["reference/FailedTwentiethSource.lean.txt"]).git_blob_sha1);
 ck("complete author source readback binds same31 current identities",M.author_readback.candidate.commit==="e54a0b4a7d4ab2b846338f778a0f498834d14552"&&M.author_readback.actual_rows.length===31);
 const failed=C.filter(x=>!x.pass);return {schema:1,status:failed.length?"FAIL_CURRENT_SOURCE_BINDINGS":"PASS_CURRENT_SOURCE_BINDINGS",check_count:C.length,failed_count:failed.length,failed,checks:C};
}
function verifyCurrentTwentiethLowCarryReview(F,M,H){
 const a=verifyTwentiethLowCarryRepair(F,M,H),b=verifyTwentiethLowCarryBindings(F,M,H),checks=[...a.checks,...b.checks];
 return {schema:1,status:checks.every(x=>x.pass)?"PASS_BOUNDED_TWENTIETH_LOW_CARRY_SOURCE_REVIEW":"FAIL_BOUNDED_TWENTIETH_LOW_CARRY_SOURCE_REVIEW",check_count:checks.length,failed_count:checks.filter(x=>!x.pass).length,failed:checks.filter(x=>!x.pass),checks,core_checks:a.check_count,current_binding_checks:b.check_count,historical_suites_reexecuted:false,execution:{Lean:0,controller:0,project_helper:0,verifier:0,decoder:0,native:0,original_provider:0,ref:0}};
}
