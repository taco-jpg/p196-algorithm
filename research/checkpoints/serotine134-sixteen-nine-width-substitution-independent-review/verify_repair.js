function verifyRepair(I,H,P){
const checks=[],check=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
for(const [k,v] of Object.entries(I.inputs)){const p=H(v.content);check("actual/cached text identity "+k,p.bytes===v.pin.bytes&&p.sha256===v.pin.sha256&&p.git_blob===v.pin.git_blob&&(!v.reported_git||v.reported_git===p.git_blob));}
const old=I.inputs.baseline_source.content,src=I.inputs.repair_source.content,aud=I.inputs.repair_audit.content,delta=JSON.parse(I.inputs["SOURCE_DELTA.json"].content),api=JSON.parse(I.inputs["API_BINDINGS.json"].content),peer=JSON.parse(I.inputs.baseline_review.content);
check("genuine prior source/API review",peer.schema==="p196-independent-source-api-review-v1"&&peer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&peer.reviewed_commit===I.identity.baseline_pair&&peer.checks_failed===0&&peer.blockers.length===0);
check("prior review binds exact old source/audit",peer.source.sha256===I.inputs.baseline_source.pin.sha256&&peer.audit.sha256===I.inputs.baseline_audit.pin.sha256);
check("exact four repair frames",I.frames.length===4&&delta.frames.length===4);
let forward=old;
for(let i=0;i<I.frames.length;i++){const f=I.frames[i],g=delta.frames[i];check("unique old frame "+i,forward.split(f.before).length-1===1);forward=forward.replace(f.before,f.after);check("author frame matches independent extraction "+i,g.before+"\n"===f.before&&g.after+"\n"===f.after);check("keeps W and eliminates local width "+f.variable,f.after.includes(" : W = "+f.variable+" := by")&&f.after.includes(".symm")&&f.after.endsWith("  subst "+f.equality+"\n"));}
check("complete source forward reconstruction",forward===src);
let inverse=src;for(let i=I.frames.length-1;i>=0;i--){const f=I.frames[i];check("unique new inverse frame "+i,inverse.split(f.after).length-1===1);inverse=inverse.replace(f.after,f.before);}
check("complete source inverse reconstruction",inverse===old);
check("exact plus20 bytes",H(src).bytes-H(old).bytes===20&&delta.net_source_byte_delta===20);
check("audit whole-byte unchanged",aud===I.inputs.baseline_audit.content);


const before=P.declarations(old),after=P.declarations(src);
check("same26 declaration names",before.length===26&&after.length===26&&eq(before.map(x=>[x.name,x.kind,x.private]),after.map(x=>[x.name,x.kind,x.private])));
for(let i=0;i<after.length;i++){check("unchanged full declaration header "+after[i].name,after[i].raw_type===before[i].raw_type);if(after[i].private)check("unchanged private proof "+after[i].name,after[i].whole===before[i].whole);}
const pub=after.filter(x=>!x.private),examples=P.auditExamples(aud);
check("full1 with25 unchanged private declarations",pub.length===1&&after.filter(x=>x.private).length===25&&examples.length===1);
const endpoint=peer.endpoints[0],raw=pub[0].raw_type,expanded=examples[0].raw_type,trim=raw.trim(),args=P.explicitArguments(raw);
check("raw public/audit equality",raw===expanded);
check("entire public type inherited exactly",trim===peer.full_public_types[endpoint]&&trim===peer.full_expanded_types[endpoint]);
check("full11 caller order unchanged",args.length===11&&eq(args,P.explicitArguments(expanded))&&eq(args,peer.argument_order[endpoint]));
check("actual API current pair",api.reviewed_commit===I.identity.pair&&api.source.commit===I.identity.pair&&api.audit.commit===I.identity.pair);
check("actual API full/raw maps",api.full_public_types[endpoint]===trim&&api.full_expanded_types[endpoint]===trim&&api.raw_public_types[endpoint]===raw&&api.raw_expanded_types[endpoint]===expanded&&eq(api.argument_order[endpoint],args));
check("fifth non-free-variable width substitution exact",old.includes(delta.unchanged_fifth_substitution)&&src.includes(delta.unchanged_fifth_substitution)&&delta.unchanged_fifth_substitution==="  have hRW : R = W-1 := by omega\n  subst hRW");
check("source imports unchanged",eq([...old.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[...src.matchAll(/^import (.+)$/gm)].map(x=>x[1])));
check("source options unchanged",eq([...old.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]),[...src.matchAll(/^set_option (.+)$/gm)].map(x=>x[1])));
check("source axiom command and namespace preserved",src.includes("#print axioms "+endpoint)&&src.lastIndexOf("#print axioms")<src.lastIndexOf("end "+peer.module));
check("no new proof escape",!(/\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(src)));


const meta=I.inputs.lean_meta_subst.content;
check("Lean prioritizes RHS free variable",meta.includes("if rhs'.isFVar then")&&meta.includes("substCore mvarId h (symm := true)")&&meta.includes("let lhs' ← whnf lhs"));
const failure=JSON.parse(I.inputs.saved_failure.content),stage=failure.stages[0];
check("actual failed run identity",failure.identity.run_id===51983357077&&failure.identity.job_id===160724717030&&failure.identity.run_attempt===1&&failure.identity.head==="ee4adbb4b64712e92f95f7878ef11878f28e0a6c");
check("saved terminal hash matches independent receipt",failure.terminal_log_bytes===I.inputs.saved_terminal.pin.bytes&&failure.terminal_log_sha256===I.inputs.saved_terminal.pin.sha256);
check("only first stage failed",failure.checks_failed===0&&failure.native_stage_count===1&&failure.accepted_module_count===0&&failure.accepted_endpoint_count===0&&eq(failure.failed_stages,["01-compile"])&&failure.full_cohort_native_acceptance===false);
check("first source is exact failed baseline",stage.module===peer.module&&stage.source_hashes_before[peer.module]===I.inputs.baseline_source.pin.sha256&&stage.source_hashes_after[peer.module]===I.inputs.baseline_source.pin.sha256);
check("no accepted object",Object.values(stage.object_hashes_before).every(x=>x===null)&&Object.values(stage.object_hashes_after).every(x=>x===null));
check("failed/three unattempted partition",eq(failure.partition.accepted,[])&&eq(failure.partition.failed,[peer.module])&&failure.partition.unattempted.length===3);
check("failed sorryAx remains rejected",failure.failed_stage_axiom_diagnostics.length===1&&failure.failed_stage_axiom_diagnostics[0].observed_axioms[endpoint].includes("sorryAx")&&failure.failed_stage_axiom_diagnostics[0].accepted===false);
const lines=I.inputs.saved_terminal.content.split("\n").filter(x=>/SixteenNineSmallFivePredecessorProfile\.lean:\d+:\d+: (error|warning):/.test(x));
check("all103 actual saved diagnostics preserved",lines.length===103&&I.inputs["ORIGINAL_DIAGNOSTICS.txt"].content===lines.join("\n")+"\n");
check("first saved error matches lost W",lines[0].includes(":442:29: error: unknown identifier 'W'"));
check("all author inverse frames complete",delta.frames.every(x=>x.forward.before===x.before&&x.forward.after===x.after&&x.inverse.before===x.after&&x.inverse.after===x.before));
for(const role of ["source","audit"]){const e=api[role],v=I.inputs["repair_"+role];check("current paired API "+role,e.commit===I.identity.pair&&e.path===v.path&&e.bytes===v.pin.bytes&&e.sha256===v.pin.sha256&&(e.git_blob||e.git_blob_sha1)===v.pin.git_blob);}
check("final author packet preserves paired source",!I.final_compare.too_large&&I.final_compare.files.length===13&&I.final_compare.files.every(x=>x.status==="added"&&!x.filename.startsWith(I.identity.prefix+"/sources/")));
check("no new review operation",Object.values(I.operations).every(x=>x===0));
return {schema:"p196-independent-width-repair-check-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,endpoint,full_public_types:{[endpoint]:trim},full_expanded_types:{[endpoint]:expanded.trim()},raw_public_types:{[endpoint]:raw},raw_expanded_types:{[endpoint]:expanded},argument_order:{[endpoint]:args},explicit_argument_counts:{[endpoint]:args.length},full_source_forward:forward===src,full_source_inverse:inverse===old,native_acceptance:false};
}

