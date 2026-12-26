function bindR2Failure(data,proposal,identity,artifact){
 const checks=[];const require=(name,condition)=>{if(!condition)throw new Error(name);checks.push({name,passed:true});};
 const entry=suffix=>{const values=Object.entries(data.files).filter(([p])=>p.endsWith(suffix));if(values.length!==1)throw new Error("Nonunique "+suffix);return values[0][1];};
 const receipt=JSON.parse(entry("/evidence/compile.json").text),log=entry("/evidence/compile.log"),deps=JSON.parse(entry("/evidence/dependency-reuse.json").text);
 require("Complete46-member console inventory",data.footer.members.length===46&&Object.keys(data.files).length===27&&Object.keys(data.statuses).length===19);
 require("Original native compilation failed",receipt.stage==="compile"&&receipt.status==="FAIL"&&receipt.exit_code===1);
 require("Exact original diagnostic",log.text==="INTERNAL PANIC: out of memory\n"&&log.sha256===receipt.log_sha256);
 require("Exact scalar source",receipt.source_sha256===proposal.files["sources/ElevenFiveFourFiveNextScalar.lean.txt"].sha256);
 require("Exact full scalar audit",receipt.audit_source_sha256===proposal.files["audits/ElevenFiveFourFiveNextScalar.lean.txt"].sha256);
 require("Original fixed memory",receipt.limits.memory_bytes===8589934592);
 require("Original fixed CPU and wall",receipt.limits.cpu_seconds===1200&&receipt.limits.wall_seconds===1200);
 require("One native thread",receipt.LEAN_NUM_THREADS==="1"&&receipt.command.includes("-j1"));
 require("Warning-as-error preserved",receipt.command.includes("-DwarningAsError=true"));
 require("No compiled object claimed",!receipt.object_sha256&&!receipt.object_bytes);
 require("No old native compilation or replay",deps.dependency_compilations===0&&deps.dependency_replays===0);
 require("Only accepted Foundation reused",Object.keys(deps.original_dependencies).join(",")==="P196.Foundations.LychrelDigitSums"&&deps.accepted_prior_targets.length===0);
 for(const kind of ["Scalar","Physical"]){const name="ElevenFiveFourFiveNext"+kind;const source=proposal.files["sources/"+name+".lean.txt"];require("Original prepared "+kind+" source exact",data.files["r91-q5-nine-rows-r2-prepare/packet/work/P196/Direct196Nongrowth/"+name+".lean"].text===source.content);require("Original work "+kind+" source exact",data.files["r91-q5-nine-rows-r2-run/work/P196/Direct196Nongrowth/"+name+".lean"].text===source.content);}
 require("No original object in decoded inventory",!Object.keys(data.files).some(p=>p.endsWith(".olean")));
 require("No successful replay or full audit receipt",!Object.keys(data.files).some(p=>/\/evidence\/(?:replay|audit)\.json$/.test(p)));
 require("Artifact belongs to exact changed candidate",artifact.workflow_run.head_sha==="f2a80c2028ac6ea1f9fd0f2d96353f3f6e2a2d37"&&artifact.workflow_run.id===51909382398);
 require("Whole raw original log exact pin",identity.bytes===198436&&identity.sha256==="d5ef14389d103bfc8d5a291de972be1a7119810fdbea53a9a0508f602caeb5d0");
 return{schema:"p196-r129-r2-original-native-failure-binding-v1",status:"EXACT_ORIGINAL_SCALAR_OOM_NO_ACCEPTED_PREFIX",candidate:"f2a80c2028ac6ea1f9fd0f2d96353f3f6e2a2d37",run:51909382398,job:160490909367,attempt:1,original_log:identity,original_log_acquisitions:1,original_archive_acquisitions:0,artifact,decoder_checks:data.checks,root_check_count:checks.length,checks,compile:receipt,literal_diagnostic:log.text,accepted_prefix:[],new_native_executions:1,old_native_executions:0,prepared_result_counter_note:"PREPARED_ONLY native_processes=0 is the pre-execution snapshot; the exact compile receipt proves one actual new native process.",missing_declaration_position:true,claimed_failure_location:null,next_action:"Proof-only scalar R3 source repair is assigned; no unchanged-input rerun or resource-cap change."};
}
