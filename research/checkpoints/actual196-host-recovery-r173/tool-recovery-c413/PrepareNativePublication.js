function(label,I,C,verifier,prefix,purpose){
 const P="root95:r173:",hm={exports:{}};new Function("module",load(P+"HashHelper"))(hm);const{H}=hm.exports;
 if(C.status!=="PASS"||C.failed!==0)throw Error("control not closed");
 const J=x=>JSON.stringify(x,null,2)+"\n",M=JSON.parse(JSON.stringify(I.manifest)),controlText=J(C);
 M.control_review={status:"ROOT_EXACT_SOURCE_INPUT_CONTROL_CLOSED",reviewer:"Root95",passed:C.passed,failed:0,control:H(controlText),grants_activation:true};
 const manifestText=J(M),planText=J(I.plan);
 if(H(planText).git_blob!==M.input_transport_plan.git_blob)throw Error("literal transport plan changed");
 const activation={schema:"p196-root95-native-activation-v1",purpose,files:{"run_exact.py":H(I.runner),"MANIFEST.json":H(manifestText),"export_original_evidence.py":H(I.exporter)},source_selection:M.targets.map(t=>t.module),accepted_provider_builds:0,accepted_provider_replays:0,complete_source_reviews:M.targets.map(t=>t.source_api_review),preparation_parent:load(P+"LiveHead"),root_control:H(controlText)};
 const cp=JSON.parse(JSON.stringify(load(P+"CurrentCheckpoint")));cp.previous_full_checkpoint=load(P+"LiveHead");cp.active_native={status:"ACTIVATION_PREPARED_NATIVE_NOT_YET_RUN",label,targets:M.targets.map(t=>({module:t.module,source:t.source,audit:t.audit})),control:H(controlText),control_counts:{passed:C.passed,failed:0},provider_count:M.providers.length,raw_roles:Object.keys(I.plan.raw_files).length,raw_bytes:I.expected_raw_bytes,accepted_provider_builds:0,accepted_provider_replays:0};
 cp.original229230_custody_commit="c413908834c47adaa84c895d93ea2f916f5addcb";
 cp.tool_runtime_recovery={status:"PUBLISHED_IMMUTABLE_INPUTS_RECOVERED",original_checkpoint:"c413908834c47adaa84c895d93ea2f916f5addcb",prior1309_control_reproduced_literally:true,proof_reruns:0};
 const native="research/checkpoints/actual196-durable-history-native-ci";
 const files=[{path:native+"/run_exact.py",content:I.runner},{path:native+"/export_original_evidence.py",content:I.exporter},{path:".github/workflows/research-serotine95-durable-history.yml",content:I.workflow},{path:native+"/MANIFEST.json",content:manifestText},{path:native+"/PLAN.json",content:planText},{path:native+"/ACTIVATE.json",content:J(activation)},{path:prefix+"/CONTROL.json",content:controlText},{path:prefix+"/CONTROL_INPUT.json",content:J(I)},{path:prefix+"/verify_control.js",content:verifier},{path:prefix+"/SourceParser.normalized.js",content:load(P+"ReviewerParserNormalized")},{path:prefix+"/HashHelpers.js",content:load(P+"HashHelper")}];
 M.targets.forEach((t,i)=>{const n=t.module.split(".").pop();files.push({path:prefix+"/"+n+".lean",content:I.sources[i]},{path:prefix+"/Audit"+n+".lean",content:I.audits[i]});});
 files.push({path:"research/checkpoints/actual196-host-recovery-r173/CURRENT_CHECKPOINT.json",content:J(cp)});
 store(P+label+"Manifest",M);store(P+label+"ManifestText",manifestText);store(P+label+"Plan",I.plan);store(P+label+"PlanText",planText);store(P+label+"Activation",activation);store(P+label+"Checkpoint",cp);store(P+label+"NativeFiles",files);
 return{files,manifest:M,checkpoint:cp,activation};
}