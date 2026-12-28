function finalizeNative662(x,H){
 const norm=v=>Array.isArray(v)?v.map(norm):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v;
 const dump=v=>JSON.stringify(norm(v),null,2)+"\n";
 const eq=(a,b)=>dump(a)===dump(b),checks=[],C=(n,p)=>{checks.push({name:n,pass:!!p});if(!p)throw Error(n);};
 const c=JSON.parse(x.construction),p=JSON.parse(x.plan),oldP=JSON.parse(x.plan),m=JSON.parse(x.manifest),files={};
 C("Root201 frozen base",c.base.commit==="6554dc1a8fd628dc810aebbee0cd4b9aabd0b474"&&c.base.tree==="cebb22379184ad37f1e2dafb98d0e9e561ab3a8b");
 C("reviewed corrected runner",H.id(x.runner).git_blob==="362ca20e516ea29785d8c61139f9818e3fbc629e");
 C("no old success label",!x.runner.includes("PASS_19_NEW_TARGET_ORIGINALS_ROOT_INTAKE_PENDING")&&x.runner.includes("PASS_9_NEW_TARGET_ORIGINALS_ROOT_INTAKE_PENDING"));
 for(const row of c.files){const t=x.texts[row.git_blob];C("full current input "+row.path,typeof t==="string"&&eq(H.id(t),{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob}));files[row.path]=t;}
 const base=c.control_directory+"/";
 for(const [path,t]of Object.entries(x.attachments)){C("safe unique documentary attachment "+path,path.startsWith("adopted_peers/")&&!path.includes("..")&&!(base+path in files)&&typeof t==="string");files[base+path]=t;}
 p.status="FINAL_ROOT_BOUND_FIXED9_INPUTS_ACTUAL_CANDIDATE_GATE_PENDING";
 p.providers[0].peer={...p.providers[0].peer,...x.providerPeer,status:"PASS_CURRENT_COPY371_COMPLETE_INDEPENDENT_REVIEW",provider_executed:false};
 p.current_control_logic_review={...p.current_control_logic_review,...x.controlReview,status:"CURRENT_AUTHOR492_AND_INDEPENDENT_BODY408_SEALED_FINAL_METADATA_AND_CANDIDATE_REVIEW_PENDING",final_digest_substitution_and_candidate_review_pending:true,final_activation_approval:false,final_activation_authority:"Root"};
 const strip=z=>{const q=JSON.parse(JSON.stringify(z));delete q.status;delete q.current_control_logic_review;delete q.providers[0].peer;return q;};
 C("all operational plan fields literal",eq(strip(p),strip(oldP)));
 const plan=dump(p),planId=H.id(plan);
 const replaceDigest=(text,label,digest)=>{const old='PLAN_SHA = "'+"0".repeat(64)+'"',next='PLAN_SHA = "'+digest+'"';C(label+" unique digest slot",text.split(old).length===2);const result=text.replace(old,next);C(label+" exact inverse",result.replace(next,old)===text);return result;};
 const runner=replaceDigest(x.runner,"runner",planId.sha256),restore=replaceDigest(x.restore,"restore",planId.sha256);
 files[base+"target_plan.json"]=plan;files[base+"run_new_targets.py"]=runner;files[base+"restore_runtime36.py"]=restore;
 m.status="FINAL_ROOT_BOUND_EXACT_INPUTS_READY_FOR_ACTUAL_CANDIDATE_GATE";
 m.final_binding_required={completed_exact_plan_digest_substitutions:2,workflow_manifest_digest_substitution:"DONE_AFTER_THIS_MANIFEST_SERIALIZATION",actual_candidate_preservation_gate:"PENDING_ROOT_AND_INDEPENDENT_PEER",executable_algorithms_changed:false,source_scope_changed:false};
 m.files=Object.entries(files).filter(([path])=>path.startsWith(base)&&path!==base+"controls_manifest.json").map(([path,t])=>({path:path.slice(base.length),...H.id(t)})).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 const manifest=dump(m),manifestId=H.id(manifest);files[base+"controls_manifest.json"]=manifest;
 const needle="--manifest-sha "+"0".repeat(64),replacement="--manifest-sha "+manifestId.sha256;
 C("workflow one manifest slot",x.workflow.split(needle).length===2);
 const workflow=x.workflow.replace(needle,replacement);C("workflow exact inverse",workflow.replace(replacement,needle)===x.workflow);
 files[".github/workflows/ffba-middle-fifteen-native662.yml"]=workflow;
 const rows=Object.entries(files).map(([path,t])=>({path,mode:"100644",type:"blob",...H.id(t)})).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 for(const r of c.files)if(![base+"target_plan.json",base+"run_new_targets.py",base+"restore_runtime36.py",base+"controls_manifest.json",".github/workflows/ffba-middle-fifteen-native662.yml"].includes(r.path))C("inherited current text literal "+r.path,files[r.path]===x.texts[r.git_blob]);
 C("exact target scope",p.targets.length===9&&p.targets.reduce((n,t)=>n+t.theorem_body_count,0)===66&&p.targets.reduce((n,t)=>n+t.expected_audits.length,0)===47&&p.targets.reduce((n,t)=>n+t.source_bytes,0)===189730);
 const construction={schema:"p196-root-native662-final-exact-construction/v1",status:"FULL_FINAL_TEXT_BINDINGS_ACTUAL_CANDIDATE_GATE_PENDING",base:c.base,scope:c.scope,control_directory:c.control_directory,provider_directory:c.provider_directory,files:rows,total:rows.length,control_files:rows.filter(r=>r.path.startsWith(base)).length,provider_files:49,plan:planId,runner:H.id(runner),restore:H.id(restore),manifest:manifestId,workflow:H.id(workflow),author:x.controlReview.author_evidence,peer:x.controlReview.peer_evidence,provider_peer:x.providerPeer,current_corrected_template:H.id(x.construction),digest_substitutions:3,checks_count:checks.length,checks,native_actions:0,ref_actions:0,original_endpoint_actions:0,proof_execution:false};
 return {files,rows,plan,runner,restore,manifest,workflow,construction:dump(construction)};
}
