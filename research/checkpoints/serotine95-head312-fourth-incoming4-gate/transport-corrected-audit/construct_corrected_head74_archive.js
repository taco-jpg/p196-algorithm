function buildCorrectedHead74Archive(baseline,baseWorkflow,hook,cfg,utf8,sha,gitBlob){
 let source=baseline,workflow=baseWorkflow;const patches=[],workflowPatches=[];
 const change=(which,label,old,next)=>{
   let s=which==="source"?source:workflow,at=s.indexOf(old);
   if(at<0||s.indexOf(old,at+old.length)>=0)throw Error("nonunique patch "+label);
   const p={label,sequential_offset:at,sequential_offset_utf8:utf8(s.slice(0,at)).length,old,new:next};
   s=s.slice(0,at)+next+s.slice(at+old.length);
   if(which==="source"){source=s;patches.push(p);}else{workflow=s;workflowPatches.push(p);}
 };
 change("source","corrected Head74 audit packet path",`PACKET = "${cfg.baseline_prefix}"`,`PACKET = "${cfg.prefix}"`);
 change("source","current original run carrier path",'CARRIER = "research/checkpoints/serotine95-head312-fourth-incoming4-gate/evidence/run-51812133932-1/original-byte-carrier"',`CARRIER = "${cfg.carrier}"`);
 const oldOriginal=source.match(/^ORIGINAL = \{[\s\S]*?\n\}/m)?.[0];if(!oldOriginal)throw Error("missing original");
 change("source","fixed original corrected-audit partial cohort",oldOriginal,"ORIGINAL = "+JSON.stringify(cfg.original,null,4));
 change("source","descriptive original run commit label","Archive unchanged original run 51812133932 evidence bytes; no proof execution","Archive unchanged original run 51821057275 evidence bytes; no proof execution");
 change("workflow","workflow case title","name: Archive Serotine95 original Head74 partial-progress bytes","name: Archive original Head74 corrected-audit partial cohort");
 change("workflow","fixed current request path",`- ${cfg.baseline_prefix}/REQUEST.json`,`- ${cfg.prefix}/REQUEST.json`);
 change("workflow","self-test current controller path",`python3 -u ${cfg.baseline_prefix}/archive_original.py --self-test`,`python3 -u ${cfg.prefix}/archive_original.py --self-test`);
 change("workflow","single first-acquisition current controller path",`python3 -u ${cfg.baseline_prefix}/archive_original.py --run`,`python3 -u ${cfg.prefix}/archive_original.py --run`);
 const pin=t=>{const bytes=utf8(t);return{bytes:bytes.length,sha256:sha(bytes),git_blob:gitBlob(bytes)};};
 const pins={source:pin(source),workflow:pin(workflow),hook:pin(hook)};
 const request={schema:"p196-r95-fixed-original-archive-request-v1",status:"UNFROZEN",root_control_review:null,repository:cfg.repo,branch:"research/serotine95-head74-partial-custody-20261224",original:cfg.original,carrier_prefix:cfg.carrier,workflow:".github/workflows/research-serotine95-head74-partial-archive.yml",proof_native_commands:0,artifact_download_attempts:1,publish_mode:"expected-head-nonforce-single-ref",expected_activation_parent_sha:null,controller_sha256:pins.source.sha256,hook_sha256:pins.hook.sha256,workflow_sha256:pins.workflow.sha256};
 pins.request=pin(JSON.stringify(request,null,2)+"\n");
 return{source,workflow,hook,request,patches,workflowPatches,pins};
}
