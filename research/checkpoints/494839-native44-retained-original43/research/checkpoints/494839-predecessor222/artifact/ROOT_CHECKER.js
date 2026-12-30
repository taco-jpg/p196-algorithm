function reviewHead13FinalBoundary(S,H){
"use strict";
const checks=[];const ck=(pass,label,detail=null)=>{checks.push({label,pass:pass===true,detail});};
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const str=k=>S[k].text, obj=k=>S[k].value, pin=k=>S[k].pin;
const P="research/checkpoints/494839-head13-data-original-artifact-custody";
const W=".github/workflows/p196_head13_data_original_artifact_custody.yml";
const stage=obj("stage"),b=obj("boundary"),h=obj("handoff");
const rowsHash=rows=>{
 const sorted=rows.slice().sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
 const chunks=sorted.map(x=>{const pre=H.utf8((x.type==="tree"?"40000":x.mode)+" "+x.path+"\0"),sha=Uint8Array.from(x.sha.match(/../g).map(h=>parseInt(h,16))),v=new Uint8Array(pre.length+20);v.set(pre);v.set(sha,pre.length);return v;});
 const n=chunks.reduce((s,x)=>s+x.length,0),head=H.utf8("tree "+n+"\0"),all=new Uint8Array(head.length+n);all.set(head);let o=head.length;for(const a of chunks){all.set(a,o);o+=a.length;}return H.sha1Bytes(all);
};
const leavesHash=files=>{
 const rec=xs=>{const direct=[],groups=new Map();for(const f of xs){const i=f.path.indexOf("/");if(i<0)direct.push({path:f.path,mode:f.mode||"100644",type:"blob",sha:f.git_blob});else{const k=f.path.slice(0,i);if(!groups.has(k))groups.set(k,[]);groups.get(k).push({...f,path:f.path.slice(i+1)});}}for(const [p,v] of groups)direct.push({path:p,mode:"040000",type:"tree",sha:rec(v)});return rowsHash(direct);};return rec(files);
};
const substitute=(rows,path,sha)=>rows.map(x=>x.path===path?{...x,sha}:x);
const map=files=>new Map(files.map(x=>[x.path,x]));
const changed=(a,z)=>{const A=map(a),Z=map(z);return [...new Set([...A.keys(),...Z.keys()])].filter(k=>!eq(A.get(k),Z.get(k)));};
for(const key of ["inputs_template","workflow_template","inputs_bound","workflow_bound","inputs_final","workflow_final","inputs_ready","workflow_ready","binding_inverse","final_inverse","ready_projection","history","reader"]){
 ck(eq(H.pin(str(key)),pin(key)),"FULL_TEXT_IDENTITY",{key,pin:pin(key)});
}
const ib=obj("inputs_template"),bound=obj("inputs_bound"),fin=obj("inputs_final"),ready=obj("inputs_ready");
const inv1=obj("binding_inverse"),inv2=obj("final_inverse");
for(const [inv,before,after,fieldA,fieldZ] of [[inv1,"inputs_template","inputs_bound","complete_before","complete_after"],[inv2,"inputs_bound","inputs_final","whole_before","whole_after"]]){
 ck(inv[fieldA]===str(before)&&inv[fieldZ]===str(after),"COMPLETE_INVERSE_BYTES",{before,after});
 ck(eq(inv.before,pin(before))&&eq(inv.after,pin(after)),"COMPLETE_INVERSE_PINS",{before,after});
 const v=JSON.parse(str(before));for(const f of inv.fields){ck(eq(v[f.key],f.before),"INVERSE_OLD_FIELD",{key:f.key});v[f.key]=f.after;}
 ck(eq(v,obj(after)),"INVERSE_FIELDS_EXHAUST_CHANGE",{before,after});
}
ck(eq(inv1.fields.map(x=>x.key),["tests","fixture_peer","fixture_author","author_validation"]),"ONLY_FOUR_FIXTURE_BINDINGS");
ck(eq(inv2.fields.map(x=>x.key),["source_stage_commit","source_stage_tree","baseline_provenance"]),"ONLY_STAGE_AND_HISTORY_FIELDS");
ck(eq(fin.tests,h.fixture)&&eq(fin.fixture_peer,h.fixture_peer)&&eq(fin.reader,h.reader)&&eq(fin.source_peer,h.reader_peer),"CLOSED_SOURCE_AND_FIXTURE_PINS");
ck(fin.source_stage_commit===stage.stage&&fin.source_stage_tree===stage.tree,"EXACT_STAGE_LOCATORS");
const hist=fin.baseline_provenance.whole_predecessor_inputs_json;
ck(typeof hist==="string"&&eq(JSON.parse(hist),bound.baseline_provenance.whole_predecessor_inputs),"LOSSLESS_HISTORY_JSON");
ck(eq(H.pin(hist),fin.baseline_provenance.inputs),"EXACT_HISTORY_ORIGINAL_BYTES");
const oldHist={...bound.baseline_provenance};delete oldHist.whole_predecessor_inputs;
const newHist={...fin.baseline_provenance};delete newHist.whole_predecessor_inputs_json;
ck(eq(oldHist,newHist),"OTHER_HISTORY_FIELDS_UNCHANGED");
ck(!/baseline_provenance|whole_predecessor_inputs/.test(str("reader")),"HISTORY_IS_NONOPERATIVE_TO_READER");
ck(str("inputs_final").split('"ready": false').length===2,"UNIQUE_INERT_READY_LITERAL");
ck(str("inputs_final").replace('"ready": false','"ready": true')===str("inputs_ready"),"READY_ONLY_TEXT_INVERSE");
ck(fin.ready===false&&ready.ready===true,"READY_BOOL_ONLY");
for(const [x,y,u,v] of [["workflow_template","workflow_bound","inputs_template","inputs_bound"],["workflow_bound","workflow_final","inputs_bound","inputs_final"],["workflow_final","workflow_ready","inputs_final","inputs_ready"]]){
 ck(str(x).split(pin(u).sha256).length===2&&str(x).replace(pin(u).sha256,pin(v).sha256)===str(y),"WORKFLOW_DIGEST_ONLY",{x,y});
}
ck(fin.required_synthetic_tests===12&&fin.current_archive_transfer_ordinal===1&&fin.maximum_current_archive_requests===1,"FIXED12_SINGLE_ARCHIVE");
ck(fin.target.run_id===52151809222&&fin.target.job_id===161264242094&&fin.target.run_attempt===1&&fin.target.artifact_id===17993445260,"EXACT_ORIGINAL_TARGET");
ck(fin.target.archive_bytes===112303913&&fin.target.archive_sha256==="4b3db3ca478652b13fd47ac75f080ab57b8c0cc51b1da1d4aab9f32af62d93c1","EXACT_ARCHIVE_IDENTITY");
ck(fin.target.data_source.git_blob==="a7d58d0625dc8a6ec1dabdf0d8b2a353c5ee93a9"&&fin.target.data_object.git_blob==="ee0882f387cffd727f911fd5e93841570b98aa15","EXACT_EXISTING_DATA_SOURCE_OBJECT");
for(const key of ["original_job_log_requests","Lean_invocations","source_invocations","raw_object_gzip_decodes","object_installations","Git_ref_changes"])ck(fin[key]===0,"NO_ADDITIONAL_OPERATION",{key});
ck(fin.limits.controller_wall_seconds===1080&&fin.limits.outer_wall_minutes===20&&fin.limits.address_space_bytes===2147483648&&fin.limits.maximum_network_requests===224&&fin.limits.maximum_git_blob_writes===96,"UNCHANGED_EXECUTION_LIMITS");
const stageCommit=obj("actual_stage"),candidate=obj("actual_candidate");
ck(stageCommit.sha===stage.stage&&stageCommit.tree.sha===stage.tree&&stageCommit.parents.length===1&&stageCommit.parents[0].sha==="94e02521027d99c1847193d8da0a90341e6ce800","ACTUAL_STAGE_COMMIT");
ck(candidate.sha===b.candidate&&candidate.tree.sha===b.candidate_tree&&candidate.parents.length===1&&candidate.parents[0].sha===stage.stage,"ACTUAL_CANDIDATE_COMMIT");
ck(h.candidate.sha===b.candidate&&h.candidate.tree===b.candidate_tree&&h.stage.sha===stage.stage,"HANDOFF_ACTUAL_BINDING");
ck(stage.files.length===142&&b.files.length===149,"EXACT_FILE_COUNTS");
ck(leavesHash(stage.files)===stage.owned_tree,"STAGE_ALL142_LEAF_TREE");
const A=new Map(stage.files.map(x=>[x.path,x])),Z=new Map(b.files.map(x=>[x.path,x]));
let preserved=0;for(const [path,f] of A){if(path==="gate/INPUTS.json")continue;const z=Z.get(path);ck(!!z&&z.git_blob===f.git_blob&&z.bytes===f.bytes&&z.sha256===f.sha256,"PRESERVED_STAGE_LEAF",{path});preserved++;}
ck(preserved===141,"ALL141_STAGE_LEAVES_PRESERVED");
const anc=Object.fromEntries(b.ancestor_boundaries.map(x=>[x.name,x]));
const allowed={root:[".github","research"],research:["checkpoints"],checkpoints:["494839-head13-data-original-artifact-custody"],github:["workflows"],workflows:["p196_head13_data_original_artifact_custody.yml"]};
for(const [name,x] of Object.entries(anc)){
 ck(x.before.truncated===false&&x.after.truncated===false,"COMPLETE_ANCESTOR",{name});
 ck(rowsHash(x.before.tree)===x.before.sha&&rowsHash(x.after.tree)===x.after.sha,"ANCESTOR_OBJECT_HASH",{name});
 const a=x.before.tree.map(y=>({path:y.path,mode:y.mode,type:y.type,sha:y.sha})),z=x.after.tree.map(y=>({path:y.path,mode:y.mode,type:y.type,sha:y.sha}));
 ck(eq(changed(a,z).sort(),allowed[name].slice().sort()),"ONLY_OWNED_ANCESTOR_DELTA",{name});
}
const owned=leavesHash(b.files);
ck(anc.checkpoints.after.tree.find(x=>x.path==="494839-head13-data-original-artifact-custody").sha===owned,"CANDIDATE_ALL149_LEAF_TREE");
ck(anc.root.before.sha===stage.tree&&anc.root.after.sha===b.candidate_tree,"ANCESTOR_ROOT_ACTUAL_COMMITS");
ck(anc.root.after.tree.find(x=>x.path==="research").sha===anc.research.after.sha&&anc.research.after.tree.find(x=>x.path==="checkpoints").sha===anc.checkpoints.after.sha,"RESEARCH_CHAIN");
ck(anc.root.after.tree.find(x=>x.path===".github").sha===anc.github.after.sha&&anc.github.after.tree.find(x=>x.path==="workflows").sha===anc.workflows.after.sha,"WORKFLOW_CHAIN");
ck(anc.workflows.after.tree.find(x=>x.path===W.split("/").pop()).sha===pin("workflow_final").git_blob,"ACTUAL_INERT_WORKFLOW");
const comp=obj("actual_compare");const expected=new Map();
for(const f of b.files)if(!A.has(f.path))expected.set(P+"/"+f.path,"added");
expected.set(P+"/gate/INPUTS.json","modified");expected.set(W,"added");
ck(comp.status==="ahead"&&comp.ahead_by===1&&comp.behind_by===0&&comp.total_commits===1&&!comp.too_large,"EXACT_ONE_COMMIT_COMPARE");
ck(comp.files.length===9&&expected.size===9,"EXACT_NINE_DIFF_PATHS");
for(const f of comp.files)ck(expected.get(f.filename)===f.status,"ACTUAL_COMPARE_PATH",{path:f.filename,status:f.status});
const rOwned=leavesHash(b.files.map(x=>x.path==="gate/INPUTS.json"?{...x,git_blob:pin("inputs_ready").git_blob}:x));
const rCheck=rowsHash(substitute(anc.checkpoints.after.tree,"494839-head13-data-original-artifact-custody",rOwned));
const rResearch=rowsHash(substitute(anc.research.after.tree,"checkpoints",rCheck));
const rWork=rowsHash(substitute(anc.workflows.after.tree,W.split("/").pop(),pin("workflow_ready").git_blob));
const rGit=rowsHash(substitute(anc.github.after.tree,"workflows",rWork));
const rRoot=rowsHash(substitute(substitute(anc.root.after.tree,"research",rResearch),".github",rGit));
ck(rRoot===h.ready_root&&rRoot===b.ready.expected_root,"INDEPENDENT_EXACT_READY_TREE",{rRoot});
ck(eq(obj("ready_projection").paths,[P+"/gate/INPUTS.json",W]),"EXACT_TWO_READY_PATHS");
ck(b.invocations.artifact===0&&b.invocations.reader===0&&b.invocations.Lean===0&&b.invocations.ref_mutations===0,"UNCONSUMED_BOUNDARY");
return{schema:"p196-head13-artifact-root-final-boundary-review-v1",status:checks.every(x=>x.pass)?"PASS_READY_BOUNDARY_ONLY":"FAIL",counts:{passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},checks,stage:stage.stage,candidate:b.candidate,candidate_tree:b.candidate_tree,ready_root:rRoot,scope:"Reuse the closed reader129, fixture1497 and template100 reviews. Review only the concrete fixture bindings, lossless history representation, stage/candidate trees and exact ready/hash-only activation. No artifact, log, fixture, native, raw decode or ref mutation occurs.",qualification:"Hosted AST and all12 synthetic cases must pass before the one exact original artifact request. No raw object identity or installation conclusion is granted."};
}
