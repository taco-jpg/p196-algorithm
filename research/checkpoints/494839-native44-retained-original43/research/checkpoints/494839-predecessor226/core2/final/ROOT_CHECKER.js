function reviewCorrectedCore(S,H) {
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const P="research/checkpoints/494839-remaining97-core-two-source-verification",W=".github/workflows/p196_remaining97_core_two_source_verification.yml";
 const pin=k=>S[k].pin,txt=k=>S[k].text,val=k=>S[k].value;
 const h=val("handoff"),b=val("boundary"),sp=val("stage_plan"),fp=val("plan"),pr=val("projection"),cfg=val("inputs"),stageCfg=val("stage_inputs"),oldCfg=val("old_inputs");
 const rowsHash=rows=>{
  const sorted=rows.slice().sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
  const chunks=sorted.map(x=>{const a=H.utf8((x.type==="tree"?"40000":x.mode)+" "+x.path+"\0"),z=Uint8Array.from(x.sha.match(/../g).map(h=>parseInt(h,16))),v=new Uint8Array(a.length+20);v.set(a);v.set(z,a.length);return v;});
  const n=chunks.reduce((s,x)=>s+x.length,0),head=H.utf8("tree "+n+"\0"),all=new Uint8Array(head.length+n);all.set(head);let at=head.length;for(const x of chunks){all.set(x,at);at+=x.length;}return H.sha1Bytes(all);
 };
 const leavesHash=fs=>{const rec=xs=>{const rows=[],groups=new Map();for(const f of xs){const i=f.path.indexOf("/");if(i<0)rows.push({path:f.path,mode:f.mode||"100644",type:"blob",sha:f.pin.git_blob});else{const k=f.path.slice(0,i);if(!groups.has(k))groups.set(k,[]);groups.get(k).push({...f,path:f.path.slice(i+1)});}}for(const[k,x]of groups)rows.push({path:k,mode:"040000",type:"tree",sha:rec(x)});return rowsHash(rows);};return rec(fs);};

 const map=fs=>new Map(fs.map(x=>[x.path,x]));
 const diff=(a,b)=>{const A=map(a),B=map(b);return [...new Set([...A.keys(),...B.keys()])].filter(k=>!eq(A.get(k),B.get(k))).sort();};
 const checkInverse=(key,before,after,expectedKeys)=>{
   const v=val(key),a=JSON.parse(txt(before));
   ck(key+" baseline",eq(v.baseline,pin(before)));ck(key+" current",eq(v.current,pin(after)));
   ck(key+" exact keys",eq(v.operations.map(x=>x.key),expectedKeys));
   for(const op of v.operations){ck(key+" old "+op.key,Object.hasOwn(a,op.key)===op.had_before&&(!op.had_before||eq(a[op.key],op.before)));a[op.key]=op.after;}
   ck(key+" whole forward reconstruction",JSON.stringify(a,null,2)+"\n"===txt(after));
   const z=JSON.parse(txt(after));for(const op of [...v.operations].reverse()){if(op.had_before)z[op.key]=op.before;else delete z[op.key];}
   ck(key+" whole reverse reconstruction",JSON.stringify(z,null,2)+"\n"===txt(before));
 };
 for(const k of ["stage_plan","plan","projection","stage_inputs","inputs","ready_inputs","workflow","ready_workflow","stage_inverse","inputs_inverse","workflow_inverse","operative"])ck("full bytes "+k,eq(H.pin(txt(k)),pin(k)));
 checkInverse("stage_inverse","old_inputs","stage_inputs",["ready","source_stage_commit","source_stage_tree","controller","tests","controller_review","controller_comparison","author_comparison","fixture_author","fixture_inverse","source_controller_inverses","author_validation","fixture_review","fixture_comparison","pre_native_failure_history","reused_closed_source_reviews"]);
 checkInverse("inputs_inverse","stage_inputs","inputs",["source_stage_commit","source_stage_tree","fixture_author","author_validation","fixture_review","fixture_comparison"]);
 ck("exact source stage",cfg.source_stage_commit===h.sole_parent&&cfg.source_stage_tree===h.stage_tree);
 ck("reviewed controls",cfg.controller.git_blob==="c7f1e777384c0a24c889eaf4cab772a6dde5de82"&&cfg.tests.git_blob==="35d4eb9415f5e0fd1bb2bc506531fd824b4399c7"&&cfg.restoration.git_blob==="ebda6cd0aac1a854ddad501a1cbf8c82e490caa5");
 ck("root narrow reviews bound",cfg.controller_review.git_blob==="1028fef3193eae2c803ce3668b7f0be285ab8f24"&&cfg.fixture_review.git_blob==="6b103fee2c064ff5d5fc5081a7f64dc40128aafb");
 ck("closed fixture author bound",cfg.fixture_author.git_blob==="ad648265109b3b38a9e35908765adf5cff3f0387");
 for(const k of ["scope","limits","toolchain","actions","restoration","qualification","source_packet","required_synthetic_tests","official_success_authentication_basis","selected_official_modules","late_metadata_bindings","selected_late_modules","recent_metadata_bindings","selected_recent_modules","additional_metadata_bindings","selected_additional_modules","additional_originals","current_recent_selection"])ck("frozen "+k,eq(cfg[k],oldCfg[k]));
 const wi=val("workflow_inverse");
 ck("stage workflow only digest",txt("old_workflow").split(pin("old_inputs").sha256).length===2&&txt("old_workflow").replace(pin("old_inputs").sha256,pin("stage_inputs").sha256)===wi.before);
 ck("final workflow exact inverse",eq(H.pin(wi.before),wi.baseline)&&eq(H.pin(wi.after),wi.current)&&wi.after===txt("workflow")&&wi.before.replace(pin("stage_inputs").sha256,pin("inputs").sha256)===wi.after);
 ck("single ready literal",txt("inputs").split('"ready": false').length===2&&txt("inputs").replace('"ready": false','"ready": true')===txt("ready_inputs"));
 ck("ready workflow only digest",txt("workflow").split(pin("inputs").sha256).length===2&&txt("workflow").replace(pin("inputs").sha256,pin("ready_inputs").sha256)===txt("ready_workflow"));
 ck("inert and ready flags",cfg.ready===false&&stageCfg.ready===false&&val("ready_inputs").ready===true);
 const oldFiles=val("old_plan").owned_files.map(x=>x.path==="gate/INPUTS.json"?{...x,pin:pin("old_inputs")}:x),sm=map(sp.owned_files),fm=map(fp.owned_files);
 ck("stage leaf count",sp.owned_files.length===126&&sm.size===126);
 ck("candidate leaf count",fp.owned_files.length===141&&fm.size===141);
 ck("all old original leaves preserved except reviewed controls",oldFiles.every(x=>["gate/controller.py","gate/tests.py","gate/INPUTS.json"].includes(x.path)||eq(sm.get(x.path)?.pin,x.pin)));
 ck("all stage leaves preserved except final INPUTS",sp.owned_files.every(x=>x.path==="gate/INPUTS.json"||eq(fm.get(x.path)?.pin,x.pin)));
 ck("stage controller fixture inputs exact",eq(sm.get("gate/controller.py").pin,cfg.controller)&&eq(sm.get("gate/tests.py").pin,cfg.tests)&&eq(sm.get("gate/INPUTS.json").pin,pin("stage_inputs")));
 ck("candidate controller fixture inputs exact",eq(fm.get("gate/controller.py").pin,cfg.controller)&&eq(fm.get("gate/tests.py").pin,cfg.tests)&&eq(fm.get("gate/INPUTS.json").pin,pin("inputs")));
 for(const s of b.subjects)ck("frozen Lean "+s.module,[...fm.values()].some(x=>eq(x.pin,s.source))&&[...map(oldFiles).values()].some(x=>eq(x.pin,s.source)));
 const compare=(name,actual,plan,before)=>{
   const expected=plan.changed_owned_files.map(x=>({path:P+"/"+x.path,status:x.status})).concat([{path:W,status:"modified"}]).sort((a,b)=>a.path.localeCompare(b.path));
   const observed=actual.files.map(x=>({path:x.filename,status:x.status})).sort((a,b)=>a.path.localeCompare(b.path));
   ck(name+" actual path delta",!actual.too_large&&actual.total_commits===1&&eq(expected,observed));
   const bm=map(before),nm=map(plan.owned_files);
   ck(name+" changed leaf set",eq(diff(before.map(x=>({path:x.path,pin:x.pin})),plan.owned_files.map(x=>({path:x.path,pin:x.pin}))),plan.changed_owned_files.map(x=>x.path).sort()));
   for(const x of plan.changed_owned_files)ck(name+" change pin "+x.path,eq(x.after,nm.get(x.path)?.pin)&&(x.status==="added"?!bm.has(x.path):eq(x.before,bm.get(x.path)?.pin)));
 };
 compare("stage",S.stage_compare,sp,oldFiles);compare("candidate",S.candidate_compare,fp,sp.owned_files);
 ck("stage actual ancestry",S.actual_stage.sha===h.sole_parent&&S.actual_stage.tree.sha===h.stage_tree&&eq(S.actual_stage.parents.map(x=>x.sha),[h.consumed_original_head]));
 ck("candidate actual ancestry",S.actual_candidate.sha===h.candidate&&S.actual_candidate.tree.sha===h.tree&&eq(S.actual_candidate.parents.map(x=>x.sha),[h.sole_parent]));
 ck("fresh original reference",S.actual_ref.object.sha===h.consumed_original_head&&h.consumed_original_head==="47fcde86aa9600fe9db2d3f9e7e30e3ed303ba9f");
 const allowed=new Map([["research/checkpoints",["494839-remaining97-core-two-source-verification"]],["research",["checkpoints"]],[".github/workflows",["p196_remaining97_core_two_source_verification.yml"]],[".github",["workflows"]],["",[".github","research"]]]);
 const verifyAnc=(label,rows,beforeRows)=>{
   const m=new Map(rows.map(x=>[x.path,x]));
   for(const x of rows){ck(label+" ancestor hash "+x.path,rowsHash(x.tree)===x.sha);if(beforeRows){const y=beforeRows.get(x.path);ck(label+" exact ancestor mutations "+x.path,eq(diff(y.tree,x.tree),allowed.get(x.path)));}}
   return m;
 };
 const verifyPlan=(label,p)=>{
   ck(label+" computed owned root",leavesHash(p.owned_files)===p.owned_tree);
   for(const x of p.owned_tree_records)ck(label+" owned tree "+x.path,rowsHash(x.tree)===x.sha);
   const before=new Map(p.ancestor_boundaries.map(x=>[x.path,x.before]));
   for(const x of p.ancestor_boundaries)ck(label+" before ancestor "+x.path,rowsHash(x.before.tree)===x.before.sha);
   const after=verifyAnc(label,p.ancestor_boundaries.map(x=>({...x.after,path:x.path})),before);
   ck(label+" root",after.get("").sha===p.expected_root);
   ck(label+" owned parent link",after.get("research/checkpoints").tree.find(x=>x.path==="494839-remaining97-core-two-source-verification").sha===p.owned_tree);
   ck(label+" workflow link",after.get(".github/workflows").tree.find(x=>x.path==="p196_remaining97_core_two_source_verification.yml").sha===p.actual_workflow.pin.git_blob);
   return after;
 };
 const sa=verifyPlan("stage",sp),fa=verifyPlan("candidate",fp);
 ck("plans bind actual roots",sp.expected_root===S.actual_stage.tree.sha&&fp.expected_root===S.actual_candidate.tree.sha);
 ck("plan roots chain",sp.ancestor_boundaries.find(x=>x.path==="").before.sha===val("old_projection").expected_ready_root&&fp.ancestor_boundaries.find(x=>x.path==="").before.sha===sp.expected_root);
 const rf=fp.owned_files.map(x=>x.path==="gate/INPUTS.json"?{...x,pin:pin("ready_inputs")}:x);
 ck("ready computed owned root",leavesHash(rf)===pr.expected_ready_owned);
 for(const x of pr.owned_tree_records)ck("ready owned tree "+x.path,rowsHash(x.tree)===x.sha);
 const ra=verifyAnc("ready",pr.ancestor_tree_records,fa);
 ck("ready owned link",ra.get("research/checkpoints").tree.find(x=>x.path==="494839-remaining97-core-two-source-verification").sha===pr.expected_ready_owned);
 ck("ready workflow link",ra.get(".github/workflows").tree.find(x=>x.path==="p196_remaining97_core_two_source_verification.yml").sha===pin("ready_workflow").git_blob);
 const checkLinks=(name,a)=>{for(const[parent,child]of[["research","checkpoints"],[".github","workflows"],["","research"],["",".github"]]){const childPath=parent?parent+"/"+child:child;ck(name+" ancestor child "+childPath,a.get(parent).tree.find(x=>x.path===child).sha===a.get(childPath).sha);}};
 checkLinks("stage",sa);checkLinks("candidate",fa);checkLinks("ready",ra);
 ck("exact ready root",ra.get("").sha===pr.expected_ready_root&&pr.expected_ready_root===h.expected_ready_root&&pr.expected_ready_root==="f8d3d45b334045e17534e10db276cc696ae58a10");
 ck("only two activation paths",eq(pr.changes.map(x=>x.path),[P+"/gate/INPUTS.json",W])&&eq(pr.changes[0].before,pin("inputs"))&&eq(pr.changes[0].after,pin("ready_inputs"))&&eq(pr.changes[1].before,pin("workflow"))&&eq(pr.changes[1].after,pin("ready_workflow")));
 const op=val("operative");ck("47 operative inputs",op.records.length===47&&op.missing.length===0);
 for(const x of op.records)ck("operative "+x.path,eq(x.pin,x.path===W?pin("workflow"):fm.get(x.path.slice(P.length+1))?.pin));
 ck("no current invocation credited",b.current_source_invocations===0&&b.current_fixture_invocations===0&&b.current_controller_invocations===0&&b.raw_operations===0&&b.ref_actions===0);
 return{schema:"p196-core97-corrected-root-boundary-comparison-v1",status:checks.every(x=>x.pass)?"PASS_EXACT_REPAIRED_BOUNDARY":"FAILED_REVIEW",candidate:h.candidate,candidate_tree:h.tree,source_stage:h.sole_parent,expected_reference:h.consumed_original_head,expected_ready_root:pr.expected_ready_root,checks,passed:checks.filter(x=>x.pass).length,failures:checks.filter(x=>!x.pass),subject_invocations:0,fixture_invocations:0,payload_actions:0};
}
