function reviewCoreFinal(S,H){
 const checks=[],ck=(label,pass,detail=null)=>checks.push({label,pass:!!pass,detail});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=k=>S[k].pin,str=k=>S[k].text,obj=k=>S[k].value;
 const P="research/checkpoints/494839-remaining97-core-two-source-verification",W=".github/workflows/p196_remaining97_core_two_source_verification.yml";
 const h=obj("handoff"),b=obj("boundary"),plan=obj("plan"),pr=obj("projection"),si=obj("stage_index"),fi=obj("index"),cfg=obj("inputs"),base=obj("inputs_template"),iv=obj("inputs_inverse"),wv=obj("workflow_inverse");
 const rowsHash=rows=>{
  const sorted=rows.slice().sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
  const chunks=sorted.map(x=>{const a=H.utf8((x.type==="tree"?"40000":x.mode)+" "+x.path+"\0"),z=Uint8Array.from(x.sha.match(/../g).map(h=>parseInt(h,16))),v=new Uint8Array(a.length+20);v.set(a);v.set(z,a.length);return v;});
  const n=chunks.reduce((s,x)=>s+x.length,0),head=H.utf8("tree "+n+"\0"),all=new Uint8Array(head.length+n);all.set(head);let at=head.length;for(const x of chunks){all.set(x,at);at+=x.length;}return H.sha1Bytes(all);
 };
 const leavesHash=fs=>{const rec=xs=>{const rows=[],groups=new Map();for(const f of xs){const i=f.path.indexOf("/");if(i<0)rows.push({path:f.path,mode:f.mode||"100644",type:"blob",sha:f.pin.git_blob});else{const k=f.path.slice(0,i);if(!groups.has(k))groups.set(k,[]);groups.get(k).push({...f,path:f.path.slice(i+1)});}}for(const[k,x]of groups)rows.push({path:k,mode:"040000",type:"tree",sha:rec(x)});return rowsHash(rows);};return rec(fs);};
 const changed=(a,z)=>{const A=new Map(a.map(x=>[x.path,x])),Z=new Map(z.map(x=>[x.path,x]));return[...new Set([...A.keys(),...Z.keys()])].filter(k=>!eq(A.get(k),Z.get(k))).sort();};
 for(const k of ["inputs_template","inputs","ready_inputs","workflow","ready_workflow","inputs_inverse","workflow_inverse","projection","plan","operative","binding"])
  ck("complete bytes "+k,eq(H.pin(str(k)),pin(k)));
 ck("complete inputs inverse before",iv.whole_before===str("inputs_template")&&eq(iv.baseline,pin("inputs_template")));
 ck("complete inputs inverse after",iv.whole_after===str("inputs")&&eq(iv.current,pin("inputs")));
 const cfg2=JSON.parse(str("inputs_template"));
 for(const op of iv.operations){ck("old binding "+op.key,Object.hasOwn(cfg2,op.key)===op.had_before&&(!op.had_before||eq(cfg2[op.key],op.before)));if(op.had_after)cfg2[op.key]=op.after;else delete cfg2[op.key];}
 ck("14 exact configuration fields",iv.operations.length===14&&new Set(iv.operations.map(x=>x.key)).size===14&&eq(cfg2,cfg));
 const expected=["source_stage_commit","source_stage_tree","tests","restoration_review","restoration_comparison","controller_review","controller_comparison","fixture_author","fixture_inverse","author_validation","fixture_review","fixture_comparison","template_review","template_comparison"];
 ck("only reviewed binding fields",eq(iv.operations.map(x=>x.key),expected));
 ck("workflow whole before pin",eq(H.pin(wv.whole_before),wv.baseline)&&wv.baseline.git_blob==="12195e57893b05c062cb1aa1055de38de74de2c6");
 ck("workflow whole after",wv.whole_after===str("workflow")&&eq(wv.current,pin("workflow")));
 ck("workflow one digest inverse",wv.whole_before.split(pin("inputs_template").sha256).length===2&&wv.whole_before.replace(pin("inputs_template").sha256,pin("inputs").sha256)===str("workflow"));
 ck("one inert ready literal",str("inputs").split('"ready": false').length===2);
 ck("ready only inputs inverse",str("inputs").replace('"ready": false','"ready": true')===str("ready_inputs"));
 ck("ready only workflow inverse",str("workflow").split(pin("inputs").sha256).length===2&&str("workflow").replace(pin("inputs").sha256,pin("ready_inputs").sha256)===str("ready_workflow"));
 ck("ready boolean boundary",cfg.ready===false&&obj("ready_inputs").ready===true);
 ck("frozen scope",eq(cfg.scope,base.scope)&&eq(cfg.scope,b.scope)&&eq(cfg.scope,pr.scope));
 ck("frozen limits",eq(cfg.limits,base.limits));
 ck("frozen exact source and controls",eq(cfg.controller,h.controller)&&eq(cfg.tests,h.fixture)&&eq(cfg.restoration,h.restoration)&&cfg.controller.git_blob==="9260cfb536b84ca16a95dd51bf4f5d22686e9555"&&cfg.tests.git_blob==="cb68dd52693aac07ae2c82427b34b85aea14a2f8"&&cfg.restoration.git_blob==="ebda6cd0aac1a854ddad501a1cbf8c82e490caa5");
 ck("closed independent reviews",cfg.fixture_review.git_blob==="c139da0c662bc35d4ee5be46c26f4c6c1862b73b"&&cfg.controller_review.git_blob==="ee4ecf2d8f1b16def967a4a92ccf0f2089509f04"&&cfg.template_review.git_blob==="3ca746228b1216917f2065db3f236e65286e8e5c");
 ck("fixed38 and scope2/45/47/4",cfg.required_synthetic_tests===38&&cfg.scope.subjects===2&&cfg.scope.original_dependencies===45&&cfg.scope.total_modules===47&&cfg.scope.new_source_axiom_commands===4);

 const ac=obj("actual_candidate"),as=obj("actual_stage");
 ck("actual candidate",ac.sha===h.candidate&&ac.tree.sha===h.tree&&ac.parents.length===1&&ac.parents[0].sha===h.sole_parent&&ac.sha===b.candidate&&ac.tree.sha===b.candidate_tree);
 ck("actual stage",as.sha===h.sole_parent&&as.tree.sha===h.stage_tree&&as.sha===cfg.source_stage_commit&&as.tree.sha===cfg.source_stage_tree&&as.parents.length===1&&as.parents[0].sha==="94e02521027d99c1847193d8da0a90341e6ce800");
 ck("plan parent and root",plan.parent_commit===as.sha&&plan.parent_tree===as.tree.sha&&plan.expected_root===ac.tree.sha);
 ck("81 stage and103 final files",si.files.length===81&&fi.files.length===103&&plan.owned_files.length===103);
 ck("stage owned tree",leavesHash(si.files)==="234d97215c04db1acc3e5d967e401663cb461b1e");
 ck("candidate owned tree",leavesHash(fi.files)===b.owned_tree&&b.owned_tree===plan.owned_tree);
 ck("candidate plan exact file records",eq(fi.files,plan.owned_files));
 const fm=new Map(fi.files.map(f=>[f.path,f]));
 for(const f of si.files){if(f.path==="gate/INPUTS.json")continue;const z=fm.get(f.path);ck("unchanged stage leaf "+f.path,!!z&&eq(f.pin,z.pin)&&f.mode===z.mode);}
 ck("changed inputs exact",eq(fm.get("gate/INPUTS.json").pin,pin("inputs")));
 const want=fi.files.filter(f=>!si.files.some(x=>x.path===f.path)).map(f=>P+"/"+f.path).concat([P+"/gate/INPUTS.json",W]).sort();
 const cmp=obj("actual_compare");ck("actual complete24 paths",cmp.too_large!==true&&cmp.files.length===24&&eq(cmp.files.map(x=>x.filename).sort(),want));
 for(const f of cmp.files)ck("actual change kind "+f.filename,f.status===(f.filename===P+"/gate/INPUTS.json"?"modified":"added"));
 const allowed={"research/checkpoints":["494839-remaining97-core-two-source-verification"],"research":["checkpoints"],".github/workflows":["p196_remaining97_core_two_source_verification.yml"],".github":["workflows"],"":[".github","research"]};
 for(const a of plan.ancestor_boundaries){
  ck("candidate ancestor hashes "+a.path,rowsHash(a.before.tree)===a.before.sha&&rowsHash(a.after.tree)===a.after.sha);
  const clean=xs=>xs.map(x=>({path:x.path,mode:x.mode,type:x.type,sha:x.sha}));
  ck("owned ancestor delta "+a.path,eq(changed(clean(a.before.tree),clean(a.after.tree)),allowed[a.path].slice().sort()));
 }
 const root=plan.ancestor_boundaries.find(a=>a.path==="");
 ck("actual candidate root binding",root.before.sha===as.tree.sha&&root.after.sha===ac.tree.sha);
 const actualAnc=new Map(plan.ancestor_boundaries.map(a=>[a.path,a.after]));
 const readyAnc=new Map(pr.ancestor_tree_records.map(a=>[a.path,a]));
 const readyFiles=fi.files.map(f=>f.path==="gate/INPUTS.json"?{...f,pin:pin("ready_inputs")}:f);
 ck("ready owned tree from all103 leaves",leavesHash(readyFiles)===pr.expected_ready_owned);
 for(const r of pr.owned_tree_records)ck("ready owned node "+r.path,rowsHash(r.tree)===r.sha);
 for(const r of pr.ancestor_tree_records){
  ck("ready ancestor hash "+r.path,rowsHash(r.tree)===r.sha);
  const before=actualAnc.get(r.path),clean=xs=>xs.map(x=>({path:x.path,mode:x.mode,type:x.type,sha:x.sha}));
  ck("ready owned ancestor delta "+r.path,!!before&&eq(changed(clean(before.tree),clean(r.tree)),allowed[r.path].slice().sort()));
 }
 const lookup=(path,leaf)=>readyAnc.get(path).tree.find(x=>x.path===leaf)?.sha;
 ck("ready owned linked",lookup("research/checkpoints","494839-remaining97-core-two-source-verification")===pr.expected_ready_owned);
 ck("ready ancestor links",lookup("research","checkpoints")===readyAnc.get("research/checkpoints").sha&&lookup("","research")===readyAnc.get("research").sha&&lookup(".github","workflows")===readyAnc.get(".github/workflows").sha&&lookup("",".github")===readyAnc.get(".github").sha);
 ck("ready workflow linked",lookup(".github/workflows","p196_remaining97_core_two_source_verification.yml")===pin("ready_workflow").git_blob);
 ck("exact ready root",readyAnc.get("").sha===pr.expected_ready_root&&pr.expected_ready_root===h.expected_ready_root&&pr.expected_ready_root==="f9962c5e1af657631d704a440a501ee4cf5013bc");
 ck("only two activation paths",eq(pr.changes.map(x=>x.path),[P+"/gate/INPUTS.json",W])&&pr.changes[0].before.git_blob===pin("inputs").git_blob&&pr.changes[0].after.git_blob===pin("ready_inputs").git_blob&&pr.changes[1].before.git_blob===pin("workflow").git_blob&&pr.changes[1].after.git_blob===pin("ready_workflow").git_blob);
 const op=obj("operative");ck("47 operative records",op.files.length===47&&op.counts.current_operative_paths===47);
 for(const x of op.files){const isW=x.path===W,z=isW?{pin:pin("workflow")}:fm.get(x.path.slice(P.length+1));ck("operative binding "+x.path,!!z&&eq(x.pin,z.pin));}
 const binding=obj("binding");ck("final binding record",eq(binding.inputs,pin("inputs"))&&eq(binding.controller,h.controller)&&eq(binding.fixture,h.fixture)&&eq(binding.restoration,h.restoration));
 ck("raw gates preserved",pr.raw_before_install_required===true&&binding.raw_before_install_required===true&&b.raw_payload_actions===0&&b.subject_invocations===0);
 return{schema:"p196-core97-root-final-boundary-comparison-v1",status:checks.every(x=>x.pass)?"PASS_EXACT_BOUNDARY":"FAILED_REVIEW",candidate:h.candidate,candidate_tree:h.tree,stage:h.sole_parent,expected_ready_root:pr.expected_ready_root,checks,checks_total:checks.length,passed:checks.filter(x=>x.pass).length,failures:checks.filter(x=>!x.pass),fixture_invocations:0,native_invocations:0,payload_actions:0};
}