function reviewCore97ProofRepair(S,H){
 const rowsHash=rows=>{
  const sorted=rows.slice().sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
  const chunks=sorted.map(x=>{const a=H.utf8((x.type==="tree"?"40000":x.mode)+" "+x.path+"\0"),z=Uint8Array.from(x.sha.match(/../g).map(h=>parseInt(h,16))),v=new Uint8Array(a.length+20);v.set(a);v.set(z,a.length);return v;});
  const n=chunks.reduce((s,x)=>s+x.length,0),head=H.utf8("tree "+n+"\0"),all=new Uint8Array(head.length+n);all.set(head);let at=head.length;for(const x of chunks){all.set(x,at);at+=x.length;}return H.sha1Bytes(all);
 };
 const leavesHash=fs=>{const rec=xs=>{const rows=[],groups=new Map();for(const f of xs){const i=f.path.indexOf("/");if(i<0)rows.push({path:f.path,mode:f.mode||"100644",type:"blob",sha:f.pin.git_blob});else{const k=f.path.slice(0,i);if(!groups.has(k))groups.set(k,[]);groups.get(k).push({...f,path:f.path.slice(i+1)});}}for(const[k,x]of groups)rows.push({path:k,mode:"040000",type:"tree",sha:rec(x)});return rowsHash(rows);};return rec(fs);};



 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const v=k=>S[k].value,t=k=>S[k].text,p=k=>S[k].pin;
 const h=v("handoff"),b=v("boundary"),sp=v("stage_plan"),fp=v("candidate_plan"),pr=v("ready_projection"),cfg=v("final_inputs"),oldCfg=v("old_inputs"),R=v("restoration");
 const P=b.owned_prefix,W=b.workflow;
 const maps=xs=>new Map(xs.map(x=>[x.path,x]));
 const delta=(aa,bb)=>{const a=maps(aa),z=maps(bb);return [...new Set([...a.keys(),...z.keys()])].filter(k=>!eq(a.get(k),z.get(k))).sort();};
 function inverse(key,before,after,expected){
  const q=v(key),a=JSON.parse(t(before));
  ck(key+" pins",eq(q.before,p(before))&&eq(q.after,p(after)));
  ck(key+" exact field list",eq(q.operations.map(x=>x.key),expected));
  for(const op of q.operations){const had=op.before_exists??true;ck(key+" original "+op.key,Object.hasOwn(a,op.key)===had&&(!had||eq(a[op.key],op.before)));if(op.after_exists===false)delete a[op.key];else a[op.key]=op.after;}
  ck(key+" exact complete forward",JSON.stringify(a,null,2)+"\n"===t(after));
  const z=JSON.parse(t(after));for(const op of [...q.operations].reverse()){if(op.before_exists??true)z[op.key]=op.before;else delete z[op.key];}
  ck(key+" exact complete inverse",JSON.stringify(z,null,2)+"\n"===t(before));
 }
 inverse("restoration_inverse","old_restoration","restoration",["source_packet","subjects","source_reviews","prior_core97_native_failure","source_revision_predecessor_restoration"]);
 inverse("stage_inputs_inverse","old_inputs","stage_inputs",["ready","source_stage_commit","source_stage_tree","controller","tests","restoration","controller_review","controller_comparison","source_packet","fixture_author","fixture_inverse","source_controller_inverses","fixture_review","fixture_comparison","prior_core97_native_failure","source_revision_binding","source_revision_predecessor_inputs"]);
 inverse("final_inputs_inverse","stage_inputs","final_inputs",["source_stage_commit","source_stage_tree"]);
 ck("exact repaired Defs plus unchanged Consumer",eq(R.subjects.map(x=>x.source.git_blob),["67b4ae587241d203c9bd5ff897a6823b9d85a32e","8621505b6493bf6cb368a0afb31cfeaf03518a75"]));
 ck("current not invoked; prior failed/blocked retained",R.subjects.every(x=>x.status==="NOT_INVOKED")&&eq(R.subjects.map(x=>x.prior_status),["OFFICIAL_COMPILE_FAILED","BLOCKED_BY_FAILED_SUBJECT"]));
 ck("four original selectors retained",eq(R.subjects.map(x=>x.axiom_commands),v("old_restoration").subjects.map(x=>x.axiom_commands)));
 ck("all source types/imports/options preserved",R.subjects.every((x,i)=>{const z={...x},y={...v("old_restoration").subjects[i]};delete z.source;delete y.source;delete z.prior_status;delete y.prior_status;return eq(z,y);}));
 ck("historical source packet exact",eq(R.source_packet.previous_packet,v("old_restoration").source_packet));
 ck("consumed original bound",R.prior_core97_native_failure.run_id===52171389610&&R.prior_core97_native_failure.job_id===161327075068&&R.prior_core97_native_failure.authentication.git_blob==="a11b18d81fe3a4136c37a3e249b6edd1c0195c87"&&R.prior_core97_native_failure.original_consumed===true);
 for(const k of ["scope","limits","toolchain","actions","qualification","required_synthetic_tests","official_success_authentication_basis","selected_official_modules","late_metadata_bindings","selected_late_modules","recent_metadata_bindings","selected_recent_modules","additional_metadata_bindings","selected_additional_modules","additional_originals","current_recent_selection"])ck("frozen "+k,eq(cfg[k],oldCfg[k]));
 ck("exact controls",cfg.controller.git_blob==="a54a1423578fdd99833cf9d6678e56a2f6807693"&&cfg.tests.git_blob==="cf61ef2e87697d2aeaf96d3a875ccabbc668e601"&&eq(cfg.restoration,p("restoration")));
 ck("exact stage binding",cfg.source_stage_commit===h.stage&&cfg.source_stage_tree===h.stage_tree);
 for(const [before,after,ik]of [["old_workflow","stage_workflow","stage_workflow_inverse"],["stage_workflow","final_workflow","final_workflow_inverse"]]){const q=v(ik);ck(ik+" complete pins",eq(q.before,p(before))&&eq(q.after,p(after)));ck(ik+" exact digest-only replacement",t(before).split(q.old_digest).length===2&&t(before).replace(q.old_digest,q.new_digest)===t(after));}
 ck("only ready field changes",t("final_inputs").split('"ready": false').length===2&&t("final_inputs").replace('"ready": false','"ready": true')===t("ready_inputs"));
 ck("only ready workflow digest changes",t("final_workflow").split(p("final_inputs").sha256).length===2&&t("final_workflow").replace(p("final_inputs").sha256,p("ready_inputs").sha256)===t("ready_workflow"));
 ck("inert and ready flags",cfg.ready===false&&v("stage_inputs").ready===false&&v("ready_inputs").ready===true);
 const oldFiles=v("old_plan").owned_files.map(x=>x.path==="gate/INPUTS.json"?{...x,pin:p("old_inputs")}:x);
 function planCheck(label,plan,before,actual,actualCompare){
  const bm=maps(before),nm=maps(plan.owned_files),d=plan.changed_owned_files;
  ck(label+" exact changed leaf set",eq(delta(before.map(x=>({path:x.path,pin:x.pin})),plan.owned_files.map(x=>({path:x.path,pin:x.pin}))),d.map(x=>x.path).sort()));
  for(const x of d)ck(label+" leaf "+x.path,eq(x.after,nm.get(x.path)?.pin)&&(x.before===null?!bm.has(x.path):eq(x.before,bm.get(x.path)?.pin)));
  const expected=d.map(x=>({path:P+"/"+x.path,status:x.before===null?"added":"modified"})).concat([{path:W,status:"modified"}]).sort((a,b)=>a.path.localeCompare(b.path));
  const observed=actualCompare.files.map(x=>({path:x.filename,status:x.status})).sort((a,b)=>a.path.localeCompare(b.path));
  ck(label+" actual complete path delta",!actualCompare.too_large&&actualCompare.total_commits===1&&eq(expected,observed));
  ck(label+" complete owned root",leavesHash(plan.owned_files)===plan.owned_tree);
  for(const x of plan.owned_tree_records)ck(label+" owned tree "+x.path,rowsHash(x.tree)===x.sha);
  const after=new Map();
  for(const x of plan.ancestor_boundaries){ck(label+" ancestor before "+x.path,rowsHash(x.before.tree)===x.before.sha);ck(label+" ancestor after "+x.path,rowsHash(x.after.tree)===x.after.sha);after.set(x.path,x.after);}
  ck(label+" actual root",after.get("").sha===actual.tree.sha&&plan.expected_root===actual.tree.sha);
  ck(label+" owned parent link",after.get("research/checkpoints").tree.find(x=>x.path==="494839-remaining97-core-two-source-verification").sha===plan.owned_tree);
  ck(label+" workflow link",after.get(".github/workflows").tree.find(x=>x.path==="p196_remaining97_core_two_source_verification.yml").sha===plan.actual_workflow.pin.git_blob);
  for(const [parent,child]of [["research","checkpoints"],[".github","workflows"],["","research"],["",".github"]]){const q=parent?parent+"/"+child:child;ck(label+" child link "+q,after.get(parent).tree.find(x=>x.path===child).sha===after.get(q).sha);}
  return after;
 }
 const sa=planCheck("stage",sp,oldFiles,S.actual_stage,S.stage_compare),fa=planCheck("candidate",fp,sp.owned_files,S.actual_candidate,S.candidate_compare);
 ck("161 then167 unique owned leaves",sp.owned_files.length===161&&maps(sp.owned_files).size===161&&fp.owned_files.length===167&&maps(fp.owned_files).size===167);
 ck("exact actual parents",eq(S.actual_stage.parents.map(x=>x.sha),[h.expected_ref])&&eq(S.actual_candidate.parents.map(x=>x.sha),[h.stage]));
 ck("plan ancestor chain",sp.ancestor_boundaries.find(x=>x.path==="").before.sha===v("old_projection").expected_ready_root&&fp.ancestor_boundaries.find(x=>x.path==="").before.sha===sp.expected_root);
 ck("fresh current original reference",S.actual_ref.object.sha===h.expected_ref&&h.expected_ref==="aeb27a223f610128a0915295ea0bad9a267477b1");
 const finalMap=maps(fp.owned_files);
 for(const [path,key]of [["gate/INPUTS.json","final_inputs"],["gate/RESTORATION.json","restoration"]])ck("operative current "+path,eq(finalMap.get(path)?.pin,p(key)));
 const readyFiles=fp.owned_files.map(x=>x.path==="gate/INPUTS.json"?{...x,pin:p("ready_inputs")}:x);
 const ownedReady=leavesHash(readyFiles),readyRows=new Map([...fa].map(([k,x])=>[k,{...x,tree:x.tree.map(y=>({...y}))}]));
 ck("ready complete owned tree",ownedReady===pr.expected_ready_owned_tree);
 readyRows.get("research/checkpoints").tree.find(x=>x.path==="494839-remaining97-core-two-source-verification").sha=ownedReady;
 readyRows.get(".github/workflows").tree.find(x=>x.path==="p196_remaining97_core_two_source_verification.yml").sha=p("ready_workflow").git_blob;
 for(const path of ["research/checkpoints","research",".github/workflows",".github",""]){
  if(path==="research")readyRows.get(path).tree.find(x=>x.path==="checkpoints").sha=readyRows.get("research/checkpoints").sha;
  if(path===".github")readyRows.get(path).tree.find(x=>x.path==="workflows").sha=readyRows.get(".github/workflows").sha;
  if(path===""){readyRows.get(path).tree.find(x=>x.path==="research").sha=readyRows.get("research").sha;readyRows.get(path).tree.find(x=>x.path===".github").sha=readyRows.get(".github").sha;}
  readyRows.get(path).sha=rowsHash(readyRows.get(path).tree);
  ck("ready ancestor "+path,pr.ancestor_binding.find(x=>x.path===path).after===readyRows.get(path).sha);
 }
 ck("exact sole ready root",readyRows.get("").sha===h.expected_ready_tree&&h.expected_ready_tree==="b1e7b610b00dfc73cc2ab424adaae5df1af08aae");
 ck("exact two activation paths",eq(pr.exact_two_path_delta,[{path:P+"/gate/INPUTS.json",mode:"100644",type:"blob",sha:p("ready_inputs").git_blob},{path:W,mode:"100644",type:"blob",sha:p("ready_workflow").git_blob}]));
 const op=v("operative_inventory");ck("46 owned plus actual workflow",op.inputs.length===46&&op.total===47&&op.actual_workflow.pin.git_blob===p("final_workflow").git_blob);
 for(const x of op.inputs)ck("operative "+x.path,eq(finalMap.get(x.path)?.pin,x.pin));
 ck("no current activation or proof acceptance",h.activation_count===0&&h.new_native_invocations===0&&!h.canonical_acceptance&&!h.ledger_adoption);
 return{schema:"p196-core97-proof-repair-root-boundary-comparison-v1",candidate:h.candidate,tree:h.candidate_tree,expected_ref:h.expected_ref,expected_ready_root:h.expected_ready_tree,checks,passed:checks.filter(x=>x.pass).length,failures:checks.filter(x=>!x.pass),native_invocations:0};

}
