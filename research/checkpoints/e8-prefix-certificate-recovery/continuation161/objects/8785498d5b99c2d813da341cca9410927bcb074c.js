function verifyLeading716(input,G,H){
 const checks=[];const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const check=(name,condition,detail)=>{if(!condition)throw Error(name);checks.push({check:name,result:"PASS",detail:detail===undefined?null:detail});};
 const texts=input.texts,J=k=>JSON.parse(texts[k]),pin=k=>G.textPin(texts[k]);
 for(const [key,expected]of Object.entries(input.pins))check("complete input identity "+key,eq(pin(key),expected),expected);
 const c=J("config"),a=J("actual_admission"),outer=J("current_outer"),old=J("baseline_outer"),inv=J("inverse"),api=J("api"),rt=J("runtime"),plan=J("frozen_plan"),src=J("source_api"),req=J("required101"),map=J("crop_map"),oldMap=J("original622_map"),deps=J("source_dependencies"),canonical=J("canonical_inputs");
 check("fixed parent exact",c.fixed_parent.commit==="56dfd482dec20793023f53be5616e91c595fec6a"&&c.fixed_parent.tree==="1c0a784894b72a51c2ce7b62cd8c7def5497a12e",c.fixed_parent);
 check("actually successful Prefix baseline",eq(J("baseline_adoption").producer,{head:c.baseline.head,run:c.baseline.run,job:c.baseline.job,attempt:1,conclusion:"success"}),c.baseline);
 check("baseline execution canonical commit",canonical.baseline_commit.sha===c.baseline.head&&canonical.baseline_commit.tree.sha===c.baseline.tree&&canonical.baseline_commit.parents.length===1,"actual executed Prefix");
 check("parent execution canonical commit",canonical.parent_commit.sha===c.fixed_parent.commit&&canonical.parent_commit.tree.sha===c.fixed_parent.tree,"fixed ROOT152");
 const generate=eval("("+texts.generator+")"),generated=generate(c,{wrapper:texts.baseline_wrapper,outer:texts.baseline_outer,workflow:texts.baseline_workflow},G);
 for(const role of ["wrapper","outer","workflow"])check("exact reproducible "+role,generated[role]===texts["current_"+role],pin("current_"+role));
 check("exact reproducible inverse",eq(generated.inverse,inv),pin("inverse"));
 for(const role of ["wrapper","workflow"]){
  let forward=texts["baseline_"+role],reverse=texts["current_"+role];
  const groups=inv.text_groups.filter(g=>g.role===role);
  for(const g of groups){check("literal count "+role+" "+g.name,forward.split(g.before).length-1===g.count,g.count);forward=forward.split(g.before).join(g.after);}
  for(const g of [...groups].reverse()){check("reverse count "+role+" "+g.name,reverse.split(g.after).length-1===g.count,g.count);reverse=reverse.split(g.after).join(g.before);}
  check("complete forward "+role,forward===texts["current_"+role],groups.length);
  check("complete reverse "+role,reverse===texts["baseline_"+role],groups.length);
 }
 function patch(obj,groups,reverse){obj=JSON.parse(JSON.stringify(obj));for(const g of reverse?[...groups].reverse():groups){let at=obj;for(const k of g.path.slice(0,-1))at=at[k];const k=g.path[g.path.length-1];check("JSON "+(reverse?"reverse ":"forward ")+g.path.join("."),eq(at[k],reverse?g.after:g.before),g.path);at[k]=JSON.parse(JSON.stringify(reverse?g.before:g.after));}return obj;}
 check("whole JSON forward exact",JSON.stringify(patch(old,inv.json_groups,false),null,2)+"\n"===texts.current_outer,inv.json_groups.length);
 check("whole JSON reverse exact",JSON.stringify(patch(outer,inv.json_groups,true),null,2)+"\n"===texts.baseline_outer,inv.json_groups.length);
 const extract=eval("("+texts.header_extractor+")");
 let count=0,unchanged=0;
 for(const file of api.function_files){
  const role=file.role,before=texts[role==="wrapper"?"baseline_wrapper":"helper_"+role],after=texts[role==="wrapper"?"current_wrapper":"helper_"+role];
  check("full definition file before "+role,eq(G.textPin(before),file.before),file.before);
  check("full definition file after "+role,eq(G.textPin(after),file.after),file.after);
  const bs=extract(before,G),as=extract(after,G);check("all function names "+role,eq(bs.map(x=>x.name),as.map(x=>x.name)),bs.length);
  for(let i=0;i<bs.length;i++){
   const row=api.functions.find(x=>x.role===role&&x.name===bs[i].name);check("complete API row "+role+"."+bs[i].name,!!row&&eq(row.before,bs[i])&&eq(row.after,as[i]),null);
   for(const [side,s,full]of [["before",bs[i],before],["after",as[i],after]]){
    check("exact signature slice "+role+"."+s.name+"."+side,full.slice(s.start_utf16,s.header_end_utf16)===s.header&&s.header_end_utf16===s.start_utf16+s.header.length&&!s.header.endsWith("\n"),s.header);
    check("exact full body slice "+role+"."+s.name+"."+side,full.slice(s.start_utf16,s.end_utf16)===s.text&&eq(G.textPin(s.text),s.pin),s.pin);
   }
   check("unchanged signature "+role+"."+bs[i].name,bs[i].header===as[i].header,bs[i].header);
   if(bs[i].text===as[i].text){unchanged++;}else check("only common schema body changed",role==="wrapper"&&bs[i].name==="common","exact inverse above");
   count++;
  }
 }
 check("65 complete function declarations",count===65&&api.function_count===65,65);
 check("64 exact function bodies",unchanged===64&&api.unchanged_function_count===64,64);
 check("inline alarm header excludes statement",api.functions.find(x=>x.role==="wrapper"&&x.name==="alarm").after.header==="def alarm(signum, frame):","exclusive colon");
 for(const [key,p]of Object.entries(J("baseline_packet").selected_controls.helpers))check("unchanged complete helper "+key,eq(pin("helper_"+key),p),p);
 check("all resource ceilings unchanged",eq(outer.limits,old.limits)&&eq(plan.limits,old.limits.original_proof_stage_limits),outer.limits);
 check("runtime artifact unchanged",eq(outer.runtime_artifact,old.runtime_artifact),outer.runtime_artifact);
 check("complete Crop transport unchanged",eq(outer.intake_transport,old.intake_transport),old.intake_transport);
 check("exact accepted input everywhere",eq(outer.accepted_input,old.accepted_input)&&eq(outer.accepted_input,a.actual_input)&&eq(outer.accepted_input,plan.native_input),outer.accepted_input);
 check("623 actual input records",Object.keys(map).length===623,623);
 check("622 original records",Object.keys(oldMap).length===622,622);
 for(const [name,record]of Object.entries(oldMap))check("full original622 preservation "+name,eq(record,map[name]),record.source_sha256);
 const crop="P196.NeutralNineCap.EightBulkLeftBoundaryCropClock";
 check("sole Crop addition",eq(Object.keys(map).filter(x=>!(x in oldMap)),[crop]),crop);
 const required=Object.keys(req.records).sort(),pending=new Set();
 function visit(name){if(pending.has(name))return;check("actual project dependency exists "+name,!!map[name],null);pending.add(name);for(const d of map[name].imports||[])if(d.startsWith("P196."))visit(d);}
 for(const m of plan.target_order)for(const d of plan.modules[m].imports)visit(d);
 check("complete transitive required101 closure",eq([...pending].sort(),required)&&required.length===101,101);
 for(const name of required){
  check("whole required101 record "+name,eq(req.records[name],map[name]),map[name].object_sha256);
  check("source dependency record "+name,eq(deps.records[name],map[name]),map[name].source_sha256);
 }
 check("required original100 plus Crop",req.original_record_count===100&&req.accepted_crop_count===1&&deps.original100_count===100,101);
 check("no target already in accepted forest",a.target_order.every(m=>!(m in map)),"one new module only");
 check("one target and two endpoints",eq(plan.target_order,a.target_order)&&plan.target_order.length===1&&a.endpoints.length===2&&outer.proof.target_count===1&&outer.proof.endpoint_count===2&&eq(outer.proof.endpoint_counts,[2]),a.endpoints);
 check("exact source identity",eq(pin("source"),a.source)&&eq(a.source,c.source)&&eq(a.source,src.source),a.source);
 const mod=plan.modules[a.target_order[0]];
 check("source binding actual plan",mod.sha256===a.source.sha256&&mod.bytes===a.source.bytes&&eq(mod.endpoints,a.endpoints)&&eq(mod.imports,[crop]),mod);
 check("all options exact",eq(mod.options,["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 4000000","set_option maxRecDepth 1000"]),mod.options);
 check("raw source forbidden-token policy",!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(texts.source),"unchanged gate policy");
 const sourceNamespace=[...texts.source.matchAll(/^namespace (.+)$/gm)].map(x=>x[1]);check("single exact source namespace",eq(sourceNamespace,["NeutralNineCap.EightBulkSevenSixteenSecondCover"]),sourceNamespace);check("two exact print axioms directives",eq([...texts.source.matchAll(/^#print axioms (.+)$/gm)].map(x=>sourceNamespace[0]+"."+x[1]),a.endpoints),a.endpoints);
 for(const t of src.public_types){check("complete public type "+t.name,texts.source.slice(t.start_utf16,t.end_utf16)===t.statement&&eq(G.textPin(t.statement),t.pin),t.pin);check("public endpoint selected "+t.name,a.endpoints.includes(t.name),t.name);}
 for(const d of src.declarations)check("complete own declaration "+d.name,texts.source.slice(d.start_utf16,d.end_utf16)===d.definition&&eq(G.textPin(d.definition),d.definition_pin)&&eq(G.textPin(d.header),d.header_pin),d.definition_pin);
 check("current source genuine same bytes",eq(J("source_genuine").source,a.source)&&J("source_genuine").compiled===false,"source review reused");
 const freeze=J("freeze");check("full freeze reproduced from admission",eq(freeze,a.actual_freeze)&&eq(pin("freeze"),a.source_preparation.source_freeze),pin("freeze"));
 check("exact local source tuple",outer.proof.source_commit===freeze.source_commit&&outer.proof.source_tree===freeze.source_tree,"bundle-only local identity");
 check("exact frozen plan",eq(pin("frozen_plan"),a.source_plan)&&outer.proof.plan_sha256===a.source_plan.sha256&&outer.proof.plan_bytes===a.source_plan.bytes&&outer.proof.plan_path===freeze.source_plan.path,a.source_plan);
 check("bundle metadata complete",c.bundle.git_blob===a.bundle.git_blob_sha&&c.bundle.bytes===freeze.bundle.bytes&&c.bundle.sha256===freeze.bundle.sha256&&outer.proof.source_bundle.sha256===c.bundle.sha256&&outer.proof.source_bundle.bytes===c.bundle.bytes,c.bundle);
 check("same pinned compiler",outer.proof.compiler_sha256===old.proof.compiler_sha256&&outer.proof.compiler_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",outer.proof.compiler_sha256);
 check("same official checker",outer.proof.checker_sha256===old.proof.checker_sha256&&outer.proof.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9",outer.proof.checker_sha256);
 for(const [field,key]of [["runner_sha256","helper_gate"],["utility_sha256","helper_utility"],["intake_sha256","helper_validator"]])check("exact installed control "+field,plan[field]===pin(key).sha256,plan[field]);
 for(const installation of plan.seven_sixteen_crop623_staging.source_control_installations){const w=J("staging").writes.find(x=>x.path===installation.path);check("actual staged support "+installation.role,!!w&&w.sha256===installation.sha256&&w.bytes===installation.bytes,installation.path);}
 check("36 complete changed files",J("source_changed").files.length===36,36);
 check("33 complete staged writes",J("staging").writes.length===33,33);
 const selectors=[...texts.current_workflow.matchAll(/^            \/([^\n]+)$/gm)].map(x=>x[1]).sort();
 check("all 87 sparse selectors exact",eq(selectors,rt.paths.map(x=>x.path).sort())&&selectors.length===87,87);
 check("all 78 inherited paths preserved",rt.inherited===78&&rt.new_controls===9&&rt.count===87,{inherited:78,new:9});
 for(const n of [...canonical.parent.nodes,...canonical.executed_baseline.nodes])check("canonical full tree "+n.path+" "+n.sha,G.treeHash(n.entries)===n.sha,n.sha);
 const bmap=new Map(canonical.executed_baseline.paths.map(x=>[x.path,x]));
 for(const row of J("baseline_runtime").paths){const actual=bmap.get(row.path),expected=row.pin?.git_blob||row.entry.sha;check("actual executed baseline leaf "+row.path,actual?.exists&&actual.entry.sha===expected,expected);}
 for(const row of rt.paths){
  check("runtime leaf complete descriptor "+row.path,/^[a-f0-9]{40}$/.test(row.pin.git_blob)&&/^[a-f0-9]{64}$/.test(row.pin.sha256)&&Number.isInteger(row.pin.bytes)&&row.mode==="100644"&&row.type==="blob",row.pin);
  if(row.origin==="UNCHANGED_EXACT_ROOT152_LEAF"){
   const p=canonical.parent.paths.find(x=>x.path===row.path),b=bmap.get(row.path);
   check("same inherited runtime leaf "+row.path,!!p?.exists&&p.entry.sha===row.pin.git_blob&&p.entry.size===row.pin.bytes&&p.entry.sha===b.entry.sha,row.pin.git_blob);
  }
 }
 check("workflow current plan digest",texts.current_workflow.includes("WRAPPER_PLAN_SHA256: '"+pin("current_outer").sha256+"'"),pin("current_outer"));
 check("workflow current wrapper guard",texts.current_workflow.includes("plan['wrapper']['sha256']=='"+pin("current_wrapper").sha256+"'")&&texts.current_workflow.includes("plan['wrapper']['bytes']=="+pin("current_wrapper").bytes),pin("current_wrapper"));
 check("workflow job limit",texts.current_workflow.includes("    timeout-minutes: 360"),360);
 check("workflow total step budget",[...texts.current_workflow.matchAll(/^        timeout-minutes: (\d+)$/gm)].reduce((n,m)=>n+Number(m[1]),0)===359,359);
 check("first source invocation only",outer.scope.new_targets_verified===0&&outer.scope.new_gate_invoked===false&&outer.scope.actual_native_result===null&&outer.scope.native_context===null,"no mathematical acceptance");
 check("source authority and complete original subtree",eq(outer.scope.actual_source_root_acceptance,pin("actual_admission"))&&outer.scope.complete_original_source_subtree.tree==="c2e1a91d287a3efb61bb456dc238f48237f5a00e"&&outer.scope.complete_original_source_subtree.ordinary_files===387,"audited identity graft only");
 check("no forbidden actions",Object.values(c.actions).every(x=>x===0||x===false),c.actions);
 return{schema:"p196.e8.leading716.native01.author-static-checks.v1",status:"PASS",check_count:checks.length,checks,compiled:false,native_result:null};
}
