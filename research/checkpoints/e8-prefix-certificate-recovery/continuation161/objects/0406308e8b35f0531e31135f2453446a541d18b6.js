function verifyLeading716Native02Baseline(input,G,H){
 const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const ck=(name,ok,detail=null)=>{if(!ok)throw Error(name);checks.push({name,pass:true,detail});};
 const T=input.texts,J=k=>JSON.parse(T[k]),P=k=>G.textPin(T[k]);
 for(const [key,pin]of Object.entries(input.pins))ck("complete ordinary identity "+key,eq(P(key),pin),pin);
 const cfg=J("assignment"),old=J("baseline_outer"),planned=J("planned_source02_plan"),prior=J("baseline_frozen_plan"),req=J("required101"),deps=J("source_dependencies"),map=J("crop_map"),base=J("original622_map"),api=J("baseline_API"),sourceAPI=J("source_API"),canonical=J("baseline_canonical");
 ck("fixed parent ROOT159",cfg.parent==="94723a897214b7340c2a12bdad8d52e01f45889a"&&cfg.parent_tree==="ea5a4b827e1659cb3cd35a31ebcd13b6b65f6ec1",cfg.parent);
 ck("actual native01 execution tuple",cfg.baseline.commit==="31f4cdb944d73af0bb29b4f591ee3da1becff8f6"&&cfg.baseline.tree==="64bed3da8e778dcecc0b0904f3dbdc9c54b795a9"&&cfg.baseline.run===52225799175&&cfg.baseline.job===161502014900&&cfg.baseline.attempt===1,cfg.baseline);
 ck("root adoption selected same controls",J("baseline_adoption").candidate===cfg.baseline.commit&&J("baseline_adoption").tree===cfg.baseline.tree,"baseline only");
 const observation=J("source_genuine_report").actual_failed_native;
 ck("historical strict failure remains explicit",observation.run===cfg.baseline.run&&observation.job===cfg.baseline.job&&observation.status==="FAILED_STRICT_BUILD_0"&&observation.ownlog==="CONSUMED_FOREVER",observation);
 for(const field of ["actual_source_commit","actual_source_tree","actual_bundle","actual_freeze","actual_source_admission","candidate"])ck("current unadmitted field null "+field,cfg[field]===null,"No emitted identity is inferred from the planned proof plan.");
 for(const [label,commit,sha,tree]of [["baseline",canonical.baseline_commit,cfg.baseline.commit,cfg.baseline.tree],["parent",canonical.parent_commit,cfg.parent,cfg.parent_tree]])ck("exact ordinary commit metadata "+label,commit.sha===sha&&commit.tree.sha===tree&&commit.parents.length===1,{sha,tree});
 for(const [kind,set]of [["executed",canonical.executed],["parent_inherited",canonical.parent_inherited]]){
  for(const [path,n]of Object.entries(set.nodes))ck("complete canonical "+kind+" node "+path,n.sha===n.complete_metadata.sha&&G.treeHash(n.complete_metadata.tree)===n.sha,n.sha);
 }
 const runtime=J("baseline_runtime");
 ck("87 baseline runtime leaves",runtime.count===87&&runtime.paths.length===87&&new Set(runtime.paths.map(x=>x.path)).size===87,87);
 const selectors=[...T.baseline_workflow.matchAll(/^            \/([^\n]+)$/gm)].map(x=>x[1]).sort();
 ck("87 exact sparse selectors",eq(selectors,runtime.paths.map(x=>x.path).sort()),selectors.length);
 let inherited=0;
 for(const row of runtime.paths){
  const actual=canonical.executed.leaves[row.path];
  ck("executed exact runtime leaf "+row.path,actual?.sha===row.pin.git_blob&&actual.mode===row.mode&&actual.type==="blob"&&(actual.size===undefined||actual.size===row.pin.bytes),row.pin);
  if(row.origin!=="NEW_EXACT_CONTROL_OR_ALIAS"){inherited++;const p=canonical.parent_inherited.leaves[row.path];ck("fixed parent exact inherited leaf "+row.path,p?.sha===row.pin.git_blob&&p.mode===row.mode&&(p.size===undefined||p.size===row.pin.bytes),row.pin);}
 }
 ck("78 inherited inputs and nine baseline control aliases",inherited===78&&runtime.new_controls===9,78);
 const extract=eval("("+T.header_extractor+")");let count=0;
 for(const file of api.function_files){
  const text=T["baseline_"+file.role],spans=extract(text,G);
  ck("whole baseline function file "+file.role,eq(G.textPin(text),file.after),file.after);
  ck("complete baseline declaration count "+file.role,spans.length===file.declaration_count,spans.length);
  for(const span of spans){
   const record=api.functions.find(x=>x.role===file.role&&x.name===span.name);
   ck("exact baseline API declaration "+file.role+"."+span.name,!!record&&eq(record.after,span),span.pin);
   ck("signature containment "+file.role+"."+span.name,span.start_utf16<=span.header_end_utf16&&span.header_end_utf16<=span.end_utf16&&text.slice(span.start_utf16,span.header_end_utf16)===span.header&&!span.header.endsWith("\n"),span.header);
   ck("complete definition "+file.role+"."+span.name,text.slice(span.start_utf16,span.end_utf16)===span.text&&eq(G.textPin(span.text),span.pin),span.pin);count++;
  }
 }
 ck("all65 baseline function bodies",count===65,65);
 ck("alarm signature is exact",extract(T.baseline_wrapper,G).find(x=>x.name==="alarm").header==="def alarm(signum, frame):","No inline body in signature metadata.");
 const baselinePacket=J("baseline_packet");
 for(const [role,pin]of Object.entries(baselinePacket.selected_controls.helpers))ck("exact retained helper "+role,eq(P("helper_"+role),pin),pin);
 for(const k of ["schema","base_commit","runner_path","runner_sha256","intake_path","intake_sha256","utility_path","utility_sha256","runtime","limits","native_input"])ck("planned SOURCE02 preserves "+k,eq(planned[k],prior[k]),planned[k]);
 ck("actual accepted Crop input retained",eq(planned.native_input,old.accepted_input)&&eq(prior.native_input,old.accepted_input),old.accepted_input);
 ck("map receipt plan identities",old.accepted_input.modules_sha256===P("crop_map").sha256&&old.accepted_input.intake_receipt_sha256===P("crop_receipt").sha256&&old.accepted_input.source_plan_sha256===P("crop_plan").sha256,old.accepted_input);
 ck("exact623 actual input",Object.keys(map).length===623&&J("crop_receipt").pairs===623,623);
 ck("exact622 original input",Object.keys(base).length===622,622);
 for(const [name,record]of Object.entries(base))ck("complete original622 record "+name,eq(record,map[name]),record.source_sha256);
 const crop="P196.NeutralNineCap.EightBulkLeftBoundaryCropClock";
 ck("sole Crop addition",eq(Object.keys(map).filter(x=>!(x in base)),[crop]),crop);
 const needed=new Set();function visit(m){if(needed.has(m))return;ck("dependency present "+m,!!map[m],null);needed.add(m);for(const i of map[m].imports||[])if(i.startsWith("P196."))visit(i);}
 for(const m of planned.target_order)for(const i of planned.modules[m].imports)visit(i);
 ck("required101 exact transitive closure",needed.size===101&&eq([...needed].sort(),Object.keys(req.records).sort()),101);
 for(const m of needed){ck("complete required record "+m,eq(req.records[m],map[m]),map[m].object_sha256);ck("complete current source dependency "+m,eq(deps.records[m],map[m]),map[m].source_sha256);}
 ck("original100 plus accepted Crop only",req.original_record_count===100&&req.accepted_crop_count===1&&deps.original100_count===100&&deps.accepted_crop_count===1,101);
 const order=deps.dependency_before_consumer_order;
 ck("current full dependency order membership",order.length===101&&eq([...order].sort(),Object.keys(req.records).sort()),101);
 for(const m of order)for(const i of map[m].imports||[])if(needed.has(i))ck("dependency before consumer "+m+" <- "+i,order.indexOf(i)<order.indexOf(m),null);
 ck("one pending target only",planned.target_order.length===1&&planned.target_order[0]==="P196.NeutralNineCap.EightBulkSevenSixteenSecondCover"&&!(planned.target_order[0]in map),planned.target_order);
 const mod=planned.modules[planned.target_order[0]];
 ck("current source exact planned binding",mod.sha256===P("source").sha256&&mod.bytes===P("source").bytes&&eq(sourceAPI.source,P("source"))&&eq(J("source_genuine_report").current_source,P("source")),P("source"));
 ck("two exact public endpoints",mod.endpoints.length===2&&eq(mod.endpoints,old.scope.mathematical_sources[0].endpoints),mod.endpoints);
 ck("same imports options endpoints",eq(mod.imports,prior.modules[planned.target_order[0]].imports)&&eq(mod.options,prior.modules[planned.target_order[0]].options)&&eq(mod.endpoints,prior.modules[planned.target_order[0]].endpoints),"source repair only");
 for(const d of sourceAPI.declarations)ck("complete current declaration metadata "+d.name,T.source.slice(d.start_utf16,d.end_utf16)===d.definition&&G.textPin(d.definition).git_blob===d.definition_pin.git_blob&&G.textPin(d.header).git_blob===d.header_pin.git_blob&&T.source.slice(d.start_utf16,d.type_end_utf16)===d.header,d.definition_pin);
 for(const t of sourceAPI.public_types){const d=sourceAPI.declarations.find(x=>x.name===t.name);ck("current public header "+t.name,!!d&&t.header===d.header&&eq(t.header_pin,d.header_pin)&&eq(t.definition_pin,d.definition_pin),t.header_pin);}
 ck("existing raw-source policy",!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(T.source),"No Lean invocation.");
 for(const [field,role]of [["runner_sha256","gate"],["utility_sha256","utility"],["intake_sha256","validator"]])ck("installed helper "+field,planned[field]===P("helper_"+role).sha256,P("helper_"+role));
 ck("fixed proof-stage resource ceilings",eq(planned.limits,old.limits.original_proof_stage_limits),old.limits.original_proof_stage_limits);
 ck("workflow first attempt guard",T.baseline_workflow.includes("assert os.environ['GITHUB_RUN_ATTEMPT']=='1'"),1);
 ck("workflow 360 minute ceiling",T.baseline_workflow.includes("    timeout-minutes: 360"),360);
 ck("workflow359 minute summed steps",[...T.baseline_workflow.matchAll(/^        timeout-minutes: (\d+)$/gm)].reduce((n,m)=>n+Number(m[1]),0)===359,359);
 ck("wrapper byte and hash guards",T.baseline_workflow.includes("plan['wrapper']['bytes']=="+P("baseline_wrapper").bytes)&&T.baseline_workflow.includes("plan['wrapper']['sha256']=='"+P("baseline_wrapper").sha256+"'"),P("baseline_wrapper"));
 return{schema:"p196.e8.leading716-native02.baseline-preparation-checks.v1",status:"PASS_EXECUTED_BASELINE_AND_PLANNED_SOURCE_BINDINGS_ACTUAL_FREEZE_PENDING",check_count:checks.length,checks,actual_source_admission:null,candidate:null,native_result:null,source_mathematics_reproved:false,original_requests:0,opaque_reads:0,local_remote_gets:0,runtime_actions:0,ref_actions:0};
}
