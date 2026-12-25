function verifyPhysical3Controls(i,b,pin,assets,helpers){
 const canonical=eval("("+helpers.canonical+")"),diff=eval("("+helpers.diff+")"),apply=eval("("+helpers.apply+")");
 const checks=[];function check(name,value,detail){checks.push({name,pass:!!value,...(detail===undefined?{}:{detail})});}
 function checkPatches(a,z,patches){let v=a;for(const p of patches){if(v.slice(p.offset,p.offset+p.old.length)!==p.old)return false;v=v.slice(0,p.offset)+p.new+v.slice(p.offset+p.old.length);}if(v!==z)return false;for(const p of [...patches].reverse()){if(v.slice(p.offset,p.offset+p.new.length)!==p.new)return false;v=v.slice(0,p.offset)+p.old+v.slice(p.offset+p.new.length);}return v===a;}
 function topBlocks(s){const matches=[...s.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z_0-9]*)\b.*$/gm)];return Object.fromEntries(matches.map(m=>{const after=s.indexOf("\n",m.index)+1,tail=s.slice(after),next=/^\S.*$/m.exec(tail),end=next?after+next.index:s.length;return[m[1],s.slice(m.index,end).trimEnd()+"\n"];}));}
 function methods(s){const cl=s.slice(s.indexOf("class NativeGate:"),s.indexOf("\ndef execute():"));const ms=[...cl.matchAll(/^    def ([A-Za-z_][A-Za-z_0-9]*)\(/gm)];return Object.fromEntries(ms.map((m,j)=>[m[1],cl.slice(m.index,j+1<ms.length?ms[j+1].index:cl.length).trimEnd()+"\n"]));}
 check("complete controller forward and inverse",checkPatches(i.controller,b.controller,b.controllerPatches));
 check("complete workflow forward and inverse",checkPatches(i.workflow,b.workflow,b.workflowPatches));
 const metaPairs=[["scope",JSON.parse(i.scope),b.scope],["source_manifest",JSON.parse(i.manifest),b.manifest],["additional_intakes",JSON.parse(i.additional),b.additional],["dependency_closure",JSON.parse(i.closure),b.closure],["original_inputs",JSON.parse(i.originalInputs),b.originalInputs]];
 const metadataDeltas={};
 for(const [name,a,z]of metaPairs){const d=diff(a,z);metadataDeltas[name]=d;check(name+" exact JSON forward",canonical(apply(a,d))===canonical(z));check(name+" exact JSON inverse",canonical(apply(z,d,true))===canonical(a));}
 const oldBlocks=topBlocks(i.controller),newBlocks=topBlocks(b.controller),changed=new Set(["load_scope","additional_specs","prepare","NativeGate","collect"]),preserved=[];
 for(const [name,body]of Object.entries(oldBlocks)){if(!changed.has(name)){check("unchanged top-level body "+name,newBlocks[name]===body);preserved.push({name,...pin(body)});}}
 check("exact single new function classifier_spec",Object.keys(newBlocks).filter(k=>!(k in oldBlocks)).join(",")==="classifier_spec");
 const om=methods(i.controller),nm=methods(b.controller),methodBindings=[];
 for(const [name,body]of Object.entries(om)){if(["__init__","execute"].includes(name))continue;check("unchanged NativeGate method "+name,nm[name]===body);methodBindings.push({name,...pin(body)});}
 check("NativeGate init changes only old-count pair",nm.__init__===om.__init__.replace('assert self.bound["old_module_count"]==7 and len(self.bound["dependencies"])==7','assert self.bound["old_module_count"]==8 and len(self.bound["dependencies"])==8'));
 let ex=om.execute;
 for(const p of b.controllerPatches.filter(p=>["Exactly nine new stage receipts","Truthful endpoint receipt counts","Truthful new native process counts","Truthful unchanged old-file count"].includes(p.reason)))ex=ex.replace(p.old,p.new);
 check("NativeGate execute changes only four cardinality literals",ex===nm.execute);
 const restored=newBlocks.additional_specs.replace('assert data["schema"]=="p196-r95-five-additional-original-standalone-inputs-v1"','assert data["schema"]=="p196-r95-four-additional-original-standalone-inputs-v1"').replace('        if spec["expected"]["module"]==CLASSIFIER:\n            assert spec==classifier_spec(scope)\n            continue\n',"");
 check("all four historical additional-input guards exact",restored===oldBlocks.additional_specs);
 check("original four descriptor dictionaries exact",canonical(b.additional.modules.slice(0,4))===canonical(JSON.parse(i.additional).modules));
 check("fifth descriptor is genuine unchanged dictionary",canonical(b.additional.modules[4])===canonical(JSON.parse(i.classifierDescriptor)));
 check("genuine descriptor byte pin",canonical(pin(i.classifierDescriptor))===canonical(i.classifierDescriptorOrigin.pin));
 check("new native classifier omitted",!b.targets.some(t=>t.module===JSON.parse(i.classifierDescriptor).expected.module));
 check("new scope exactly 3/3/9/8",b.scope.new_module_count===3&&b.scope.new_endpoint_count===3&&b.scope.new_native_stage_count===9&&b.scope.old_module_count===8);
 check("old7 order retained, classifier eighth",canonical(b.scope.selected_old_modules.slice(0,7))===canonical(JSON.parse(i.scope).selected_old_modules)&&b.scope.selected_old_modules[7]===JSON.parse(i.classifierDescriptor).expected.module);
 check("inactive root base peer all null",b.scope.status==="UNFROZEN"&&b.scope.activation_base===null&&b.scope.root_control_review===null&&b.scope.peer_control_review===null);
 check("no proof-side project graph alteration",canonical(b.closure.edges)===canonical(JSON.parse(i.closure).edges));
 const seen=new Set(["Std"]);for(const module of b.closure.project_order){check("topological dependency "+module,b.closure.edges[module].every(x=>seen.has(x)));seen.add(module);}
 check("all original native counters remain zero",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>b.scope[k]===0));
 check("resource cap constants exact",["CAP=8*1024**3","BUDGET=1200",'FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]'].every(x=>i.controller.includes(x)&&b.controller.includes(x)));
 check("workflow changes labels only",b.workflowPatches.every(p=>p.old.startsWith("name:")||!p.old.includes("\n")));
 const bindings=[];
 for(let j=0;j<3;j++){
  const t=b.targets[j],src=assets.targets[j].source,aud=assets.targets[j].audit,rev=assets.targets[j].review;
  for(const [role,o]of [["source",src],["audit",aud]]){const p=pin(o.content);check("target "+j+" "+role+" complete pin",p.bytes===t[role+"_bytes"]&&p.sha256===t[role+"_sha256"]&&p.git_blob===t[role+"_git_blob"]);}
  check("target "+j+" exact genuine source review pin",pin(rev.content).git_blob===t.review.git_blob&&pin(rev.content).sha256===t.review.sha256&&pin(rev.content).bytes===t.review.bytes);
  const r=JSON.parse(rev.content);check("target "+j+" review status and blockers",r.status===t.review.status&&Array.isArray(r.blockers)&&r.blockers.length===0);
  check("target "+j+" actual source import order",canonical(src.content.split("\n").map(x=>x.trim()).filter(x=>x.startsWith("import ")).map(x=>x.slice(7)))===canonical(t.source_imports));
  check("target "+j+" project import order",canonical(t.imports)===canonical(t.source_imports.filter(x=>x!=="Std")));
  const decl="theorem "+t.endpoints[0].split(".").pop()+"\n",start=src.content.indexOf(decl)+decl.length,raw=src.content.slice(start,src.content.indexOf(" := by",start)),type=raw.trim();
  const em=/^example(?=\s|\()/m.exec(aud.content),ea=em.index+em[0].length,at=aud.content.slice(ea,aud.content.indexOf(" :=",ea)).trim();
  check("target "+j+" full source/audit type exact",type===at);
  check("target "+j+" stored full declaration exact",t.public_source_type===decl+raw);
  check("target "+j+" audit endpoint",canonical([...aud.content.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]))===canonical(t.endpoints));
  check("target "+j+" source axiom commands",canonical([...src.content.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]))===canonical(t.source_axiom_commands));
  if(j===0){check("repaired review unchanged parser schema",r.schema==="p196-independent-source-api-review-v1"&&r.reviewed_commit===t.source_origin_commit&&canonical(r.endpoints)===canonical(t.endpoints)&&r.full_expanded_audit_matches_public_type_byte_for_byte===true&&r.checks_failed===0);check("repaired review full type",r.full_public_type.trim()===type);}
  if(j>0)check("later target descriptor unchanged "+j,canonical(t)===canonical(JSON.parse(i.scope).targets[j+1]));
  bindings.push({module:t.module,endpoints:t.endpoints,source:{commit:t.source_origin_commit,path:t.source_origin_path,...pin(src.content)},audit:{commit:t.audit_origin_commit,path:t.audit_origin_path,...pin(aud.content)},review:t.review,full_public_type:type,full_expanded_type:at,type_pin:pin(type),mathematical_source_rereview:false});
 }
 const d=JSON.parse(i.classifierDescriptor),r=JSON.parse(assets.classifierReport.content);
 check("classifier report exact genuine descriptor binding",pin(assets.classifierReport.content).bytes===d.intake_review.bytes&&pin(assets.classifierReport.content).sha256===d.intake_review.sha256&&pin(assets.classifierReport.content).git_blob===d.intake_review.git_blob);
 check("classifier true original expected schema",d.schema==="p196-original-standalone-module-intake-bound-v1");
 check("classifier genuine original expectation fixed",d.expected.run_id===51800149642&&d.expected.run_attempt===1&&d.expected.target_index===1&&d.expected.source_commit==="738ac8f704dc5c5f45a91f923ffa65089fc9e73d"&&d.expected.original_source_packet_commit==="2a109f92de6b861ea19cf0088536d4d0affd924d");
 check("classifier source imports are Std plus SixSupport",canonical(d.expected.source_imports)===canonical(["Std",d.expected.imports[0]])&&d.expected.imports.length===1&&d.expected.imports[0].endsWith(".OuterElevenNineSixRecurrenceSupport"));
 check("classifier genuine original object identity",d.expected_object.bytes===2556392&&d.expected_object.sha256==="c6bbc60256eb5bf73ecfac8b7a03e2d5491327a26f0d891de1c3ddb7688097bd"&&d.object.git_blob==="4ef61ef791b2820063a4be2af21c644f68d85eb1");
 for(const role of ["source","audit"])check("classifier "+role+" original full pins",["bytes","sha256","git_blob"].every(f=>d[role+"_member"][f]===d.expected[role][f]));
 check("classifier actual report status",r.schema==="p196-independent-original-module-intake-v1"&&r.status==="PASS"&&r.checks_failed===0&&r.blockers.length===0&&r.unresolved_checker_or_evidence_failures===0);
 check("classifier original run and job only",r.original_run_id===51800149642&&r.original_job_id===160141239906&&r.original_attempt===1&&r.original_head===d.expected.source_commit);
 check("classifier only individual acceptance",canonical(r.accepted_modules)===canonical([d.expected.module])&&r.accepted_endpoint_count===1&&r.original_cohort_status==="FAILED"&&r.whole_cohort_acceptance===null&&d.original_cohort_status==="FAILED");
 check("classifier null standalone trace key cohort",d.standalone_trace===null&&d.canonical_replay_key===null&&d.cohort_receipt===null);
 check("classifier later failure and untouched successors retained",r.failed_module===b.targets[0].module&&r.failed_stage==="02-compile"&&r.failed_module_object===null&&canonical(r.unstarted_modules)===canonical(b.targets.slice(1).map(t=>t.module)));
 check("classifier original archive identity",d.archive.format==="zip"&&d.archive.bytes===38850129&&d.archive.git_blob==="d58eff923e8339d30bda21052b97fac2cf1bf1d0"&&d.archive.sha256==="36b623324f37cef4a7f536b7e09a8e0b9e1802b8b2101cf14b610090bfeeea99");
 check("classifier original report archive identity",r.artifact.id===17855270025&&r.artifact.original_member_count===204&&r.artifact.original_manifest_pin_count===203&&["bytes","sha256","git_blob"].every(f=>r.artifact[f]===d.archive[f]));
 check("classifier three original receipt log start pins",["stage_receipts","stage_logs","stage_started"].every(k=>Array.isArray(d[k])&&d[k].length===3));
 check("classifier fixed reader exact current report schema",b.fixedReader.includes('review["whole_cohort_acceptance"] is None')&&!b.fixedReader.includes('spec["status"]')&&!b.fixedReader.includes('spec["trace"]'));
 return {checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,metadataDeltas,
  protectedBindings:{top_level:preserved,native_methods:methodBindings,old_block_count:Object.keys(oldBlocks).length,new_block_count:Object.keys(newBlocks).length},
  sourceApiBindings:{schema:"p196-r140-three-physical-source-api-bindings-v1",targets:bindings,counts:b.counts,source_body_changes_by_preparer:0,accepted_proof_reruns:0,genuine_existing_source_reviews_reused:true}};
}
