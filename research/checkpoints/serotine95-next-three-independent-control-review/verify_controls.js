function verifyNextThreeControls(I,U,G,pythonRegions,declarations){
 "use strict";
 function binderNames(type){
 let depth=0,start=-1,names=[];
 for(let i=0;i<type.length;i++){
  const c=type[i];
  if(depth===0&&c===":")break;
  if(c==="("||c==="{"||c==="["){if(depth===0)start=i;depth++;}
  else if(c===")"||c==="}"||c==="]"){depth--;if(depth===0&&start>=0){const body=type.slice(start+1,i);const colon=body.indexOf(":");if(colon>=0)names.push(...body.slice(0,colon).trim().split(/\s+/).filter(Boolean));start=-1;}}
 }
 return names;
}

 const checks=[],normalize=v=>v&&typeof v==="object"?Array.isArray(v)?v.map(normalize):Object.fromEntries(Object.keys(v).sort().map(k=>[k,normalize(v[k])])):v,eq=(a,b)=>JSON.stringify(normalize(a))===JSON.stringify(normalize(b)),check=(id,ok,evidence)=>checks.push({id,status:ok?"PASS":"FAIL",...(evidence===undefined?{}:{evidence})});
 const pin=t=>{const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
 const F=I.files,J=k=>JSON.parse(F[k].content),hashes={},body=k=>F[k].content,has=(s,...x)=>x.every(t=>s.includes(t));
 for(const[k,f]of Object.entries(F)){hashes[k]=pin(f.content);check("saved complete UTF-8 input "+k,hashes[k].git_blob===f.sha,{commit:f.commit,path:f.path,...hashes[k]});}
 const C=J("final_contract"),S=J("final_scope"),D=J("delta"),RD=J("restoration_delta"),RC=J("restoration_contract"),P=J("project_closure"),TI=J("inventory"),AD=J("additional_original_imports"),GB=J("original_graft_bindings"),M=J("preparation_manifest"),BP=J("baseline_control_peer"),BA=J("baseline_acceptance");
 const names=["ElevenFourteenNineIncomingProfile","OneNineSevenIncomingProfile","NineFourteenTenTwoFourthPredecessorProfile"],mods=names.map(x=>"P196.Actual196NongrowthAdjacency."+x);
 const oldmods=["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.GrowingNineUpperCutBoundary","P196.Actual196NongrowthAdjacency.OuterOneThreeColumnImage","P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal","P196.Actual196NongrowthAdjacency.ReturnedNineFourteenIncomingProfile","P196.Actual196NongrowthAdjacency.NineFourteenTenTwoIncomingProfile"];
 const endpoints=S.targets.flatMap(x=>x.endpoints);
 check("immutable current core",I.metadata.core.sha===I.config.core&&I.metadata.core.parents[0].sha===I.config.base);
 check("current contract core binding",C.reviewed_commit===I.config.core&&C.source_snapshot===I.config.core&&S.source_commit===I.config.core);
 check("current report interface",C.required_schema==="p196-r95-affine-nine-consumers-control-review-v1"&&C.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
 for(const[k,v]of Object.entries({new_module_count:3,new_endpoint_count:3,new_native_stages:9,old_module_count:6})){check("current exact cardinality "+k,C[k]===v&&S[k]===v&&P[k]===v);}
 check("exact selected module order",eq(S.targets.map(x=>x.module),mods)&&endpoints.length===3&&S.targets.every(x=>x.endpoints.length===1));
 check("three targets genuinely new",BA.full_cohort_native_acceptance===true&&BA.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&BA.checks_failed===0&&BA.checks_passed===633&&BA.accepted_module_count===6&&BA.accepted_endpoint_count===11&&BA.native_stage_count===18&&BA.accepted.every(x=>!mods.includes(x.module)));
 check("actual executed baseline identity",BA.identity.head===D.baseline.executed_activation&&BA.identity.run_id===51965385590&&D.baseline.core===I.config.baseline&&BP.reviewed_commit===I.config.baseline&&BP.checks_failed===0&&BP.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
 check("genuine baseline review exact pin",eq(hashes.baseline_control_peer,{bytes:D.baseline.genuine_peer.bytes,sha256:D.baseline.genuine_peer.sha256,git_blob:D.baseline.genuine_peer.git_blob})&&F.baseline_control_peer.commit===D.baseline.genuine_peer.commit);
 const roleKeys=Object.keys(C.roles);
 check("exact eight control roles",eq(roleKeys.sort(),["controller","original_provider","workflow","project_closure","original_import_bindings","original_graft_bindings","additional_original_imports","additional_original_restorer"].sort()));
 for(const[role,b]of Object.entries(C.roles))check("current role "+role,b.path===F[role].path&&eq(hashes[role],{bytes:b.bytes,sha256:b.sha256,git_blob:b.git_blob}));
 check("fixed descriptor independently recomputed",U.sha256(U.utf8encode(JSON.stringify(normalize(S.targets))))===C.target_descriptor_sha256&&C.target_descriptor_sha256==="13e2db8d0ab0a723141f39b90d0f385392575f3a47bf540155c45e8da50971e6");
 check("unfrozen approvals and base",S.status==="UNFROZEN"&&S.activation_base===null&&S.root_control_review===null&&S.independent_control_review===null&&S.activation_branch==="research/serotine95-affine-nine-consumers-r1-native-20261224");
 check("source and native constraints explicit",S.target_sources_unchanged===true&&S.authentic_original_receipt_binding===true&&S.canonical_verifier_invoked===false&&S.pending119_dependencies.length===0&&["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>S[k]===0));
 const execDelta=[["controller","baseline_controller",D.controller,25],["workflow","baseline_workflow",D.workflow,4],["additional_original_restorer","baseline_restorer",RD.restorer,3]];
 for(const[current,old,d,n]of execDelta){
  check("complete replacement count "+current,d.replacements.length===n);
  let forward=body(old),inverse=body(current);
  for(const x of d.replacements){const count=forward.split(x.before).length-1;check("forward unique "+current+" "+x.label,count===1);forward=forward.replace(x.before,x.after);}
  for(const x of [...d.replacements].reverse()){const count=inverse.split(x.after).length-1;check("inverse unique "+current+" "+x.label,count===1);inverse=inverse.replace(x.after,x.before);}
  check("complete forward and inverse "+current,forward===body(current)&&inverse===body(old)&&eq(hashes[old],d.before)&&eq(hashes[current],d.after));
 }
 const FB=J("functions"),regions={},changed={};
 for(const[role,old,group]of [["controller","baseline_controller",FB.controller],["additional_original_restorer","baseline_restorer",FB.restorer]]){
  const a=pythonRegions(body(old)),b=pythonRegions(body(role));regions[role]=b.map((x,i)=>({name:x.name,kind:x.kind,before:pin(a[i]?.body||""),after:pin(x.body),unchanged:a[i]?.body===x.body}));
  check("whole region order "+role,eq(a.map(x=>[x.name,x.kind]),b.map(x=>[x.name,x.kind]))&&eq(hashes[old],{bytes:group.before.bytes,sha256:group.before.sha256,git_blob:group.before.git_blob})&&group.before.commit===F[old].commit&&group.before.path===F[old].path&&eq(hashes[role],group.after));
  for(let i=0;i<b.length;i++){const r=regions[role][i],g=group.regions[i];check("complete region "+role+" "+r.name,g.name===r.name&&g.kind===r.kind&&g.unchanged===r.unchanged&&eq(g.before,r.before)&&eq(g.after,r.after));}
  changed[role]=regions[role].filter(x=>!x.unchanged).map(x=>x.name);
 }
 check("seven controller callable changes only",eq(changed.controller,["load_scope","bind_control_review","preflight","prepare","NativeGate","NativeGate.__init__","NativeGate.execute","collect"])&&regions.controller.length===35&&regions.controller.filter(x=>x.kind==="def"&&!["NativeGate.stage.kill_group","NativeGate.stage.interrupt"].includes(x.name)).length===32&&regions.controller.filter(x=>x.kind==="def"&&!["NativeGate.stage.kill_group","NativeGate.stage.interrupt"].includes(x.name)&&x.unchanged).length===25);
 check("both stage cleanup closures unchanged",regions.controller.filter(x=>["NativeGate.stage.kill_group","NativeGate.stage.interrupt"].includes(x.name)).length===2&&regions.controller.filter(x=>["NativeGate.stage.kill_group","NativeGate.stage.interrupt"].includes(x.name)).every(x=>x.unchanged));
 check("five original restoration verification routines exact",regions.additional_original_restorer.length===6&&eq(changed.additional_original_restorer,["restore"])&&regions.additional_original_restorer.filter(x=>x.unchanged).length===5);
 const code=body("controller"),rest=body("additional_original_restorer"),wf=body("workflow"),list=n=>JSON.parse(new RegExp("^"+n+"=(\\[[\\s\\S]*?\\n\\])","m").exec(code)[1]),inputPins=JSON.parse(/^INPUT_PINS=(\{[\s\S]*?\n\})/m.exec(code)[1]);
 check("literal selected new and old lists",eq(list("EXPECTED_MODULES"),mods)&&eq(list("EXPECTED_ENDPOINTS"),endpoints)&&eq(list("EXPECTED_OLD_MODULES"),oldmods));
 const executableFiles={"PROJECT_CLOSURE.json":"project_closure","FULL_TYPE_INVENTORY.json":"inventory","ORIGINAL_GIT_BINDINGS.json":"original_graft_bindings","INTAKE.json":"original_import_bindings","ADDITIONAL_ORIGINAL_IMPORTS.json":"additional_original_imports","restore_original_members.py":"additional_original_restorer"};
 for(const[name,k]of Object.entries(executableFiles))check("literal bound input "+name,eq(inputPins[name],{bytes:hashes[k].bytes,sha256:hashes[k].sha256}));
 check("correct final receipt3/3/9 and full3 old12 files",has(code,'"strict_compilations":3,"official_same_object_replays":3,"native_processes":9,','"modules":self.accepted,"endpoint_count":3,"explicit_imported_types":3,','"old_source_object_files_unchanged":12,"old_module_builds":0,"old_module_replays":0,','assert len(self.receipts)==9 and len(self.accepted)==3'));
 check("hardened resource and strict flags retained",has(code,'FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]',"CAP=8*1024**3","BUDGET=1200",'assert len(os.sched_getaffinity(0))==1')&&has(wf,"timeout-minutes: 40",'LEAN_NUM_THREADS: "1"','KERNEL_REPLAY_JOBS: "1"'));

 const sourceBindings=[],fullPublic={},fullAudit={},rawPublic={},rawAudit={},args={};
 check("inventory cardinality",TI.new_module_count===3&&TI.new_endpoint_count===3&&TI.modules.length===3);
 for(let i=0;i<3;i++){
  const t=S.targets[i],src="target"+i+"_source_copy",aud="target"+i+"_audit_copy",peer="target"+i+"_peer_copy",r=J(peer),inv=TI.modules[i];
  for(const role of ["source","audit"]){
   const copy="target"+i+"_"+role+"_copy",origin="target"+i+"_"+role+"_origin",b=r[role];
   check("exact paired "+i+" "+role,body(copy)===body(origin)&&F[origin].commit===t[role+"_origin_commit"]&&F[origin].path===t[role+"_origin_path"]&&F[copy].path===t[role+"_path"]);
   check("selected "+i+" "+role+" pin",eq(hashes[copy],{bytes:t[role+"_bytes"],sha256:t[role+"_sha256"],git_blob:t[role+"_git_blob"]})&&eq(hashes[copy],{bytes:b.bytes,sha256:b.sha256,git_blob:b.git_blob||b.git_blob_sha1})&&b.commit===t[role+"_origin_commit"]&&b.path===t[role+"_origin_path"]);
  }
  const po="target"+i+"_peer_origin",pb=t.original_source_review;
  check("genuine source peer "+i,body(peer)===body(po)&&F[po].commit===pb.commit&&F[po].path===pb.path&&eq(hashes[peer],{bytes:pb.bytes,sha256:pb.sha256,git_blob:pb.git_blob})&&F[peer].path===I.config.prefix+"/"+pb.local_file);
  check("source review interface "+i,r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.reviewed_commit===t.source_origin_commit&&r.checks_failed===0&&r.blockers.length===0&&r.native_acceptance===false&&r.independent_of_source_author===true&&r.source_or_audit_edits_by_reviewer===false);
  const decl=declarations(body(src)).filter(x=>x.kind==="theorem"&&!x.private),examples=[...body(aud).matchAll(/(?:^|\n)example([\s\S]*?):=/g)];
  const imports=[...body(src).matchAll(/^import ([^\r\n]+)$/gm)].map(x=>x[1]),commands=[...body(src).matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),auditCommands=[...body(aud).matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  check("selected complete declarations "+i,decl.length===1&&examples.length===1&&eq(decl.map(x=>t.module+"."+x.name),t.endpoints)&&eq(inv.endpoints,t.endpoints)&&inv.module===t.module&&eq(r.endpoints,t.endpoints));
  check("imports and exact project order "+i,eq(imports,t.imports)&&eq(imports,r.imports)&&imports.every(m=>oldmods.includes(m))&&eq(P.new_modules[i],{module:t.module,imports,endpoints:t.endpoints}));
  check("strict source options and paired status "+i,has(body(src),"set_option autoImplicit false","set_option Elab.async false")&&t.source_origin_commit===t.audit_origin_commit&&t.source_or_audit_edited===false);
  check("exact axiom commands and namespace placement "+i,eq(commands,t.endpoints)&&eq(auditCommands,t.endpoints)&&eq(t.source_axiom_commands,commands)&&eq(t.audit_axiom_commands,auditCommands)&&eq(t.source_axiom_resolved_endpoints,t.endpoints)&&t.source_axiom_namespace===t.module&&body(src).lastIndexOf("#print axioms ")<body(src).lastIndexOf("end "+t.module));
  for(let n=0;n<decl.length;n++){
   const endpoint=t.endpoints[n],x=decl[n].raw_type,y=examples[n][1];
   fullPublic[endpoint]=x.trim();fullAudit[endpoint]=y.trim();rawPublic[endpoint]=x;rawAudit[endpoint]=y;
   args[endpoint]=binderNames(x).length;
   check("complete source and imported audit type "+endpoint,x.trim()===y.trim()&&inv.raw_public_types[endpoint]===x&&inv.raw_expanded_types[endpoint]===y&&inv.full_public_types[endpoint]===x.trim()&&inv.full_expanded_types[endpoint]===y.trim());
   check("actual genuine full type maps "+endpoint,r.full_public_types[endpoint]===x.trim()&&r.full_expanded_types[endpoint]===y.trim()&&r.full_expanded_audit_matches_public_type_byte_for_byte===true&&(r.public_argument_counts||r.explicit_argument_counts)[endpoint]===args[endpoint]);
   check("literal imported theorem application "+endpoint,body(aud).includes(endpoint)&&new RegExp("\\b"+endpoint.split(".").at(-1)+"\\b").test(body(src)));
  }
  check("preserved complete review in control inventory "+i,list("CONTROL_FILES").includes(pb.local_file)&&list("EXECUTABLE_INPUT_FILES").includes(pb.local_file));
  sourceBindings.push({module:t.module,source_origin:{commit:t.source_origin_commit,path:t.source_origin_path,...hashes[src]},audit_origin:{commit:t.audit_origin_commit,path:t.audit_origin_path,...hashes[aud]},genuine_peer:{commit:pb.commit,path:pb.path,...hashes[peer]},endpoints:t.endpoints,imports,argument_counts:Object.fromEntries(t.endpoints.map(e=>[e,args[e]]))});
 }
 check("all three complete endpoint maps",Object.keys(fullPublic).length===3&&eq(fullPublic,fullAudit)&&eq(Object.keys(fullPublic),endpoints));
 const oldP=J("baseline_project"),oldAD=J("baseline_additional"),oldGB=J("baseline_grafts");
 check("five old project records retained",eq(P.old_modules.slice(0,5),oldP.old_modules)&&P.old_modules.length===6&&eq(P.old_modules.map(x=>x.module),oldmods));
 check("old import-only and new module partition",eq(P.project_order,[...oldmods,...mods])&&P.native_reexecution_of_old===0&&P.old_modules.every(x=>x.new_native_calls===0)&&eq(P.unselected_dependencies,[]));
 for(const m of P.project_order){const edges=P.project_edges[m];check("acyclic dependency "+m,Array.isArray(edges)&&edges.every(e=>P.project_order.indexOf(e)>=0&&P.project_order.indexOf(e)<P.project_order.indexOf(m)));}
 check("exact five additional module selection",eq(AD.selected_modules,oldmods.slice(1))&&AD.modules.length===5&&eq(AD.modules.slice(0,4),oldAD.modules)&&AD.new_original_acquisitions===0&&AD.new_intake_invocations===0&&AD.new_proof_commands===0&&AD.whole_archive_reconstruction===false);
 check("exact eighty prior grafts retained",GB.grafts.length===111&&eq(GB.grafts.slice(0,80),oldGB.grafts)&&GB.original_payload_downloads===0);
 check("unchanged Foundation/provider metadata",eq(hashes.original_provider,{bytes:BP.original_provider.bytes,sha256:BP.original_provider.sha256,git_blob:BP.original_provider.git_blob})&&eq(hashes.original_import_bindings,{bytes:BP.original_import_bindings.bytes,sha256:BP.original_import_bindings.sha256,git_blob:BP.original_import_bindings.git_blob})&&!I.metadata.base_compare.files.some(x=>["original_provider.py","INTAKE.json","minimal-dependency-closure.json","original92_SHA256SUMS.json","original-foundation-acceptance.json"].includes(x.filename.slice(I.config.prefix.length+1))));
 const N=AD.modules[4],Q=J("ninefour_intake"),ready=J("ninefour_ready"),fm=J("ninefour_manifest"),tr=J("ninefour_transport"),newModule=oldmods[5];
 check("genuine intake and ready identities",F.ninefour_intake.commit==="fa6773b24ef4ad44223c7feafdf7c65daa1f6dac"&&F.ninefour_ready.commit===I.config.base&&Q.schema==="p196-nine-fourteen-original-byte-intake-review-v1"&&Q.status==="ORIGINAL_BYTES_AND_THREE_ACCEPTED_RECEIPTS_VERIFIED"&&Q.checks_passed===739&&Q.checks_failed===0&&eq(Q.blockers,[])&&Q.restoration_ready===true&&ready.readiness===true&&ready.status===Q.status&&ready.current_intake_checks.passed===739&&ready.current_intake_checks.failed===0);
 for(const[role,key]of [["intake_review","ninefour_intake"],["file_manifest","ninefour_manifest"],["transport_receipt","ninefour_transport"],["ready_descriptor","ninefour_ready"]]){const b=N[role];check("actual new original authority "+role,b.commit===F[key].commit&&b.path===F[key].path&&eq({bytes:b.bytes,sha256:b.sha256,git_blob:b.git_blob},hashes[key]));}
 check("new import genuinely accepted original only",N.expected.module===newModule&&N.expected.target_index===1&&N.expected.run_id===51948507121&&N.expected.run_attempt===1&&N.expected.source_commit==="acb4a6cc2be6ae90b0f0d6f696cc352b62bc0bcd"&&N.expected.original_source_packet_commit==="1d7f384753219723dd947e719b671cc6ddb43937"&&Q.accepted_module_count===1&&Q.accepted_endpoint_count===1&&Q.modules.length===1&&Q.modules[0].module===newModule&&eq(N.original,ready.original)&&eq(N.original,Q.original));
 check("original failed partition retained",N.original.conclusion==="failure"&&N.original_cohort_status==="FAILED"&&Q.original_cohort_status==="FAILED_FIRST_MODULE_ACCEPTED"&&N.cohort_receipt===null&&Q.cohort_receipt===null&&eq(N.original_partition,Q.original_partition)&&eq(N.original_partition,ready.original_partition)&&eq(N.original_partition.accepted,[newModule])&&N.original_partition.failed.length===1&&N.original_partition.unattempted.length===2&&eq(RC.original_partition,N.original_partition));
 check("current no original intake or proof action",N.no_current_archive_reconstruction===true&&N.no_current_intake_invocation===true&&RC.new_proof_commands===0&&RC.new_intake_invocations===0&&RC.original_endpoint_requests===0&&RC.archive_reconstruction===false&&RC.trace===null&&RC.canonical_replay_key===null);
 for(const a of N.intake_assertions){let v=Q;for(const k of a.path)v=v?.[k];check("genuine intake assertion "+a.path.join("."),eq(v,a.value));}
 check("full genuine intake object assertions",N.intake_assertions.some(x=>eq(x.path,["modules",0])&&eq(x.value,Q.modules[0]))&&N.intake_assertions.some(x=>eq(x.path,["original_partition"])&&eq(x.value,N.original_partition)));
 const three=k=>({bytes:k.bytes,sha256:k.sha256,git_blob:k.git_blob});
 const selectedEvidence=[Q.modules[0].source,Q.modules[0].audit,Q.modules[0].object,Q.modules[0].accepted_module,...Q.modules[0].stage_receipts,...Q.modules[0].stage_started,...Q.modules[0].stage_logs,Q.dependency_context,Q.run_identity,Q.native_result,Q.manifest];
 for(const k of selectedEvidence){const b=N.members.find(x=>x.member===k.member);check("previously intaken selected member "+k.member,!!b&&eq(three(b),three(k))&&b.commit===k.carrier_commit&&b.path===k.carrier_path);}
 for(const role of ["source","audit","object"]){const k=role==="source"?N.source_member:role==="audit"?N.audit_member:N.object;check("ready "+role+" actual pin",eq(three(k),three(ready[role]))&&eq(three(k),three(Q.modules[0][role]))&&(role==="object"||eq(three(k),N.expected[role])));}
 check("only selected six original objects in project",P.old_modules[5].object_bytes===N.object.bytes&&P.old_modules[5].object_sha256===N.object.sha256&&P.old_modules[5].source_bytes===N.source_member.bytes&&P.old_modules[5].source_sha256===N.source_member.sha256&&N.object.bytes===2243912&&N.object.git_blob==="03e364d6f965b2a0d3af84a42bef00894f199ecb"&&N.object.sha256==="4376289a0e18ae89c58cee3fbad275356301737885e1f8baf788f3c1f2f9a273");
 check("accepted import three receipts and no generated trace",N.stage_receipts.length===3&&N.stage_started.length===3&&N.stage_logs.length===3&&eq(N.stage_receipts.map(three),Q.modules[0].stage_receipts.map(three))&&eq(N.stage_receipts.map(three),ready.stage_receipts.map(three))&&N.trace===null&&N.canonical_replay_key===null&&Q.trace===null&&Q.canonical_replay_key===null&&Q.modules[0].trace===null&&Q.modules[0].canonical_replay_key===null);
 check("full imported accepted interface and standard axioms",eq(N.expected.endpoints,ready.endpoints)&&eq(ready.full_public_types,ready.full_expanded_types)&&eq(ready.full_public_types,Q.modules[0].full_public_types)&&Object.values(ready.observed_axioms).every(x=>eq([...x].sort(),["Classical.choice","Quot.sound","propext"]))&&eq(ready.observed_axioms,Q.modules[0].observed_axioms));
 check("exact original import dependency objects",eq(N.expected.imports,[oldmods[0],oldmods[4]])&&N.expected.imports.every(m=>{const a=ready.direct_dependencies[m],b=P.old_modules.find(x=>x.module===m);return a&&b&&a.object.bytes===b.object_bytes&&a.object.sha256===b.object_sha256&&a.source.bytes===b.source_bytes&&a.source.sha256===b.source_sha256;}));

 const newGrafts=GB.grafts.slice(80),tree=I.metadata.graft_tree,leaves=tree.tree.filter(x=>x.type==="blob"),leafMap=Object.fromEntries(leaves.map(x=>[x.path,x]));
 check("actual appended Git subtree only metadata",tree.truncated===false&&tree.sha==="ef82704a9ba4e90da0f3a5cbd111093919c17e6a"&&leaves.length===31&&newGrafts.length===31&&new Set(newGrafts.map(x=>x.path)).size===31&&N.members.length===27);
 for(const b of newGrafts){const relative=b.path.replace(/^original-members\/nine-fourteen\//,""),x=leafMap[relative];check("actual new graft metadata "+relative,!!x&&x.mode==="100644"&&x.sha===b.git_blob&&x.size===b.bytes);}
 for(const b of N.members){const origin=fm.files["members/"+b.member],g=newGrafts.find(x=>x.path===b.local_file);
  check("carrier and genuine inventory member "+b.member,b.commit===N.carrier.commit&&b.path===N.carrier.prefix+"/members/"+b.member&&!!origin&&origin.role==="unchanged-original-zip-member"&&eq(three(b),three(origin))&&!!g&&eq(three(b),three(g))&&g.origin_commit===b.commit&&g.origin_path===b.path);
 }
 for(const[role,key]of [["intake_review","ninefour_intake"],["file_manifest","ninefour_manifest"],["transport_receipt","ninefour_transport"],["ready_descriptor","ninefour_ready"]]){const b=N[role],g=newGrafts.find(x=>x.path===b.local_file);check("genuine authority graft "+role,!!g&&eq(three(g),hashes[key])&&g.origin_commit===F[key].commit&&g.origin_path===F[key].path);}
 for(const[k,value]of [["manifest",fm],["transport",tr]])check("original archive identity "+k,eq(value.original,N.original)&&value.original_archive_bytes===N.archive.bytes&&value.original_archive_sha256===N.archive.sha256&&value.computed_original_zip_git_blob===N.archive.computed_git_blob&&value.original_zip_git_blob===null&&value.original_zip_path===null&&eq(value.original_artifact_acquisitions,N.archive.original_artifact_acquisitions));
 check("original transport and null whole-ZIP state",tr.status==="ORIGINAL_BYTES_VERIFIED_FOR_IMMUTABLE_CARRIER"&&tr.all_original_bytes_preserved===true&&tr.all_original_member_crc_and_manifest_pins_verified===true&&tr.original_zip_verified===true&&tr.proof_native_commands===0&&tr.carrier_prefix===N.carrier.prefix&&N.archive.whole_blob_stored===false&&N.archive.original_artifact_acquisitions.total===1&&N.archive.computed_git_blob==="2402bcab225ef503c9e4cc7a97db8a70904b113d");
 check("restoration algorithm checks genuine intake fail closed",has(rest,'assert report["checks_failed"]==0 and report["blockers"]==[]','for item in spec["intake_assertions"]:','assert value==item["value"]','assert data==path.read_bytes()','assert item[field]==saved[field]','assert all(m in old for m in expected["imports"])'));
 check("selected accepted-module and partial-cohort controls retained",has(rest,'assert accepted["status"]=="STANDALONE_ACCEPTED_MODULE"','assert outcome["status"] in ("FAILED","STANDALONE_ACCEPTED_ALL_TARGETS")','assert outcome["status"]==spec["original_cohort_status"]','assert module in outcome["completed_modules"]','assert outcome["produced_objects"][module]==object_pin','assert outcome["receipts"][3*(index-1):3*index]==receipts','assert spec["cohort_receipt"] is None'));
 check("all original stage and object checks retained",has(rest,'assert stage["status"]=="PASS" and stage["returncode"]==0','assert stage["source_hashes_before"]==stage["source_hashes_after"]','assert stage["object_hashes_after"][module]==object_pin','assert stage["command"]==expected_command','assert compile_axioms==audit_axioms==accepted["observed_axioms"]','assert stage["address_space_limit_bytes"]==CAP and len(stage["cpu_affinity"])==1'));
 check("restoration receipt truthful and no old proof commands",has(rest,'"new_compilations":0,"new_replays":0,"new_mathematical_credit":0,','"original_endpoint_requests":0,"new_intake_invocations":0,','"archive_reconstruction":False,"context_trace_written":False,"ledger_written":False','"REUSED_FIVE_PREVIOUSLY_INTAKEN_ORIGINAL_OBJECTS"')&&!/subprocess\.(?:run|Popen)\([^\n]*(?:lean|kernel)/.test(rest));
 check("restoration contract exact selection",eq(RC.additional_original_module,N.expected)&&eq(RC.genuine_intake,N.intake_review)&&eq(RC.ready_descriptor,N.ready_descriptor)&&RC.old_module_count===6&&eq(RC.old_modules,oldmods)&&RC.selected_intake_members===27&&RC.appended_graft_count===31&&RC.accepted_original_stages===3&&RC.accepted_original_endpoints===1&&RC.partial_original_stage_count===4&&RC.restoration_algorithms_unchanged===true);
 const changes=I.metadata.base_compare.files,relativeChanges=changes.map(x=>x.filename.slice(I.config.prefix.length+1));
 check("actual complete core delta",I.metadata.base_compare.too_large!==true&&changes.length===79&&changes.every(x=>x.filename.startsWith(I.config.prefix+"/"))&&!changes.some(x=>x.filename.startsWith(".github/")));
 check("old grafts absent from actual change set",GB.grafts.slice(0,80).every(x=>!relativeChanges.includes(x.path))&&newGrafts.every(x=>changes.some(y=>y.filename===I.config.prefix+"/"+x.path&&y.status==="added")));
 check("selected source audit and peer paths changed exactly",S.targets.every(t=>[t.source_path,t.audit_path,I.config.prefix+"/"+t.original_source_review.local_file].every(path=>changes.some(x=>x.filename===path))));
 const FD=J("final_binding_delta"),finalChanges=I.metadata.final_compare.files;
 check("final actual documentary-only paths",I.metadata.final_compare.too_large!==true&&eq(finalChanges.map(x=>x.filename.slice(I.config.prefix.length+1)).sort(),["CONTROL_REVIEW_CONTRACT.json","CORE_READBACK_RECEIPT.json","FINAL_BINDING_DELTA.json","PREPARATION_MANIFEST.json","PUBLICATION_READBACK.json","READINESS.json","scope.json"].sort()));
 check("final core binding and zero executable changes",FD.core_commit===I.config.core&&FD.required_reviewed_commit===I.config.core&&FD.source_snapshot===I.config.core&&FD.executable_changes===0&&FD.source_audit_review_changes===0&&FD.original_graft_changes===0&&FD.scope_status==="UNFROZEN"&&FD.frames.length===4&&FD.changed_document_count===4&&FD.changed_semantic_leaf_count===15);
 const frameKeys={"scope.json":["scope","final_scope"],"CONTROL_REVIEW_CONTRACT.json":["contract","final_contract"],"READINESS.json":["readiness","final_readiness"],"PREPARATION_MANIFEST.json":["core_preparation_manifest","preparation_manifest"]};
 const get=(x,path)=>path.reduce((v,k)=>v?.[k],x),set=(x,path,value)=>{let v=x;for(let i=0;i<path.length-1;i++)v=v[path[i]];v[path.at(-1)]=value;};
 let semanticCount=0;
 for(const f of FD.frames){const keys=frameKeys[f.path];check("full documentary byte frame "+f.path,!!keys&&f.before===body(keys[0])&&f.after===body(keys[1])&&eq(pin(f.before),f.before_pin)&&eq(pin(f.after),f.after_pin)&&f.inverse_exact===true);
  let forward=JSON.parse(f.before),inverse=JSON.parse(f.after);
  for(const c of f.changes){semanticCount++;check("documentary exact semantic field "+f.path+"/"+c.path.join("."),eq(get(forward,c.path),c.before)&&eq(get(inverse,c.path),c.after));set(forward,c.path,c.after);}
  for(const c of [...f.changes].reverse())set(inverse,c.path,c.before);
  check("documentary semantic whole inverse "+f.path,eq(forward,JSON.parse(f.after))&&eq(inverse,JSON.parse(f.before)));
 }
 check("documentary leaf count independently counted",semanticCount===15&&FD.whole_inverse_exact===true);
 for(const[k,f]of Object.entries(F)){if(f.path?.startsWith(I.config.prefix+"/")&&f.commit===I.config.core){const rel=f.path.slice(I.config.prefix.length+1),saved=M.files[rel];if(saved&&!frameKeys[rel])check("final manifest retained pin "+rel,eq(three(saved),hashes[k]));}}
 check("final manifest counts and exact roles",M.source_snapshot===I.config.core&&M.reviewed_commit===I.config.core&&eq(M.counts,{new_modules:3,new_endpoints:3,new_stages:9,old_imports:6})&&eq(M.roles,C.roles)&&M.active_workflow_written===false);
 const PR=J("publication_receipt");
 check("author publication receipt current identities only",PR.required_reviewed_commit===I.config.core&&PR.source_snapshot===I.config.core&&PR.binding_commit===I.config.binding&&PR.complete_text_version_count===54&&PR.complete_text_readbacks.length===54&&PR.actual_original_graft_metadata_checks.length===31);
 check("final commit metadata and sole receipt update",I.metadata.final.sha===I.config.final&&I.metadata.final.parents.length===1&&I.metadata.final.parents[0].sha===I.config.binding&&I.metadata.final.tree.sha==="e3bb7d6cb12a821ba0de23bac71f94e85e6a9694");
 return {schema:"p196-incoming-next-three-static-control-checks-v1",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,checks,hashes,source_bindings:sourceBindings,full_public_types:fullPublic,full_expanded_types:fullAudit,raw_public_types:rawPublic,raw_expanded_types:rawAudit,public_argument_counts:args,controller_regions:regions.controller,restorer_regions:regions.additional_original_restorer,changed_regions:changed,new_original_module:N.expected,original_partition:N.original_partition,graft_metadata_count:leaves.length,source_or_gate_edits:false,native_invocations:0,original_endpoint_requests:0,binary_reads:0,production_validator_invocations:0,intake_invocations:0,ref_changes:0};
}

