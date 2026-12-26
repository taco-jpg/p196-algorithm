function verifyResidualFourControls(I,U,G,pythonRegions,declarations,binderNames){
 "use strict";
 const checks=[],norm=v=>v&&typeof v==="object"?Array.isArray(v)?v.map(norm):Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v,eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const check=(id,ok,evidence)=>checks.push({id,status:ok?"PASS":"FAIL",...(evidence===undefined?{}:{evidence})});
 const pin=t=>{const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
 const three=x=>({bytes:x?.bytes,sha256:x?.sha256,git_blob:x?.git_blob||x?.git_blob_sha1});
 const F=I.files,body=k=>F[k].content,J=k=>JSON.parse(body(k)),H={},C=J("final_contract"),S=J("final_scope"),D=J("delta"),FB=J("functions"),P=J("project_closure"),TI=J("inventory"),API=J("source_api"),M=J("preparation_manifest"),BP=J("baseline_control_peer"),BA=J("baseline_acceptance"),L=J("lineage"),BB=J("baseline_bindings"),FD=J("final_binding"),PR=J("publication_receipt");
 const oldmods=["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.GrowingNineUpperCutBoundary","P196.Actual196NongrowthAdjacency.OuterOneThreeColumnImage","P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal","P196.Actual196NongrowthAdjacency.ReturnedNineFourteenIncomingProfile","P196.Actual196NongrowthAdjacency.NineFourteenTenTwoIncomingProfile"];
 const names=["NineFourteenTenTwoFourthPredecessorProfile","SixThreeNineIncomingProfile","SixThreeFourteenFourPredecessorProfile","FiveNineNineIncomingProfile"],mods=names.map(x=>"P196.Actual196NongrowthAdjacency."+x),endpoints=S.targets.flatMap(x=>x.endpoints),counts={new_modules:4,new_endpoints:5,new_stages:12,old_imports:6};
 for(const[k,f]of Object.entries(F)){H[k]=pin(f.content);check("complete saved UTF-8 input "+k,H[k].git_blob===f.sha,{commit:f.commit,path:f.path,...H[k],retrieval_mode:f.retrieval_mode||"complete immutable UTF-8 read"});}
 check("exact current immutable core",I.metadata.core.sha===I.config.core&&I.metadata.core.tree.sha===I.config.tree&&I.metadata.core.parents[0].sha===I.config.base);
 check("exact inactive evidence base",I.metadata.base.sha===I.config.base&&I.metadata.base.tree.sha===BB.actual_base_tree&&BB.actual_base===I.config.base);
 check("actual final contract core bindings",C.reviewed_commit===I.config.core&&C.source_snapshot===I.config.core&&S.source_commit===I.config.core);
 check("standard required control interface",C.required_schema==="p196-r95-affine-nine-consumers-control-review-v1"&&C.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&C.source_api_reviews_preserved===true&&C.source_audit_changed===false&&eq(C.blockers,[]));
 for(const[k,v]of Object.entries({new_module_count:4,new_endpoint_count:5,new_native_stages:12,old_module_count:6}))check("current cardinality "+k,C[k]===v&&S[k]===v&&P[k]===v);
 check("exact ordered module and endpoint counts",eq(S.targets.map(t=>t.module),mods)&&eq(S.targets.map(t=>t.endpoints.length),[1,1,1,2])&&endpoints.length===5);
 check("descriptor independently computed",U.sha256(U.utf8encode(JSON.stringify(norm(S.targets))))===C.target_descriptor_sha256&&C.target_descriptor_sha256==="43039c66689045dbbe8f898607a1c9d8a20747c6ac086f3fb3cb2caecb17ab7e");
 check("baseline genuine report bound",D.baseline.core===I.config.baseline_core&&D.baseline.final===I.config.baseline_final&&D.baseline.actual_evidence_base===I.config.base&&BP.reviewed_commit===I.config.baseline_core&&BP.checks_passed===304&&BP.checks_failed===0&&BP.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&eq(H.baseline_control_peer,three(D.baseline.genuine_peer))&&F.baseline_control_peer.commit===D.baseline.genuine_peer.commit);
 check("baseline report no runtime inference",BP.operations.native_actions===0&&BP.operations.original_endpoint_requests===0&&BP.operations.binary_reads===0&&BP.source_or_gate_edits===false);
 const roleNames=["controller","original_provider","workflow","project_closure","original_import_bindings","original_graft_bindings","additional_original_imports","additional_original_restorer"];
 check("exact eight roles",eq(Object.keys(C.roles).sort(),roleNames.slice().sort()));
 for(const k of roleNames)check("actual role "+k,C.roles[k].path===F[k].path&&eq(H[k],three(C.roles[k])));
 check("scope genuinely inactive",S.status==="UNFROZEN"&&S.activation_base===null&&S.root_control_review===null&&S.independent_control_review===null&&S.activation_branch==="research/serotine95-affine-nine-consumers-r1-native-20261224");
 check("zero unauthorized native additions",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>S[k]===0)&&S.canonical_verifier_invoked===false&&eq(S.pending119_dependencies,[])&&S.target_sources_unchanged===true&&S.authentic_original_receipt_binding===true);
 for(const[cur,old,part,n]of [["controller","baseline_controller",D.controller,18],["workflow","baseline_workflow",D.workflow,3]]){
  check("complete substitution count "+cur,part.patches.length===n);
  let fw=body(old),iv=body(cur);
  for(const[x,i]of part.patches.map((x,i)=>[x,i])){check("unique forward substitution "+cur+"/"+i,fw.split(x.before).length===2);fw=fw.replace(x.before,x.after);}
  for(const[x,i]of part.patches.map((x,i)=>[x,i]).reverse()){check("unique inverse substitution "+cur+"/"+i,iv.split(x.after).length===2);iv=iv.replace(x.after,x.before);}
  check("whole executable forward and inverse "+cur,fw===body(cur)&&iv===body(old)&&eq(H[old],three(part.before))&&eq(H[cur],three(part.after))&&part.full_forward_exact===true&&part.full_inverse_exact===true);
 }
 const oldregions=pythonRegions(body("baseline_controller")),regions=pythonRegions(body("controller"));
 check("whole 35 region order",regions.length===35&&eq(oldregions.map(x=>[x.name,x.kind]),regions.map(x=>[x.name,x.kind]))&&FB.controller.regions.length===35);
 const bindings=regions.map((r,i)=>({name:r.name,kind:r.kind,before:pin(oldregions[i].body),after:pin(r.body),unchanged:r.body===oldregions[i].body}));
 for(let i=0;i<bindings.length;i++)check("complete controller region "+bindings[i].name,eq(bindings[i],FB.controller.regions[i]));
 const changed=bindings.filter(x=>!x.unchanged).map(x=>x.name),closures=["NativeGate.stage.kill_group","NativeGate.stage.interrupt"];
 check("only expected five callables and containing class changed",eq(changed,["load_scope","bind_control_review","preflight","NativeGate","NativeGate.execute","collect"]));
 check("32 callables with27 exact",bindings.filter(x=>x.kind==="def"&&!closures.includes(x.name)).length===32&&bindings.filter(x=>x.kind==="def"&&!closures.includes(x.name)&&x.unchanged).length===27&&FB.callables===32&&FB.unchanged_callables===27);
 check("both nested cleanup closures exact",bindings.filter(x=>closures.includes(x.name)).length===2&&bindings.filter(x=>closures.includes(x.name)).every(x=>x.unchanged)&&FB.all_nested_closures_unchanged===true);
 check("function binding full controller pins",eq(H.baseline_controller,three(FB.controller.before))&&eq(H.controller,three(FB.controller.after))&&FB.controller.before.commit===I.config.base);
 const code=body("controller"),wf=body("workflow"),has=(s,...xs)=>xs.every(x=>s.includes(x));
 const list=n=>JSON.parse(new RegExp("^"+n+"=(\\[[\\s\\S]*?\\n\\])","m").exec(code)[1]),inputPins=JSON.parse(/^INPUT_PINS=(\{[\s\S]*?\n\})/m.exec(code)[1]);
 check("literal selected lists",eq(list("EXPECTED_MODULES"),mods)&&eq(list("EXPECTED_ENDPOINTS"),endpoints)&&eq(list("EXPECTED_OLD_MODULES"),oldmods));
 check("literal descriptor",code.includes('TARGET_DESCRIPTOR_SHA="'+C.target_descriptor_sha256+'"'));
 const inputKeys={"PROJECT_CLOSURE.json":"project_closure","FULL_TYPE_INVENTORY.json":"inventory","ORIGINAL_GIT_BINDINGS.json":"original_graft_bindings","INTAKE.json":"original_import_bindings","ADDITIONAL_ORIGINAL_IMPORTS.json":"additional_original_imports","restore_original_members.py":"additional_original_restorer"};
 for(const[n,k]of Object.entries(inputKeys))check("literal input pin "+n,eq(inputPins[n],{bytes:H[k].bytes,sha256:H[k].sha256}));
 check("truthful fixed4/full5/12 accepted summary",has(code,'"strict_compilations":4,"official_same_object_replays":4,"native_processes":12,','"modules":self.accepted,"endpoint_count":5,"explicit_imported_types":5,','"old_source_object_files_unchanged":12,"old_module_builds":0,"old_module_replays":0,','assert len(self.receipts)==12 and len(self.accepted)==4'));
 check("fixed resource and strict command limits",has(code,'FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]',"CAP=8*1024**3","BUDGET=1200",'assert len(os.sched_getaffinity(0))==1')&&has(wf,"timeout-minutes: 40",'LEAN_NUM_THREADS: "1"','KERNEL_REPLAY_JOBS: "1"'));
 const unchanged=["original_provider","original_import_bindings","original_graft_bindings","additional_original_imports","additional_original_restorer","restoration_contract","closure"];
 for(const k of unchanged){const base=F["baseline_"+k],name=F[k].path.split("/").at(-1),now=I.metadata.current_directory.find(x=>x.name===name),bd=I.metadata.base_directory.find(x=>x.name===name),fd=I.metadata.final_directory.find(x=>x.name===name);
  check("complete unchanged old-import/control bytes "+k,body(k)===base.content&&now.sha===H[k].git_blob&&bd.sha===now.sha&&fd.sha===now.sha&&now.size===H[k].bytes);
 }
 check("zero restoration substitutions",D.restorer.unchanged===true&&eq(three(D.restorer.binding),H.additional_original_restorer)&&J("restoration_delta").substitutions.length===0&&J("restoration_delta").whole_source_unchanged===true&&J("restoration_delta").new_intake===0&&J("restoration_delta").new_old_native_calls===0);
 const GB=J("original_graft_bindings"),AD=J("additional_original_imports"),OP=J("baseline_project"),RD=J("restoration_delta"),RC=J("restoration_contract");
 const subtree=I.metadata.current_directory.find(x=>x.name==="original-members"),basesubtree=I.metadata.base_directory.find(x=>x.name==="original-members"),finalsubtree=I.metadata.final_directory.find(x=>x.name==="original-members");
 check("all111 saved original grafts unchanged",GB.grafts.length===111&&eq(GB,J("baseline_original_graft_bindings"))&&subtree.sha===basesubtree.sha&&subtree.sha===finalsubtree.sha&&subtree.sha===BB.original_member_subtree_unchanged&&BB.unchanged_grafts===111&&RD.grafts_unchanged===111);
 check("all six original bindings unchanged",eq(P.old_modules,OP.old_modules)&&eq(AD,J("baseline_additional_original_imports"))&&eq(RC,J("baseline_restoration_contract"))&&eq(P.old_modules.map(x=>x.module),oldmods)&&RC.old_module_count===6);
 check("no new custody or proof command",AD.new_original_acquisitions===0&&AD.new_intake_invocations===0&&AD.new_proof_commands===0&&AD.whole_archive_reconstruction===false&&GB.original_payload_downloads===0&&P.native_reexecution_of_old===0);
 check("current original partition retained",eq(AD.modules[4],J("baseline_additional_original_imports").modules[4])&&AD.modules[4].original_cohort_status==="FAILED"&&AD.modules[4].cohort_receipt===null&&AD.modules[4].trace===null&&AD.modules[4].canonical_replay_key===null);
 check("all old/new project ordering",eq(P.project_order,[...oldmods,...mods])&&P.old_modules.every(x=>x.new_native_calls===0)&&eq(P.unselected_dependencies,[]));
 for(const mod of P.project_order)check("project edge ordering "+mod,Array.isArray(P.project_edges[mod])&&P.project_edges[mod].every(x=>P.project_order.indexOf(x)>=0&&P.project_order.indexOf(x)<P.project_order.indexOf(mod)));
 const sourceBindings=[],pub={},aud={},rawPub={},rawAud={},argCounts={};
 check("full type inventory counts",TI.new_module_count===4&&TI.new_endpoint_count===5&&TI.modules.length===4&&API.targets.length===4);
 for(let i=0;i<4;i++){
  const t=S.targets[i],sk=`target${i}_source_copy`,ak=`target${i}_audit_copy`,pk=`target${i}_peer_copy`,r=J(pk),inv=TI.modules[i],api=API.targets[i];
  for(const role of ["source","audit"]){
   const ck=`target${i}_${role}_copy`,ok=`target${i}_${role}_origin`,b=r[role];
   check("actual paired source role "+i+"/"+role,body(ck)===body(ok)&&F[ok].commit===t[role+"_origin_commit"]&&F[ok].path===t[role+"_origin_path"]&&F[ck].path===t[role+"_path"]);
   check("paired source and peer pin "+i+"/"+role,eq(H[ck],{bytes:t[role+"_bytes"],sha256:t[role+"_sha256"],git_blob:t[role+"_git_blob"]})&&eq(H[ck],three(b))&&b.commit===t[role+"_origin_commit"]&&b.path===t[role+"_origin_path"]&&b.git_blob_sha1===H[ck].git_blob);
  }
  const rp=t.original_source_review,ok=`target${i}_peer_origin`;
  check("actual genuine review copied unchanged "+i,body(pk)===body(ok)&&F[ok].commit===rp.commit&&F[ok].path===rp.path&&eq(H[pk],three(rp))&&F[pk].path===I.config.prefix+"/"+rp.local_file);
  check("genuine source review interface "+i,r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.reviewed_commit===t.source_origin_commit&&r.checks_failed===0&&eq(r.blockers,[])&&r.independent_of_source_author===true&&(r.source_or_audit_edits_by_reviewer===false||r.source_or_audit_edits_by_reviewer===0)&&r.native_acceptance===false);
  const ds=declarations(body(sk)).filter(x=>x.kind==="theorem"&&!x.private),ex=[...body(ak).matchAll(/(?:^|\n)example([\s\S]*?):=/g)];
  const imports=[...body(sk).matchAll(/^import ([^\r\n]+)$/gm)].map(x=>x[1]),srcCommands=[...body(sk).matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),auditCommands=[...body(ak).matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  check("complete ordered public declarations "+i,ds.length===t.endpoints.length&&ex.length===t.endpoints.length&&eq(ds.map(x=>t.module+"."+x.name),t.endpoints)&&eq(inv.endpoints,t.endpoints)&&eq(r.endpoints,t.endpoints)&&eq(api.endpoints,t.endpoints)&&inv.module===t.module&&api.module===t.module);
  check("exact imported project providers "+i,eq(imports,t.imports)&&eq(imports,r.imports)&&imports.every(x=>oldmods.includes(x))&&eq(P.new_modules[i],{module:t.module,imports,endpoints:t.endpoints}));
  check("strict source options and paired snapshot "+i,has(body(sk),"set_option autoImplicit false","set_option Elab.async false")&&t.source_origin_commit===t.audit_origin_commit&&t.source_or_audit_edited===false);
  check("exact source/audit axiom commands "+i,eq(srcCommands,t.endpoints)&&eq(auditCommands,t.endpoints)&&eq(srcCommands,t.source_axiom_commands)&&eq(auditCommands,t.audit_axiom_commands)&&eq(t.source_axiom_resolved_endpoints,t.endpoints)&&t.source_axiom_namespace===t.module&&body(sk).lastIndexOf("#print axioms ")<body(sk).lastIndexOf("end "+t.module));
  for(let j=0;j<ds.length;j++){
   const e=t.endpoints[j],x=ds[j].raw_type,y=ex[j][1],args=binderNames(x);
   pub[e]=x.trim();aud[e]=y.trim();rawPub[e]=x;rawAud[e]=y;argCounts[e]=args.length;
   check("complete actual source/audit type "+e,x.trim()===y.trim()&&inv.raw_public_types[e]===x&&inv.raw_expanded_types[e]===y&&inv.full_public_types[e]===x.trim()&&inv.full_expanded_types[e]===y.trim());
   check("genuine public/expanded type map "+e,r.full_public_types[e]===x.trim()&&r.full_expanded_types[e]===y.trim()&&r.full_expanded_audit_matches_public_type_byte_for_byte===true&&(r.public_argument_counts||r.explicit_argument_counts)[e]===args.length);
   check("current API type maps "+e,api.raw_public_types[e]===x&&api.raw_expanded_types[e]===y&&api.full_public_types[e]===x.trim()&&api.full_expanded_types[e]===y.trim());
   check("full applied imported endpoint "+e,body(ak).replace(/\s+/g," ").includes(e+" "+args.join(" ")));
  }
  check("genuine reviews in both collected control sets "+i,list("CONTROL_FILES").includes(rp.local_file)&&list("EXECUTABLE_INPUT_FILES").includes(rp.local_file));
  sourceBindings.push({module:t.module,endpoints:t.endpoints,source_origin:{commit:t.source_origin_commit,path:t.source_origin_path,...H[sk]},audit_origin:{commit:t.audit_origin_commit,path:t.audit_origin_path,...H[ak]},genuine_peer:{commit:rp.commit,path:rp.path,...H[pk]},imports,argument_counts:Object.fromEntries(t.endpoints.map(e=>[e,argCounts[e]]))});
 }
 check("exact five complete maps and caller counts",Object.keys(pub).length===5&&eq(pub,aud)&&eq(Object.keys(pub),endpoints)&&eq(Object.values(argCounts),[10,9,9,9,13]));
 check("current Fourth repair binding",S.targets[0].source_origin_commit==="32b0edda424d43e4df7ed853a8e4d7aaf74e3a80"&&S.targets[0].audit_origin_commit===S.targets[0].source_origin_commit&&S.targets[0].original_source_review.commit==="7005bbc5a5ac14b6884a064e20ae8cd1971cd2c4");
 check("current Five corrected binding",S.targets[3].source_origin_commit==="e4f23b3ad00514e61411bec5047c9d4090eaa231"&&S.targets[3].audit_origin_commit===S.targets[3].source_origin_commit&&S.targets[3].original_source_review.commit==="2d7fe76047af394e2286841cad9dfe350f43d996");
 check("reviewer authored source has genuine external source peer",S.targets[1].source_origin_commit==="bf594357384f16bd49ba7b312519a6c35f525d78"&&S.targets[1].original_source_review.commit==="fb0d455e69353ded2337c1b0819c9083341a7ad7"&&J("target1_peer_copy").independent_of_source_author===true);
 check("current original terminal identity from saved receipt",BA.identity.run_id===51973942418&&BA.identity.job_id===160694916550&&BA.identity.run_attempt===1&&BA.identity.head==="aa4818a6696893faee5a1cfa507018c1ed2da15b"&&eq(BA.identity,L.prior.identity)&&eq(H.baseline_acceptance,three(L.prior))&&F.baseline_acceptance.commit===I.config.base);
 check("truthful prior partial acceptance",BA.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&BA.checks_passed===257&&BA.checks_failed===0&&BA.full_cohort_native_acceptance===false&&BA.accepted_module_count===2&&BA.accepted_endpoint_count===3&&eq(BA.partition,L.prior.partition));
 check("prior successful OneNine and TenSeventeen excluded",eq(BA.partition.accepted,["P196.Actual196NongrowthAdjacency.OneNineSevenIncomingProfile","P196.Actual196NongrowthAdjacency.TenSeventeenNineIncomingProfile"])&&BA.partition.accepted.every(x=>!mods.includes(x)));
 check("only failed Fourth retried and three new modules selected truthfully",eq(BA.partition.failed,[mods[0]])&&eq(BA.partition.unattempted,[])&&eq(L.successor.modules,mods)&&L.successor.FourthPredecessor_repaired_pair===S.targets[0].source_origin_commit&&L.successor.SixThreeNine_first_attempt_pair===S.targets[1].source_origin_commit&&L.successor.SixThreeFourteen_first_attempt_pair===S.targets[2].source_origin_commit&&L.successor.FiveNineNine_corrected_first_attempt_pair===S.targets[3].source_origin_commit);
 check("all22 known accepted modules excluded",L.known_accepted_targets_excluded.length===22&&new Set(L.known_accepted_targets_excluded).size===22&&L.known_accepted_targets_excluded.every(x=>!mods.includes(x))&&eq(L.known_accepted_targets_excluded,M.known_accepted_targets_excluded));
 const coreChanges=I.metadata.base_compare.files,finalChanges=I.metadata.final_compare.files,rels=coreChanges.map(x=>x.filename.slice(I.config.prefix.length+1));
 check("bounded complete core path delta",I.metadata.base_compare.too_large!==true&&coreChanges.length===41&&coreChanges.every(x=>x.filename.startsWith(I.config.prefix+"/"))&&!coreChanges.some(x=>x.filename.startsWith(".github/")));
 check("current core compared paths match author receipt",eq(coreChanges.map(x=>({path:x.filename,status:x.status})),PR.actual_core_delta)&&PR.actual_inactive_base===I.config.base&&PR.required_reviewed_commit===I.config.core);
 check("unchanged original controls absent from changes",unchanged.every(k=>!coreChanges.some(x=>x.filename===F[k].path))&&!coreChanges.some(x=>x.filename.includes("/original-members/")));
 check("only expected selected source/audit/review paths change",eq(rels.filter(x=>x.startsWith("sources/")||x.startsWith("reviews/")).sort(),[...names.map(n=>"sources/"+n+".lean.txt"),...names.map((_,i)=>"sources/ImportedAudit"+(i+1)+".lean.txt"),...names.map(n=>"reviews/"+n+".COMBINED_REVIEW.json")].sort()));
 for(const[k,f]of Object.entries(F))if(f.current_copy){const md=I.metadata.baseline_copy_directory.find(x=>x.name===f.current_copy.path.split("/").at(-1));check("actual retained baseline copy "+k,!!md&&md.sha===H[k].git_blob&&md.size===H[k].bytes);}
 check("actual frozen baseline scope copy provenance",I.metadata.base_directory.find(x=>x.name==="scope.json").sha===H.baseline_scope.git_blob);
 const expectedFinal=["CONTROL_REVIEW_CONTRACT.json","CORE_READBACK_RECEIPT.json","FINAL_BINDING_DELTA.json","PREPARATION_MANIFEST.json","PUBLICATION_READBACK.json","READINESS.json","scope.json"];
 check("actual final documentary-only delta",I.metadata.final_compare.too_large!==true&&eq(finalChanges.map(x=>x.filename.slice(I.config.prefix.length+1)).sort(),expectedFinal.sort()));
 check("four final raw frames and15 fields",FD.reviewed_core===I.config.core&&FD.source_snapshot===I.config.core&&FD.core_tree===I.config.tree&&FD.frames.length===4&&FD.semantic_change_count===15&&FD.executable_source_audit_review_unchanged===true&&FD.roles_unchanged===true&&eq(J("contract").roles,J("final_contract").roles)&&FD.root_control_review===null&&FD.independent_control_review===null&&FD.activation_base===null);
 const fkeys={"scope.json":["scope","final_scope"],"CONTROL_REVIEW_CONTRACT.json":["contract","final_contract"],"READINESS.json":["readiness","final_readiness"],"PREPARATION_MANIFEST.json":["core_preparation_manifest","preparation_manifest"]};
 const get=(o,p)=>p.reduce((v,k)=>v[k],o),set=(o,p,v)=>{let n=o;for(let i=0;i<p.length-1;i++)n=n[p[i]];n[p.at(-1)]=v;};let leaves=0;
 const difference=(a,b,path=[])=>{
  if(eq(a,b))return[];
  if(a&&b&&typeof a==="object"&&typeof b==="object"&&!Array.isArray(a)&&!Array.isArray(b)){
   const keys=[...new Set([...Object.keys(a),...Object.keys(b)])].sort();
   return keys.flatMap(k=>difference(a[k],b[k],[...path,k]));
  }
  return[{path,field:path.join("."),before:a,after:b}];
 };
 for(const fr of FD.frames){
  const name=fr.path.slice(I.config.prefix.length+1),keys=fkeys[name];
  check("full raw documentary frame "+name,!!keys&&fr.before===body(keys[0])&&fr.after===body(keys[1])&&eq(pin(fr.before),three(fr.before_pin))&&eq(pin(fr.after),three(fr.after_pin))&&eq(fr.forward,{before:fr.before,after:fr.after})&&eq(fr.inverse,{before:fr.after,after:fr.before}));
  const fw=JSON.parse(fr.before),iv=JSON.parse(fr.after),actual=difference(fw,iv);
  check("declared semantic fields match independent recursive diff "+name,eq(actual.map(({field,before,after})=>({field,before,after})),fr.semantic_changes));
  for(const ch of actual){leaves++;check("exact documentary field "+name+"/"+ch.field,eq(get(fw,ch.path),ch.before)&&eq(get(iv,ch.path),ch.after));set(fw,ch.path,ch.after);}
  for(const ch of [...actual].reverse())set(iv,ch.path,ch.before);
  check("complete semantic inverse "+name,eq(fw,JSON.parse(fr.after))&&eq(iv,JSON.parse(fr.before)));
 }
 check("independently counted15 final leaves",leaves===15);
 check("final manifest and readiness exact pending state",M.reviewed_commit===I.config.core&&M.source_snapshot===I.config.core&&eq(M.counts,counts)&&M.target_descriptor_sha256===C.target_descriptor_sha256&&M.status==="UNFROZEN_CONTROLS_PENDING"&&M.scope_approval===null&&M.source_or_audit_edits===false&&M.native_or_original_actions===0&&J("final_readiness").source_commit===I.config.core&&J("final_readiness").activation_allowed===false&&J("final_readiness").root_control_review===null&&J("final_readiness").independent_control_review===null&&J("final_readiness").activation_base===null);
 for(const[k,f]of Object.entries(F))if(f.commit===I.config.core&&f.path.startsWith(I.config.prefix+"/")){
  const rel=f.path.slice(I.config.prefix.length+1),stored=M.files[rel];
  if(stored&&!fkeys[rel])check("final manifest current immutable pin "+rel,eq(three(stored),H[k]));
 }
 check("current publication receipt identities",PR.required_reviewed_commit===I.config.core&&PR.source_snapshot===I.config.core&&PR.documentary_binding===I.config.binding&&PR.core_tree===I.config.tree&&eq(PR.counts,counts)&&PR.target_descriptor_sha256===C.target_descriptor_sha256&&PR.scope_status==="UNFROZEN"&&PR.root_control_review===null&&PR.independent_control_review===null&&PR.activation_base===null&&Object.values(PR.operations).every(x=>x===0)&&eq(PR.preservation_parents,FD.additional_preservation_parents)&&eq(PR.actual_documentary_delta,I.metadata.binding_compare.files.map(x=>({path:x.filename,status:x.status}))));
 check("sole receipt final child",I.metadata.final.sha===I.config.final&&I.metadata.final.parents.length===1&&I.metadata.final.parents[0].sha===I.config.binding&&I.metadata.binding.parents.length===3&&eq(I.metadata.binding.parents.map(x=>x.sha),[I.config.core,"cc0de4155441daab0d1cb4f6e812a2fce43ed198","72eafda002c152761ecfadd126d544be9570a5cd"])&&I.metadata.receipt_compare.too_large!==true&&eq(I.metadata.receipt_compare.files.map(x=>x.filename),[I.config.prefix+"/PUBLICATION_READBACK.json"]));
 return{schema:"p196-incoming-residual-four-static-control-checks-v1",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,checks,hashes:H,source_bindings:sourceBindings,full_public_types:pub,full_expanded_types:aud,raw_public_types:rawPub,raw_expanded_types:rawAud,public_argument_counts:argCounts,controller_regions:bindings,changed_regions:changed,baseline_control_checks_reused:304,old_imports_unchanged:6,original_grafts_unchanged:111,original_partition:BA.partition,source_or_gate_edits:false,native_invocations:0,original_endpoint_requests:0,binary_reads:0,production_validator_invocations:0,intake_invocations:0,ref_changes:0};
}
