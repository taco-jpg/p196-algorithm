function reviewScalarFiveControl(I,H,P,PY,V){
 const checks=[],C=(name,pass)=>checks.push({name,pass:!!pass}),F=I.files,B=I.baseline;
 const j=n=>JSON.parse(F[n]),same=V.same,core="17f1a9adb34f485f66efa646f4a748288f4aa95c",prefix=I.prefix;
 const brief=m=>({sha:m.sha,tree:m.tree.sha,parents:m.parents.map(p=>p.sha)});
 const S=j("scope.json"),prior=JSON.parse(B["scope.json"].content),K=j("CONTROL_REVIEW_CONTRACT.json"),D=j("CONTROL_DELTA.json"),M=I.actualMetadata;
 const pin=(s,r)=>{const h=H(s);return h.bytes===r.bytes&&h.sha256===r.sha256&&h.git_blob===(r.git_blob||r.git_blob_sha1||r.git_blob_sha);};
 C("actual immutable source/control core",M[core].tree.sha==="19803678ff45e9097831d38ab7d3803cfab0bc1e");
 C("actual ordered source/review parents",same(brief(M[core]).parents,["327cdb7ca64714f1d178cb2449f91ab475c5b4ad","954ec46f9c0423821f30caa961cd707e78eac052"]));
 C("actual current gate subtree",I.gateTree==="46c4e2ec65e44554bf308630a1c726c32b10c509");
 C("exact88 actual core changes",I.coreDelta.changes.length===88);
 C("exact72 additions and16 modifications",I.coreDelta.changes.filter(x=>!x.old).length===72&&I.coreDelta.changes.filter(x=>x.old&&x.current).length===16);
 C("no deletion/outside gate",I.coreDelta.changes.every(x=>x.current&&x.path.startsWith(prefix+"/")));
 C("original member subtree unchanged",I.originalMembers?.sha==="62b1b5611cee8407d8cb129424e0f6cb4cfefdfc");
 C("no active workflow",I.activeWorkflow===null);
 const manifest=j("CURRENT_CORE_FILE_MANIFEST.json");
 C("complete current manifest plus self",manifest.current_files.length===115&&Object.keys(F).length===116);
 for(const r of manifest.current_files){
  C("current complete version "+r.path,pin(F[r.path],r));
  const e=I.coreLeaves[r.path];C("actual current tree member "+r.path,e?.sha===r.git_blob&&e.size===r.bytes&&e.type==="blob");
 }
 const self=I.coreLeaves["CURRENT_CORE_FILE_MANIFEST.json"];C("complete manifest actual binding",self.sha===H(F["CURRENT_CORE_FILE_MANIFEST.json"]).git_blob&&self.size===H(F["CURRENT_CORE_FILE_MANIFEST.json"]).bytes);
 for(const m of I.preparationMetadata)C("actual source ancestry metadata "+m.sha,!!M[m.sha]&&same(brief(M[m.sha]),m));
 C("all25 source ancestry roles retained",I.requiredSourceAncestors.length===25);
 for(const p of I.requiredSourceAncestors)C("reachable selected role "+p.role+" "+p.module,p.path_from_planned_parent.at(-1)===p.sha&&brief(M[core]).parents.includes(p.path_from_planned_parent[0])&&p.path_from_planned_parent.every((sha,n)=>n===p.path_from_planned_parent.length-1||M[sha]?.parents.some(q=>q.sha===p.path_from_planned_parent[n+1])));
 const old= B["prepare_affine_nine_consumers_gate.py"].content, now=F["prepare_affine_nine_consumers_gate.py"];
 C("whole concrete controller forward frame",D.controller.complete_before===old&&D.controller.complete_after===now&&V.forward(old,D.controller.patches)===now);
 C("whole concrete controller inverse frame",V.forward(now,D.controller.patches,true)===old);
 C("exact one descriptor-only substitution",D.controller.patches.length===1&&old.split(priorDescriptor()).length===2&&old.replace(priorDescriptor(),K.target_descriptor_sha256)===now);
 function priorDescriptor(){return "8a744f99fafc45ddd16b13325634f4b99ae7f8360663ea86304f4b40143eb303";}
 C("literal descriptor matches current targets",V.assignment(now,"TARGET_DESCRIPTOR_SHA")===H(V.stable(S.targets)).sha256&&K.target_descriptor_sha256===H(V.stable(S.targets)).sha256);
 C("descriptor exact expected",K.target_descriptor_sha256==="154aa007a04f92a62de529019e8dfb45d7db2314ac78f21ce0edba1da64c6fdc");
 const oldRegions=PY(old),newRegions=PY(now),FB=j("FUNCTION_BINDINGS.json").controller;
 C("exact35 unchanged Python regions",oldRegions.length===35&&newRegions.length===35&&FB.total_regions===35);
 for(let n=0;n<35;n++)C("whole region unchanged "+oldRegions[n].name,oldRegions[n].name===newRegions[n].name&&oldRegions[n].body===newRegions[n].body&&pin(newRegions[n].body,FB.regions[n].after));
 C("all32 callables two nested closures unchanged",FB.whole_callables===32&&FB.unchanged_whole_callables===32&&FB.nested_closures===2&&FB.unchanged_nested_closures===2);
 for(const [role,r]of Object.entries(K.roles)){
  const name=r.path.slice(prefix.length+1);
  C("contract current eight-role pin "+role,pin(F[name],r));
  if(role!=="controller")C("complete runtime role unchanged "+role,F[name]===B[name].content);
 }
 for(const n of ["FULL_TYPE_INVENTORY.json","RESTORATION_CONTRACT.json","RESTORATION_DELTA.json","minimal-dependency-closure.json","AUDIT_SCOPE_REPAIR_BINDINGS.json","AUDIT_REPAIR_CONTROL_DELTA.json","SOURCE_REVIEW_PUBLICATION_QUALIFICATIONS.json","BLOCKED_PREPARATION_HISTORY.json"])C("unchanged accepted control/history "+n,F[n]===B[n].content);
 C("same five module order",same(S.targets.map(t=>t.module),prior.targets.map(t=>t.module))&&S.targets.length===5);
 C("five endpoints fifteen stages old six",S.new_module_count===5&&S.new_endpoint_count===5&&S.new_native_stages===15&&S.old_module_count===6);
 C("no premature activation",S.status==="UNFROZEN"&&S.source_commit===null&&S.activation_base===null&&S.root_control_review===null&&S.independent_control_review===null);
 C("all prohibited execution counters zero",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>S[k]===0)&&S.canonical_verifier_invoked===false&&S.pending119_dependencies.length===0);
 const types=j("FULL_TYPE_INVENTORY.json");
 for(let n=0;n<5;n++){
  const t=S.targets[n],p=prior.targets[n],sn=t.source_path.slice(prefix.length+1),an=t.audit_path.slice(prefix.length+1),r=t.original_source_review,review=JSON.parse(F[r.local_file]),pub=P.declarations(F[sn]).filter(x=>!x.private),audit=P.auditExamples(F[an]);
  C("current source pin "+t.module,pin(F[sn],{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob}));
  C("current audit pin "+t.module,pin(F[an],{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob}));
  C("genuine review pin "+t.module,pin(F[r.local_file],r)&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.checks_failed===0&&review.blockers.length===0);
  C("genuine review source/audit exact "+t.module,pin(F[sn],review.source)&&pin(F[an],review.audit));
  C("full public/audit cardinality "+t.module,pub.length===1&&audit.length===1&&t.endpoints.length===1&&t.explicit_imported_types===1);
  const ep=t.endpoints[0],raw=pub[0].raw_type,args=P.explicitArguments(raw),app=audit[0].body.trim().replace(/^by\s+exact\s+/,"");
  C("full raw imported type identity "+t.module,raw===audit[0].raw_type&&types.modules[n].raw_public_types[ep]===raw&&types.modules[n].raw_expanded_types[ep]===raw);
  C("exact full argument application "+t.module,app===ep+" "+args.join(" "));
  C("genuine full type retained "+t.module,review.raw_public_types[ep]===raw&&review.raw_expanded_types[ep]===raw);
  C("whole imported audit unchanged "+t.module,F[an]===B[an].content);
  C("standalone scope precedes example "+t.module,F[an].slice(0,F[an].indexOf("example")).includes("open DecimalDigits FoldedDecimal Lychrel196")&&F[an].slice(0,F[an].indexOf("example")).includes("set_option autoImplicit false")&&F[an].slice(0,F[an].indexOf("example")).includes("set_option Elab.async false"));
  C("no prohibited proof escape "+t.module,!/\b(?:sorry|admit|native_decide|unsafe|axiom)\b/.test(F[sn].replace(/--[^\n]*/g,"")));
  if(n>0){C("other four complete sources unchanged "+t.module,F[sn]===B[sn].content);C("other four complete review packets unchanged "+t.module,F[r.local_file]===B[r.local_file].content);C("other four complete descriptors unchanged "+t.module,same(t,p));}
 }
 const newS=F["sources/FourElevenEvenThirdIncomingProfile.lean.txt"],oldS=B["sources/FourElevenEvenThirdIncomingProfile.lean.txt"].content,ds=P.declarations(newS),os=P.declarations(oldS),PB=j("SOURCE_PROOF_REPAIR_BINDINGS.json");
 C("whole new source exactly author reviewed pair",newS===I.authorNewSource&&S.targets[0].source_origin_commit==="35f51dda271bb2ffc265c6923d092ae7b5137aaa");
 C("genuine repair reviewer exact origin",S.targets[0].original_source_review.commit==="fc5fe21ccb6045f3f02db81bdf6032583dcf5305");
 C("only284 source bytes added",H(newS).bytes-H(oldS).bytes===284&&PB.bytes_added===284);
 C("seventeen declarations no new API",ds.length===17&&os.length===17);
 for(let n=0;n<17;n++){C("unchanged declaration header "+ds[n].name,ds[n].name===os[n].name&&ds[n].prefix===os[n].prefix&&ds[n].raw_type===os[n].raw_type);if(ds[n].name!=="growing_four_even_third")C("other declaration whole frame "+ds[n].name,ds[n].whole===os[n].whole);}
 const d=ds.find(x=>x.name==="growing_four_even_third");C("explicit reflected-bit proof splits",d.private&&d.body.includes("hvCases")&&d.body.includes("htCases")&&d.body.includes("Nat.reduceMod"));
 C("entire source frame precise",PB.complete_source_before===oldS&&PB.complete_source_after===newS);
 const L=j("NATIVE_ATTEMPT_LINEAGE.json"),failure=JSON.parse(I.savedFailure),latch=JSON.parse(I.savedLatch);
 C("failed original retained exact",F["five-even-upper-clock-scalar-repair1-baseline/FAILED_ORIGINAL_RESULT.json"]===I.savedFailure&&pin(I.savedFailure,L.prior));
 C("failed attempt accepts zero",L.prior.status==="TRANSCRIPT_VALID_NO_ACCEPTED_MODULE"&&L.prior.accepted_module_count===0&&L.prior.partition.accepted.length===0&&L.prior.partition.failed.length===1&&L.prior.partition.unattempted.length===4);
 C("closed original/parser latch retained",F["five-even-upper-clock-scalar-repair1-baseline/FAILED_ORIGINAL_LATCH.json"]===I.savedLatch&&latch.original_terminal_requests===1&&latch.original_parser_invocations===1&&latch.terminal_state==="CLOSED1_BODY_SAVED"&&latch.parser_state==="CLOSED1_RESULT_SAVED");
 C("exact55 accepted exclusions no rerun",L.known_accepted_targets_excluded.length===55&&S.targets.every(t=>!L.known_accepted_targets_excluded.includes(t.module)));
 C("111 original graft bindings unchanged",j("ORIGINAL_GIT_BINDINGS.json").grafts.length===111);
 C("no native/original/replay claimed",L.accepted_proof_reexecutions===0&&L.original_requests===0&&L.native_actions===0&&L.original_transcript_reparsed===false&&L.successor.current_native_acceptance===false);
 const bind=I.bindingFiles,bd=JSON.parse(bind["FINAL_BINDING_DELTA.json"]),cr=JSON.parse(bind["CORE_READBACK_RECEIPT.json"]),pub=JSON.parse(I.finalReceipt),binding="63693aab76bb9badcb2646280452ff9d0615b4dd",final="4c04614c2bd0bd33d0ae253eb6da08f13db61060";
 C("binding actual sole core",same(brief(M[binding]).parents,[core]));
 C("final actual sole binding",same(brief(M[final]).parents,[binding]));
 C("exact6 documentary binding modifications",I.bindingDelta.changes.length===6&&I.bindingDelta.changes.every(x=>x.old&&x.current&&bind[x.path.slice(prefix.length+1)]!==undefined));
 C("exact1 final receipt replacement",I.finalDelta.changes.length===1&&I.finalDelta.changes[0].path===prefix+"/PUBLICATION_READBACK.json");
 for(const x of I.bindingDelta.changes){const n=x.path.slice(prefix.length+1);C("complete changed binding "+n,H(bind[n]).git_blob===x.current.sha&&H(bind[n]).bytes===x.current.size);}
 C("complete final actual tree version",H(I.finalReceipt).git_blob===I.finalDelta.changes[0].current.sha&&H(I.finalReceipt).bytes===84558);
 C("exact4 frames and six null-to-core leaves",bd.frames.length===4&&bd.changed_json_leaves.length===6&&bd.changed_json_leaves.every(x=>x.before===null&&x.after===core));
 const allowed={"scope.json":["source_commit"],"CONTROL_REVIEW_CONTRACT.json":["reviewed_commit","source_snapshot"],"READINESS.json":["source_commit"],"PREPARATION_MANIFEST.json":["source_commit","reviewed_commit"]};
 for(const [name,fields]of Object.entries(allowed)){
  const a=JSON.parse(F[name]),b=JSON.parse(bind[name]);for(const k of fields){C("binding exact field "+name+"/"+k,a[k]===null&&b[k]===core);a[k]=core;}
  C("whole binding frame inverse "+name,same(a,b)&&bd.frames.find(x=>x.path===name).complete_before===F[name]&&bd.frames.find(x=>x.path===name).complete_after===bind[name]);
 }
 C("binding receipt actual core metadata",same(cr.actual_core,brief(M[core])));
 C("final receipt actual core and binding",same(pub.actual_core,brief(M[core]))&&same(pub.actual_binding,brief(M[binding])));
 C("final receipt counts honest",pub.complete_core_reads===116&&pub.complete_binding_reads===6&&pub.total_pre_receipt_complete_versions===122);
 C("no review authority prematurely assigned",pub.scope_status==="UNFROZEN"&&pub.root_control_review===null&&pub.independent_control_review===null&&pub.activation_base===null);
 C("author382 reconstruction separately attributed",I.authorReproduction.checks_passed===382&&I.authorReproduction.checks_failed===0&&I.authorReproduction.generated_file_count===78&&I.authorReproducedExactly===true);
 return{schema:"p196-root95-five-private-proof-repair-independent-checks-v1",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,original196_status:"UNDECIDED"};
}
