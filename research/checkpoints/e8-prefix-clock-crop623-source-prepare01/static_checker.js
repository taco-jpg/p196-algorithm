(function verify(d,H,G){
 const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const ck=(name,ok,detail=null)=>{checks.push({check:name,result:ok?"PASS":"FAIL",detail});};
 const {C,P,O,S,J,A,HA,Q,QC,qp,B,cfg,src,oldsrc,inverse,adm,proof,map,original,complete,functions,baselineFunctions,donorFunctions}=d;
 ck("parsed driver constants exact",eq(d.parsedConstants,C));
 const allowed=["status","branch","proposal_parent_commit","target_order","modules","target_counts","scope","native_input","intake_path","intake_sha256","actual_intake_control","source_restoration_policy","evidence","support_files","required_result_intake","historical_required_result_intake","historical_Crop_native_required_result_intake","prefix_clock_crop623_staging"];
 for(const k of new Set([...Object.keys(O),...Object.keys(P)]))if(!allowed.includes(k))ck("original plan unchanged "+k,eq(O[k],P[k]));
 for(let i=0;i<O.evidence.length;i++)ck("original evidence dictionary "+i,eq(O.evidence[i],P.evidence[i]));
 for(let i=0;i<O.support_files.length;i++)ck("original support dictionary "+i,eq(O.support_files[i],P.support_files[i]));
 ck("exact evidence and support boundaries",O.evidence.length===465&&P.evidence.length===490&&O.support_files.length===21&&P.support_files.length===28);
 ck("strict zero-byte evidence preserved",O.evidence.filter(x=>x.bytes===0).length===21&&P.evidence.slice(0,465).filter(x=>x.bytes===0).length===21);
 ck("one module one endpoint",eq(P.target_order,[cfg.module])&&eq(Object.keys(P.modules),[cfg.module])&&P.target_counts.printed_endpoints===1&&B.target_count===1&&B.printed_endpoints===1);
 ck("exact installed7 input controls",eq(P.support_files.slice(21),C.SOURCE_CONTROL_BINDINGS.map(({path,sha256,bytes})=>({path,sha256,bytes})))&&C.SOURCE_CONTROL_BINDINGS.length===7);
 for(const row of d.bundleRows)ck("full closed bundle text "+row.path,eq(G.textPin(d.bodies[row.git_blob]),{git_blob:row.git_blob,sha256:row.sha256,bytes:row.bytes}));
 const current=J.sources.find(x=>x.role==="prefix_clock"),pcur=Q.sources.find(x=>x.role==="prefix_clock");
 ck("current joint standalone API projection",eq(A.current_declarations,current.declarations)&&eq(A.source,current.source)&&eq(A.current_joint_api,S.joint_source_api));
 ck("current3177 full checks",QC.check_count===3177&&QC.checks.length===3177&&QC.checks.every(x=>x.pass===true)&&QC.failures.length===0&&Q.check_count===3177&&Q.pass_count===3177);
 ck("current peer strict status",Q.schema==="p196.e8.four-source-numeric-normalization-independent-source-review.v1"&&Q.status==="PASS_SOURCE_REPAIR_CURRENT_API_DEPENDENCY_AND_COMPLETE_CUSTODY_ONLY_UNCOMPILED"&&Q.blockers.length===0&&Q.requested_source_changes.length===0&&Q.requested_metadata_changes.length===0&&Q.compiled===false&&Q.native_acceptance===null&&Q.accepted_map_union===false&&Object.values(Q.actions).every(x=>Number.isInteger(x)&&x===0));
 ck("current peer custody exact",eq(qp.review,S.current_source_review)&&eq(qp.checks,S.current_source_checks)&&eq(qp.manifest,{git_blob:B.source_manifest.git_blob,sha256:B.source_manifest.sha256,bytes:B.source_manifest.bytes})&&qp.remaining_blockers.length===0);
 ck("current source historical pair",eq(pcur.current,A.source)&&eq(pcur.historical,A.historical_source)&&eq(inverse.new_source,A.source)&&eq(inverse.old_source,A.historical_source));
 ck("one exact public header",eq(A.public_endpoints,HA.public_types)&&eq(pcur.public_endpoints,A.public_endpoints.map(x=>({name:x.name.split(".").at(-1),header:x.header,header_pin:x.header_pin}))));
 ck("UTF16 codepoint compatibility",[...src,...oldsrc].every(c=>c.codePointAt(0)<=65535));
 for(let i=0;i<49;i++){const a=HA.declarations[i],b=current.declarations[i];ck("current exact body "+b.name,src.slice(b.start_utf16,b.end_utf16)===b.definition&&eq(G.textPin(b.definition),b.definition_pin));ck("current exact header "+b.name,src.slice(b.start_utf16,b.type_end_utf16)===b.header&&eq(G.textPin(b.header),b.header_pin));ck("preserved declaration signature "+b.name,a.name===b.name&&a.kind===b.kind&&a.private===b.private&&a.header===b.header&&eq(a.header_pin,b.header_pin)&&oldsrc.slice(a.start_utf16,a.end_utf16)===a.definition);if(a.kind==="theorem"&&!a.private)ck("whole public proof unchanged "+b.name,a.definition===b.definition);}
 let forward=oldsrc,reverse=src,po=0,pn=0;
 for(const[i,r]of inverse.regions.entries()){ck("source225 region "+i,po<=r.start_utf16&&r.start_utf16<r.end_utf16&&pn<=r.new_start_utf16&&r.new_start_utf16<r.new_end_utf16&&oldsrc.slice(r.start_utf16,r.end_utf16)===r.old_text&&src.slice(r.new_start_utf16,r.new_end_utf16)===r.new_text,{name:r.name,kind:r.kind});po=r.end_utf16;pn=r.new_end_utf16;}
 for(const r of [...inverse.regions].reverse()){forward=forward.slice(0,r.start_utf16)+r.new_text+forward.slice(r.end_utf16);reverse=reverse.slice(0,r.new_start_utf16)+r.old_text+reverse.slice(r.new_end_utf16);}
 ck("whole source225 exact forward/reverse",forward===src&&reverse===oldsrc&&inverse.regions.length===225);
 ck("joint236 authority with11 reference-only regions",Q.source_scope.exact_source_inverse_regions===236&&Q.source_scope.prefix_clock_regions===225&&Q.source_scope.head_three_regions===11&&d.otherInverse.historical_sources_and_changes.reduce((s,x)=>s+x.regions.length,0)===11);
 ck("exact Crop623 admission",eq(adm.actual_tuple,C.ACCEPTED)&&adm.pairs===623&&adm.reused_original_pairs===622&&adm.added_targets===1&&adm.all622_complete_records_identical===true&&adm.no_union_with_other623_maps===true&&adm.no_accepted_proof_recompilation_or_replay===true);
 const crop="P196.NeutralNineCap.EightBulkLeftBoundaryCropClock";
 ck("exact Crop new complete record",eq(adm.new_record,map[crop])&&map[crop].source_sha256===proof.source.sha256&&map[crop].object_sha256===proof.object.sha256);
 for(const[name,rec]of Object.entries(original))ck("original622 whole record "+name,eq(map[name],rec));
 for(const[name,rec]of Object.entries(complete.records))ck("required101 whole record "+name,eq(map[name],rec));
 const closure=new Set();function visit(m){if(closure.has(m))return;ck("accepted import exists "+m,!!map[m]);if(!map[m])return;closure.add(m);for(const x of map[m].imports)if(x.startsWith("P196."))visit(x);}for(const m of A.imports)visit(m);
 ck("full101 import closure",eq([...closure].sort(),Object.keys(complete.records).sort())&&closure.size===101&&!closure.has(cfg.module));
 for(const x of A.source_files){const t=d.bodies[x.pin.git_blob];ck("complete accepted supplier "+x.module,eq(G.textPin(t),x.pin)&&map[x.module].source_sha256===x.pin.sha256);}
 for(const x of A.complete_consumed_supplier_spans){const t=d.bodies[x.source.git_blob];ck("complete accepted span "+x.qualified_name,t.split(x.body).length===2);}
 for(const x of A.own_private_aliases)ck("own exact private alias "+x.name,src.split(x.definition).length===2&&oldsrc.split(x.definition).length===2&&d.bodies[x.supplier.source.git_blob].split(x.supplier.definition).length===2);
 for(const x of A.inherited_private_aliases)ck("inherited exact private alias "+x.name,d.bodies[x.source.git_blob].split(x.definition).length===2&&d.bodies[x.supplier.source.git_blob].split(x.supplier.definition).length===2);
 for(const x of proof.statements)ck("accepted Crop public statement "+x.name,d.bodies[proof.source.git_blob].split(x.statement).length===2);
 ck("exact source raw token guard",!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(src));
 const actualPrints=[...src.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);
 ck("actual raw print order",eq(actualPrints,S.targets[0].print_order)&&eq(actualPrints.map(x=>x.includes(".")?x:cfg.namespace+"."+x),S.targets[0].endpoints));
 ck("exact source imports and options",eq([...src.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),A.imports)&&eq([...src.matchAll(/^set_option .+$/gm)].map(x=>x[0]),A.options));
 ck("source target pending only",S.actual_source_freeze===null&&S.native_result===null&&S.targets[0].actual_acceptance===false&&S.scope.pending_external_source_dependencies.length===0);
 ck("unchanged resource limits",eq(C.LIMITS,d.baselineConstants.LIMITS)&&eq(C.ORIGINAL_NATIVE_LIMITS,d.cropConstants.ORIGINAL_NATIVE_LIMITS));
 for(const name of Object.keys(baselineFunctions)){ck("all42 function signatures "+name,baselineFunctions[name].split("\n")[0]===functions[name].split("\n")[0]);if(baselineFunctions[name]===functions[name])ck("unchanged complete primary function "+name,true,{pin:G.textPin(functions[name])});}
 for(const name of ["intake_plan","original_recovered","restore","accepted_metadata"])ck("exact executed Crop function "+name,functions[name]===donorFunctions[name],{pin:G.textPin(functions[name])});
 for(const name of ["resource_limits","command","first_attempt","exact_archive","pinned","check_source","install_input_controls","exact_native_bundle","limited_source_command","source_maintenance","reuse_maintenance_tests","scoped_endpoints"])ck("unchanged critical guard "+name,functions[name]===baselineFunctions[name]);
 ck("strict three-field descriptor predicate",functions.pinned.includes('set(binding) == {"path", "sha256", "bytes"}')&&functions.pinned.includes('type(binding["bytes"]) is int and binding["bytes"] >= 0'));
 const only=(s,p)=>[...s.matchAll(p)].map(x=>x[0]);
 ck("unchanged workflow pinned actions",eq(only(d.baselineWorkflow,/uses: [^\n]+/g),only(d.workflow,/uses: [^\n]+/g)));
 ck("unchanged workflow limits",eq(only(d.baselineWorkflow,/timeout-minutes: \d+/g),only(d.workflow,/timeout-minutes: \d+/g))&&eq(only(d.baselineWorkflow,/timeout --signal=TERM --kill-after=30s 1260s/g),only(d.workflow,/timeout --signal=TERM --kill-after=30s 1260s/g)));
 ck("all original attempt gates retained",functions.first_attempt===baselineFunctions.first_attempt&&d.workflow.includes("assert os.environ['GITHUB_RUN_ATTEMPT']=='1'"));
 ck("no stale Carry input in live controls",!d.workflow.includes("Carry")&&!d.workflow.includes("carry624")&&!d.driver.includes("Carry624")&&!d.driver.includes("accepted_carry624"));
 ck("exact phase CPU memory limits",C.LIMITS.cpu_affinity_count===1&&C.LIMITS.address_space_bytes===8589934592&&C.LIMITS.cpu_seconds===1200&&C.LIMITS.wall_seconds===1260);
 ck("exact bundles data and installed write counts",d.bundleRows.length===24&&B.original_bundle_members===24&&B.fresh_data_write_count===27&&B.fresh_write_count===34&&B.evidence_copies.length===22&&B.actual_metadata.length===3);
 return{schema:"e8-prefix-clock-crop623-preparer-static-checks-v1",status:checks.every(x=>x.result==="PASS")?"PASS_SOURCE_ONLY_NO_INVOCATION":"FAIL",check_count:checks.length,checks,failures:checks.filter(x=>x.result!=="PASS")};
})
