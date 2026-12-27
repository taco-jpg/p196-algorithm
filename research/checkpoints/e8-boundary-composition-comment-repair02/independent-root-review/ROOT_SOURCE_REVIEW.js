function boundaryCommentRepairChecks(){
 const G=eval(load("RootGitObjectIntegrityUtilitiesSource")),checks=[],t=load("BoundaryRepairRootAuthorTexts"),by=load("BoundaryRepairRootAuthorByPin"),cp="research/checkpoints/e8-boundary-composition-comment-repair02",p=load("BoundaryRepairPacket"),a=load("BoundaryRepairAPI"),oa=load("BoundaryRepairOriginalAPI"),n=load("BoundaryRepairSourceText"),o=load("BoundaryRepairOldSourceText"),iv=load("BoundaryRepairInverse"),old=load("BoundaryRepairOriginalGenuine");
 const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),ck=(check,pass,detail)=>{if(!pass)throw Error(check);checks.push({check,result:"PASS",detail});};
 ck("Original and repaired complete source identities",eq(G.textPin(o),iv.old_source)&&eq(G.textPin(n),iv.new_source),{old:iv.old_source,current:iv.new_source});
 ck("Exact forward single character insertion",n===o.slice(0,699)+"s"+o.slice(699)&&n.length===o.length+1,{offset_utf16:699,inserted:"s"});
 ck("Exact reverse source identity",n.slice(0,699)+n.slice(700)===o,iv.old_source);
 const oc=o.indexOf("/-"),nc=n.indexOf("/-"),oe=o.indexOf("-/",oc)+2,ne=n.indexOf("-/",nc)+2;
 ck("Only changed byte lies in the same opening comment",oc===nc&&oc<=694&&oe===744&&ne===745&&699<oe,{comment_start:oc,old_comment_end:oe,new_comment_end:ne});
 ck("All content outside the opening comment remains exact",o.slice(0,oc)===n.slice(0,nc)&&o.slice(oe)===n.slice(ne),{old_end:oe,new_end:ne});
 ck("Namespace through end of module is byte identical",o.slice(o.indexOf("namespace "))===n.slice(n.indexOf("namespace ")),{module:a.module,namespace:a.namespace});
 ck("Original reviewed mathematics is reused without modification",eq(old.source,iv.old_source)&&old.status.startsWith("PASS_")&&old.check_count===540&&old.blockers.length===0&&old.source_changes_requested.length===0,{review:load("BoundaryRepairOriginalGenuinePin"),status:old.status,checks:old.check_count});
 const raw=/\b(sorry|admit|axiom|native_decide|implemented_by)\b/g;
 const oh=[...o.matchAll(raw)].map(x=>({token:x[0],offset:x.index}));
 ck("Original raw guard rejection was exactly the comment token",oh.length===1&&oh[0].token==="axiom"&&oh[0].offset===694,oh);
 ck("Corrected full source passes unchanged raw guard",[...n.matchAll(raw)].length===0,{raw_source:true,comment_exemption:false});
 for(const k of ["module","namespace","imports","options","public_endpoints","printed_endpoints","complete_pending_provider_texts","proof_contract","compiled","native_result"])ck("Original API field unchanged: "+k,eq(a[k],oa[k]),{field:k});
 ck("Exactly four declarations preserved",a.declarations.length===4&&oa.declarations.length===4,{count:4});
 for(let i=0;i<4;i++){const d=a.declarations[i],q=oa.declarations[i];ck("Full declaration and header preserved: "+d.qualified_name,d.name===q.name&&d.qualified_name===q.qualified_name&&d.header===q.header&&d.complete===q.complete&&eq(d.header_pin,q.header_pin)&&eq(d.complete_pin,q.complete_pin),{name:d.qualified_name,header_pin:d.header_pin,complete_pin:d.complete_pin});
 ck("Complete declaration source slices: "+d.qualified_name,n.slice(d.start_utf16,d.type_end_utf16)===d.header&&n.slice(d.start_utf16,d.end_utf16)===d.complete&&eq(G.textPin(d.header),d.header_pin)&&eq(G.textPin(d.complete),d.complete_pin),{start:d.start_utf16,type_end:d.type_end_utf16,end:d.end_utf16});
 ck("Declaration offsets shift only by inserted byte: "+d.qualified_name,d.start_utf16===q.start_utf16+1&&d.type_end_utf16===q.type_end_utf16+1&&d.end_utf16===q.end_utf16+1,{name:d.qualified_name,shift:1});}
 ck("Exact six-module Crop623 scope",p.cohort.modules===6&&p.cohort.endpoints===31&&p.cohort.actual_input_pairs===623&&p.cohort.accepted_dependencies===101&&eq(p.cohort.counts,[2,5,3,12,4,5]),{input_pairs:623,dependencies:101,modules:6,endpoints:31});
 for(const s of p.cohort.source_order){const v=by[s.git_blob];ck("Complete cohort source pin: "+s.module,!!v&&eq(G.textPin(v.text),{git_blob:s.git_blob,sha256:s.sha256,bytes:s.bytes}),{module:s.module,source:s.git_blob});ck("Unchanged raw native guard over complete cohort source: "+s.module,[...v.text.matchAll(raw)].length===0,{module:s.module,comment_exemption:false});ck("Exact cohort endpoint count: "+s.module,s.endpoints.length===s.endpoint_count,{module:s.module,endpoints:s.endpoint_count});}
 const gate=t[cp+"/history/UNCHANGED_NATIVE_GATE.py"];ck("Exact existing native gate preserved",G.textPin(gate).git_blob==="3dbbd4bc26a1e82d2e1f5155fc3855a2749eee3e"&&gate.includes('assert not re.search(r"\\b(sorry|admit|axiom|native_decide|implemented_by)\\b", source.read_text())'),G.textPin(gate));
 const driver=t[cp+"/history/FAILED_GATE_DRIVER.txt"],d0=JSON.parse(driver.split("\n")[0]);
 ck("Observed original failure preceded every Lean target",d0.status==="failed"&&d0.proof_gate_status==="not_started"&&d0.targets.length===0&&driver.includes("line 281, in main")&&driver.includes("AssertionError"),{driver:G.textPin(driver),status:d0.proof_gate_status,targets:d0.targets});
 ck("Original compiler replay was absent",d0.existing_pairs_compilation===false&&d0.existing_pairs_replay===false,{compiled_existing:false,replayed_existing:false});
 ck("Actual positive return hypotheses remain in all public endpoints",a.public_endpoints.every(x=>x.type.includes("(hk : 0<k)")&&x.type.includes("ReturningRightCaps (304*k) R")),{endpoints:4,same_return:true});
 ck("Source-only review creates no compile acceptance",a.compiled===false&&a.native_result===null,{compiled:false,native_result:null});
 store("BoundaryRepairRootStaticChecks",checks);return{checks:checks.length,all_pass:true};
}
