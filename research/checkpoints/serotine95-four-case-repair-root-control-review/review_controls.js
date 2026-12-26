function reviewFourCaseRepair(input,U,G,P) {
 const checks=[],ck=(name,pass)=>checks.push({name,pass:pass===true});
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const canonical=o=>JSON.stringify(o,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
 const pin=s=>{const b=U.utf8encode(s);return{bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};};
 const cp=(label,s,p)=>{const v=pin(s);for(const k of ["bytes","sha256","git_blob"])ck(label+" "+k,v[k]===p[k]);};
 const F=input.coreFiles,B=input.baselineFiles,C=input.contract,J=(f,n)=>JSON.parse(f[n].content);
 const scope=J(F,"scope.json"),base=J(B,"scope.json"),finalScope=J(input.finalFiles,"scope.json");
 ck("actual immutable core",C.reviewed_commit===input.core&&C.source_snapshot===input.core);
 ck("current four/full8/12/old5",[C.new_module_count,C.new_endpoint_count,C.new_native_stages,C.old_module_count].join(",")==="4,8,12,5");
 ck("eight fixed role bindings",Object.keys(C.roles).length===8);
 for(const [role,p]of Object.entries(C.roles)){
   const key=p.path.slice(input.prefix.length+1),file=F[key],meta=input.coreMetadata.find(m=>m.key===key);
   cp("role "+role,file.content,p);ck("actual core role metadata "+role,!!meta&&meta.sha===p.git_blob&&meta.size===p.bytes);
 }
 const d=input.delta.controller,old=B["prepare_affine_nine_consumers_gate.py"].content,now=F["prepare_affine_nine_consumers_gate.py"].content;
 cp("old controller",old,d.before);cp("new controller",now,d.after);
 ck("one descriptor literal only",d.substitutions.length===1&&d.substitutions[0].occurrences===1);
 const sub=d.substitutions[0];ck("exact forward",old.split(sub.before).length===2&&old.replace(sub.before,sub.after)===now);
 ck("exact inverse",now.split(sub.after).length===2&&now.replace(sub.after,sub.before)===old);
 ck("old descriptor correct",U.sha256(U.utf8encode(canonical(base.targets)))===input.baselineRoot.target_descriptor_sha256);
 const digest=U.sha256(U.utf8encode(canonical(scope.targets)));
 ck("new descriptor independently computed",digest===C.target_descriptor_sha256&&digest==="48265a3454bdbecd71b13966b7a73f29cd39a70cfc9b0f6a92b36f1d6924933c");
 ck("descriptor syntax unchanged",sub.before.startsWith('TARGET_DESCRIPTOR_SHA="')&&sub.after==='TARGET_DESCRIPTOR_SHA="'+digest+'"');
 const regions=P(old),next=P(now);
 ck("all35 runtime regions",regions.length===35&&next.length===35);
 for(let i=0;i<regions.length;i++)ck("whole runtime region "+regions[i].name,regions[i].name===next[i].name&&regions[i].kind===next[i].kind&&regions[i].body===next[i].body);
 const functions=J(F,"FUNCTION_BINDINGS.json");ck("32 unchanged callables",functions.non_nested_callables===32&&functions.unchanged_non_nested_callables===32&&functions.changed_non_nested_callables.length===0);
 ck("workflow byte exact",F["research-serotine95-affine-nine-consumers.yml.txt"].content===B["research-serotine95-affine-nine-consumers.yml.txt"].content);
 for(const name of ["original_provider.py","restore_original_members.py","PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","INTAKE.json","ORIGINAL_GIT_BINDINGS.json","ADDITIONAL_ORIGINAL_IMPORTS.json"])
   ck("unchanged accepted method/input "+name,F[name].content===B[name].content&&F[name].sha===B[name].sha);
 ck("four exact module order",equal(scope.targets.map(x=>x.module),base.targets.map(x=>x.module))&&scope.targets.length===4);
 for(let i=1;i<4;i++)ck("whole untouched target "+i,equal(scope.targets[i],base.targets[i]));
 const a=scope.targets[0],source=F["sources/NineFourteenTenTwoIncomingProfile.lean.txt"],audit=F["sources/ImportedAudit1.lean.txt"],review=F["reviews/NineFourteenTenTwoIncomingProfile.COMBINED_REVIEW.json"];
 ck("both repaired origins",a.source_origin_commit===input.sourcePair&&a.audit_origin_commit===input.sourcePair);
 cp("selected repaired source",source.content,{bytes:a.source_bytes,sha256:a.source_sha256,git_blob:a.source_git_blob});
 cp("selected unchanged audit",audit.content,{bytes:a.audit_bytes,sha256:a.audit_sha256,git_blob:a.audit_git_blob});
 ck("actual source metadata",input.coreMetadata.some(m=>m.key==="sources/NineFourteenTenTwoIncomingProfile.lean.txt"&&m.sha===a.source_git_blob));
 ck("unchanged audit bytes",audit.content===B["sources/ImportedAudit1.lean.txt"].content);
 cp("current genuine source review",review.content,a.original_source_review);
 ck("actual current peer",a.original_source_review.commit===input.sourceReviewCommit&&a.original_source_review.git_blob===input.sourceReviewPin.git_blob);
 ck("root source independent73",input.sourceReview.checks_passed===73&&input.sourceReview.checks_failed===0&&input.sourceReview.reviewed_commit===input.sourcePair&&input.sourceReview.independent_of_source_author===true);
 ck("public full8 still exact",equal(J(F,"FULL_TYPE_INVENTORY.json"),J(B,"FULL_TYPE_INVENTORY.json")));
 ck("scope unfrozen",scope.status==="UNFROZEN"&&scope.source_commit===null&&scope.root_control_review===null&&scope.independent_control_review===null&&scope.activation_base===null);
 ck("scope execution caps exact",["new_module_count","new_endpoint_count","old_module_count","new_native_stages","old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries","canonical_verifier_invoked","pending119_dependencies","activation_branch","mode"].every(k=>equal(scope[k],base[k])));
 ck("five metadata frames",input.metadataDelta.frames.length===5);
 for(const f of input.metadataDelta.frames){
   const key=f.path.slice(input.prefix.length+1),meta=input.coreMetadata.find(x=>x.key===key);
   ck("actual baseline metadata "+key,B[key].content===f.before);
   cp("before metadata "+key,f.before,f.before_pin);cp("after metadata "+key,f.after,f.after_pin);
   ck("actual core metadata frame "+key,F[key].content===f.after&&meta.sha===f.after_pin.git_blob&&meta.size===f.after_pin.bytes);
 }
 ck("four documentary frames15 leaves",input.finalDelta.frames.length===4&&input.finalDelta.field_changes.length===15);
 for(const f of input.finalDelta.frames){
   const key=f.path.slice(input.prefix.length+1),obj=JSON.parse(f.before),meta=input.finalMetadata.find(x=>x.name===key);
   ck("actual documentary before "+key,F[key].content===f.before);
   for(const d of f.field_changes){const path=d.path.split("/").slice(1).map(x=>x.replace(/~1/g,"/").replace(/~0/g,"~"));let at=obj;for(const k of path.slice(0,-1))at=at[k];const last=path.at(-1);ck("documentary leaf "+key+d.path,equal(at[last],d.before));at[last]=d.after;}
   ck("whole documentary structure "+key,equal(obj,JSON.parse(f.after)));
   cp("final frame "+key,f.after,f.after_pin);ck("actual final frame "+key,input.finalFiles[key].content===f.after&&meta.sha===f.after_pin.git_blob&&meta.size===f.after_pin.bytes);
 }
 ck("final approval fields remain unset",finalScope.status==="UNFROZEN"&&finalScope.source_commit===input.core&&finalScope.root_control_review===null&&finalScope.independent_control_review===null&&finalScope.activation_base===null);
 ck("only six documentary binding paths",input.bindingComparison.files.length===6&&input.bindingComparison.files.every(f=>["scope.json","CONTROL_REVIEW_CONTRACT.json","READINESS.json","PREPARATION_MANIFEST.json","CORE_READBACK_RECEIPT.json","FINAL_BINDING_DELTA.json"].includes(f.filename.slice(input.prefix.length+1))));
 ck("receipt-only final child",input.receiptComparison.files.length===1&&input.receiptComparison.files[0].filename===input.prefix+"/PUBLICATION_READBACK.json");
 ck("19 prepared paths confined to inactive packet",input.coreComparison.files.length===19&&input.coreComparison.files.every(x=>x.filename.startsWith(input.prefix+"/")));
 ck("actual first failure unaccepted",input.original.checks_failed===0&&input.original.accepted_module_count===0&&input.original.partition.failed[0]===a.module&&input.original.partition.unattempted.length===3);
 ck("baseline genuine checks reused",input.baselineRoot.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&input.baselineRoot.checks_failed===0&&input.baselinePeer.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&input.baselinePeer.checks_failed===0);
 const bad=checks.filter(x=>!x.pass);
 return {schema:C.required_schema,status:bad.length?"BLOCKED":C.required_status,reviewer:"Root95/Bowen",control_author:"/root/incoming_repair_gate",independent_of_control_author:true,reviewed_commit:input.core,source_snapshot:input.core,new_module_count:4,new_endpoint_count:8,new_native_stages:12,old_module_count:5,target_descriptor_sha256:digest,source_api_reviews_preserved:true,source_audit_changed:false,blockers:bad.map(x=>x.name),...C.roles,checks_passed:checks.length-bad.length,checks_failed:bad.length,checks,baseline_reuse:{root_checks:264,peer_checks:221,method:"One literal exact inverse and all35 whole regions unchanged; no repeated old proof execution."},source_change:{pair:input.sourcePair,genuine_review:input.sourceReviewCommit,checks_reused:73,claim:"Only previously failed private proof body repaired; selected exact source/audit preserved during execution."},operations:{native_executions:0,original_endpoint_requests:0,old_proof_reexecutions:0,source_edits:0,ref_mutations:0},native_acceptance:false,original196_status:"UNDECIDED"};
}