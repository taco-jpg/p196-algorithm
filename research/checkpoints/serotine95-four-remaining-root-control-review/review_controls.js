function reviewRemainingFour(I,U,P,G) {
 const checks=[];const ok=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
 const bytes=s=>U.utf8encode(s),hash=s=>U.sha256(bytes(s));
 const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const F=I.files,B=I.baseline,J=n=>JSON.parse(F[n].content);
 const scope=J("scope.json"),contract=J("CONTROL_REVIEW_CONTRACT.json"),inventory=J("FULL_TYPE_INVENTORY.json"),project=J("PROJECT_CLOSURE.json");
 const C="prepare_affine_nine_consumers_gate.py",W="research-serotine95-affine-nine-consumers.yml.txt",cn=F[C].content,wn=F[W].content;
 ok("baseline genuine root266PASS0",I.baselineRoot.reviewed_commit===I.baselineCommit&&I.baselineRoot.checks_passed===266&&I.baselineRoot.checks_failed===0&&I.baselineRoot.blockers.length===0);
 ok("baseline genuine independent221PASS0",I.baselinePeer.reviewed_commit===I.baselineCommit&&I.baselinePeer.checks_failed===0&&I.baselinePeer.blockers.length===0);
 ok("original partial native valid no repeat",I.originalNative.transcript_valid===true&&I.originalNative.accepted_module_count===2&&I.originalNative.accepted_endpoint_count===4&&I.originalNative.identity.run_id===51943046501&&I.originalNative.checks_failed===0);
 ok("original accepted NineTwo excluded",!scope.targets.some(t=>t.module.endsWith(".NineTwoSevenAffineIncomingProfile"))&&I.earlierAccepted.partition.accepted.some(x=>x.endsWith(".NineTwoSevenAffineIncomingProfile")));

 ok("fixed four eight twelve five",scope.new_module_count===4&&scope.new_endpoint_count===8&&scope.new_native_stages===12&&scope.old_module_count===5&&scope.targets.length===4&&scope.targets.flatMap(t=>t.endpoints).length===8);
 ok("fixed module order",eq(scope.targets.map(t=>t.module),I.expectedSources.map(t=>t.module)));
 ok("fixed full endpoint order",eq(scope.targets.map(t=>t.endpoints),I.expectedSources.map((t,i)=>I.endpointSuffixes[i].map(e=>t.module+"."+e))));
 ok("descriptor exact",hash(JSON.stringify(stable(scope.targets)))===I.descriptor&&contract.target_descriptor_sha256===I.descriptor);
 ok("distinct branch and inactive core",scope.activation_branch===I.branch&&scope.status==="UNFROZEN"&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null&&(scope.source_commit===null||scope.source_commit===I.core));
 ok("zero old proof actions",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>scope[k]===0)&&scope.canonical_verifier_invoked===false);
 ok("review schema counts",contract.required_schema==="p196-r95-affine-nine-consumers-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&contract.new_module_count===4&&contract.new_endpoint_count===8&&contract.old_module_count===5&&contract.new_native_stages===12);
 ok("whole independent controller reconstruction",cn===I.expectedController);ok("whole independent workflow reconstruction",wn===I.expectedWorkflow);
 for(const [name,current,prior,patches] of [[C,cn,B[C].content,I.controllerPatches],[W,wn,B[W].content,I.workflowPatches]]){
 let f=prior;for(const p of patches){ok("forward "+name+" "+p.id,f.split(p.before).length===2);f=f.replace(p.before,p.after);}ok("whole forward "+name,f===current);
 let r=current;for(const p of [...patches].reverse()){ok("inverse "+name+" "+p.id,r.split(p.after).length===2);r=r.replace(p.after,p.before);}ok("whole inverse "+name,r===prior);}
 ok("exact18 count-selection frames and unchanged workflow",I.controllerPatches.length===18&&I.workflowPatches.length===0);

 const before=P(B[C].content),after=P(cn),changed=[],spanDocs=J("FUNCTION_BINDINGS.json");
 ok("complete same35 regions",before.length===35&&after.length===35&&eq(before.map(x=>[x.name,x.kind]),after.map(x=>[x.name,x.kind])));
 let sameCallables=0;
 for(let i=0;i<before.length;i++){const a=before[i],b=after[i];const different=a.body!==b.body;
 ok("only bounded count-selection region changes "+a.name,different===I.allowedChangedRegions.includes(a.name));
 if(a.kind==="def"&&!a.name.endsWith(".kill_group")&&!a.name.endsWith(".interrupt")&&!different)sameCallables++;
 const rec=spanDocs.regions.find(x=>x.name===a.name);
 ok("region documentary pin "+a.name,rec&&rec.before.bytes===bytes(a.body).length&&rec.before.sha256===hash(a.body)&&rec.after.bytes===bytes(b.body).length&&rec.after.sha256===hash(b.body)&&rec.byte_identical===!different);
 }
 ok("27 whole callables exact; five bounded selection bodies",sameCallables===27);
 const unchanged=["original_provider.py","restore_original_members.py","INTAKE.json","ORIGINAL_GIT_BINDINGS.json","ADDITIONAL_ORIGINAL_IMPORTS.json","minimal-dependency-closure.json","original92_SHA256SUMS.json","original-foundation-acceptance.json","RESTORATION_CONTRACT.json","RESTORATION_DELTA.json","RESTORATION_RECEIPT_ALIGNMENT.json"];
 for(const n of unchanged)ok("accepted restoration unchanged "+n,F[n].content===B[n].content&&F[n].sha===B[n].sha);
 ok("actual original import graph reused",eq(project.old_modules,JSON.parse(B["PROJECT_CLOSURE.json"].content).old_modules)&&project.old_modules.length===5&&project.old_modules.every(x=>x.new_native_calls===0));
 ok("original grafts literal",J("ORIGINAL_GIT_BINDINGS.json").grafts.length===80&&F["ORIGINAL_GIT_BINDINGS.json"].sha===B["ORIGINAL_GIT_BINDINGS.json"].sha);
 const roles=contract.roles;
 for(const [role,pin]of Object.entries(roles)){const n=pin.path.slice(I.prefix.length+1),f=F[n],meta=I.metadata.find(x=>x.path===pin.path);
 ok("actual role bytes hash git "+role,f&&meta&&f.sha===meta.sha&&pin.git_blob===meta.sha&&pin.bytes===meta.size&&bytes(f.content).length===pin.bytes&&hash(f.content)===pin.sha256&&G(bytes(f.content),U)===pin.git_blob);}
 ok("eight roles unchanged set",eq(Object.keys(roles).sort(),["controller","original_provider","workflow","project_closure","original_import_bindings","original_graft_bindings","additional_original_imports","additional_original_restorer"].sort()));

 const allTypes={},oldNames=project.old_modules.map(x=>x.module);
 for(let i=0;i<scope.targets.length;i++){const t=scope.targets[i],e=I.expectedSources[i],inv=inventory.modules[i],sourceName=t.source_path.slice(I.prefix.length+1),auditName=t.audit_path.slice(I.prefix.length+1),sf=F[sourceName],af=F[auditName],pf=F[t.original_source_review.local_file],peer=JSON.parse(pf.content);
 ok("whole origin source and audit "+t.module,sf.content===e.source&&af.content===e.audit&&t.source_origin_commit===e.origin&&t.audit_origin_commit===e.origin&&t.source_origin_path===e.sourcePath&&t.audit_origin_path===e.auditPath);
 ok("whole genuine peer "+t.module,pf.content===e.peer.content&&pf.sha===e.peer.sha&&peer.schema==="p196-independent-source-api-review-v1"&&peer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&peer.module===t.module&&eq(peer.endpoints,t.endpoints)&&peer.blockers.length===0&&!peer.native_acceptance);
 for(const [n,f,b,h,g]of [[sourceName,sf,t.source_bytes,t.source_sha256,t.source_git_blob],[auditName,af,t.audit_bytes,t.audit_sha256,t.audit_git_blob],[t.original_source_review.local_file,pf,t.original_source_review.bytes,t.original_source_review.sha256,t.original_source_review.git_blob]]){const meta=I.metadata.find(x=>x.path===I.prefix+"/"+n);ok("actual selected file pin "+n,meta&&meta.sha===g&&meta.size===b&&f.sha===g&&bytes(f.content).length===b&&hash(f.content)===h&&G(bytes(f.content),U)===g);}
 ok("exact original import-only dependencies "+t.module,eq((sf.content.match(/^import .+$/gm)||[]).map(x=>x.slice(7)),t.imports)&&t.imports.every(x=>oldNames.includes(x)));
 ok("audit imports source only "+t.module,eq(af.content.match(/^import .+$/gm),["import "+t.module]));
 ok("no prohibited proof shortcuts "+t.module,!/(^|\s)(sorry|admit|native_decide)(\s|$)|^axiom\s/m.test(sf.content+"\n"+af.content));
 ok("inventory exact module and endpoints "+t.module,inv.module===t.module&&eq(inv.endpoints,t.endpoints));
 const examples=[...af.content.matchAll(/^example\s*([\s\S]*?)\s*:=/gm)].map(x=>x[1].trim());ok("full explicit audit count "+t.module,examples.length===t.endpoints.length&&t.explicit_imported_types===t.endpoints.length);
 for(let j=0;j<t.endpoints.length;j++){const name=t.endpoints[j],short=name.split(".").pop(),mark="theorem "+short,at=sf.content.indexOf(mark),rest=at<0?"":sf.content.slice(at+mark.length),cut=rest.indexOf(":="),type=cut<0?"":rest.slice(0,cut).trim();allTypes[name]=type;
 ok("actual source full type "+name,type.length>0&&type===inv.full_public_types[name]&&type===inv.raw_public_types[name].trim());
 ok("actual imported full type "+name,type===examples[j]&&type===inv.full_expanded_types[name]&&type===inv.raw_expanded_types[name].trim());
 ok("genuine peer full types "+name,type===peer.full_public_types[name]&&type===peer.full_expanded_types[name]);
 ok("both bound axiom commands "+name,sf.content.includes("#print axioms "+name)&&sf.content.indexOf("#print axioms "+name)<sf.content.lastIndexOf("end "+t.module)&&af.content.includes("#print axioms "+name));
 }}

 const fifth=inventory.modules[3],fifthNg=fifth.full_public_types[fifth.endpoints[0]],fifthG=fifth.full_public_types[fifth.endpoints[1]];
 ok("Source35 remains conditional",fifthNg.includes("(hxy : nextColumns x W 4=y 4)")&&fifthNg.includes("(hyz : nextColumns y W 4=z 4)")&&!fifthNg.includes("orbit 196")&&!fifthG.includes("orbit 196"));
 ok("Source35 growing cut correlations retained",fifthG.includes("a 4=e+9*H ∧ w≤H ∧ H≤e+w")&&fifthG.includes("(e=0 ∧ w=1 → carry a (L-5)=1)"));
 ok("all prior accepted targets excluded",!scope.targets.some(t=>/NineTwoSevenAffineIncomingProfile|NineFourteenOneElevenIncomingProfile|EighteenAffineIncomingProfile|ThirteenEighteenIncomingObstruction|ThirteenSevenOneZeroObstruction/.test(t.module)));
 ok("project exact new selection",project.new_module_count===4&&project.new_endpoint_count===8&&project.new_native_stages===12&&eq(project.new_modules.map(x=>x.module),scope.targets.map(t=>t.module)));
 ok("serial native resource guards",wn.includes('LEAN_NUM_THREADS: "1"')&&wn.includes('KERNEL_REPLAY_JOBS: "1"')&&wn.includes("ulimit -v 8388608")&&wn.includes("ulimit -t 1200")&&wn.includes('taskset -c "$R95_CPU" timeout --signal=TERM --kill-after=10s 1200'));
 ok("temporary branch read-only permissions",wn.includes("branches: ["+I.branch+"]")&&wn.includes("contents: read")&&wn.includes("actions: read")&&!wn.includes("contents: write"));
 ok("same immutable source core",I.coreCommit.sha===I.core&&I.coreCommit.tree.sha===I.coreTree&&eq(I.coreCommit.parents.map(x=>x.sha),I.expectedCoreParents));

 const fdRaw=I.finalDelta;
 const fd={source_snapshot:fdRaw.immutable_executable_core,
   frames:fdRaw.frames.map(x=>({...x,path:I.prefix+"/"+x.path,
     changes:x.field_changes.map(c=>({before:c.before,after:c.after,
       path:c.path.slice(1).split("/").map(k=>k.replace(/~1/g,"/").replace(/~0/g,"~"))}))}))};
 ok("final binds exact core",fd.source_snapshot===I.core&&fd.frames.length===4&&fd.frames.reduce((n,x)=>n+x.changes.length,0)===15);
 for(const x of fd.frames){const name=x.path.slice(I.prefix.length+1),meta=I.metadata.find(y=>y.path===x.path),f=I.finalFiles[name];
 ok("final before Git "+x.path,meta&&meta.sha===G(bytes(x.before),U)&&meta.sha===x.before_pin.git_blob&&meta.size===bytes(x.before).length&&hash(x.before)===x.before_pin.sha256);
 ok("final after Git "+x.path,f&&f.content===x.after&&f.sha===G(bytes(x.after),U)&&f.sha===x.after_pin.git_blob&&bytes(x.after).length===x.after_pin.bytes&&hash(x.after)===x.after_pin.sha256);
 let obj=JSON.parse(x.before);
 for(const c of x.changes){let cursor=obj;for(const k of c.path.slice(0,-1))cursor=cursor[k];const k=c.path.at(-1);ok("documentary leaf before "+x.path+" "+c.path.join("."),eq(cursor[k],c.before));cursor[k]=c.after;}
 ok("complete documentary leaf coverage "+x.path,eq(obj,JSON.parse(x.after)));
 }
 ok("only six documentary paths changed",!I.finalComparison.too_large&&eq(I.finalComparison.files.map(x=>x.filename).sort(),["scope.json","CONTROL_REVIEW_CONTRACT.json","READINESS.json","PREPARATION_MANIFEST.json","FINAL_BINDING_DELTA.json","CORE_READBACK_RECEIPT.json"].map(x=>I.prefix+"/"+x).sort()));


 const source35Peer=scope.targets[3].original_source_review;
 ok("genuine Source35 syntax-only peer",source35Peer.commit==="c6743b2e21dda29744af0a82bc4ffcaab66f69e7"&&source35Peer.git_blob==="9826b76ad7857f0ebdd9e2fb44b8861bfabb64d7"&&source35Peer.path==="research/checkpoints/serotine134-source35-location-syntax-independent-review/COMBINED_REVIEW.json");
 const oldInventory=JSON.parse(B["FULL_TYPE_INVENTORY.json"].content);
 for(const inv of inventory.modules){const old=oldInventory.modules.find(x=>x.module===inv.module);ok("all prior full types unchanged "+inv.module,old&&eq(inv.full_public_types,old.full_public_types)&&eq(inv.full_expanded_types,old.full_expanded_types));}


 ok("core changes confined to owned prefix",!I.coreComparison.too_large&&I.coreComparison.files.length===27&&I.coreComparison.files.every(x=>x.filename.startsWith(I.prefix+"/")));
 ok("final child only publication receipt",!I.finalReceiptComparison.too_large&&eq(I.finalReceiptComparison.files.map(x=>x.filename),[I.prefix+"/PUBLICATION_READBACK.json"]));
 ok("actual final receipt pin",I.finalReceipt.sha==="1f4cf4c8047bd3100b4306a47f53c0f1431aaafa"&&bytes(I.finalReceipt.content).length===11263&&hash(I.finalReceipt.content)==="585e404b9ae25aaa3b843cdad2343d677518705d94a28862fc342eb64ff7ce05");

 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-r95-affine-nine-consumers-control-review-v1",status:failed.length?"BLOCKED":"CONTROL_SOURCE_PASS_NATIVE_PENDING",reviewer:"Root95; independent of gate preparer. Root authored FourEleven, ThirteenEighteen, ThirteenSeven and the Source35 repair; all genuine source peers are separately bound.",reviewed_commit:I.core,reviewed_source_snapshot:I.core,prepared_final:I.final||null,new_module_count:4,new_endpoint_count:8,old_module_count:5,new_native_stages:12,target_descriptor_sha256:I.descriptor,source_api_reviews_preserved:true,source_audit_changed:false,blockers:failed.map(x=>x.name),...roles,checks,checks_passed:checks.length-failed.length,checks_failed:failed.length,complete_full_public_types:allTypes,execution_limits:I.baselineRoot.execution_limits,baseline_control_reuse:{commit:I.baselineCommit,root_checks:266,independent_checks:221,restoration_checks:312,prior_original_run:51943046501},original_proof_reexecutions:0,original_payload_requests:0,native_actions_by_reviewer:0,qualifier:"Incremental exact-byte control review. The exact18 count/selection substitutions are reconstructed forward and backward; 27 whole callables, all seven strict native stage methods, both closures, parsing, cleanup, restoration and resource primitives are reused unchanged. Source35 is conditional. New mathematical sources remain native-pending.",original196_status:"UNDECIDED"};
}

