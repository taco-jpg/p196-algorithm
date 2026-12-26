function reviewNineOneFifthNineTwo(I,U,P){
 const checks=[];const ok=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
 const F=I.files,B=I.baselineFiles,J=n=>JSON.parse(F[n].content),bytes=s=>U.utf8encode(s),hash=s=>U.sha256(bytes(s));
 const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const scope=J("scope.json"),contract=J("CONTROL_REVIEW_CONTRACT.json"),delta=J("CONTROL_DELTA.json");
 const controller=F["prepare_nine_one_fifth_nine_two_gate.py"].content,workflow=F["research-serotine95-nine-one-fifth-nine-two.yml.txt"].content;
 const oldController=B["prepare_eighteen_one_eleven_fifth_gate.py"].content,oldWorkflow=B["research-serotine95-eighteen-one-eleven-fifth.yml.txt"].content;
 const descriptor=hash(JSON.stringify(stable(scope.targets)));
 ok("exact new3/full4/9 old1 frozen target shape",scope.new_module_count===3&&scope.new_endpoint_count===4&&scope.new_native_stages===9&&scope.old_module_count===1&&scope.targets.length===3&&scope.targets.flatMap(t=>t.endpoints).length===4);
 ok("unarmed core and no old proof actions",scope.status==="UNFROZEN"&&scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null&&scope.old_builds===0&&scope.old_replays===0&&scope.new_tool_builds===0&&scope.new_trace_files===0&&scope.new_ledger_entries===0&&!scope.canonical_verifier_invoked);
 ok("exact source core review schema",contract.required_schema==="p196-r95-nine-one-fifth-nine-two-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
 ok("target descriptor agrees with literal controller",descriptor===contract.target_descriptor_sha256&&controller.includes('TARGET_DESCRIPTOR_SHA="'+descriptor+'"'));
 ok("baseline controller actually reviewed",I.baselineRootReview.reviewed_commit==="dea6823fada2a5d7a924c3279170566499622669"&&I.baselineRootReview.checks_failed===0&&I.baselineRootReview.blockers.length===0);
 ok("baseline independent control review actual",I.baselinePeer.reviewed_commit==="dea6823fada2a5d7a924c3279170566499622669"&&I.baselinePeer.blockers.length===0);
 ok("baseline original partial acceptance retained",I.baselineNative.status==="PARTIAL_FULL1_STANDALONE_ACCEPTED_SECOND_COMPILE_FAILED"&&I.baselineNative.root_original_transcript_review.full_cohort_native_acceptance===false&&I.baselineNative.root_original_transcript_review.checks_failed===0&&I.baselineNative.identity.run_id===51928173233&&I.baselineNative.native_conclusion==="failure"&&I.baselineNative.accepted_modules.length===1&&I.baselineNative.accepted_modules[0]==="P196.Actual196NongrowthAdjacency.EighteenAffineIncomingProfile"&&I.baselineNative.failed_modules[0].repair_pair==="275ece5b1321712ced5423e0890ada1672836d01"&&I.baselineNative.unattempted_modules[0]==="P196.Actual196NongrowthAdjacency.Source35FifthColumnConstraint");
 ok("baseline original terminal remains CLOSED1",I.baselineNative.original_log.acquisition==="ACQUIRED_ONCE_CLOSED"&&I.baselineNative.original_log.requests===1);
 for(const [label,d,old,current] of [["controller",delta.controller,oldController,controller],["workflow",delta.workflow,oldWorkflow,workflow]]){
  ok(label+" actual baseline pin",d.baseline.bytes===bytes(old).length&&d.baseline.sha256===hash(old));
  ok(label+" actual successor pin",d.current.bytes===bytes(current).length&&d.current.sha256===hash(current));
  let forward=old;
  for(const t of d.ordered_substitutions){const n=forward.split(t.before).length-1;ok(label+" forward occurrence "+t.id,n===t.occurrences,{actual:n,expected:t.occurrences});forward=forward.split(t.before).join(t.after);}
  ok(label+" entire forward equals actual successor",forward===current);
  let inverse=current;
  for(const t of [...d.ordered_substitutions].reverse()){const n=inverse.split(t.after).length-1;ok(label+" inverse occurrence "+t.id,n===t.occurrences,{actual:n,expected:t.occurrences});inverse=inverse.split(t.after).join(t.before);}
  ok(label+" entire inverse equals accepted baseline",inverse===old);
 }
 ok("exact10 controller and3 workflow groups",delta.controller.ordered_substitutions.length===10&&delta.workflow.ordered_substitutions.length===3);
 const funcs=J("FUNCTION_BINDINGS.json"),before=P(oldController),after=P(controller);
 ok("same complete35region32callable partition",before.length===35&&after.length===35&&funcs.whole_regions===35&&funcs.whole_callables===32&&eq(before.map(x=>[x.name,x.kind]),after.map(x=>[x.name,x.kind])));
 let unchanged=0,changed=[];
 for(let i=0;i<before.length;i++){
  const a=before[i],b=after[i],record=funcs.regions.find(x=>x.name===a.name);
  ok("whole region pins "+a.name,!!record&&record.kind===a.kind&&record.before.bytes===bytes(a.body).length&&record.before.sha256===hash(a.body)&&record.after.bytes===bytes(b.body).length&&record.after.sha256===hash(b.body));
  ok("whole region unchanged declaration "+a.name,!!record&&record.byte_identical===(a.body===b.body));
  if(a.kind==="def"&&!a.name.endsWith(".kill_group")&&!a.name.endsWith(".interrupt")){if(a.body===b.body)unchanged++;else changed.push(a.name);}
 }
 ok("exact28 unchanged whole callables",unchanged===28);
 ok("only four literal-bearing callables changed",eq(changed,["load_scope","bind_control_review","preflight","collect"]));
 for(const n of ["NativeGate.stage.kill_group","NativeGate.stage.interrupt"]){ok("unchanged complete nested closure "+n,before.find(x=>x.name===n)?.body===after.find(x=>x.name===n)?.body);}
 const roles=contract.roles;
 ok("six required roles only",eq(Object.keys(roles).sort(),["controller","original_provider","workflow","project_closure","original_import_bindings","original_graft_bindings"].sort()));
 for(const [role,pin] of Object.entries(roles)){const n=pin.path.slice(I.prefix.length+1),f=F[n],entry=I.directory.find(x=>x.name===n);ok("complete role content and Git binding "+role,!!f&&pin.path===I.prefix+"/"+n&&bytes(f.content).length===pin.bytes&&hash(f.content)===pin.sha256&&f.sha===pin.git_blob&&entry?.sha===f.sha&&entry?.size===pin.bytes);}
 for(const n of ["original_provider.py","INTAKE.json","ORIGINAL_GIT_BINDINGS.json"]){ok("exact accepted reusable file "+n,F[n].content===B[n].content&&F[n].sha===B[n].sha);}
 const metadata=J("METADATA_DELTA.json");
 ok("four complete changed documentary frames",metadata.whole_frames.length===4);
 for(const x of metadata.whole_frames){ok("actual original complete frame "+x.name,B[x.name].content===x.before&&B[x.name].sha===x.before_pin.git_blob&&bytes(x.before).length===x.before_pin.bytes&&hash(x.before)===x.before_pin.sha256);ok("actual new complete frame "+x.name,F[x.name].content===x.after&&F[x.name].sha===x.after_pin.git_blob&&bytes(x.after).length===x.after_pin.bytes&&hash(x.after)===x.after_pin.sha256);}

 const inventory=J("FULL_TYPE_INVENTORY.json"),completeTypes={};
 ok("full4 inventory scope",inventory.new_module_count===3&&inventory.new_endpoint_count===4&&inventory.modules.length===3);
 const expectedOrigins=["275ece5b1321712ced5423e0890ada1672836d01","dfc4ee2838d074f3add068d1959e501ae50c076e","9dde8a3f5430bfec3ef185a7390c5499d4ff3e5b"];
 for(let ti=0;ti<scope.targets.length;ti++){
  const t=scope.targets[ti],sn=t.source_path.slice(I.prefix.length+1),an=t.audit_path.slice(I.prefix.length+1),sf=F[sn],af=F[an],rf=F[t.original_source_review.local_file],peer=JSON.parse(rf.content),inv=inventory.modules[ti];
  ok("exact paired immutable origin "+t.module,t.source_origin_commit===expectedOrigins[ti]&&t.audit_origin_commit===expectedOrigins[ti]);
  for(const [role,file] of [["source",sf],["audit",af]]){
   ok("actual "+role+" bytes and Git "+t.module,bytes(file.content).length===t[role+"_bytes"]&&hash(file.content)===t[role+"_sha256"]&&file.sha===t[role+"_git_blob"]);
   const p=peer[role];ok("genuine peer origin "+role+" "+t.module,p.commit===t[role+"_origin_commit"]&&p.path===t[role+"_origin_path"]&&p.bytes===t[role+"_bytes"]&&p.sha256===t[role+"_sha256"]&&(p.git_blob||p.git_blob_sha1)===t[role+"_git_blob"]);
  }
  ok("complete original source peer bytes "+t.module,rf.content===I.originalPeers[ti].content&&rf.sha===t.original_source_review.git_blob&&bytes(rf.content).length===t.original_source_review.bytes&&hash(rf.content)===t.original_source_review.sha256);
  ok("genuine source peer status and module "+t.module,peer.schema==="p196-independent-source-api-review-v1"&&peer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&peer.module===t.module&&eq(peer.endpoints,t.endpoints)&&peer.blockers.length===0&&peer.native_acceptance===false);
  ok("source Foundation-only imports "+t.module,eq(sf.content.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"])&&eq(t.imports,["P196.Foundations.LychrelDigitSums"]));
  ok("audit imports selected source "+t.module,eq(af.content.match(/^import .+$/gm),["import "+t.module]));
  ok("no sorry admit native_decide or custom axioms "+t.module,!/(^|\s)(sorry|admit|native_decide)(\s|$)|^axiom\s/m.test(sf.content+"\n"+af.content));
  ok("full type inventory module order "+t.module,inv.module===t.module&&eq(inv.endpoints,t.endpoints));
  const examples=[...af.content.matchAll(/^example\s*([\s\S]*?)\s*:=/gm)].map(x=>x[1].trim());
  ok("all literal imported examples counted "+t.module,examples.length===t.endpoints.length&&t.explicit_imported_types===t.endpoints.length);
  for(let j=0;j<t.endpoints.length;j++){
   const e=t.endpoints[j],short=e.split(".").pop(),mark="theorem "+short,at=sf.content.indexOf(mark),rest=at<0?"":sf.content.slice(at+mark.length),cut=rest.indexOf(":="),actualType=cut<0?"":rest.slice(0,cut).trim(),expected=inv.full_public_types[e];completeTypes[e]=expected;
   ok("full public source type "+e,at>=0&&actualType===expected&&inv.raw_public_types[e].trim()===expected);
   ok("full imported audit type "+e,examples[j]===expected&&inv.full_expanded_types[e]===expected&&inv.raw_expanded_types[e].trim()===expected);
   ok("genuine peer full source and audit types "+e,peer.full_public_types[e]===expected&&peer.full_expanded_types[e]===expected);
   ok("source axiom command inside namespace "+e,sf.content.includes("#print axioms "+e)&&sf.content.indexOf("#print axioms "+e)<sf.content.lastIndexOf("end "+t.module));
   ok("imported axiom command "+e,af.content.includes("#print axioms "+e));
  }
 }
 const oneEleven=inventory.modules[0].full_public_types[inventory.modules[0].endpoints[0]];
 const fifth=inventory.modules[1],fifthNg=fifth.full_public_types[fifth.endpoints[0]],fifthG=fifth.full_public_types[fifth.endpoints[1]];
 const nineTwo=inventory.modules[2].full_public_types[inventory.modules[2].endpoints[0]];
 ok("nine-two retains positive time actual row width and all affine bits",nineTwo.includes("Canonical (orbit 196 k) d W")&&nineTwo.includes("0 < k")&&nineTwo.includes("5 ≤ W")&&nineTwo.includes("[4,11+2*b,5+5*b+3*c,1+15*(1-c)+2*e]")&&nineTwo.includes("e*(1-b)"));
 ok("one-eleven profile retains four-step guard actual row and whole joins",oneEleven.includes("4 ≤ k")&&oneEleven.includes("Canonical (orbit 196 k) d W")&&oneEleven.includes("5 ≤ W")&&oneEleven.includes("k-4")&&!oneEleven.endsWith(": False"));
 ok("fifth local NG clocks and same-row joins remain explicit",fifthNg.includes("(hxng : carry x W=0)")&&fifthNg.includes("(hyng : carry y W=0)")&&fifthNg.includes("(hzng : carry z W=0)")&&fifthNg.includes("(hxy : nextColumns x W 4=y 4)")&&fifthNg.includes("(hyz : nextColumns y W 4=z 4)"));
 ok("fifth growing width and carry correlation remain explicit",fifthG.includes("(hL : 5 ≤ L)")&&fifthG.includes("(hg : carry a L=1)")&&fifthG.includes("a 4=e+9*H ∧ w≤H ∧ H≤e+w")&&fifthG.includes("(e=0 ∧ w=1 → carry a (L-5)=1)"));
 ok("fifth caller attachment not promoted",!fifthNg.includes("orbit 196")&&!fifthG.includes("orbit 196"));
 ok("accepted previous and separate dependency-bearing modules excluded",!scope.targets.some(t=>/EighteenAffine|TenFourSixZeroDeeper|ReturnedNineFourteen|NineFourteenOneTwo|TenTwelveElevenNine|NineFourteenTenTwo|FourElevenThirteen|FiveTwoSeven|FiveTwoThreeZero/.test(t.module)));
 for(const n of ["NativeGate.stage","NativeGate.stage.kill_group","NativeGate.stage.interrupt"]){ok("complete native execution primitive unchanged "+n,before.find(x=>x.name===n)?.body===after.find(x=>x.name===n)?.body);}
 for(const a of before.filter(x=>x.name==="NativeGate"||x.name.startsWith("NativeGate."))){
  ok("entire native class method or closure unchanged "+a.name,a.body===after.find(x=>x.name===a.name)?.body);
 }

 const project=J("PROJECT_CLOSURE.json"),manifest=J("INPUT_MANIFEST.json"),base=J("BASELINE_BINDINGS.json");
 ok("one existing accepted Foundation only",project.old_module_count===1&&project.old_modules.length===1&&project.old_modules[0].module==="P196.Foundations.LychrelDigitSums"&&project.old_modules[0].new_native_calls===0&&project.old_modules[0].object_bytes===13922984&&project.old_modules[0].object_sha256==="a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4"&&project.old_modules[0].source_bytes===218799&&project.old_modules[0].source_sha256==="ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57");
 ok("project exact3/full4/9",project.new_module_count===3&&project.new_endpoint_count===4&&project.new_native_stages===9&&project.new_modules.length===3);
 ok("manifest six roles match contract",eq(manifest.roles,roles));
 for(const g of base.grafts){const d=I.directory.find(x=>x.name===g.path);ok("unchanged original graft metadata "+g.path,d?.sha===g.git_blob&&d?.size===g.bytes&&g.local_path===I.prefix+"/"+g.path);}
 const closure=I.directory.find(x=>x.name==="minimal-dependency-closure.json");
 ok("original minimal closure preserved",closure?.sha==="972c878632bfa1c254125b0b30098a9bd23f99af"&&closure?.size===4268);
 ok("exact serial resource guards",workflow.includes('LEAN_NUM_THREADS: "1"')&&workflow.includes('KERNEL_REPLAY_JOBS: "1"')&&workflow.includes("ulimit -v 8388608")&&workflow.includes("ulimit -t 1200")&&workflow.includes('taskset -c "$R95_CPU" timeout --signal=TERM --kill-after=10s 1200'));
 ok("workflow exact temporary branch read-only permissions",workflow.includes("branches: ["+scope.activation_branch+"]")&&workflow.includes("contents: read")&&workflow.includes("actions: read")&&!workflow.includes("contents: write"));
 ok("receipt summary3/3/9 and full4",/"strict_compilations":\s*3,\s*"official_same_object_replays":\s*3,\s*"native_processes":\s*9/.test(controller)&&/"endpoint_count":\s*4,\s*"explicit_imported_types":\s*4/.test(controller));
 ok("attempt1 original head and event identity guards",controller.includes('assert os.environ.get("GITHUB_RUN_ATTEMPT")=="1"')&&controller.includes('assert os.environ.get("GITHUB_EVENT_NAME")=="push"')&&controller.includes('assert os.environ.get("GITHUB_SHA")==git("rev-parse","HEAD").decode().strip()'));
 const fd=JSON.parse(I.finalFiles["FINAL_BINDING_DELTA.json"].content),fc=JSON.parse(I.finalFiles["CONTROL_REVIEW_CONTRACT.json"].content),fs=JSON.parse(I.finalFiles["scope.json"].content);
 ok("five final documentary frames and seven fields",fd.total_documents===5&&fd.total_fields===7&&fd.changes.length===5&&fd.changes.reduce((n,f)=>n+f.changes.length,0)===7);
 for(const f of fd.changes){
  const before=F[f.name],after=I.finalFiles[f.name];
  ok("actual entire final before "+f.name,before.content===f.before&&before.sha===f.before_pin.git_blob&&bytes(before.content).length===f.before_pin.bytes&&hash(before.content)===f.before_pin.sha256);
  ok("actual entire final after "+f.name,after.content===f.after&&after.sha===f.after_pin.git_blob&&bytes(after.content).length===f.after_pin.bytes&&hash(after.content)===f.after_pin.sha256);
  let forward=f.before,inverse=f.after;
  for(const change of f.changes){const k=change.path[0];ok("only declared null-to-core field "+f.name+"."+k,change.path.length===1&&change.before===null&&change.after===I.core);const a='"'+k+'": null',b='"'+k+'": "'+I.core+'"';ok("unique final forward field "+f.name+"."+k,forward.split(a).length-1===1);forward=forward.replace(a,b);}
  for(const change of [...f.changes].reverse()){const k=change.path[0],a='"'+k+'": null',b='"'+k+'": "'+I.core+'"';ok("unique final inverse field "+f.name+"."+k,inverse.split(b).length-1===1);inverse=inverse.replace(b,a);}
  ok("complete forward and inverse final frame "+f.name,forward===f.after&&inverse===f.before);
 }
 const allowed=["scope.json","CONTROL_REVIEW_CONTRACT.json","INPUT_MANIFEST.json","PREPARATION_MANIFEST.json","READINESS.json","FINAL_BINDING_DELTA.json","CORE_READBACK_RECEIPT.json","PUBLICATION_READBACK.json"].map(x=>I.prefix+"/"+x).sort();
 ok("actual final compare exact eight documentary paths",I.finalComparison.behind_by===0&&eq(I.finalComparison.files.map(x=>x.filename).sort(),allowed));
 ok("final roles and target descriptor unchanged",eq(fc.roles,roles)&&fc.target_descriptor_sha256===descriptor&&fc.reviewed_commit===I.core&&fc.source_snapshot===I.core);
 ok("final target scope unchanged and still unarmed",eq(fs.targets,scope.targets)&&fs.source_commit===I.core&&fs.status==="UNFROZEN"&&fs.activation_base===null&&fs.root_control_review===null&&fs.independent_control_review===null);
 ok("completed actual original evidence in core ancestry",I.evidenceAncestry.behind_by===0&&I.evidenceAncestry.merge_base_commit.sha==="f9ad718ee55b307ab92f6490328a593afbe4337d");
 ok("core actual parents preserve partial original and genuine source reviews",eq(I.coreCommit.parents.map(x=>x.sha),["f9ad718ee55b307ab92f6490328a593afbe4337d","30a629fd0c0fef84e1fcb1e85bcfbaf44429da05","88b33daa3b9bb3fe0086579ddf5423d8aff8b7d9","0c9adb05e3fba2bcad3a1046090769ea63d10c3a"]));
 const failures=checks.filter(x=>!x.pass);
 return {schema:contract.required_schema,status:failures.length?"CONTROL_SOURCE_FAIL":"CONTROL_SOURCE_PASS_NATIVE_PENDING",reviewer:"Root95 / independent of current control preparer; author of NineTwoSeven source, whose separate genuine R134 mathematical review is preserved. Root independently source-reviewed Incoming Source35Fifth.",reviewed_commit:I.core,reviewed_source_snapshot:I.core,prepared_final:I.final,new_module_count:3,new_endpoint_count:4,old_module_count:1,new_native_stages:9,target_descriptor_sha256:descriptor,source_api_reviews_preserved:true,source_audit_changed:false,blockers:failures.map(x=>x.name),...roles,checks,checks_passed:checks.length-failures.length,checks_failed:failures.length,complete_full_public_types:completeTypes,execution_limits:{cpus:1,memory_bytes:8589934592,native_seconds:1200,lean_max_heartbeats:4000000},original_proof_reexecutions:0,original_payload_requests:0,native_actions_by_reviewer:0,qualifier:"Complete actual-byte incremental control review; no native or accepted-proof rerun. Repaired NineOne and first NineTwoSeven retain their actual canonical predecessors. Source35Fifth remains conditional with caller attachment unproved. Accepted Eighteen is excluded. The entire NativeGate class, all seven methods and both nested closures are byte-identical to the original partial full4 gate.",original196_status:"UNDECIDED"};
}
