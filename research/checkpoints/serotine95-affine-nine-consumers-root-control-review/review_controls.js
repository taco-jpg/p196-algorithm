function reviewAffineConsumers(I,U,P){
 const checks=[];const ok=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
 const F=I.files,B=I.baselineFiles,J=n=>JSON.parse(F[n].content),bytes=s=>U.utf8encode(s),hash=s=>U.sha256(bytes(s));
 const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const scope=J("scope.json"),contract=J("CONTROL_REVIEW_CONTRACT.json"),delta=J("CONTROL_DELTA.json");
 const controller=F["prepare_affine_nine_consumers_gate.py"].content,workflow=F["research-serotine95-affine-nine-consumers.yml.txt"].content;
 const oldController=B["prepare_nine_one_fifth_nine_two_gate.py"].content,oldWorkflow=B["research-serotine95-nine-one-fifth-nine-two.yml.txt"].content;
 const descriptor=hash(JSON.stringify(stable(scope.targets)));
 ok("exact six/full11/eighteen old5 scope",scope.new_module_count===6&&scope.new_endpoint_count===11&&scope.new_native_stages===18&&scope.old_module_count===5&&scope.targets.length===6&&scope.targets.flatMap(t=>t.endpoints).length===11);
 ok("unarmed core and no old proof actions",scope.status==="UNFROZEN"&&scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null&&scope.old_builds===0&&scope.old_replays===0&&scope.new_tool_builds===0&&scope.new_trace_files===0&&scope.new_ledger_entries===0&&!scope.canonical_verifier_invoked);
 ok("exact source core review schema",contract.required_schema==="p196-r95-affine-nine-consumers-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
 ok("target descriptor agrees with literal controller",descriptor===contract.target_descriptor_sha256&&controller.includes('TARGET_DESCRIPTOR_SHA="'+descriptor+'"'));
 ok("baseline controller actually reviewed",I.baselineRootReview.reviewed_commit==="5013c843838d9a8b2751680a2c8b3457dae4abe7"&&I.baselineRootReview.checks_failed===0&&I.baselineRootReview.blockers.length===0);
 ok("baseline independent control review actual",I.baselinePeer.reviewed_commit==="5013c843838d9a8b2751680a2c8b3457dae4abe7"&&I.baselinePeer.blockers.length===0);
 const bn=I.baselineNative;
 ok("baseline actual partial native partition",bn.identity.run_id===51931467512&&bn.identity.job_id===160561254940&&bn.identity.run_attempt===1&&bn.checks_failed===0&&bn.full_cohort_native_acceptance===false&&bn.accepted_module_count===1&&bn.accepted_endpoint_count===1&&bn.native_stage_count===4&&eq(bn.partition,{accepted:["NineFourteenOneElevenIncomingProfile"],failed:["Source35FifthColumnConstraint"],unattempted:["NineTwoSevenAffineIncomingProfile"]}));
 ok("baseline original terminal remains CLOSED1",bn.original_terminal.status==="CLOSED"&&bn.original_terminal.original_terminal_acquisitions===1&&bn.original_terminal.bytes===60012&&bn.original_terminal.sha256==="f2d07412fd5486cd6283292335bad35a03302aadfee6ef18413a369c503fcf3f");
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
 ok("exact32 controller and6 workflow groups",delta.controller.ordered_substitutions.length===32&&delta.workflow.ordered_substitutions.length===6);
 const funcs=J("FUNCTION_BINDINGS.json"),before=P(oldController),after=P(controller);
 ok("same complete35region32callable partition",before.length===35&&after.length===35&&funcs.whole_regions===35&&funcs.whole_callables===32&&eq(before.map(x=>[x.name,x.kind]),after.map(x=>[x.name,x.kind])));
 let unchanged=0,changed=[];
 for(let i=0;i<before.length;i++){
  const a=before[i],b=after[i],record=funcs.regions.find(x=>x.name===a.name);
  ok("whole region pins "+a.name,!!record&&record.kind===a.kind&&record.before.bytes===bytes(a.body).length&&record.before.sha256===hash(a.body)&&record.after.bytes===bytes(b.body).length&&record.after.sha256===hash(b.body));
  ok("whole region unchanged declaration "+a.name,!!record&&record.byte_identical===(a.body===b.body));
  if(a.kind==="def"&&!a.name.endsWith(".kill_group")&&!a.name.endsWith(".interrupt")){if(a.body===b.body)unchanged++;else changed.push(a.name);}
 }
 ok("exact25 unchanged whole callables",unchanged===25&&funcs.unchanged_whole_callables===25);
 ok("only seven count and restoration callables changed",eq(changed,["load_scope","bind_control_review","preflight","prepare","NativeGate.__init__","NativeGate.execute","collect"])&&eq(changed,funcs.changed_whole_callables));
 for(const n of ["NativeGate.stage.kill_group","NativeGate.stage.interrupt"]){ok("unchanged complete nested closure "+n,before.find(x=>x.name===n)?.body===after.find(x=>x.name===n)?.body);}
 const roles=contract.roles;
 ok("eight required roles only",eq(Object.keys(roles).sort(),["controller","original_provider","workflow","project_closure","original_import_bindings","original_graft_bindings","additional_original_imports","additional_original_restorer"].sort()));
 for(const [role,pin] of Object.entries(roles)){const n=pin.path.slice(I.prefix.length+1),f=F[n],entry=I.directory.find(x=>x.name===n);ok("complete role content and Git binding "+role,!!f&&pin.path===I.prefix+"/"+n&&bytes(f.content).length===pin.bytes&&hash(f.content)===pin.sha256&&f.sha===pin.git_blob&&entry?.sha===f.sha&&entry?.size===pin.bytes);}
 for(const n of ["original_provider.py","INTAKE.json","minimal-dependency-closure.json","original92_SHA256SUMS.json","original-foundation-acceptance.json"]){ok("exact accepted reusable file "+n,F[n].content===B[n].content&&F[n].sha===B[n].sha);}
 const metadata=J("METADATA_DELTA.json");
 ok("five complete changed documentary frames",metadata.whole_frames.length===5);
 for(const x of metadata.whole_frames){ok("actual original complete frame "+x.name,B[x.name].content===x.before&&B[x.name].sha===x.before_pin.git_blob&&bytes(x.before).length===x.before_pin.bytes&&hash(x.before)===x.before_pin.sha256);ok("actual new complete frame "+x.name,F[x.name].content===x.after&&F[x.name].sha===x.after_pin.git_blob&&bytes(x.after).length===x.after_pin.bytes&&hash(x.after)===x.after_pin.sha256);}

 const inventory=J("FULL_TYPE_INVENTORY.json"),completeTypes={};
 ok("full11 inventory scope",inventory.new_module_count===6&&inventory.new_endpoint_count===11&&inventory.modules.length===6);
 const expectedOrigins=["9dde8a3f5430bfec3ef185a7390c5499d4ff3e5b","e8307bbfb616b5a11ccde0b36f8e729d27eb5b0d","2d95ddf4f6ce05a52414ec4e890de29e79a218ed","da2328abba2bae013f86400a8970a9afc3193b86","02bcc8c3006c8d0af1b7253180f2d27cf3cf23fb","f2ead26d6bbf3e20180516952c836bc8d37152b3"];
 const oldNames=["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.GrowingNineUpperCutBoundary","P196.Actual196NongrowthAdjacency.OuterOneThreeColumnImage","P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal","P196.Actual196NongrowthAdjacency.ReturnedNineFourteenIncomingProfile"];
 for(let ti=0;ti<scope.targets.length;ti++){
  const t=scope.targets[ti],sn=t.source_path.slice(I.prefix.length+1),an=t.audit_path.slice(I.prefix.length+1),sf=F[sn],af=F[an],rf=F[t.original_source_review.local_file],peer=JSON.parse(rf.content),inv=inventory.modules[ti];
  ok("exact paired immutable origin "+t.module,t.source_origin_commit===expectedOrigins[ti]&&t.audit_origin_commit===expectedOrigins[ti]);
  for(const [role,file] of [["source",sf],["audit",af]]){
   ok("actual "+role+" bytes and Git "+t.module,bytes(file.content).length===t[role+"_bytes"]&&hash(file.content)===t[role+"_sha256"]&&file.sha===t[role+"_git_blob"]);
   const p=peer[role];ok("genuine peer origin "+role+" "+t.module,p.commit===t[role+"_origin_commit"]&&p.path===t[role+"_origin_path"]&&p.bytes===t[role+"_bytes"]&&p.sha256===t[role+"_sha256"]&&(p.git_blob||p.git_blob_sha1)===t[role+"_git_blob"]);
  }
  ok("complete original source peer bytes "+t.module,rf.content===I.originalPeers[ti].content&&rf.sha===t.original_source_review.git_blob&&bytes(rf.content).length===t.original_source_review.bytes&&hash(rf.content)===t.original_source_review.sha256);
  ok("genuine source peer status and module "+t.module,peer.schema==="p196-independent-source-api-review-v1"&&peer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&peer.module===t.module&&eq(peer.endpoints,t.endpoints)&&peer.blockers.length===0&&peer.native_acceptance===false);
  ok("source exact selected accepted-old imports "+t.module,eq((sf.content.match(/^import .+$/gm)||[]).map(x=>x.slice(7)),t.imports)&&t.imports.every(x=>oldNames.includes(x)));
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
 const fifth=inventory.modules[5],fifthNg=fifth.full_public_types[fifth.endpoints[0]],fifthG=fifth.full_public_types[fifth.endpoints[1]];
 ok("fifth retains same-row joins and conditional status",fifthNg.includes("(hxng : carry x W=0)")&&fifthNg.includes("(hyng : carry y W=0)")&&fifthNg.includes("(hzng : carry z W=0)")&&fifthNg.includes("(hxy : nextColumns x W 4=y 4)")&&fifthNg.includes("(hyz : nextColumns y W 4=z 4)")&&!fifthNg.includes("orbit 196")&&!fifthG.includes("orbit 196"));
 ok("fifth retains growing cut correlations",fifthG.includes("(hL : 5 ≤ L)")&&fifthG.includes("(hg : carry a L=1)")&&fifthG.includes("a 4=e+9*H ∧ w≤H ∧ H≤e+w")&&fifthG.includes("(e=0 ∧ w=1 → carry a (L-5)=1)"));
 ok("accepted NineOne and Eighteen excluded",!scope.targets.some(t=>/NineFourteenOneElevenIncomingProfile|EighteenAffineIncomingProfile/.test(t.module)));
 ok("exact fixed target sequence",eq(scope.targets.map(t=>t.module.split(".").pop()),["NineTwoSevenAffineIncomingProfile","FourElevenThirteenAffineIncomingProfile","TenTwelveElevenNineIncomingProfile","NineFourteenTenTwoIncomingProfile","ThirteenEighteenIncomingObstruction","Source35FifthColumnConstraint"]));
 for(const n of ["NativeGate.stage","NativeGate.stage.kill_group","NativeGate.stage.interrupt"]){ok("complete native execution primitive unchanged "+n,before.find(x=>x.name===n)?.body===after.find(x=>x.name===n)?.body);}
 for(const a of before.filter(x=>x.kind==="def"&&!changed.includes(x.name))){
  ok("entire unchanged parser, guard or native callable "+a.name,a.body===after.find(x=>x.name===a.name)?.body);
 }

 const project=J("PROJECT_CLOSURE.json"),manifest=J("INPUT_MANIFEST.json"),base=J("BASELINE_BINDINGS.json");
 ok("five original imports in topological order",project.old_module_count===5&&project.old_modules.length===5&&eq(project.old_modules.map(x=>x.module),oldNames)&&project.old_modules.every(x=>x.new_native_calls===0));
 const fixedObjects=[
 [218799,"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",13922984,"a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4"],
 [4946,"4e06c9a4c124b9d02cd229740cb0ada4c3b9f8f57548b5004754e4ecbe5724b1",364648,"402d712d3aad4bda63c12d561de637c77b34454b4a38b80392608b2d4b3d9853"],
 [11163,"c85323a84fae0f427df945076e95668e55901bbdb740be9a461bba86b924ac96",590160,"25c3961e82497f261ff32e3714eccd6870bb5a03f2cd77d8f65ab8bbea606a62"],
 [3700,"e66e4e7a630bc1c04b75a97d46e5d2015cda7763109ef114f685743d0bd9a699",133256,"aa92855fcc6c9edbcefa2694396ba6b89add412703854735ba6e8d44a744fe13"],
 [17437,"e58ce03fdf138956d33bbbb2b566eb2a5d787387949e7b0cc6f998d23ed8b62c",1487472,"655d9c4f5c4d5dfd6edd13c7cd5e2e5363be98295dfd1f6afcb6c364d8fa225a"]];
 for(let i=0;i<5;i++){const m=project.old_modules[i];ok("accepted original source/object pins "+m.module,eq([m.source_bytes,m.source_sha256,m.object_bytes,m.object_sha256],fixedObjects[i]));ok("old imports topological "+m.module,m.imports.every(x=>oldNames.slice(0,i).includes(x)||!x.startsWith("P196.")));}
 ok("project exact6/full11/18",project.new_module_count===6&&project.new_endpoint_count===11&&project.new_native_stages===18&&project.new_modules.length===6);
 ok("manifest eight roles match contract",eq(manifest.roles,roles));
 const grafts=J("ORIGINAL_GIT_BINDINGS.json").grafts;
 ok("exact eighty original grafts",grafts.length===80);
 for(const g of grafts){const d=g.path.startsWith("original-members/")?I.originalMembers.tree.find(x=>x.path===g.path.slice("original-members/".length)):I.directory.find(x=>x.name===g.path);ok("actual original graft metadata "+g.path,d?.sha===g.git_blob&&d?.size===g.bytes);}
 const rr=I.restorationReview;
 ok("completed genuine restoration component312PASS0",rr.status==="PASS_COMPONENT_ONLY"&&rr.checks_passed===312&&rr.checks_failed===0&&rr.blockers.length===0&&rr.checks.every(x=>x.pass)&&rr.reviewed_commit==="870c20af365e3211c75e103c65a6f63c982fe119");
 ok("restoration reviewed complete script and descriptor unchanged",I.restorationInput.restorer.content===F["restore_original_members.py"].content&&I.restorationInput.descriptor.content===F["ADDITIONAL_ORIGINAL_IMPORTS.json"].content);
 ok("restoration no native/intake/original/binary actions",rr.old_native_commands===0&&rr.new_intake_invocations===0&&rr.original_endpoint_calls===0&&rr.binary_payload_reads===0);
 const closure=I.directory.find(x=>x.name==="minimal-dependency-closure.json");
 ok("original minimal closure preserved",closure?.sha==="972c878632bfa1c254125b0b30098a9bd23f99af"&&closure?.size===4268);
 ok("exact serial resource guards",workflow.includes('LEAN_NUM_THREADS: "1"')&&workflow.includes('KERNEL_REPLAY_JOBS: "1"')&&workflow.includes("ulimit -v 8388608")&&workflow.includes("ulimit -t 1200")&&workflow.includes('taskset -c "$R95_CPU" timeout --signal=TERM --kill-after=10s 1200'));
 ok("workflow exact temporary branch read-only permissions",workflow.includes("branches: ["+scope.activation_branch+"]")&&workflow.includes("contents: read")&&workflow.includes("actions: read")&&!workflow.includes("contents: write"));
 ok("receipt summary6/6/18 and full11",/"strict_compilations":\s*6,\s*"official_same_object_replays":\s*6,\s*"native_processes":\s*18/.test(controller)&&/"endpoint_count":\s*11,\s*"explicit_imported_types":\s*11/.test(controller));
 ok("attempt1 original head and event identity guards",controller.includes('assert os.environ.get("GITHUB_RUN_ATTEMPT")=="1"')&&controller.includes('assert os.environ.get("GITHUB_EVENT_NAME")=="push"')&&controller.includes('assert os.environ.get("GITHUB_SHA")==git("rev-parse","HEAD").decode().strip()'));
 const fd=JSON.parse(I.finalFiles["FINAL_BINDING_DELTA.json"].content),fc=JSON.parse(I.finalFiles["CONTROL_REVIEW_CONTRACT.json"].content),fs=JSON.parse(I.finalFiles["scope.json"].content);
 ok("five complete final documentary frames",fd.frames.length===5&&fd.source_snapshot===I.core);
 const expectedFields={"scope.json":["source_commit"],"CONTROL_REVIEW_CONTRACT.json":["reviewed_commit","source_snapshot"],"PREPARATION_MANIFEST.json":["source_snapshot","reviewed_commit","parent_commit","parent_tree","base_commit","base_tree","additional_parents"],"READINESS.json":["source_snapshot"],"INPUT_MANIFEST.json":["source_snapshot"]};
 for(const f of fd.frames){
  ok("actual entire final before "+f.name,F[f.name].content===f.before);
  ok("actual entire final after "+f.name,I.finalFiles[f.name].content===f.after);
  const a=JSON.parse(f.before),b=JSON.parse(f.after),changedKeys=[...new Set([...Object.keys(a),...Object.keys(b)])].filter(k=>!eq(a[k],b[k]));
  ok("only permitted final documentary fields "+f.name,eq(changedKeys.sort(),expectedFields[f.name].slice().sort()));
  const expected=JSON.parse(f.before);
  if(f.name==="PREPARATION_MANIFEST.json"){
   expected.source_snapshot=I.core;expected.reviewed_commit=I.core;expected.parent_commit="870c20af365e3211c75e103c65a6f63c982fe119";expected.parent_tree="9f2f7c2b58c8c4e45e8250f84cf535c694dc48c7";
   expected.base_commit="2b93877fbe07cf504a511ef09f094dee62d672c3";expected.base_tree="cb7fda844c804479b3da3f36870f30d7a1f8adbc";expected.additional_parents=I.coreCommit.parents.slice(1).map(x=>x.sha);
  }else{for(const k of expectedFields[f.name]){ok("null-to-core field "+f.name+"."+k,a[k]===null&&b[k]===I.core);expected[k]=I.core;}}
  ok("entire final metadata is exact allowed binding "+f.name,eq(expected,b));
  ok("actual raw frame formatting preserved "+f.name,JSON.stringify(a,null,2)+"\n"===f.before&&JSON.stringify(b,null,2)+"\n"===f.after);
 }
 const allowed=["scope.json","CONTROL_REVIEW_CONTRACT.json","INPUT_MANIFEST.json","PREPARATION_MANIFEST.json","READINESS.json","FINAL_BINDING_DELTA.json","CORE_READBACK_RECEIPT.json","PUBLICATION_READBACK.json"].map(x=>I.prefix+"/"+x).sort();
 ok("actual final compare exact eight documentary paths",I.finalComparison.behind_by===0&&eq(I.finalComparison.files.map(x=>x.filename).sort(),allowed));
 ok("final roles and target descriptor unchanged",eq(fc.roles,roles)&&fc.target_descriptor_sha256===descriptor&&fc.reviewed_commit===I.core&&fc.source_snapshot===I.core);
 ok("final target scope unchanged and still unarmed",eq(fs.targets,scope.targets)&&fs.source_commit===I.core&&fs.status==="UNFROZEN"&&fs.activation_base===null&&fs.root_control_review===null&&fs.independent_control_review===null);
 ok("completed actual original evidence in core ancestry",I.evidenceAncestry.behind_by===0&&I.evidenceAncestry.merge_base_commit.sha==="b475269e216d4682555323edcefdc079264a2966");
 ok("core actual parents preserve partial original and genuine source reviews",eq(I.coreCommit.parents.map(x=>x.sha),["870c20af365e3211c75e103c65a6f63c982fe119","000b2214776167eda44f9db94197308fb2fd58b4","ca5bb608734eb3b6a2d8c9d722b756883a3b01ab","88b33daa3b9bb3fe0086579ddf5423d8aff8b7d9","11453f56199f4ced24e20a96506e179b299d0e25","b4d970daee85d9f9575c6248f7b8f38c63bf7fe7"]));
 const failures=checks.filter(x=>!x.pass);
 return {schema:contract.required_schema,status:failures.length?"CONTROL_SOURCE_FAIL":"CONTROL_SOURCE_PASS_NATIVE_PENDING",reviewer:"Root95 / independent of gate preparer. Root authored NineTwo, FourEleven, ThirteenEighteen and the Source35 repair; genuine independent source reviews are bound separately.",reviewed_commit:I.core,reviewed_source_snapshot:I.core,prepared_final:I.final,new_module_count:6,new_endpoint_count:11,old_module_count:5,new_native_stages:18,target_descriptor_sha256:descriptor,source_api_reviews_preserved:true,source_audit_changed:false,blockers:failures.map(x=>x.name),...roles,checks,checks_passed:checks.length-failures.length,checks_failed:failures.length,complete_full_public_types:completeTypes,execution_limits:{cpus:1,memory_bytes:8589934592,native_seconds:1200,lean_max_heartbeats:4000000},original_proof_reexecutions:0,original_payload_requests:0,native_actions_by_reviewer:0,restoration_component:{checks_passed:rr.checks_passed,checks_failed:rr.checks_failed,reviewed_commit:rr.reviewed_commit},qualifier:"Complete actual-byte incremental control review; no native or accepted-proof rerun. Execution primitives and parsers are unchanged; seven callables change fixed selections, counts, or bound original import restoration. Source35 remains conditional. Accepted NineOne and Eighteen are excluded. All new sources remain native-pending.",original196_status:"UNDECIDED"};
}

