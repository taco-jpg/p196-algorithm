function checkB3410Target(F,H){
 const checks=[];const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g,"");
 function need(id,ok,detail){checks.push({id,passed:!!ok,detail});}
 for(const row of F.catalog)need("input:"+row.key,same(H.pin(F[row.key]),row.pin),row.pin);
 const d=JSON.parse(F.descriptor),targets=JSON.parse(F.targets),inv=JSON.parse(F.inventories),plan=JSON.parse(F.source_plan),entry=JSON.parse(F.entrypoint),peerMap=JSON.parse(F.peer_map),peer=JSON.parse(F.peer_report);
 const expectedModule="P196.Direct196Overflow.BThreeFourTenSaturated";
 const ns="Direct196Overflow.BThreeFourTenSaturated";
 const names=[
  ns+".actual_six_five_nine_fourth_ge_nine",
  ns+".actual_twelve_ten_eighteen_fourth_eq_eighteen",
  ns+".actual_three_four_ten_fourth_eq_eighteen",
  ns+".actual_six_nine_zero_impossible",
  ns+".actual_twelve_eighteen_small_impossible"
 ];
 const queries=names.map(n=>["axioms",n]),commands=names.map(n=>"#print axioms "+n);
 const imports=s=>[...s.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
 const cmds=s=>s.split("\n").filter(line=>line.trimStart().startsWith("#"));
 const pins={source:H.pin(F.source),audit:H.pin(F.audit),imported_axiom:H.pin(F.imported)};
 const kinds=[["source",F.source],["audit",F.audit],["imported_axiom",F.imported]];
 need("one-disabled-target",targets.length===1&&same(targets[0],d)&&d.enabled===false&&d.activation_authority==="NONE_DISABLED_DESCRIPTOR_ONLY","No dispatch/ref/lease authority");
 need("module-identity",d.module===expectedModule&&d.module===plan.target.module&&d.module===entry.target.module,d.module);
 for(const [kind,text] of kinds){
  const pin=pins[kind];
  need(kind+":bytes",same(d[kind+"_pin"],[pin.bytes,pin.sha256])&&d[kind+"_git_sha1"]===pin.git_blob,pin);
  need(kind+":imports",same(imports(text),d[kind+"_imports"]),imports(text));
  need(kind+":literal-command-inventory",same(cmds(text),commands)&&same(d[kind+"_commands"],commands),commands);
  need(kind+":ordered-query-inventory",same(d[kind+"_queries"],queries)&&new Set(d[kind+"_queries"].map(x=>x[1])).size===5,queries);
  need(kind+":no-unlisted-command",cmds(text).length===5&&cmds(text).every(s=>s.startsWith("#print axioms ")),"Exactly five axiom outputs, no #check/#eval/#reduce");
 }
 need("unchanged-source",same(pins.source,plan.target.source)&&same(pins.source,entry.target.source)&&pins.source.git_blob==="a2c2e667cbc7f03915fe482694ceb6036cebd7ac","Original18,320B source");
 need("unchanged-audit",same(pins.audit,plan.target.audit)&&same(pins.audit,entry.target.audit)&&pins.audit.git_blob==="89d723ed818acb749f5918f31e11b6935b0881ea","Original1,904B audit");
 need("exact-source-imports",same(d.source_imports,["Lean","P196.Direct196Overflow.BTenEighteenZeroNineReturn","P196.Actual196TwoFourteenPZeroAOneObstruction","P196.Actual196NongrowthAdjacency.ThreeFourUniformIncoming"])&&same(d.source_imports,plan.target.imports),"Original direct imports");
 need("separate-imports",same(d.audit_imports,[expectedModule])&&same(d.imported_axiom_imports,[expectedModule]),"Both audits import the compiled target");
 const actualDecls=[...F.source.matchAll(/^theorem\s+([A-Za-z0-9_]+)([\s\S]*?) := by/gm)];
 need("five-public-theorems",actualDecls.length===5&&d.public_theorem_declarations===5&&plan.target.full_theorem_count===5,"No new or omitted endpoint");
 need("zero-predicates",(F.source.match(/^def\s+/gm)||[]).length===0&&d.predicate_declarations===0&&plan.target.definition_count===0,"No predicate signature/body audit invented");
 const ex=[...F.audit.matchAll(/^example\s*:\s*([\s\S]*?)\s*:=\s*\n\s*_root_\.([A-Za-z0-9_.]+)/gm)];
 const typeStrings=[
 "∀ (t n : Nat) (d : Nat → Nat), Canonical (orbit 196 t) d n → wordPrefix (columnSum d n) 3=[6,5,9] → 9≤columnSum d n 3",
 "∀ (t n : Nat) (d : Nat → Nat), Canonical (orbit 196 t) d n → wordPrefix (columnSum d n) 3=[12,10,18] → columnSum d n 3=18",
 "∀ (t n : Nat) (d : Nat → Nat), Canonical (orbit 196 t) d n → wordPrefix (columnSum d n) 3=[3,4,10] → columnSum d n 3=18",
 "∀ (t n : Nat) (d : Nat → Nat), Canonical (orbit 196 t) d n → wordPrefix (columnSum d n) 3=[6,9,0] → False",
 "∀ (t n v : Nat) (d : Nat → Nat), v<2 → Canonical (orbit 196 t) d n → wordPrefix (columnSum d n) 3=[12,18,v] → False"
 ];
 need("five-full-literals",ex.length===5&&d.literal_declarations===5&&inv.full_type_audit.literal_declaration_count===5,"Five anonymous examples, not printed #check declarations");
 for(let i=0;i<5;i++){
  need("source-header:"+i,actualDecls[i]&&ns+"."+actualDecls[i][1]===names[i]&&norm(actualDecls[i][2])===norm(plan.target.theorem_endpoints[i].raw_type),"Complete selected source header versus retained exact plan");
  need("source-entrypoint:"+i,same(plan.target.theorem_endpoints[i],entry.target.theorem_endpoints[i]),"Original public contract retained");
  need("literal-type:"+i,ex[i]&&ex[i][2]===names[i]&&norm(ex[i][1])===norm(typeStrings[i]),ex[i]?.[1]);
  need("inventory-full-type:"+i,inv.full_type_audit.literal_declarations[i].literal_declaration===ex[i]?.[0]&&inv.full_type_audit.literal_declarations[i].full_type===ex[i]?.[1],"Exact complete literal declaration");
  need("inventory-source-type:"+i,inv.source.public_declarations[i].raw_type===actualDecls[i]?.[2],"Exact complete source type");
 }
 need("imported-audit-minimal",F.imported==="import "+expectedModule+"\n\n"+commands.join("\n")+"\n"&&pins.imported_axiom.bytes===524,"One import plus exactly five fully qualified axiom commands");
 need("audit-literal-count-compatible",(F.audit.match(/^(?:theorem|example)\s+(?:literal_[A-Za-z0-9_]+)?/gm)||[]).length===5,"Same healthy257 count expression, tested against literal original audit");
 const expectedSource=expectedModule.replaceAll(".","/")+".lean",expectedObject=expectedModule.replaceAll(".","/")+".olean";
 need("hierarchical-source-path",d.source_relative_path===expectedSource,"P196/Direct196Overflow/BThreeFourTenSaturated.lean");
 need("hierarchical-object-path",d.object_relative_path===expectedObject,"P196/Direct196Overflow/BThreeFourTenSaturated.olean");
 need("distinct-audit-paths",d.audit_relative_path==="audits/BThreeFourTenSaturatedFullAudit.lean"&&d.imported_axiom_relative_path==="audits/BThreeFourTenSaturatedImportedAxioms.lean"&&d.audit_relative_path!==d.imported_axiom_relative_path,"Separate imported/full-type audit sources");
 for(const [kind,_] of kinds){
  const path=d[kind+"_relative_path"],archive=d[kind+"_archive_path"];
  need(kind+":safe-path",typeof path==="string"&&!path.startsWith("/")&&!path.split("/").includes("..")&&!path.includes("\\")&&/^[A-Za-z0-9_./]+\.lean$/.test(path),path);
  need(kind+":archive-path",archive==="source/"+path+".txt","Exact bytes archived as .lean.txt");
  need(kind+":consumer-path-alias",d[kind+"_path"]===path,"Root runner consumes the exact kind_path field");
 }
 const stages=["compile","default_replay","imported_axiom_audit","full_literal_audit"];
 need("four-actions",same(d.required_leaf_stage_order,stages)&&d.required_leaf_stage_count===4&&same(inv.four_stages.map(s=>s.kind),stages),"No accepted-provider stage and no combined third/fourth action");
 need("same-official-replay-module",inv.four_stages[1].official_checker_module===expectedModule&&inv.four_stages[1].input_object===expectedObject,"Default official same-object replay");
 need("same-compiled-object",inv.four_stages.slice(1).every(s=>s.same_compiled_object_required===true),"All later stages bind the exact new raw object");
 need("four-stage-query-shapes",same(inv.four_stages.map(s=>s.expected_queries.length),[5,0,5,5]),"Five source prints, silent official replay, five imported prints, five full-audit prints");
 need("129-scope",Object.keys(plan.providers).length===129&&plan.pending_provider_count===0&&same(d.provider_scope,{accepted:129,pending:0,targets:1,nodes:130,provider_project_edges:197,total_project_edges:200,standard_runtime_roots:["Lean","Std"],provider_execution_permitted:false}),"Scope metadata only; normalized transport belongs to Frontier");
 need("old-source-peer",peer.passed===50&&peer.failed===0&&peerMap.source===pins.source.git_blob&&peerMap.audit===pins.audit.git_blob&&peerMap.plan===H.pin(F.source_plan).git_blob,"Original whole source/API50/0+5 is retained");
 need("old9789-observation-not-reconstructed",entry.original_observation.raw_config_reconstructed===false&&entry.original_observation.raw_readiness_reconstructed===false&&entry.original_observation.b3410.native_actions===0&&same(inv.original_9789_observation,entry.original_observation),"Observed-only missing raw bodies remain missing");
 need("600s-hosted-limits",inv.prospective_hosted_limits.cpu_seconds_per_stage===600&&inv.prospective_hosted_limits.wall_seconds_per_stage===600&&inv.prospective_hosted_limits.memory_bytes===8589934592&&inv.prospective_hosted_limits.cpu_count===1&&inv.prospective_hosted_limits.lean_threads===1,"Current disabled hosted proposal; no timeout increase");
 need("old1200s-intake-retained",same(inv.retained_uninvoked_intake_limits,entry.runtime.limits)&&entry.runtime.limits.seconds_per_action===1200,"Historical uninvoked metadata preserved separately");
 need("allowed-axioms",same(inv.allowed_axioms,["propext","Classical.choice","Quot.sound"]),"Observed sets must be subsets; no fabricated output");
 need("healthy257-input-pin",H.pin(F.runner257).git_blob==="d845cd584d1dc174e5c2d4e54bb2c4612d1d83c7","Original runner unchanged");
 need("healthy257-three-stage-disclosed",F.runner257.includes('component["status"] = "THREEPASS_PENDING_FINAL_INPUT_BINDINGS"')&&inv.healthy257_differences_required.some(s=>s.includes("third action")),"The new fourth-stage contract is explicit");
 need("healthy257-query-format",F.runner257.includes('expected = [tuple(item) for item in expected]')&&F.runner257.includes('require(observed == expected, "Ordered full-query output mismatch: " + repr(observed))'),"Ordered kind/name pairs match existing parser");
 need("no-native-or-activation",inv.native_actions===0&&inv.provider_reads===0&&inv.provider_execution===0&&inv.activation===false&&d.enabled===false,"Descriptor/intake checks only");
 const findings=checks.filter(r=>!r.passed);
 return{schema:"p196.b3410.disabled-target-check.v1",status:findings.length?"FAILED_METADATA_CHECK":"PASS_DISABLED_TARGET_METADATA_NATIVE_UNINVOKED",passed:checks.length-findings.length,failed:findings.length,checks,findings,source:H.pin(F.source),audit:H.pin(F.audit),imported_axiom_audit:H.pin(F.imported),target_descriptor:H.pin(F.descriptor),query_outputs_per_future_stage:[5,0,5,5],whole_literal_types:5,native_actions:0,python_runner_executed:false,provider_actions:0,ref_or_activation_actions:0,qualification:"Actual V8 bytes/schema/declaration/query/path checks only. The existing Lean source peer is referenced, not repeated. No executable runner or workflow is authored, invoked, activated, or declared accepted by this packet."};
}

if(typeof module!=="undefined"){
 module.exports=checkB3410Target;
 if(require.main===module){
  const fs=require("node:fs"),path=require("node:path"),root=path.resolve(process.argv[2]||".");
  const catalog=JSON.parse(fs.readFileSync(path.join(root,"check_inputs.json"),"utf8")),F={catalog};
  for(const row of catalog)F[row.key]=fs.readFileSync(path.join(root,row.path),"utf8");
  const H=new Function(fs.readFileSync(path.join(root,"reference/checksum_helper.js"),"utf8"))();
  const result=checkB3410Target(F,H);process.stdout.write(JSON.stringify(result,null,2)+"\n");process.exitCode=result.failed?1:0;
 }
}
