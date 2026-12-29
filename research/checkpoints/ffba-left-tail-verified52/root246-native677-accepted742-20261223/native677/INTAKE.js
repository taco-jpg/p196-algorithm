function intake677(x,H,J){
 const checks=[],C=(name,pass)=>checks.push({name,pass:!!pass});
 const eq=(a,b)=>J(a)===J(b),p=x.plan,t=p.target,r=x.result,b=r.original_builder_receipt;
 const expected={run:52445416202,job:162238356202,candidate:"71ad4d50629d9f4ba4d2612dc3f87d92d1757689",
 source:"df9a7728bbbf58a4d1aacbd3563738c5485178dd4666d172fb46be1eb8bccfb8",
 manifest:"16f00bd2da4d487da7a98a03b2a204506212d086684752b576d265cf0adb5309",
 plan:"33760e88dd3490830ebad2ff2861bb38382642c50f630cbc1dea9e11bc4df307",
 core:"c14d221c169d0d1a5fdb1252df27455422d90c531d7cd9326252b7b6ecf7ec03",
 pairs:"1f62b0a086dc3a83db91e4d30793978d3dc64be399c22b2f63ad3bd890c2e049"};
 C("actual successful original run",x.run.id===expected.run&&x.run.head_sha===expected.candidate&&
   x.run.status==="completed"&&x.run.conclusion==="success"&&x.run.run_attempt===1&&x.run.event==="push");
 C("actual successful original job",x.job.id===expected.job&&x.job.status==="completed"&&x.job.conclusion==="success");
 C("proof and preservation steps passed",["Reuse391 accepted pairs and compile only repaired FourCell",
   "Preserve the original evidence and reusable objects"].every(n=>x.job.steps.some(s=>s.name===n&&s.conclusion==="success")));
 C("raw tool decoding is exact",x.raw.structuredContent.content===x.log);
 const records=x.log.split("\n").flatMap((line,i)=>{const k=line.indexOf("{");if(k<0)return[];
   try{return[{line:i+1,text:line.slice(k),value:JSON.parse(line.slice(k))}]}catch{return[]}});
 C("one original result",records.filter(z=>z.value.schema==="p196-native677-original/v1").length===1);
 C("bound console result",eq(records.find(z=>z.value.schema==="p196-native677-original/v1").value,r));
 C("literal console projection",x.projection===records.find(z=>z.value.schema==="p196-native677-original/v1").text+"\n");
 C("exact current plan bytes",H.id(x.planText).sha256===expected.plan&&eq(JSON.parse(x.planText),p));
 C("exact accepted741 bytes",H.id(x.coreText).sha256===expected.core&&eq(JSON.parse(x.coreText),x.core)&&x.core.accepted_count===741&&x.core.pairs.length===741);
 C("exact391 selected bytes",H.id(x.pairsText).sha256===expected.pairs&&eq(JSON.parse(x.pairsText),x.pairs)&&x.pairs.length===391);
 C("exact control manifest",H.id(x.manifestText).sha256===expected.manifest);
 C("exact4a32 source",H.id(x.sourceText).sha256===expected.source&&H.id(x.sourceText).bytes===17535);
 C("only the repaired FourCell module",t.module==="P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtySixFourCellSources"&&r.target===t.module&&b.module===t.module);
 C("scope4 bodies4 public audits",t.theorem_body_count===4&&t.expected_audits.length===4&&x.sourceText.split("\n").filter(l=>/^theorem /.test(l)).length===4&&x.sourceText.split("\n").filter(l=>/^#print axioms /.test(l)).length===4);
 C("no forbidden proof token",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(x.sourceText));
 C("unchanged theorem resource setting",x.sourceText.includes("set_option maxHeartbeats 4000000")&&x.sourceText.includes("set_option autoImplicit false"));
 C("manifest binds all actual controls",JSON.parse(x.manifestText).files.every(f=>x.files[f.path]!==undefined&&eq(H.id(x.files[f.path]),{bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob})));
 C("existing741 tuples bind all391",x.pairs.every(v=>{const a=x.core.pairs[v.ordinal-1];return a&&["module","source_sha256","object_sha256"].every(k=>a[k]===v[k])&&eq(a.imports,v.imports)}));
 const seen=new Set();let topo=true;for(const q of x.pairs){topo=topo&&!seen.has(q.module)&&q.imports.filter(i=>i.startsWith("P196.")).every(i=>seen.has(i));seen.add(q.module);}
 C("project dependencies available in order",topo&&t.direct_imports.filter(i=>i.startsWith("P196.")).every(i=>seen.has(i)));
 C("new module absent from accepted741",!x.core.pairs.some(v=>v.module===t.module));
 C("exact native job binding",eq(r.new_job,{GITHUB_REF_NAME:p.branch,GITHUB_RUN_ATTEMPT:"1",GITHUB_RUN_ID:String(expected.run),GITHUB_SHA:expected.candidate}));
 C("native success status",r.status==="PASS_FRESH_FOUR_CELL_COMPILE_REPLAY_FOUR_AUDITS"&&r.root_intake_pending===true);
 C("one fresh builder call",r.builder_calls===1&&r.automatic_retry===false);
 C("no accepted compile replay or old evidence calls",["accepted_compile_calls","accepted_replay_calls","old_intake_calls","old_original_log_calls"].every(k=>r[k]===0));
 C("391 pairs and783 selected files",r.accepted_pairs===391&&r.selected_pairs===391&&r.copied_members===783);
 C("read-only accepted source/object preservation",r.accepted_inputs_unchanged===true&&r.controls_and_tools_unchanged===true);
 C("remote catalog was not appended",r.accepted_count===741&&r.accepted_count_after_remote_run===741);
 C("original pins agree",r.core_sha256===expected.core&&r.pairs_sha256===expected.pairs&&r.plan_sha256===expected.plan&&r.manifest_sha256===expected.manifest);
 C("exact previous artifact reused once",r.download_calls===1&&r.download_status==="DOWNLOADED_EXACT_ZIP"&&r.donor_sha256===p.donor.sha256&&p.donor.id===18111411455);
 C("pinned runtime installed successfully",r.installer_exit_code===0&&/^[a-f0-9]{64}$/.test(r.runtime_receipt_sha256));
 C("original receipt and duplicate agree",eq(b,r.verified.receipt)&&r.original_builder_receipt_sha256===r.verified.receipt_sha256);
 C("builder receipt byte reconstruction",H.id(x.builderReceiptText).sha256===r.original_builder_receipt_sha256&&eq(JSON.parse(x.builderReceiptText),b));
 C("builder success and unchanged source",b.passed===true&&b.axiom_audit_passed===true&&b.source_unchanged===true&&b.source_sha256===expected.source);
 C("exact Lean/checker runtime",b.lean_sha256===p.runtime.lean_sha256&&b.checker_sha256===p.runtime.checker_sha256);
 C("both original proof stages successful",eq(b.steps.map(z=>z.name),["compile","official_kernel_replay"])&&b.steps.every(z=>z.exit_code===0&&z.seconds>=0&&z.seconds<1200));
 const object=b.source.replace(/\.lean$/,".olean");
 C("original compile command",eq(b.steps[0].command,[p.runtime.lean,"-j1","-o",object,b.source]));
 C("original same-object replay command",eq(b.steps[1].command,[p.runtime.checker,t.module]));
 C("original output object binding",r.verified.object.bytes===1857920&&r.verified.object.sha256===b.olean_sha256&&/^[a-f0-9]{64}$/.test(b.olean_sha256));
 C("original source binding",r.verified.source.bytes===17535&&r.verified.source.sha256===expected.source&&eq(r.source,r.verified.source));
 C("exact4 axiom names",eq(Object.keys(b.axioms).sort(),[...t.expected_audits].sort()));
 C("only allowed axioms",Object.values(b.axioms).every(a=>a.every(v=>["propext","Classical.choice","Quot.sound"].includes(v))));
 C("audit observations agree",eq(b.axioms,r.verified.axioms));
 C("exact resource limits retained",p.resources.rlimit_as_bytes===8589934592&&p.resources.rlimit_cpu_seconds===1200&&p.resources.subprocess_wall_timeout_seconds===1200&&p.resources.cpu_affinity_slots===1&&p.resources.lean_flag==="-j1");
 for(const step of b.steps){const z=records.filter(z=>z.value.module===t.module&&z.value.name===step.name);
  C("single console "+step.name,z.length===1);C("same console "+step.name,z.length===1&&eq(Object.fromEntries(Object.entries(z[0].value).filter(([k])=>k!=="module")),step));}
 C("artifact names this exact successful run",x.artifact.id===18112657798&&x.artifact.workflow_run.id===expected.run&&x.artifact.workflow_run.head_sha===expected.candidate&&x.artifact.name==="p196-native677-four-cell-52445416202-1");
 C("artifact size and digest",x.artifact.size_in_bytes===901397344&&x.artifact.digest==="sha256:86e8103f1fce611e29df719c93359e2cc29fe4630ff912903a4734cad11b4c8f"&&!x.artifact.expired);
 const passed=checks.every(z=>z.pass);
 return {schema:"p196-native677-root-intake/v1",status:passed?"PASS_ADMIT_FOURCELL_AS742":"FAIL_NO_ADMISSION",checks,
  previous_accepted_count:741,accepted_count:passed?742:741,run:expected.run,job:expected.job,candidate:expected.candidate,
  new_pair:passed?{module:t.module,imports:t.direct_imports,source_sha256:expected.source,object_sha256:b.olean_sha256}:null,
  source_identity:H.id(x.sourceText),raw_identity:H.id(J(x.raw)),decoded_identity:H.id(x.log),
  console_projection_identity:H.id(x.projection),builder_receipt_identity:H.id(x.builderReceiptText),
  compile_seconds:b.steps[0].seconds,replay_seconds:b.steps[1].seconds,axioms:b.axioms,
  scope:"Full unchanged ReturningLeftCap0 and Q37=8::6::6::8::T premises imply Head12CompleteTrace and Phase37FourCellOpeningTrace. P196 remains unresolved."};
}