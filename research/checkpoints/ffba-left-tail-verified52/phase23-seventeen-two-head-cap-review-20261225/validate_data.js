function validateQ31TwoHead(packet,meta) {
 const checks=[],check=(name,pass,detail)=>checks.push({name,pass:!!pass,detail:detail??null});
 const b=meta.binding,m=meta.manifest,ct=meta.actual_subtree,co=meta.actual_commit;
 check("exact immutable commit",co.sha==="8dc33c32db019ab14a3e0d616fbe9ead9f7fb679");
 check("exact actual tree",co.tree.sha===b.tree&&b.tree==="b11f95d12b18c9dbb9bd6ec2ec1d75b54e09ac83");
 check("exact sole parent",co.parents.length===1&&co.parents[0].sha===b.sole_parent);
 check("bound current subtree",ct.sha===b.subtree&&!ct.truncated);
 check("72 exact files",b.files.length===72&&Object.keys(packet).length===72&&ct.tree.filter(x=>x.type==="blob").length===72);
 for(const f of b.files){
  const s=packet[f.path],t=ct.tree.find(x=>x.path===f.path&&x.type==="blob");
  check("content "+f.path,typeof s==="string"&&sha256(s)===f.sha256&&utf8(s).length===f.utf8_bytes);
  check("actual tree "+f.path,!!t&&t.sha===f.git_blob&&t.size===f.utf8_bytes&&t.mode==="100644");
 }
 check("exact packet total902887",Object.values(packet).reduce((a,s)=>a+utf8(s).length,0)===902887);
 const src=packet["RootEightPhaseTwentyThreeSeventeenTwoHead.lean"],parent=packet["support/RootEightPhaseTwentyThreeSeventeenSuffix.lean"];
 check("current source8a598 exact",sha256(src)==="8a5987e5a13d8daa14de04ae9c7751cb4773301226afaa293be8b69a5f007039");
 check("current12558 bytes",utf8(src).length===12558);
 const I=inspectLeanSource(src),P=inspectLeanSource(parent);
 check("one exact direct import",JSON.stringify(I.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyThreeSeventeenSuffix"]));
 check("four full headers",Object.keys(I.declarations).length===4);
 check("two endpoint audits",I.audits.length===2&&I.audits.every(n=>I.declarations[n]));
 check("no own proof placeholders",!(/\b(?:sorry|admit|native_decide)\b|#eval|#reduce/.test(src)));
 for(const setting of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"])check(setting,src.includes(setting));
 const core=JSON.parse(packet["evidence/accepted537/core537.json"]),dep=JSON.parse(packet["dependency_bindings.json"]);
 check("exact historical accepted537 core",sha256(packet["evidence/accepted537/core537.json"])==="71f31c3be90f4a9e9c4c52ae0c5b4ca1f4b06f83eb46ce4e41072c7dab35ad5a"&&core.accepted_count===537&&core.pairs.length===537);
 check("33 complete accepted support snapshots",dep.support_sources.length===33);
 const normalize=x=>JSON.stringify({module:x.module,source_sha256:x.source_sha256,object_sha256:x.object_sha256,imports:x.imports});
 for(const f of dep.support_sources){
  const a=core.pairs.find(x=>x.module===f.module);
  check("accepted tuple "+f.module,!!a&&normalize(a)===normalize(f.tuple)&&sha256(packet[f.path])===a.source_sha256);
  check("exact imports "+f.module,JSON.stringify(inspectLeanSource(packet[f.path]).imports)===JSON.stringify(f.imports));
 }
 check("current direct parent e2eb",sha256(parent)==="e2eb3b6d81ff1daaef958b8a355fc75f289c791df8247dcbcbb309ac9072821a");
 const receipt=JSON.parse(packet["adopted_parent_repair_review/original_success/receipt.json"]),result=JSON.parse(packet["adopted_parent_repair_review/original_success/result.json"]);
 check("exact original parent receipt ee6e",sha256(packet["adopted_parent_repair_review/original_success/receipt.json"])==="ee6e596548ea6f953175a2eeaf3195b0d365445cab79c24206eb9feb9336ced0");
 check("current successful parent source",receipt.source_sha256===sha256(parent)&&receipt.passed===true&&receipt.source_unchanged===true);
 check("same accepted original object",receipt.olean_sha256==="8922ee5a7da31c4d5fa3d4fd82e56b083f890a91dd336bbe59bfac576e1c2691"&&dep.direct_tuples[0].object_sha256===receipt.olean_sha256);
 check("original parent compile0",receipt.steps.find(x=>x.name==="compile").exit_code===0);
 check("original parent replay0",receipt.steps.find(x=>x.name==="official_kernel_replay").exit_code===0);
 check("original three audited endpoints",receipt.axiom_audit_passed===true&&Object.keys(receipt.axioms).length===3);
 check("exact full parent delta peer",sha256(packet["adopted_parent_repair_review/review.json"])==="81461c629d56eebc6b30419cea64126fdd2106cfb918fa543921fccf41078426");
 check("failed07090 retained separately",sha256(packet["adopted_parent_repair_review/history/original_07090.lean.txt"])==="07090e0709b95c4f76d7ea051470a172b7cf5a5fdcd4d5f99709d4a0d3fc0c29"&&JSON.parse(packet["adopted_parent_repair_review/history/original_receipt.json"]).passed===false);
 check("namespace preflight exact inverse",src.replace("open PhaseTwentySevenNineNineSecond\n","")===packet["history/author_preflight_1acada.lean.txt"]);
 const oldH=P.declarations["UniformCapLeftTailDynamics.PhaseTwentyThreeSeventeenSuffix.returning_nine_nine_seventeen_suffix"].header;
 const newH=I.declarations["UniformCapLeftTailDynamics.PhaseTwentyThreeSeventeenTwoHead.returning_nine_nine_seventeen_two_head"].header;
 check("literal complete old public result",newH.replace("returning_nine_nine_seventeen_two_head","returning_nine_nine_seventeen_suffix").replace("\n        ∧ Phase31TwoHeadRefinement Q","")===oldH);
 const lastTuple=s=>{let i=s.lastIndexOf("  exact ⟨");let l=s.slice(i,s.indexOf("\n\n",i));l=l.slice(l.indexOf("⟨")+1,l.indexOf("⟩"));return l.replace(/\s+/g,"").split(",");};
 const oc=lastTuple(parent),nc=lastTuple(src);
 check("parent18 entries",oc.length===18);
 check("new19 entries",nc.length===19);
 check("entire18 constructor prefix",JSON.stringify(nc.slice(0,18))===JSON.stringify(oc)&&nc[18]==="hrefinement");
 check("single same-B producer",(src.match(/returning_nine_nine_seventeen_suffix\n      Q h P hrow12 V B J htrace hlater hBword/g)||[]).length===1);
 check("same h31 hsuffix refinement",src.includes("same_trace_two_head_refinement Q h31 hsuffix"));
 check("actual trace positions",src.includes("⟨_,_,_,hrow32,h32,hm32,h33,_,_,hr33,_⟩ := h31"));
 check("whole A reverse1 outlet1 retained",I.declarations["UniformCapLeftTailDynamics.PhaseTwentyThreeSeventeenTwoHead.phase32_two_head_forces_second_nine"].header.includes("(hrA : exitCarry A.reverse 1=1)"));
 check("full terminal16 in raw map",src.includes("(hmap : phase32Prefix U=A++[16])"));
 check("full residual terminal16 returned",src.includes("phase32AfterSecond K 9=T++[16]"));
 check("both nil and singleton A cases retained",src.includes("cases A with\n  | nil =>")&&src.includes("    cases A1 with\n    | nil =>"));
 check("residual length includes terminal",src.includes("have hRlen : R.length=K.length+1"));
 check("same Y empty residual[9] retained",src.includes("have hSsingle : S=[9]"));
 check("same actual source-Y nonempty",src.includes("have hYne : Y≠[]"));
 for(const a of meta.api_contracts.theorems)check("complete API "+a.name,sha256(packet[a.path])===a.source_sha256&&inspectLeanSource(packet[a.path]).declarations[a.name].header===a.header);
 for(const a of meta.api_contracts.definitions)check("complete definition "+a.name,sha256(packet[a.path])===a.source_sha256&&packet[a.path].includes(a.text));
 const privateApi=dep.inherited_private_api;
 check("inherited exact private reverse digits header",inspectLeanSource(packet[privateApi.target_source]).declarations[privateApi.target_name].header===privateApi.complete_header);
 check("no new private alias",!src.includes("mkPrivateNameCore"));
 for(const a of meta.ancestor_checks)check("ancestor "+a.path,a.all_other_entries_unchanged===true);
 return {schema:"p196-q31-two-head-cap-validation/v1",status:checks.every(c=>c.pass)?"PASS_STATIC_DATA_AND_INTERFACE":"FAIL",checks_passed:checks.filter(c=>c.pass).length,checks_total:checks.length,checks,compiler_calls:0,checker_calls:0,proof_calls:0,object_reads:0,accepted_replays:0,intake_calls:0,archive_calls:0,ref_or_workflow_actions:0};
}
