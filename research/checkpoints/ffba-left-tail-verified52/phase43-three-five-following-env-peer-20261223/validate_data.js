function validateReview(files,commit,manifest,binding,H,D) {
  const checks=[]; const ok=(name,value)=>checks.push({name,pass:!!value});
  const src=files["RootEightPhaseFortyThreeThreeFiveFollowing.lean"];
  const dep=JSON.parse(files["dependency_bindings.json"]);
  const apis=JSON.parse(files["api_contracts.json"]);
  const core=JSON.parse(files["accepted607/core607.json"]);
  const parentPath="support/P196/UniformCapLeftTailDynamics/RootEightPhaseFortyThreeThreeSameJ.lean";
  const parent=files[parentPath];
  ok("subject SHA",H.sha256(src)==="86d30c3b789388530afab7092ace162095ffb04015120f38f955bec19d048c39");
  ok("subject bytes",H.utf8(src).length===8310);
  ok("subject Git",H.gitBlobOfText(src,H.utf8)==="3467952f3e2df93fbdb11135cd05c0689d9f9869");
  ok("actual author commit",commit.sha==="eff3a859de0d1f9bcdf5b035377845b2c2688c09");
  ok("actual author tree",commit.commit.tree.sha==="903ca2771f0ba5cadd2ec3e3d2a82dce3cb5af83");
  ok("sole reviewed parent",commit.parents.length===1&&commit.parents[0].sha==="91a63934ce04b7b30c7d0a9492f939974b352f5d");
  ok("55 files",Object.keys(files).length===55&&binding.files.length===55&&commit.files.length===55);
  ok("751694 bytes",Object.values(files).reduce((n,s)=>n+H.utf8(s).length,0)===751694);
  for(const row of binding.files) {
    const s=files[row.path],actual=commit.files.find(x=>x.filename===binding.prefix+"/"+row.path);
    ok("current content SHA "+row.path,H.sha256(s)===row.sha256);
    ok("current content bytes "+row.path,H.utf8(s).length===row.bytes);
    ok("current content Git "+row.path,H.gitBlobOfText(s,H.utf8)===row.git_blob);
    ok("actual added tree "+row.path,actual&&actual.status==="added"&&actual.sha===row.git_blob);
  }
  for(const row of manifest.files) {
    ok("manifest binding "+row.path,files[row.path]!==undefined&&H.sha256(files[row.path])===row.sha256&&H.utf8(files[row.path]).length===row.bytes);
  }
  ok("exact607 source authority",H.sha256(files["accepted607/core607.json"])==="cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a");
  ok("607 unchanged count",core.accepted_count===607&&core.pairs.length===607);
  ok("original544 incomplete preserved",core.original544_whole_gate_passed===false);
  ok("21 full sources",dep.sources.length===21);
  ok("18 accepted tuples",dep.sources.filter(x=>x.accepted_tuple).length===18);
  ok("3 pending sources",dep.sources.filter(x=>!x.accepted_tuple).length===3);
  for(const row of dep.sources) {
    const path="support/"+row.module.replaceAll(".","/")+".lean",s=files[path];
    ok("supplier SHA "+row.module,H.sha256(s)===row.sha256);
    ok("supplier Git "+row.module,H.gitBlobOfText(s,H.utf8)===row.git_blob);
    ok("supplier bytes "+row.module,H.utf8(s).length===row.utf8_bytes);
    const old=core.pairs.find(x=>x.module===row.module);
    if(row.accepted_tuple) {
      ok("accepted tuple exact "+row.module,JSON.stringify(old)===JSON.stringify(row.accepted_tuple));
      ok("accepted source exact "+row.module,old&&old.source_sha256===row.sha256);
    } else ok("pending unaccepted "+row.module,!old&&row.status.includes("PENDING"));
  }
  ok("40 complete contracts",apis.length===40);
  for(const api of apis) {
    const path="support/"+api.module.replaceAll(".","/")+".lean",s=files[path];
    ok("API full text "+api.module+"."+api.name,s.includes(api.full_text));
    ok("API source SHA "+api.name,H.sha256(s)===api.source_sha256);
    ok("API source Git "+api.name,H.gitBlobOfText(s,H.utf8)===api.source_git_blob);
    if(api.kind==="header")ok("API exact header "+api.name,D(s,api.name,"header")===api.full_text);
    if(api.kind==="body"||api.kind==="theorem")ok("API header and complete body present "+api.name,api.full_text.startsWith(D(s,api.name,"header")));
  }
  const heads=JSON.parse(files["complete_headers.json"]);
  ok("five complete own headers",Object.keys(heads).length===5);
  for(const[name,h]of Object.entries(heads)){
    const short=name.split(".").pop();
    ok("own full header "+short,D(src,short,"header")===h.header);
    ok("own header offset "+short,src.indexOf(h.header)===h.start);
  }
  const defs=JSON.parse(files["complete_definitions.json"]);
  ok("no new definitions or private macros",defs.definitions.length===0&&defs.new_private_macros.length===0&&!src.includes("mkPrivateName"));
  const publics=Array.from(src.matchAll(/^theorem (\w+)/gm)).map(x=>x[1]);
  const audits=Array.from(src.matchAll(/^#print axioms (\w+)/gm)).map(x=>x[1]);
  ok("two full public audits",publics.length===2&&JSON.stringify(publics)===JSON.stringify(audits));
  const imports=src.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7));
  ok("two actual imports",JSON.stringify(imports)===JSON.stringify(dep.direct_imports)&&imports.length===2);
  ok("accepted Reset only call-pattern evidence",!imports.some(x=>x.endsWith("RootEightPhaseFourteenHeadFourteenReset"))&&!src.includes("reverse_shifted_tail"));
  for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 10000","maxHeartbeats 4000000"])ok("unchanged option "+option,src.includes("set_option "+option));
  ok("literal bounded namespace",src.includes("open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge"));
  ok("no unsupported tactic or admitted body",!src.includes("by_contra")&&!/\b(sorry|admit)\b|^axiom\s|^unsafe\s/m.test(src));
  const old=D(parent,"returning_phase43_three_same_j","header"),now=D(src,"returning_phase43_three_five_following","header");
  const oldResult=old.slice(old.indexOf("    Head12CompleteTrace")).replace(/\s*:=\s*$/,"").trim();
  const newResult=now.slice(now.indexOf("    Head12CompleteTrace")).replace(/\s*:=\s*$/,"").trim();
  ok("literal11-field prior result prefix",newResult.startsWith(oldResult+" ∧"));
  const preservation=JSON.parse(files["prior_result_preservation.json"]);
  const finalConstructor=D(src,"returning_phase43_three_five_following","body").match(/exact ⟨hHead12,([\s\S]*?)⟩\s*$/);
  const actualConstructor=finalConstructor?("hHead12,"+finalConstructor[1]).split(",").map(x=>x.trim()):[];
  ok("complete12-field constructor",actualConstructor.length===12);
  ok("literal11-field constructor prefix",JSON.stringify(actualConstructor.slice(0,11))===JSON.stringify(preservation.constructor_prefix));
  ok("new actual double-tail condition",now.includes("((Q 53).tail.headD 0=5 →\n        exitCarry (Q 53).tail.tail.reverse 1=1)"));
  ok("complete terminal10 retained in raw return",D(src,"phase52_nine_five_following","header").includes("phase52FifteenResidual (9::D)=(5::R)++[10] ∧"));
  ok("no raw nonempty assumptions",!D(src,"phase52_nine_five_following","header").includes("≠[]"));
  ok("same parent Y and S used",src.includes("phase52_nine_five_following D T hD hT hmap52"));
  ok("literal14/6 bridge",src.includes("ShiftedNinePrefix.word (14::D.reverse) 6"));
  ok("true two inlet1 digit streams",D(src,"reverse_one_nine_residual","header").includes("digits D 1++[p]")&&D(src,"reverse_one_nine_residual","header").includes("digits D.reverse 1++[9]"));
  ok("actual source and target bounds used",src.includes("(14::D.reverse) 6 hsource hsource0 htarget"));
  const history=files["history/unpublished_raw_before_alias_expansion.lean.txt"];
  const note=JSON.parse(files["history/author_preflight.json"]);
  ok("unexecuted fragment hash retained",H.sha256(history)===note.old_fragment_sha256&&!note.observed_compiler_failure&&!note.native_execution);
  const oldBody=D(history,"phase52_nine_five_following","body");
  const newBody=D(src,"phase52_nine_five_following","body");
  const currentBlock="    have hstep := shifted_nine_fourteen_bridge D hD\n    change ShiftedNinePrefix.word (14::D.reverse) 6=10::F.reverse at hstep\n    rw [hF] at hstep\n    exact hstep";
  const oldBlock="    simpa only [F,hF] using shifted_nine_fourteen_bridge D hD";
  ok("exact raw author-preflight inverse",newBody.replace(currentBlock,oldBlock)===oldBody);
  ok("raw public type unchanged",D(history,"phase52_nine_five_following","header")===D(src,"phase52_nine_five_following","header"));
  const peerPins={
    "adopted_same_j/env_peer.json":"3e7e9ffa9089cd5d7a38b3a5d650b6a27948b47e7c50c3b5414c9da891666dff",
    "adopted_head7/root_peer.json":"0d5c7b9b46bcf2e63453a3ec4940727de10ab62a478b27d9581dddc2cf2a57d5",
    "adopted_uniform/tail_peer.json":"35379d99b2813e3f95768ce14ea9ccf1e383d62979a722dd65fd3378f1eec3a3",
    "adopted_606_repair/env_delta_peer.json":"c78fa1a67b31803e946acfdc253a2c89b77514e31e43cb678bb46463178b6338"
  };
  for(const[path,sha]of Object.entries(peerPins))ok("exact complete adopted peer "+path,H.sha256(files[path])===sha);
  const failed=checks.filter(x=>!x.pass);
  return{schema:"p196-independent-source-data-validation/v1",status:failed.length?"FAIL":"PASS",checks:checks.length,failed,records:checks,
    execution_context:"CLOUD_V8_TEXT_HASH_SCHEMA_ONLY",compiler_calls:0,checker_calls:0,object_reads:0,accepted_replays:0,scalar_enumeration_calls:0};
}
