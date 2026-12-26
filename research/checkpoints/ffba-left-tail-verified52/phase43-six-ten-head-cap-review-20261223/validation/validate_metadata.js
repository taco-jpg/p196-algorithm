function validate(input,H) {
  const checks=[];
  const add=(name,pass,evidence)=>checks.push({name,pass:!!pass,...(evidence===undefined?{}:{evidence})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const basename="RootEightPhaseFortyThreeSixTenHead.lean";
  const old=input.base_files[basename],cur=input.successor_files[basename];
  const base=input.base_binding,succ=input.successor_binding;
  const before="  subst c1\n",after="  rw [hcsame] at hUinner hres44\n";
  const count=(s,t)=>s.split(t).length-1;
  add("original source exact hash",H.sha256(old)==="18ca7e962a169529b056f3b2f7e21fc50b198582ad1b4147caa1d4f0448003f8");
  add("current source exact hash",H.sha256(cur)==="532a6b507b2527d5e4da29df4c09e7ca5049d01b555f0cb58be231235e317da1");
  add("current source exact size",H.utf8(cur).length===12152);
  add("unique old rewrite site",count(old,before)===1);
  add("unique current rewrite site",count(cur,after)===1);
  add("exact forward one-site delta",old.replace(before,after)===cur);
  add("exact inverse one-site delta",cur.replace(after,before)===old);
  add("retained full original source",input.successor_files["history/RootEightPhaseFortyThreeSixTenHead_18ca.lean.txt"]===old);
  const oi=H.inspectLeanSource(old),ci=H.inspectLeanSource(cur);
  add("six unchanged declarations",Object.keys(ci.declarations).length===6&&eq(Object.keys(oi.declarations),Object.keys(ci.declarations)));
  for(const [name,d] of Object.entries(oi.declarations))
    add("unchanged complete header "+name,ci.declarations[name]?.header===d.header);
  add("only direct accepted parent import",eq(ci.imports,["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSixLaterHeads"]));
  add("imports unchanged",eq(oi.imports,ci.imports));
  add("all three audits unchanged",ci.audits.length===3&&eq(oi.audits,ci.audits));
  for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 10000","maxHeartbeats 4000000"])
    add("option unchanged "+option,cur.includes("set_option "+option)&&old.includes("set_option "+option));
  add("no sorry/admit/axiom/native_decide",!/\b(sorry|admit|axiom|native_decide)\b/.test(cur));
  for(const [label,bind,files,commit] of [
      ["base",base,input.base_files,input.base_commit],
      ["successor",succ,input.successor_files,input.successor_commit]]) {
    add(label+" exact commit",commit.sha===bind.commit);
    add(label+" exact tree",commit.commit.tree.sha===bind.tree);
    add(label+" exact parent",commit.parents.length===1&&commit.parents[0].sha===bind.sole_parent);
    add(label+" exact file count",Object.keys(files).length===bind.file_count);
    add(label+" added-only commit delta",commit.files.length===bind.files.length&&commit.files.every(f=>f.status==="added"));
    for(const row of bind.files) {
      const text=files[row.relative];
      add(label+" bytes/hash "+row.relative,typeof text==="string"&&H.sha256(text)===row.sha256&&H.utf8(text).length===row.bytes);
      add(label+" actual commit path/blob "+row.relative,commit.files.some(f=>f.filename===row.path&&f.sha===row.git_blob&&f.status==="added"));
    }
  }
  add("successor preserves original full packet by sole-parent added-only delta",succ.sole_parent===base.commit&&input.successor_commit.files.every(f=>f.status==="added"&&f.filename.startsWith(succ.prefix+"/")));
  const deps=JSON.parse(input.base_files["dependency_bindings.json"]);
  const apis=JSON.parse(input.base_files["api_contracts.json"]);
  const supports=Object.fromEntries(deps.support_sources.map(s=>[s.module,{...s,text:input.base_files[s.path]}]));
  add("twenty-one complete supplier texts",Object.keys(supports).length===21);
  const core=JSON.parse(input.core601_text);
  add("exact retained accepted601 core hash",H.sha256(input.core601_text)==="20b7afc99831881e0974bd5fd0b35c97ec4f163e80b3bdbc0fc3a3c777b5b014");
  add("retained601 count",core.accepted_count===601&&core.pairs.length===601);
  const parent=deps.direct_supplier;
  for(const [name,s] of Object.entries(supports)) {
    add("complete supplier hash/size "+name,H.sha256(s.text)===s.sha256&&H.utf8(s.text).length===s.bytes);
    add("literal supplier imports "+name,eq(H.inspectLeanSource(s.text).imports,s.accepted_tuple.imports));
    if(name!==parent.module) {
      const actual=core.pairs.find(p=>p.module===name);
      add("unchanged accepted601 source/object/import tuple "+name,!!actual&&actual.module===s.accepted_tuple.module&&actual.source_sha256===s.accepted_tuple.source_sha256&&actual.object_sha256===s.accepted_tuple.object_sha256&&eq(actual.imports,s.accepted_tuple.imports));
    }
  }
  add("forty-six full API contracts",apis.length===46);
  for(const api of apis) {
    const s=supports[api.module];
    add("API exact text hash "+api.module+"."+api.name,H.sha256(api.text)===api.sha256);
    add("API belongs to exact full source "+api.module+"."+api.name,!!s&&s.text.includes(api.text)&&api.source_sha256===s.sha256&&api.source_git_blob===s.git_blob);
  }
  const registry=JSON.parse(input.successor_files["registry.json"]);
  add("three current endpoint registry rows",registry.length===3);
  for(const row of registry)
    add("current registry/header "+row.theorem,row.source_sha256===succ.current_source.sha256&&ci.declarations[row.theorem]?.header===row.header);
  const preserved=JSON.parse(input.base_files["prior_predicate_preservation.json"]);
  add("literal old result prefix preserved",preserved.old_predicates===8&&preserved.new_predicates===10&&preserved.new_conclusion.startsWith(preserved.old_conclusion+" ∧"));
  add("current physical header matches frozen mathematical header",ci.declarations["UniformCapLeftTailDynamics.PhaseFortyThreeSixTenHead.returning_phase43_six_ten_head_seven"].header===preserved.new_header);
  add("old result extracted from exact accepted parent",supports[parent.module].text.includes(preserved.old_header));
  add("single original parent producer call",count(cur,"returning_phase43_six_later_heads Q h hsix hp hk6")===1);
  add("same L equality explicit",cur.includes("have hLsame : L1=L := (List.cons.inj hKword).2.symm"));
  add("same c explicit equality",cur.includes("have hcsame : c1=c := hc1def.symm.trans hcdef.symm"));
  add("only consumed words receive c equality",cur.includes(after)&&!cur.includes(before));
  add("same W equality explicit",cur.includes("have hWsame : W1=W := (List.cons.inj (hUinner.symm.trans hUword)).2"));
  add("actual Q47 tail identified before use",cur.includes("have hAtail : (Q 47).tail=Z"));
  add("actual target port from full retained predicate",cur.includes("using h50.2.2.2.2.2.2 hhead8"));
  add("full terminal16 raw premise",cur.includes("(h44 : sixFollowingResidual M 1=W++[16])"));
  add("full terminal4 raw premise",cur.includes("(hmap : sixPhase48Residual Y 6=T++[4])"));
  add("actual phase46 aligned inlet01",cur.includes("(hNword : N=N152CarrySeparation.NeutralRunInverse.aligned W 0 1)"));
  add("actual phase48 aligned inlet11",cur.includes("(hYword : Y=N152CarrySeparation.NeutralRunInverse.aligned Z 1 1)"));
  add("phase48 residual retains forward inlet0",apis.find(a=>a.name==="sixPhase48Residual").text.includes("(digits Y 0++[2+exitCarry Y 0])"));
  add("phase44 residual retains forward inlet1",apis.find(a=>a.name==="sixFollowingResidual").text.includes("(digits M 1++[8+exitCarry M 1])"));
  add("phase46 residual retains forward/reverse inlet1",apis.find(a=>a.name==="sixPhase46Residual").text.includes("(digits N 1++[4+exitCarry N 1])")&&apis.find(a=>a.name==="sixPhase46Residual").text.includes("exitCarry N.reverse 1"));
  add("true low inlet after source10 retained",cur.includes("aligned P 1 0"));
  add("nil L cases explicit",count(cur,"| nil => exact False.elim ((by decide : (0:Nat)≠10) hl)")===2);
  add("nil W case explicit",cur.includes("| nil => exact False.elim (hWne rfl)"));
  add("both target nil cases explicit",cur.includes("2≤(0:Nat) := hZtwo")&&cur.includes("2≤(0:Nat) := hTtwo"));
  add("no nonempty inner-tail hypotheses introduced",!ci.declarations["UniformCapLeftTailDynamics.PhaseFortyThreeSixTenHead.phase44_phase46_ten_high_source"].header.includes("P≠[]"));
  const receiptText=input.base_files["original_parent604/receipt.json"],resultText=input.base_files["original_parent604/original_result.json"];
  const receipt=JSON.parse(receiptText),result=JSON.parse(resultText);
  add("genuine original604 receipt exact hash",H.sha256(receiptText)==="fbe5505b3c3ba5a13f9f092b66621a50ac9a2d192a3c5be85be2da73e8f531b6");
  add("genuine original604 result exact hash",H.sha256(resultText)==="c23c12a08c84a28413632f32871ed778f5d686345fe72a8bb2b9dac4e5e0367b");
  add("parent source/object identities",receipt.source_sha256===parent.sha256&&receipt.olean_sha256===parent.accepted_tuple.object_sha256&&result.object_sha256===receipt.olean_sha256);
  add("both original parent steps successful",receipt.steps.length===2&&receipt.steps.every(s=>s.exit_code===0));
  add("four original parent audits allowed",Object.keys(receipt.axioms).length===4&&Object.values(receipt.axioms).every(a=>a.every(x=>["propext","Quot.sound","Classical.choice"].includes(x))));
  add("parent source unchanged and accepted",receipt.passed===true&&receipt.source_unchanged===true&&receipt.axiom_audit_passed===true);
  add("actual parent execution603 recorded",result.accepted_context.count===603&&result.accepted_context.accepted_core_sha256==="607dab81b0f9640e7589bcfcde088d5d5ad6de8df6180ccd772620dcd83c235c");
  add("no accepted parent rebuild/replay",result.accepted_context.accepted_compilations===0&&result.accepted_context.accepted_replays===0&&result.separate_imported_audit_claimed===false);
  add("retained Root raw-peer exact hash",H.sha256(input.base_files["adopted_parent/root_raw_peer.json"])==="ae29e698b2651b1dea8c917b62fc00bfd77bf660ca59221e46141cb8b4bbba91");
  add("retained Cap additions-peer exact hash",H.sha256(input.base_files["adopted_parent/cap_additions_peer.json"])==="2a2591962a9d7f20b67b8c8b94b62f14a09c95ebb1a3eefe438bacd8aab09b95");
  const repair=JSON.parse(input.successor_files["repair.json"]);
  add("preflight not mislabelled actual failure",repair.native_failure_claimed===false&&repair.old_source_ever_run===false&&repair.native_calls===0);
  return {schema:"p196-k6-ten-head-independent-validation/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",execution:"CLOUD_V8_TEXT_HASH_METADATA_ONLY",check_count:checks.length,checks,proof_calls:0,native_calls:0,object_reads:0,archive_reads:0,accepted_replays:0};
}
