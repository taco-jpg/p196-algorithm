function validateK3HeadSeven(files) {
 const H=Function(files["integrity_helpers.js"]+";return {sha256,utf8,inspectLeanSource,stripLeanCommentsAndStrings};")();
 const checks=[],check=(name,pass)=>checks.push({name,pass:!!pass});
 const source=files["RootEightPhaseFortyThreeThreeHeadSeven.lean"],got=H.inspectLeanSource(source);
 const registry=JSON.parse(files["endpoint_registry.json"]),headers=JSON.parse(files["complete_headers.json"]),defs=JSON.parse(files["complete_definitions.json"]);
 const deps=JSON.parse(files["dependency_bindings.json"]),apis=JSON.parse(files["api_contracts.json"]),core=JSON.parse(files["accepted607/core607.json"]);
 const prior=JSON.parse(files["prior_result_preservation.json"]),report=JSON.parse(files["accepted607/acceptance_review.json"]);
 check("frozen source hash",H.sha256(source)==="f7d1ad046170ca4dbc043c40b2220832864bcd61806eb131d502c2cdcee3243b");
 check("frozen source bytes",H.utf8(source).length===8181);
 check("two direct imports",JSON.stringify(got.imports)===JSON.stringify(registry.imports)&&got.imports.length===2);
 check("two endpoint audits",got.audits.length===2&&JSON.stringify(got.audits)===JSON.stringify(registry.audits));
 check("four proof headers",Object.keys(got.declarations).length===4&&Object.keys(headers).length===4);
 for(const [n,h] of Object.entries(headers))check("full header "+n,got.declarations[n]?.header===h);
 for(const d of defs)check("full own definition "+d.name,source.includes(d.full_text));
 check("no admissions or native evaluation",!(/\b(sorry|admit|axiom|native_decide|run_tac|unsafe)\b/.test(H.stripLeanCommentsAndStrings(source))));
 check("fixed options",source.includes("set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 4000000"));
 check("core607 identity",H.sha256(files["accepted607/core607.json"])==="cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a"&&core.accepted_count===607&&core.pairs.length===607);
 check("607 original authority",report.accepted_count===607&&report.outputs["core607.json"].sha256===H.sha256(files["accepted607/core607.json"]));
 check("dbf original receipt exact",H.sha256(files["accepted607/receipt.json"])==="393a568b8e414168e17f03c7dba975c03229c986e62ab57fe02c357e53968d57");
 check("full dbf peer exact",H.sha256(files["adopted_dbf/root_peer.json"])==="a5c9ab191598da98973cace969b369959973f9ede97f01743a376123f0f0df32");
 check("606 correction peer exact",H.sha256(files["adopted_parent_repair/env_delta_peer.json"])==="c78fa1a67b31803e946acfdc253a2c89b77514e31e43cb678bb46463178b6338");
 check("fourteen full suppliers",deps.suppliers.length===14);
 for(const d of deps.suppliers){
  const s=files[d.source_path];check("source identity "+d.module,H.sha256(s)===d.source_sha256&&H.utf8(s).length===d.source_bytes);
  if(d.status==="ACCEPTED_IN_EXACT607"){
   const t=core.pairs[d.accepted_order_index];
   check("accepted tuple "+d.module,!!t&&t.module===d.module&&t.source_sha256===d.source_sha256&&t.object_sha256===d.accepted_tuple.object_sha256&&JSON.stringify(t.imports)===JSON.stringify(d.accepted_tuple.imports));
   check("accepted source imports "+d.module,JSON.stringify(H.inspectLeanSource(s).imports)===JSON.stringify(t.imports));
  }else check("explicit sole pending generic",d.module==="P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyOneFiftyThreeComplete"&&d.source_sha256==="f2e7970fc9a4bdee9ba216dcf43470f93e42abe0ff031fdfd47c6fe1330b2c60"&&d.accepted_tuple===null&&d.status==="SOURCE_ONLY_PEER_AND_NATIVE_PENDING");
 }
 check("thirteen accepted one pending",deps.suppliers.filter(d=>d.status==="ACCEPTED_IN_EXACT607").length===13);
 for(const a of apis){const d=deps.suppliers.find(d=>d.module===a.module);check("full API "+a.module+"."+a.name,!!d&&d.source_sha256===a.source_sha256&&files[d.source_path].includes(a.full_text));}
 check("twentyone exact contracts",apis.length===21);
 const expectedHeader=prior.supplier_complete_header.replace("theorem returning_phase43_three_later_rows","theorem returning_phase43_three_head_seven").slice(0,-2)+"∧ ThreeHeadSevenTrace Q :=";
 check("literal nine to ten physical header",prior.new_complete_header===expectedHeader&&Object.values(headers).includes(expectedHeader));
 const actualFields=Array.from({length:8},(_,i)=>"hprior"+".2".repeat(i)+".1").concat(["hprior"+".2".repeat(8),"htrace"]);
 check("all nine old constructor entries",source.replace(/\s/g,"").includes("exact⟨"+actualFields.join(",")+"⟩"));
 const slices={
  "same earlier W identification":"have hWactual : (Q 45).tail.tail=W",
  "same original J word":"have hHseven : H=7::J",
  "true following forward0":"have hJf : exitCarry J 0=1",
  "true following reverse1":"have hJr : exitCarry J.reverse 1=1",
  "new nonempty from actual forward port":"simpa only [hnil,exitCarry] using hJf",
  "full Q52 aligned suffix":"K=15::N152CarrySeparation.NeutralRunInverse.aligned H.tail 0 1",
  "actual source reverse0":"exitCarry Z.tail.reverse 0=0",
  "raw whole word retention":"NineDownstreamWords W V A D Z G H ∧",
  "raw prior head retention":"NineHeadRelations W A D Z G H ∧ NineSevenRelations",
  "full generic trace retention":"FiftyOneFiftyThreeTrace Q ∧",
  "necessary low rows":"(w=8 ∧ c=0 ∧ n=16 ∧ q=0 ∧ v=13 ∧ z=9 ∧ d=0)"
 };
 for(const [n,s] of Object.entries(slices))check(n,source.includes(s));
 check("prior producer once",(source.match(/have hprior := returning_phase43_three_later_rows/g)||[]).length===1);
 check("generic producer once",(source.match(/returning_phase51_fiftythree_complete Q h/g)||[]).length===1);
 check("own and transitive native pending",registry.status==="SOURCE_ONLY_NATIVE_PENDING"&&registry.transitive_pending.length===1);
 return {schema:"p196-k3-head-seven-author-static-validation/v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",check_count:checks.length,checks,execution:"V8_TEXT_HASH_METADATA_ONLY",native_calls:0,object_reads:0,archive_reads:0,accepted_replays:0};
}
