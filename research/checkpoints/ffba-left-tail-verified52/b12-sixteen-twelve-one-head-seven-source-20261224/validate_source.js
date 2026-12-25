function validateHeadSeven(files, H) {
  const checks=[];
  const check=(name,passed,details=null)=>checks.push({name,passed:!!passed,details});
  const source=files["RootEightThirteenTwelveSixteenTwelveOneHeadSeven.lean"];
  check("exact frozen source",H.sha256(source)==="00f9d7ee366d9b17a9ee6535122855a64ce4693999e681574688230baeade097");
  check("exact source UTF8 bytes",H.utf8(source).length===45824);
  const own=H.inspectLeanSource(source), deps=JSON.parse(files["dependency_bindings.json"]);
  check("two exact direct imports",JSON.stringify(own.imports)===JSON.stringify(deps.direct_imports.map(x=>x.module)));
  check("four full endpoint audits",own.audits.length===4 && new Set(own.audits).size===4);
  check("ten public/private theorem headers",Object.keys(own.declarations).length===10);
  check("no proof placeholder or native tactic",!(/\bsorry\b|\badmit\b|\bnative_decide\b|\bby_contra\b|Nat\.reduceEq|run_tac|evalTactic/.test(source)));
  check("original resource options",source.includes("set_option maxHeartbeats 4000000")&&source.includes("set_option maxRecDepth 10000")&&source.includes("set_option Elab.async false"));
  const hc=JSON.parse(files["complete_headers.json"]);
  for(const row of hc.headers)check("own full header "+row.name,own.declarations[row.name]?.header===row.header&&H.sha256(row.header)===row.header_sha256);
  const physical=source.slice(source.indexOf("theorem returning_phase10_twelve_one_sixteen_twelve_one_head_seven"));
  const header=physical.slice(0,physical.indexOf(" := by")).replace("returning_phase10_twelve_one_sixteen_twelve_one_head_seven","returning_phase10_twelve_one_sixteen_twelve_one_head_six");
  check("literal complete78-field result prefix",header.startsWith(hc.parent_complete_header+" ∧"));
  check("exact inherited constructor plus one field",source.includes("exact ⟨"+hc.inherited_constructor_entries.join(",")+",hhead7⟩")&&hc.inherited_constructor_entries.length===78&&hc.result_count===79);
  const pm=JSON.parse(files["history/adopted_head_six_packet/manifest.json"]);
  for(const row of pm.files_excluding_manifest){const text=files["history/adopted_head_six_packet/"+row.path];check("unchanged parent packet "+row.path,typeof text==="string"&&H.sha256(text)===row.sha256&&H.utf8(text).length===row.utf8_bytes);}
  const core=JSON.parse(files["evidence/current534/core534.json"]);
  check("exact frozen534 context",core.accepted_count===534&&core.pairs.length===534&&H.sha256(files["evidence/current534/core534.json"])==="e5ec98f79ac8271dfb75b99ea4addce7aaf7eb2e38e3701c69cd61c9d4fa7a13");
  for(const row of deps.source_api_snapshots){
    const text=files[row.path];check("support source "+row.module,H.sha256(text)===row.source_sha256&&H.utf8(text).length===row.utf8_bytes);
    const pair=core.pairs.find(x=>x.module===row.module);
    check("support status "+row.module,row.accepted_pair?JSON.stringify(row.accepted_pair)===JSON.stringify(pair)&&pair.source_sha256===row.source_sha256:pair===undefined);
  }
  for(const row of deps.complete_api_contracts){const text=files[row.path];const got=H.inspectLeanSource(text).declarations[row.name]?.header;check("full API header "+row.name,got===row.header&&H.sha256(got)===row.header_sha256);}
  for(const row of JSON.parse(files["definition_contracts.json"]).contracts)check("exact definition "+row.declaration,files[row.path].includes(row.text)&&H.sha256(row.text)===row.sha256);
  check("adopted full d209 peer",H.sha256(files["adopted_reviews/head_six_tail_review.json"])==="23c7d8cf5887bdd074520f510114f2142db486095631cb85c131e5d70425a5c4"&&JSON.parse(files["adopted_reviews/head_six_tail_review.json"]).status==="PASS_STATIC_SOURCE_MATHEMATICS_AND_API");
  const receipt=JSON.parse(files["evidence/late_ports/receipt.json"]), late=core.pairs.find(x=>x.module==="P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySevenNineNineSecond");
  check("existing341e original acceptance metadata",receipt.passed&&receipt.axiom_audit_passed&&receipt.source_sha256===late.source_sha256&&receipt.olean_sha256===late.object_sha256);
  check("accepted generic phase29 API used",source.includes("have h29ne := phase29_ten_second_not_four_nine")&&!source.includes("phase27_two_five_head31"));
  check("genuine phase27 tail reverse inlet1 outlet1",source.includes("(hPtail : exitCarry P.tail.reverse 1=1)"));
  check("phase28 residual keeps true low quotient",source.includes("digits R ((t+1)/10)++[4+exitCarry R ((t+1)/10)]"));
  check("phase28 aligned suffix keeps true p quotient",source.includes("aligned Z (p/10) 1"));
  check("same original Q12 support; auxiliary B0 not identified",source.includes("returning_phase12_two_phase29_ten_trace Q h P0 hrow12")&&!source.includes("B0=B")&&!source.includes("B=B0"));
  for(const token of ["phase20AfterThird K w=Z++[16]","N=phase22AfterThird M v","phase24AfterSecond R u=Y++[4]","phase26AfterSecond S v=Z++[16]","phase28AfterSecond R t=V++[10]"])check("complete terminal equation "+token,source.includes(token));
  check("all declared execution counters zero",Object.values(deps.runtime_action_counts).every(x=>x===0));
  return {schema:"p196-head-seven-author-text-api-validation/v1",status:checks.every(x=>x.passed)?"PASS_SOURCE_TEXT_API_AND_CONTEXT_ONLY":"FAIL",check_count:checks.length,passed:checks.filter(x=>x.passed).length,checks,limits:"No Lean compilation, proof replay, scalar census, archive, accepted-object, intake, or ref action. These checks do not establish native correctness or performance."};
}
