function verifyThirteenSevenPacket(input, pin) {
  const checks=[];
  const ck=(id,pass,detail)=>checks.push({id,pass,...(detail===undefined?{}:{detail})});
  const S=input.source,A=input.audit,api=input.api,M="P196.Actual196NongrowthAdjacency.ThirteenSevenOneZeroObstruction";
  const names=["admissible_output_cannot_start_thirteen_seven_one_zero","actual196_thirteen_seven_one_zero_prefix_impossible"];
  const expectedArgs=[["p","L","ha","hL","h0","h1","h2","h3"],["k","W","d","hk","hcanon","hW","h0","h1","h2","h3"]];
  function declarations(text){
    const m=[...text.matchAll(/^(private )?(def|theorem) ([A-Za-z0-9_]+)\b/gm)];
    return m.map((x,i)=>{let end=i+1<m.length?m[i+1].index:text.length;const p=text.indexOf("\n#print",x.index);if(p>=0&&p<end)end=p;return {name:x[3],private:!!x[1],kind:x[2],text:text.slice(x.index,end).trimEnd()+"\n"};});
  }
  const d=declarations(S),pub=d.filter(x=>!x.private),priv=d.filter(x=>x.private);
  ck("source_expected_sha",pin(S).sha256==="cf108bf56b80f6140e4d42c795015824ae3a03018a602cad8ece21d770123ceb");
  ck("source_expected_blob",pin(S).git_blob_sha1==="f1aae344a9c9fd2eced1b3459ee2b500bba7116c");
  ck("audit_expected_sha",pin(A).sha256==="67fa335313445912ccfd8d97a96d1e7d34f6b21e97d6e69321669608a3fc85f4");
  ck("audit_expected_blob",pin(A).git_blob_sha1==="eb343b6a822fa6a0c4c07cda798a827c96ef60d3");
  ck("exact_eleven_declarations",d.length===11&&priv.length===9&&pub.length===2);
  ck("unique_declaration_names",new Set(d.map(x=>x.name)).size===d.length);
  ck("public_order",JSON.stringify(pub.map(x=>x.name))===JSON.stringify(names));
  ck("only_foundation_import",JSON.stringify(S.match(/^import .+$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]));
  ck("single_current_namespace",JSON.stringify(S.match(/^namespace .+$/gm))===JSON.stringify(["namespace "+M]));
  ck("single_current_end",JSON.stringify(S.match(/^end .+$/gm))===JSON.stringify(["end "+M]));
  ck("audit_only_current_import",JSON.stringify(A.match(/^import .+$/gm))===JSON.stringify(["import "+M]));
  for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])ck("exact_option_"+option,S.includes("set_option "+option)&&A.includes("set_option "+option));
  ck("no_forbidden_proof_syntax",!/\b(sorry|admit|axiom|native_decide)\b/.test(S.replace(/^#print axioms .+$/gm,"")));
  ck("no_extra_decl_commands",! /^(instance|opaque|constant|abbrev|axiom|noncomputable)/m.test(S));
  const commands=names.map(n=>"#print axioms "+M+"."+n);
  ck("source_print_order",JSON.stringify(S.match(/^#print axioms .+$/gm))===JSON.stringify(commands));
  ck("audit_print_order",JSON.stringify(A.match(/^#print axioms .+$/gm))===JSON.stringify(commands));
  ck("all_source_prints_inside_namespace",commands.every(c=>S.indexOf(c)>S.indexOf("namespace "+M)&&S.indexOf(c)<S.indexOf("end "+M)));
  const examples=[...A.matchAll(/^example([\s\S]*?)\s*:=([\s\S]*?)(?=\nexample|\n#print|(?![\s\S]))/gm)];
  ck("exact_two_full_examples",examples.length===2);
  const full={},expanded={},raw={},rawExpanded={},pins={},orders={};
  pub.forEach((x,i)=>{
    const fqn=M+"."+x.name,body=x.text,afterName=body.slice(("theorem "+x.name).length),r=afterName.slice(0,afterName.indexOf(":="));
    const er=A.slice(examples[i].index+"example".length,A.indexOf(":=",examples[i].index));
    full[fqn]=r.trim();expanded[fqn]=er.trim();raw[fqn]=r;rawExpanded[fqn]=er;
    pins[fqn]={raw_public:pin(r),raw_audit:pin(er),trimmed:pin(r.trim())};orders[fqn]=expectedArgs[i];
    ck("complete_type_trim_equality_"+i,r.trim()===er.trim(),{raw_equal:r===er});
    ck("author_public_type_"+i,api.full_public_types[fqn]===r.trim());
    ck("author_expanded_type_"+i,api.full_expanded_types[fqn]===er.trim());
    ck("author_argument_order_"+i,JSON.stringify(api.caller_arguments[fqn])===JSON.stringify(expectedArgs[i]));
    ck("complete_audit_application_"+i,examples[i][2].trim()===fqn+" "+expectedArgs[i].join(" "));
    ck("public_false_result_"+i,r.trim().endsWith(": False"));
  });
  for(const role of ["source","audit"]){
    const p=pin(role==="source"?S:A),a=api[role];
    ck("api_"+role+"_paired_origin",a.commit===input.pair);
    ck("api_"+role+"_bytes",a.bytes===p.bytes);
    ck("api_"+role+"_sha",a.sha256===p.sha256);
    ck("api_"+role+"_git",a.git_blob===p.git_blob_sha1);
  }
  ck("donor_inventory_six",input.donors.helpers.length===6);
  const reused=[];
  input.donors.helpers.forEach(h=>{
    const donor=h.origin==="02bcc8c3006c8d0af1b7253180f2d27cf3cf23fb"?input.donorThirteen:input.donorFour;
    const actual=d.find(x=>x.name===h.name),old=declarations(donor).find(x=>x.name===h.name);
    ck("exact_actual_donor_"+h.name,!!actual&&!!old&&actual.text===old.text);
    ck("exact_documented_body_"+h.name,!!actual&&actual.text===h.text);
    const p=pin(h.text);
    ck("exact_documented_pin_"+h.name,p.bytes===h.bytes&&p.sha256===h.sha256&&p.git_blob_sha1===h.git_blob);
    reused.push({name:h.name,origin:h.origin,...p});
  });
  const fresh=priv.filter(x=>!input.donors.helpers.some(h=>h.name===x.name));
  ck("exact_three_new_scalars",JSON.stringify(fresh.map(x=>x.name))===JSON.stringify(["ng_0_1_seven","ng_1_1_one","ng_1_0_zero_impossible"]));
  ck("three_scalar_cases_use_full_cell_conjunction",fresh.every(x=>x.text.includes("rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩")));
  ck("positive_time_guard",full[M+"."+names[1]].includes("(hk : 0 < k)"));
  ck("actual_width_five_guard",full[M+"."+names[1]].includes("(hW : 5 ≤ W)"));
  ck("local_width_four_guard",full[M+"."+names[0]].includes("(hL : 4 ≤ L)"));
  const local=pub[0].text,actual=pub[1].text;
  ck("growth_nongrowth_split_from_actual_carry",local.includes("by_cases hz : carry p L = 0")&&local.includes("carry_bounded p L ha.2.2.1 L (Nat.le_refl L)"));
  ck("growing_head_bound_called",local.includes("growing_outer_at_most_ten p L ha hg"));
  const calls=["ng_cell p L 0 0 0 13","ng_cell p L 1 0 1 7","ng_cell p L 2 1 1 1","ng_cell p L 3 1 0 0"];
  ck("four_same_row_cell_calls",calls.every(x=>local.includes(x)));
  ck("correlated_first_to_second",local.includes("hng hl1 hh1 h1"));
  ck("correlated_second_to_third",local.includes("hng hl2 hh2 h2"));
  ck("correlated_third_to_fourth",local.includes("hng hl3 hh3 h3"));
  ck("actual_predecessor_called_once",actual.split("actual_predecessor k W d hk hcanon hW").length===2);
  ck("actual_uses_same_admissible_predecessor",actual.includes("(columnSum a L) L ha hL"));
  ck("four_full_actual_column_transports",[0,1,2,3].every(i=>actual.includes("((hcols "+i+" (by omega)).trans h"+i+")")));
  ck("no_extra_time_or_clock_premise",!full[M+"."+names[1]].includes("carry")&&!full[M+"."+names[1]].includes("nextWidth"));
  ck("donor_peers_are_source_only",input.peerThirteen.status==="SOURCE_API_PASS_NATIVE_PENDING"&&input.peerFour.status==="SOURCE_API_PASS_NATIVE_PENDING"&&input.peerThirteen.native_acceptance===false&&input.peerFour.native_acceptance===false);
  ck("scalar_diagnostics_retained_only",input.scalarResult.length===3&&input.scalarResult.reduce((n,x)=>n+x.assignments,0)===228&&input.scalarResult.every(x=>x.failures.length===0));
  return {checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,module:M,endpoints:names.map(n=>M+"."+n),full_public_types:full,full_expanded_types:expanded,raw_public_types:raw,raw_expanded_types:rawExpanded,type_pins:pins,argument_order:orders,reused_declarations:reused,new_scalar_names:fresh.map(x=>x.name),declarations:d.map(x=>({name:x.name,private:x.private,kind:x.kind,...pin(x.text)}))};
}
