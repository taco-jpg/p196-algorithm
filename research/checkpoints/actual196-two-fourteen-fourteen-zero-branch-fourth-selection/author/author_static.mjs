function verify(I,H) {
  const checks=[];
  function check(id,ok,detail){checks.push({id,pass:!!ok,detail});}
  function raw(s,token){const a=s.indexOf(token)+token.length;const b=s.indexOf(":=",a);return s.slice(a,b);}
  check("source_identity",JSON.stringify(H(I.source))===JSON.stringify(I.expected.source),"Complete proposed source identity.");
  check("audit_identity",JSON.stringify(H(I.audit))===JSON.stringify(I.expected.audit),"Complete proposed imported audit identity.");
  check("parent_identity",JSON.stringify(H(I.parent))===JSON.stringify(I.expected.parent),"Exact pending parent91a315 source, not native acceptance.");
  check("public_count",(I.source.match(/^theorem /gm)||[]).length===2,"Exactly two public endpoints.");
  check("audit_example_count",(I.audit.match(/^example$/gm)||[]).length===2,"Exactly two fully expanded imported types.");
  check("axiom_command_count",(I.audit.match(/^#print axioms /gm)||[]).length===2,"Every public endpoint has an axiom audit command.");
  const ex=I.audit.split(/^example$/m).slice(1);
  for(let i=0;i<2;i++){
    const r=raw(I.source,"theorem "+I.names[i]);
    const a=ex[i].slice(0,ex[i].indexOf(":="));
    check("public_type_"+i,r===I.types[i],"Entire untrimmed public type.");
    check("expanded_type_"+i,a===r,"Entire imported audit type equals source byte for byte.");
    check("audit_call_"+i,I.audit.includes("exact "+I.module+"."+I.names[i]+"\n    "+I.arguments[i]),"All nine explicit arguments in original order.");
    check("axiom_endpoint_"+i,I.audit.includes("#print axioms "+I.module+"."+I.names[i]),"Exact qualified public axiom target.");
    check("type_pin_"+i,JSON.stringify(H(r))===JSON.stringify(I.expected.types[i]),"Raw complete type pin.");
  }
  const old=raw(I.parent,"theorem actual196_two_fourteen_fourteen_small_fourth_incoming");
  check("whole_parent_retained",I.types[1].replace(I.insertion,"")===old,"Only the precise conditional selector is inserted.");
  check("single_insertion",I.types[1].split(I.insertion).length===2,"No second insertion or hidden change.");
  check("no_new_parent_premise",I.types[1].slice(0,I.types[1].indexOf(":\n"))===old.slice(0,old.indexOf(":\n")),"Nine parent caller binders unchanged.");
  check("literal_utility_block_1",I.source.includes(I.utilities[0])&&I.parent.includes(I.utilities[0]),"Literal source-reviewed helper reuse.");
  check("literal_utility_block_2",I.source.includes(I.utilities[1])&&I.parent.includes(I.utilities[1]),"Literal source-reviewed scalar and clock adapter reuse.");
  check("strict_autoImplicit",I.source.includes("set_option autoImplicit false"),"No implicit undeclared inputs.");
  check("strict_async",I.source.includes("set_option Elab.async false"),"Deterministic elaboration setting.");
  check("strict_heartbeats",I.source.includes("set_option maxHeartbeats 4000000"),"Unchanged finite resource gate.");
  check("strict_depth",I.source.includes("set_option maxRecDepth 100000"),"Unchanged finite depth gate.");
  check("no_holes",!/\b(sorry|admit|axiom|native_decide)\b/.test(I.source),"No proof holes, custom axioms or native_decide in source.");
  check("no_trust_override",!/\b(unsafe|partial|extern|implemented_by)\b/.test(I.source),"No implementation override in source.");
  check("source_namespace",I.source.includes("namespace "+I.module+"\n")&&I.source.endsWith("end "+I.module+"\n"),"Matching exact module namespace.");
  check("audit_import",I.audit.startsWith("import "+I.module+"\n"),"Audit imports exactly the proposed module.");
  check("direct_imports",JSON.stringify(I.source.split("\n").filter(x=>x.startsWith("import ")))===JSON.stringify(I.expected.imports),"Exact three direct imports.");
  check("actual_clocks",I.source.includes("actual_positive_clock k W d hc hW"),"Actual predecessor construction uses the existing numeric width-clock bound.");
  check("same_predecessor_widths",(I.source.match(/have hLW : L = W := by/g)||[]).length===3,"All three inverse links conserve the same proven width.");
  check("same_witness_reconstruction",I.source.includes("hcanR,hadmR,hgR,hnextR,hjoinR,hprefixR,hlowR,hhighR⟩"),"Complete retained same-row reconstruction appears.");
  check("source_only",I.status==="SOURCE_ONLY_UNCOMPILED","No native or kernel acceptance is inferred.");
  return {schema:"p196-zero-branch-fourth-author-static-v1",status:checks.every(x=>x.pass)?"AUTHOR_STATIC_PASS_NATIVE_PENDING":"AUTHOR_STATIC_FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,native_processes:0,original_requests:0,accepted_replays:0,qualification:"Text, type and custody checks only. This is not Lean elaboration or a mathematical proof certificate."};
}
