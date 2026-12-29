return function check(F,H){
  const checks=[];
  const check=(name,ok,detail={})=>checks.push({name,pass:!!ok,...detail});
  const old=F["original/BTwoEightNineFourthBound.lean"];
  const selected=F["BTwoEightNineFourthBound.lean"];
  const R=JSON.parse(F["repair.json"]);
  let forward=old,inverse=selected;
  for(const [i,e] of R.edits.entries()){
    check("old_edit_unique_"+i,forward.split(e.old).length===2);
    forward=forward.replace(e.old,e.new);
  }
  for(const [i,e] of [...R.edits].reverse().entries()){
    check("new_edit_unique_"+i,inverse.split(e.new).length===2);
    inverse=inverse.replace(e.new,e.old);
  }
  check("whole_forward",forward===selected);
  check("whole_inverse",inverse===old);
  check("delta65",H.utf8(selected).length-H.utf8(old).length===65);
  for(const [label,body,pin] of [["old",old,R.original_source],["selected",selected,R.selected_source],["audit",F["BTwoEightNineFourthBound.full3.audit.lean"],R.audit],["failed_log",F["original/strict-build.log"],R.diagnostics.original_failed_log]]){
    check(label+"_bytes",H.utf8(body).length===pin.bytes);
    check(label+"_sha256",H.sha256(body)===pin.sha256);
  }
  const P=JSON.parse(F["dependency_plan.json"]),O=JSON.parse(F["original/dependency_plan.json"]);
  check("124_provider_rows_whole_literal",JSON.stringify(P.providers)===JSON.stringify(O.providers)&&Object.keys(P.providers).length===124);
  check("graph_whole_literal",JSON.stringify(P.graph)===JSON.stringify(O.graph));
  check("topology_whole_literal",JSON.stringify(P.topological_order)===JSON.stringify(O.topological_order));
  check("target_imports_literal",JSON.stringify(P.target.imports)===JSON.stringify(O.target.imports));
  check("three_full_types_literal",JSON.stringify(P.target.theorem_endpoints)===JSON.stringify(O.target.theorem_endpoints));
  check("zero_definitions_literal",P.target.definition_count===0&&O.target.definition_count===0);
  check("audit_pin_literal",JSON.stringify(P.target.audit)===JSON.stringify(O.target.audit));
  for(const e of O.target.theorem_endpoints){
    check(e.local_name+"_old_header",old.includes(e.header+" := by"));
    check(e.local_name+"_new_header",selected.includes(e.header+" := by"));
    check(e.local_name+"_audit",F["BTwoEightNineFourthBound.full3.audit.lean"].includes(e.name));
  }
  check("imports_literal",selected.match(/^import .+$/gm).join("\n")===old.match(/^import .+$/gm).join("\n"));
  check("private_prefix_literal",selected.split("\ntheorem ")[0]===old.split("\ntheorem ")[0]);
  check("last_theorem_and_prints_literal",selected.slice(selected.indexOf("theorem actual_two_eight_nine_fourteen_impossible"))===old.slice(old.indexOf("theorem actual_two_eight_nine_fourteen_impossible")));
  check("no_admission_added",!/(?:^|\n)\s*(?:sorry|admit|axiom)\b/.test(selected));
  check("exact_first_insert",selected.includes("change carry q R=1 at one\n    have width"));
  check("exact_second_insert",selected.includes("change carry q 4≤1 at lowBit\n    have stronger"));
  return {schema:"p196.author_narrow_delta_checks.v1",status:checks.every(c=>c.pass)?"PASS_SOURCE_DELTA_ONLY":"FAIL",checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,independent:false,native_actions:0};
}