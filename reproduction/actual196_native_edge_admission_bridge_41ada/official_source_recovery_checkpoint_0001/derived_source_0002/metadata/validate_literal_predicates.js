function validateBridgeLiteralPredicates(files) {
  const J=p=>JSON.parse(files[p]), O="original_hosted_compile_source/";
  const strict=J("expected/plan.json"), row=strict.modules[0], endpoint=J(O+"compile_source/harness/endpoint_plan.json");
  const inventory=J(O+"compile_source/harness/import_inventory.json"), inputs=J(O+"compile_source/harness/execution_inputs.json");
  const compiled=J("original_compile_evidence/compiler_stage_receipt.json"), report=J("original_compile_evidence/compiled_only_report.json");
  const binding=J("actual_compile_acceptance.json"), requirements=J("requirements.json");
  const roots={
    "source_scope.py.inc":{plan:strict,row,endpoint,inventory,inputs,compiled},
    "freeze_actual_plan.py":{inventory:J("frozen_inputs.json"),binding,accepted:binding.independent_acceptance,descriptor:binding.independent_acceptance?.descriptor,root_accepted:binding.root_adoption,root_descriptor:binding.root_adoption?.descriptor,root_review:J("original_compile_evidence/root_strict_adoption.json"),inputs,compiled,imports_inventory:inventory,report,seed:J("plan_seed.json"),endpoint,plan:strict,row},
    "run_first_official.py":{inputs,inventory,plan:J("plan.json"),parent_inventory:J("history/parent_source_inventory.json"),requirements,original:report},
    "restore_inputs.py":{index:J("checkout_payload_index.json"),requirements,expected:requirements.runtime}
  };
  const checks=[];
  function value(root,path) {
    for(const m of path.matchAll(/\['([A-Za-z_]\w*)'\]|\[(\d+)\]/g)) {
      const k=m[1]??Number(m[2]);
      if(root===null||root===undefined||!Object.prototype.hasOwnProperty.call(root,k))throw Error("Missing metadata selector "+path);
      root=root[k];
    }
    return root;
  }
  const literal=x=>x==="True"?true:x==="False"?false:x==="None"?null:x.startsWith("'")?x.slice(1,-1):Number(x);
  for(const [file,variables] of Object.entries(roots)) {
    const text=files[file];
    const direct=/\b([A-Za-z_]\w*)((?:\['[A-Za-z_]\w*'\])+(?:\[\d+\])?)\s*(==|!=|is)\s*('[^'\n]*'|True|False|None|-?\d+)(?!\w)/g;
    for(const m of text.matchAll(direct)) {
      if(!Object.prototype.hasOwnProperty.call(variables,m[1]))continue;
      const actual=value(variables[m[1]],m[2]),expected=literal(m[4]);
      checks.push({file,line:text.slice(0,m.index).split("\n").length,selector:m[1]+m[2],operator:m[3],actual,expected,pass:m[3]==="!="?actual!==expected:actual===expected});
    }
    const length=/len\(([A-Za-z_]\w*)((?:\['[A-Za-z_]\w*'\])*)\)\s*==\s*(\d+)/g;
    for(const m of text.matchAll(length)) {
      if(!Object.prototype.hasOwnProperty.call(variables,m[1]))continue;
      const item=value(variables[m[1]],m[2]),actual=Array.isArray(item)||typeof item==="string"?item.length:item!==null&&typeof item==="object"?Object.keys(item).length:null,expected=Number(m[3]);
      checks.push({file,line:text.slice(0,m.index).split("\n").length,selector:"len("+m[1]+m[2]+")",actual,expected,pass:actual===expected});
    }
  }
  return {schema:"p196-native-edge-admission-bridge-official-current-literal-predicates-source-validation-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",check_count:checks.length,checks,scope:"Literal comparisons against retained JSON only; no Python evaluation, AST, import, or subject invocation.",subject_calls:0,freezer_calls:0,compiler_calls:0,proof_calls:0,original_calls:0};
}
