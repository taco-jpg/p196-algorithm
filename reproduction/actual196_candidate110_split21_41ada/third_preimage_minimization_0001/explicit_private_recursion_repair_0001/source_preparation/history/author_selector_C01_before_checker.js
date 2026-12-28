function checkExplicitPrivateRecursionRepair(before, after, expectedBefore, expectedAfter, priorAPI, inventory, savedReceipt, rootFailure, describe) {
  const rows=[];
  function check(id, actual, expected) {
    const pass=JSON.stringify(actual)===JSON.stringify(expected);
    rows.push({id, pass, actual, expected});
  }
  const edits=[
    {line:25, before:"  | .join left right => left.values ++ right.values\n",
      after:"  | .join left right => ChunkedLiteral.values left ++ ChunkedLiteral.values right\n"},
    {line:32, before:"      if i < m then left.read i fallback else right.read (i - m) fallback\n",
      after:"      if i < m then ChunkedLiteral.read left i fallback else ChunkedLiteral.read right (i - m) fallback\n"}
  ];
  for(const key of ["bytes","sha256","git_blob"]) {
    check("whole.before."+key,describe(before)[key],expectedBefore[key]);
    check("whole.after."+key,describe(after)[key],expectedAfter[key]);
  }
  let replay=before, inverse=after;
  for(const e of edits) {
    check("span."+e.line+".unique.before",before.split(e.before).length-1,1);
    check("span."+e.line+".unique.after",after.split(e.after).length-1,1);
    check("span."+e.line+".line",before.slice(0,before.indexOf(e.before)).split("\n").length,e.line);
    replay=replay.replace(e.before,e.after);
  }
  for(const e of [...edits].reverse()) inverse=inverse.replace(e.after,e.before);
  check("delta.exact.forward",replay===after,true);
  check("delta.exact.inverse",inverse===before,true);
  const b=before.split("\n"), a=after.split("\n");
  check("delta.changed_lines",b.map((line,i)=>line===a[i]?null:i+1).filter(x=>x!==null),[25,32]);
  check("delta.line_count",a.length,b.length);
  check("delta.byte_increment",describe(after).bytes-describe(before).bytes,60);
  check("delta.suffix_from_line34",a.slice(33).join("\n")===b.slice(33).join("\n"),true);
  const literalMarker="/- Bounded literal representation; exact saved entries, in original order. -/";
  check("literal.marker.unique",after.split(literalMarker).length-1,1);
  check("literal.entire_suffix_exact",after.slice(after.indexOf(literalMarker))===before.slice(before.indexOf(literalMarker)),true);
  function declaration(raw,name,kind) {
    const needle="\n"+kind+" "+name;
    const start=raw.indexOf(needle)+1;
    if(start===0) throw Error("missing declaration "+name);
    const rest=raw.slice(start);
    const end=rest.indexOf("\n\n");
    return end<0?rest:rest.slice(0,end);
  }
  for(const name of priorAPI.public_definitions)
    check("public.definition."+name,declaration(after,name,"def"),declaration(before,name,"def"));
  for(const ep of priorAPI.endpoints) {
    const name=ep.name.split(".").pop();
    check("endpoint.statement."+name,declaration(after,name,"theorem").split(" := by")[0],ep.statement);
    check("endpoint.body."+name,declaration(after,name,"theorem"),declaration(before,name,"theorem"));
  }
  check("public.definition.count",(after.match(/^def /gm)||[]).length,14);
  check("public.theorem.count",(after.match(/^theorem /gm)||[]).length,2);
  check("literal.noinline.count",(after.match(/^@\[noinline\]$/gm)||[]).length,602);
  check("finite.block.count",(after.match(/^private theorem transition_mask_block_[0-9]{4}\b/gm)||[]).length,31);
  check("progress.count",(after.match(/^#check /gm)||[]).length,43);
  check("axiom.prints",after.split("\n").filter(x=>x.startsWith("#print axioms ")),["#print axioms transition_mask_certificate","#print axioms quotient_language_eq"]);
  check("literal.root.count",(after.match(/^private def (originalTransitions|originalTerminalMasks|stateMap|quotientTransitions|quotientTerminalMasks)_tree\b/gm)||[]).length,5);
  check("imports",after.split("\n").filter(x=>x.startsWith("import ")),["import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"]);
  check("options",after.split("\n").filter(x=>x.startsWith("set_option ")),before.split("\n").filter(x=>x.startsWith("set_option ")));
  check("recursion.values.explicit",(after.slice(0,after.indexOf("private def ChunkedLiteral.read")).match(/ChunkedLiteral\.values (left|right)/g)||[]).length,2);
  check("recursion.read.explicit",(after.slice(after.indexOf("private def ChunkedLiteral.read"),after.indexOf("private theorem array_getD_append")).match(/ChunkedLiteral\.read (left|right)/g)||[]).length,2);
  check("recursion.private_signatures",after.split("\n").filter(x=>x.startsWith("private def ChunkedLiteral.")),before.split("\n").filter(x=>x.startsWith("private def ChunkedLiteral.")));
  check("no.source.holes",/\b(sorry|admit|sorryAx|native_decide|implemented_by|unsafe)\b/.test(after),false);
  check("no.new.axioms",/^(\s*axiom|\s*constant)\b/m.test(after),false);
  check("prior.accepted_imports",priorAPI.accepted_imports,13);
  check("prior.target_closure",priorAPI.target_closure,14);
  check("inventory.accepted",inventory.accepted_dependency_modules,13);
  check("inventory.required",inventory.required_dependency_modules,13);
  check("inventory.pending",inventory.pending_full_dependency_modules,[]);
  check("inventory.module_count",inventory.modules.length,13);
  check("inventory.closure",inventory.prospective_total_module_closure,14);
  check("resources.compile",priorAPI.resources.compile_seconds,600);
  check("resources.kernel",priorAPI.resources.same_object_kernel_seconds,600);
  check("resources.audit",priorAPI.resources.fresh_axiom_audit_seconds,60);
  check("resources.address_space",priorAPI.resources.address_space_bytes,8589934592);
  check("resources.threads",priorAPI.resources.threads,1);
  check("resources.stack",priorAPI.resources.stack_kib,262144);
  check("resources.fatal",priorAPI.resources.warnings_fatal,true);
  check("saved.failure.status",savedReceipt.status,"COMPILER_ERROR");
  check("saved.failure.returncode",savedReceipt.returncode,1);
  check("saved.failure.protections",savedReceipt.protected_inputs_unchanged,true);
  check("Root.failure.source.sha",rootFailure.source.sha256,expectedBefore.sha256);
  check("Root.failure.errors",rootFailure.observed.errors.length,37);
  check("Root.failure.invalid_fields",rootFailure.observed.errors.filter(x=>x.message.startsWith("invalid field")).length,4);
  check("Root.failure.change",rootFailure.observed.errors.filter(x=>x.message.startsWith("'change'")).length,2);
  check("Root.failure.decide",rootFailure.observed.errors.filter(x=>x.message.includes("'decide'")).length,31);
  check("Root.failure.no_object",rootFailure.observed.compiled_object,"ABSENT_FROM_THIS_EXECUTION");
  check("Root.failure.closed",rootFailure.closed,{original:1,observer:1,decoder:1,archive:0,permanently_closed:true});
  check("Root.failure.not_accepted",rootFailure.accepted,false);
  return {schema:"p196.third.explicit_private_recursion_repair1.static_source_checks.v1",
    scope:"New exact text delta and current source/API bindings only; no Lean or finite-predicate evaluation.",
    source:expectedAfter, before:expectedBefore, rows,
    successful:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,
    subject_calls:0,proof_calls:0,finite_predicate_calls:0,compiler_calls:0,
    original_requests:0,observer_calls:0,decoder_calls:0,archive_calls:0,ref_calls:0};
}
