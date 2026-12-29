function build226Controls(baseline, target, scope, fingerprint) {
  const groups = {runner:[], workflow:[]};
  function change(text, part, label, before, after, expected) {
    if (before === after || before.length === 0) throw new Error("Empty delta: "+label);
    const count=text.split(before).length-1;
    if (count!==expected) throw new Error("Unexpected occurrence count: "+label+"="+count);
    const offsets=[]; let at=0;
    while ((at=text.indexOf(before,at))>=0) { offsets.push(at); at+=before.length; }
    const next=text.split(before).join(after);
    groups[part].push({label,occurrences:count,before,after,offsets_before:offsets,
      whole_before:fingerprint(text),whole_after:fingerprint(next)});
    return next;
  }
  function py(value, depth=0) {
    if (value === null) return "None";
    if (value === true) return "True";
    if (value === false) return "False";
    if (typeof value==="string" || typeof value==="number") return JSON.stringify(value);
    const pad="  ".repeat(depth), inner="  ".repeat(depth+1);
    if (Array.isArray(value)) return value.length?"[\n"+value.map(x=>inner+py(x,depth+1)).join(",\n")+"\n"+pad+"]":"[]";
    return Object.keys(value).length?"{\n"+Object.entries(value).map(([k,v])=>inner+JSON.stringify(k)+": "+py(v,depth+1)).join(",\n")+"\n"+pad+"}":"{}";
  }
  let runner=baseline["HOSTED_RUNNER.py"];
  runner=change(runner,"runner","scope_docstring",
    '"""Sole generic221 core using33 original providers plus Root-admitted208; no provider replay, repository build, ref write, or credential use."""',
    '"""Sole generic226 SixElevenFutureSupport using only the exact original Foundation object; no provider replay, repository build, ref write, or credential use."""',1);
  runner=change(runner,"runner","packet_root",
    'PACKET = "research/checkpoints/fifteen-six-reduction-core-hosted221"',
    'PACKET = "'+scope.root+'"',1);
  const oldSelected=runner.slice(runner.indexOf("SELECTED_PROVIDERS = "),runner.indexOf("TARGETS = "));
  runner=change(runner,"runner","minimal_provider_selection",oldSelected,
    'SELECTED_PROVIDERS = '+py(["P196.Foundations.LychrelDigitSums"])+'\n',1);
  const oldTargets=runner.slice(runner.indexOf("TARGETS = "),runner.indexOf("STANDARD_PINS = "));
  runner=change(runner,"runner","sole_target_and_complete_query_contract",oldTargets,
    "TARGETS = "+py([target])+"\n",1);
  runner=change(runner,"runner","selected_count",
    "len(SELECTED_PROVIDERS) == 34 and len(set(SELECTED_PROVIDERS)) == 34",
    "len(SELECTED_PROVIDERS) == 1 and len(set(SELECTED_PROVIDERS)) == 1",1);
  runner=change(runner,"runner","carrier_count",
    'len(carriers) == 34 and len({row["module"] for row in carriers}) == 34',
    'len(carriers) == 1 and len({row["module"] for row in carriers}) == 1',1);
  runner=change(runner,"runner","restored_count",
    'len(self.provider_paths) == 34','len(self.provider_paths) == 1',1);
  runner=change(runner,"runner","final_restoration_count",
    'len(self.report["restored_accepted_objects"]) == 34',
    'len(self.report["restored_accepted_objects"]) == 1',1);
  runner=change(runner,"runner","authority_provider_count",
    '"mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": 34',
    '"mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": 1',1);
  runner=change(runner,"runner","result_schema",
    '"p196-fifteen-six-reduction-core-hosted-native-result-v1"',JSON.stringify(scope.schema),1);
  runner=change(runner,"runner","success_status",
    '"PASS_FIFTEEN_SIX_REDUCTION_CORE"',JSON.stringify(scope.pass_status),1);
  runner=change(runner,"runner","authority_status",
    '"ROOT_APPROVED_FIFTEEN_SIX_REDUCTION_CORE_ACCEPTED_OBJECTS_ONLY"',JSON.stringify(scope.authority_status),1);
  let workflow=baseline["HOSTED_WORKFLOW.yml.txt"];
  workflow=change(workflow,"workflow","workflow_name",
    "name: P196 sole fifteen-six reduction core with admitted parent reuse",
    "name: P196 sole six-eleven future support core with original Foundation reuse",1);
  const slugCount=workflow.split("fifteen-six-reduction").length-1;
  workflow=change(workflow,"workflow","isolated_scope_paths",
    "fifteen-six-reduction","six-eleven-future-support",slugCount);
  workflow=change(workflow,"workflow","working_scope226",
    "six-eleven-future-support-core-hosted221","six-eleven-future-support-core-hosted226",2);
  workflow=change(workflow,"workflow","workflow_step_name",
    "Verify the exact activated runner and the sole fifteen-six core",
    "Verify the exact activated runner and the sole six-eleven support core",1);
  workflow=change(workflow,"workflow","current_runner_pin",
    fingerprint(baseline["HOSTED_RUNNER.py"]).sha256,fingerprint(runner).sha256,2);
  function reverse(text, records) {
    for (const group of [...records].reverse()) {
      if(text.split(group.after).length-1!==group.occurrences) throw new Error("Non-exact inverse "+group.label);
      text=text.split(group.after).join(group.before);
    }
    return text;
  }
  if(reverse(runner,groups.runner)!==baseline["HOSTED_RUNNER.py"]||
     reverse(workflow,groups.workflow)!==baseline["HOSTED_WORKFLOW.yml.txt"])
    throw new Error("Whole baseline inverse failed");
  return {runner,workflow,groups,runner_pin:fingerprint(runner),workflow_pin:fingerprint(workflow),
    baseline_runner:fingerprint(baseline["HOSTED_RUNNER.py"]),
    baseline_workflow:fingerprint(baseline["HOSTED_WORKFLOW.yml.txt"]),
    complete_inverses_pass:true};
}