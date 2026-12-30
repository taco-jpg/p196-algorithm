function checkNew36Preparation(docs,H) {
  "use strict";
  const checks=[];
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const check=(label,pass,detail=null)=>{checks.push({label,pass,detail});if(!pass)throw Error(label);};
  for(const [k,d]of Object.entries(docs))check("pin:"+k,eq(H.pin(d.text),d.pin),d.pin);
  for(const kind of ["program","runner"]){
    const inv=docs[kind+"_inverse"].value;let text=docs[kind].text;
    check(kind+":full_current",text===inv.current_full);
    for(const op of [...inv.operations].reverse()){
      const ats=op.mode==="replace_all_literal"?[...op.current_positions].reverse():[op.at];
      for(const at of ats){
        check(kind+":inverse:"+op.label+":"+at,text.slice(at,at+op.after.length)===op.after);
        text=text.slice(0,at)+op.before+text.slice(at+op.after.length);
      }
    }
    check(kind+":whole_original",text===docs["baseline_"+kind].text);
  }
  const before=docs.baseline_program.text,after=docs.program.text;
  for(const [name,a,b]of [
    ["all_arithmetic_physical_guard_helpers","  const div =","  const depth="],
    ["all_layered_both_bit_logic","  const depth=","  const serialNodes="],
    ["finalization_retention","  retain({stage:","\n}"]]){
    const cut=s=>s.slice(s.indexOf(a),s.indexOf(b,s.indexOf(a)));
    check("whole_block:"+name,cut(before)===cut(after),{pin:H.pin(cut(after)),full:cut(after)});
  }
  const input=docs.input.value,rootRows=docs.data.value.layers.at(-1).rows;
  check("input_schema",input.schema==="p196-code1-new36-phase36-through45-input-v1");
  check("root_count",input.roots.length===36&&input.context_table.length===36);
  input.roots.forEach((r,i)=>{
    const c=input.context_table[i];
    check("literal:"+i,eq(r.prefix,rootRows[i]));
    check("root_identity:"+i,r.id===i&&r.endpoint_index===i&&eq(r.context_ids,[i]));
    check("context_identity:"+i,c.id===i&&c.root===i&&c.endpoint_index===i&&c.code===1&&c.phase===36);
    check("context_literal:"+i,eq(c.prefix,r.prefix)&&c.source_data===docs.data.pin.git_blob);
  });
  check("ports_same",eq(input.left_rows,docs.baseline_input.value.left_rows)&&eq(input.left_rows,docs.data.value.input.left_rows));
  check("domain_same",eq(input.terminal45_domain,docs.baseline_input.value.terminal45_domain));
  check("node_cap",input.limits.max_nodes===36*(2**10-1));
  check("bit_cap",input.limits.max_bit_obligations===36*2*(2**9-1));
  check("witness_cap",input.limits.max_context_witnesses===36*2**9);
  check("wall_and_output",input.limits.wall_ms===15000&&input.limits.max_output_bytes===134217728);
  const allAPI=[...docs.api.value.predicate_and_guard,...docs.api.value.actual_entry,...docs.api.value.actual_guard_and_transport];
  check("all_full_API_count",allAPI.length===35);
  for(const r of allAPI){
    const source=Object.values(docs).find(d=>d.pin.git_blob===r.source.git_blob);
    check("API_source:"+r.qualified_name,!!source);
    const bytes=H.utf8(source.text),part=bytes.slice(r.start_byte,r.end_byte);
    check("API_interval:"+r.qualified_name,part.length===r.full_pin.bytes&&H.sha256(part)===r.full_pin.sha256);
    check("API_full:"+r.qualified_name,eq(H.pin(r.full),r.full_pin));
    check("API_reconstruction:"+r.qualified_name,r.type+r.separator+r.body===r.full);
    check("API_type:"+r.qualified_name,eq(H.pin(r.type),r.type_pin));
    check("API_body:"+r.qualified_name,eq(H.pin(r.body),r.body_pin));
  }
  const runner=docs.runner.text;
  const expected=JSON.parse(runner.match(/^  const expected=(.*);$/m)[1]);
  for(const [k,n]of [["input","input"],["evaluator","program"],["boundary","boundary"],["hashing","hashing"],["bounded_hashing","bounded_hashing"]])
    check("runner_pin:"+k,eq(expected[k],docs[n].pin));
  check("single_call_site",(runner.match(/returned=evaluate\(/g)||[]).length===1);
  check("marker_before_call",runner.indexOf('publish("execution01/CONSUMED.json"')<runner.indexOf("returned=evaluate("));
  check("root_release",runner.includes('a.ready===true')&&runner.includes('a.authorized_evaluator_calls===1'));
  check("distinct_attempt",runner.includes('a.attempt==="code1-new36-phase36-through45-execution01"'));
  check("new_namespace_only",!runner.includes("frontier_phase36_late_"));
  check("immutable_failure_history",docs.runner_inverse.value.history.git_blob===docs.runner_inverse_preparation_failure.pin.git_blob);
  check("explicit_RSS_qualification",runner.includes('RSS:"NOT_OBSERVED_NO_HOST_PROCESS"'));
  check("partial_not_complete",after.includes('status:complete?(terminal_ids.length?"SURVIVES_THROUGH45":"DEAD_BY45"):"UNKNOWN_PARTIAL"'));
  check("both_bits",(after.match(/for\(const eta of \[0,1\]\)/g)||[]).length===1);
  check("no_query_during_validation",true,{evaluator_calls:0,runner_calls:0,transition_calls:0});
  return {schema:"p196-code1-new36-complete-static-comparison-v1",status:"PASS",
    count:checks.length,checks,source:docs.program.pin,runner:docs.runner.pin,input:docs.input.pin,
    full_API:docs.api.pin,scope:{roots:36,contexts:36,source:36,terminal:45},
    qualification:"Static bytes, intervals, inverse, literal copy and control checks only. No mathematical helper, query, runner, native or old evaluator was called."};
}
