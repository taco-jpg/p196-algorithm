function checkRemaining22Preparation(H, docs) {
  "use strict";
  const checks=[],equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const check=(name,pass,evidence)=>{checks.push({name,pass:!!pass,evidence});if(!pass)throw Error(name);};
  const input=docs.input.value,prior=docs.prior.value,api=docs.api.value;
  for(const [name,r] of Object.entries(docs)){
    if(r&&typeof r.text==="string"&&r.pin)
      check("pin."+name,equal(H.pin(r.text),r.pin),r.pin);
  }
  check("input.scope",input.source_phase===36&&input.terminal_phase===45&&input.roots.length===22&&input.context_table.length===66,null);
  check("prior.complete",prior.status==="COMPLETE"&&prior.nodes.length===312&&prior.witnesses.length===126,docs.prior.pin);
  check("roots.literal_order",equal(input.roots.map(r=>r.prefix),docs.summary.value.remaining_rows),docs.summary.pin);
  const oldNode=new Map(prior.nodes.map(n=>[n.id,n]));
  for(const r of input.roots){
    const n=oldNode.get(r.prior_node_id);
    check("root."+r.id+".original",n&&n.phase===36&&equal(n.prefix,r.prefix),{prior_node_id:r.prior_node_id});
    check("root."+r.id+".contexts",equal(n.context_ids,[21,22,23])&&r.context_ids.length===3,null);
    for(const id of r.context_ids){
      const c=input.context_table[id],oc=prior.context_table[c.prior_context_id];
      check("context."+id+".source",c.root===r.id&&c.prior_node_id===r.prior_node_id&&equal(c.original_phase27_context,oc),{seed:c.seed,code:c.code,old_context:c.prior_context_id});
      check("context."+id+".witness",equal(c.prior_witness,prior.witnesses[c.prior_witness_position])&&c.prior_witness.terminal_id===r.prior_node_id,null);
      check("context."+id+".exact_pair",equal([c.seed,c.code],[[0,4],[2,5],[4,5]][c.prior_context_id-21]),null);
    }
  }
  const terminalLine=docs.terminal.text.split("\n").find(s=>/^  \| 45 =>/.test(s));
  const domain=JSON.parse(terminalLine.slice(terminalLine.indexOf("=>")+2));
  check("domain45.exact",domain.length===97&&equal(domain,input.terminal45_domain),docs.terminal.pin);
  const leftFull=api.called.find(r=>r.name==="leftRows").full;
  check("leftRows.exact",equal(JSON.parse(leftFull.slice(leftFull.indexOf(":=")+2)),input.left_rows),null);
  const old=docs.oldEvaluator.text,current=docs.evaluator.text;
  const helpers=s=>s.slice(s.indexOf("  const div ="),s.indexOf("  // "));
  check("normalization_helpers.unchanged",helpers(old)===helpers(current),H.pin(helpers(current)));
  const edge=s=>s.slice(s.indexOf("  const partialEdgeParts ="),s.indexOf("  const depth="));
  check("partialEdgeB_helpers.unchanged",edge(old)===edge(current),H.pin(edge(current)));
  let forward=old;
  for(const op of docs.evaluatorInverse.value.operations)forward=forward.replace(op.old,op.new);
  check("evaluator.whole_forward",forward===current,null);
  let reverse=current;
  for(const op of docs.evaluatorInverse.value.operations.slice().reverse())reverse=reverse.replace(op.new,op.old);
  check("evaluator.whole_inverse",reverse===old,null);
  let runnerOld=docs.runner.text;
  for(const op of docs.runnerHashInverse.value.operations.slice().reverse())runnerOld=runnerOld.replace(op.new,op.old);
  check("runner.hash_overlay_inverse",runnerOld===docs.runnerDraft.text,null);
  for(const r of [...api.own,...api.called]){
    check("API."+r.qualified_name+".reconstruction",r.type+r.separator+r.body===r.full,null);
    check("API."+r.qualified_name+".full_pin",equal(H.pin(r.full),r.full_pin),r.full_pin);
    check("API."+r.qualified_name+".type_pin",equal(H.pin(r.type),r.type_pin),r.type_pin);
    check("API."+r.qualified_name+".body_pin",equal(H.pin(r.body),r.body_pin),r.body_pin);
  }
  check("API.counts",api.own.length===4&&api.called.length===19,null);
  check("own.prints",(docs.lean.text.match(/^#print axioms /gm)||[]).length===3,null);
  check("resource.node_bound",22*(2**10-1)===input.limits.max_nodes,null);
  check("resource.edge_bound",22*2*(2**9-1)===input.limits.max_bit_obligations,null);
  check("resource.witness_bound",66*2**9===input.limits.max_context_witnesses,null);
  const runner=docs.runner.text,call="returned=evaluate(JSON.parse(input.text),retain);";
  check("runner.one_call_site",runner.split(call).length===2,null);
  check("runner.release_before_call",runner.indexOf("ROOT_RELEASE_REQUIRED")<runner.indexOf(call),null);
  check("runner.latch_before_call",runner.indexOf('store("frontier_phase36_late_attempt",consumed)')<runner.indexOf(call),null);
  check("runner.durable_before_call",runner.indexOf('await publish("execution01/CONSUMED.json"')<runner.indexOf(call),null);
  check("runner.pin_bindings",[docs.input.pin,docs.evaluator.pin,docs.boundary.pin].every(p=>runner.includes(JSON.stringify(p))),null);
  check("runner.no_retry",runner.includes("retry_permitted:false")&&runner.includes("ATTEMPT_ALREADY_CONSUMED"),null);
  check("runner.retain_before_hash",runner.indexOf("HASH_PENDING_ORIGINAL_RETAINED")<runner.indexOf("resultPin=pinResult(originalText)"),null);
  check("partial.no_negative_adoption",current.includes(':"UNKNOWN_PARTIAL"')&&current.includes('status:complete?"COMPLETE":"PARTIAL_UNRESOLVED"'),null);
  new Function("return ("+current+");");
  new Function("return ("+runner+");");
  check("syntax.parse_only",true,{function_calls:0});
  return {schema:"p196-remaining22-through45-static-preflight-v1",status:"PASS",
    checks,check_count:checks.length,inputs:docs.input.pin,evaluator:docs.evaluator.pin,
    runner:docs.runner.pin,Lean:docs.lean.pin,API:docs.api.pin,
    actions:{new_query_calls:0,old_query_calls:0,guard_or_partial_edge_evaluations:0,
      compiler_calls:0,host_probes:0,original4238_attempt_access:0},
    qualification:"Static identity, complete source/API and copied context checks only. Independent source/control peer and root release remain required."};
}
