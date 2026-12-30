function checkResidual87Preparation(c,H) {
  "use strict";
  const checks=[],add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
  const same=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
  const api=JSON.parse(c.api.text),input=JSON.parse(c.input.text),boundary=JSON.parse(c.boundary.text);
  for(const [name,d]of Object.entries(c.documents))add("pin:"+name,same(H.pin(d.text),d.pin));
  for(const [name,oldDoc,nowDoc,invDoc]of [
    ["program",c.old_program,c.program,c.program_inverse],
    ["runner",c.old_runner,c.runner,c.runner_inverse]]) {
    const inv=JSON.parse(invDoc.text);let f=oldDoc.text,r=nowDoc.text;
    for(const e of inv.operations){add(name+":forward_region:"+checks.length,f.split(e.before).length-1===(e.occurrences??1));f=f.split(e.before).join(e.after);}
    for(const e of inv.operations.slice().reverse()){add(name+":inverse_region:"+checks.length,r.split(e.after).length-1===(e.occurrences??1));r=r.split(e.after).join(e.before);}
    add(name+":whole_forward",f===nowDoc.text);add(name+":whole_inverse",r===oldDoc.text);
  }
  const interval=(s,a,b)=>{const p=s.indexOf(a),q=s.indexOf(b,p+a.length);if(p<0||q<0)throw Error("BLOCK_BOUNDARY");return s.slice(p,q);};
  const old=c.old_program.text,now=c.program.text,runner=c.runner.text;
  add("physical_ports_unchanged",interval(old,"  const div =","  // This is")===interval(now,"  const div =","  // Full existing"));
  add("full_partial_edge_unchanged",interval(old,"  const partialEdgeParts =","  const depth=")===interval(now,"  const partialEdgeParts =","  const depth="));
  add("depth_key_unchanged",interval(old,"  const depth=","  const nodes=")===interval(now,"  const depth=","  const nodes="));
  add("finalization_unchanged",old.slice(old.indexOf('  retain({stage:"PRE_SERIALIZATION"'))===now.slice(now.indexOf('  retain({stage:"PRE_SERIALIZATION"')));
  add("old53_stub_removed",!now.includes("const pair53_ok=t!==53;"));
  add("same_trimmed_pair53",now.includes("const pair53=[getD(base,1),getD(base,2)];")&&now.includes("const pair53_ok=t!==53 || input.pair53_domain.some(r=>equal(r,pair53));"));
  add("phase_specific_domain",now.includes("input.terminal_domains[t].some(r=>equal(r,base.slice(0,profile_width)))"));
  add("new_phase_range",now.includes("for(let s=45;s<53;s++)")&&now.includes('ck(46<=t && t<=53,"GUARD_OUTSIDE_FROZEN_PHASES")'));
  add("both_bits",now.includes("for(const eta of [0,1])")&&now.includes('edges.length===2*nodes.filter(n=>n.phase<53).length,"BOTH_BITS_COMPLETE"'));
  add("partial_unknown",now.includes(':"UNKNOWN_PARTIAL"')&&now.includes('complete?"COMPLETE":"PARTIAL_UNRESOLVED"'));
  add("guard_conjunction",now.includes("value:(restriction&&profile_ok)&&pair53_ok"));
  add("marker_before_call",runner.indexOf('const consumedPin=await publish("execution01/CONSUMED.json"')<runner.indexOf('const evaluate=Function(source.text'));
  add("single_call_site",(runner.match(/returned=evaluate\(/g)||[]).length===1);
  add("exclusive_attempt",runner.includes('"ATTEMPT_ALREADY_CONSUMED"')&&c.attempt_present===false);
  add("inert_activation",JSON.parse(c.activation_template.text).ready===false&&c.activation_present===false);
  add("strict_release",runner.includes("a.ready===true")&&runner.includes("a.authorized_evaluator_calls===1")&&runner.includes("a.old_query_calls===0"));
  add("finalization_adoption",runner.includes("returned.finalization_failure===null")&&runner.includes("observedMs<=15000")&&runner.includes("resultPin.bytes<=134217728"));
  add("failure_retention",runner.includes('status:"HASH_PENDING_ORIGINAL_RETAINED"')&&runner.includes('"ORIGINAL_RETAINED_CONTROL_FAILURE"')&&runner.includes("retry_permitted:false"));
  for(const r of api.own.concat(api.called)){
    const d=c.reference_by_pin[r.source.git_blob],n=r.qualified_name,at=d?d.text.indexOf(r.full):-1;
    add("API:source:"+n,!!d&&same(H.pin(d.text),r.source));
    add("API:reconstruct:"+n,r.type+r.separator+r.body===r.full);
    for(const f of ["full","type","body"])add("API:"+f+"_pin:"+n,same(H.pin(r[f]),r[f+"_pin"]));
    add("API:interval:"+n,at>=0&&H.utf8(d.text.slice(0,at)).length===r.start_byte&&H.utf8(d.text.slice(0,at)+r.full).length===r.end_byte);
  }
  add("API_counts",api.own.length===3&&api.called.length===35&&api.source_map.length===18);
  add("physical_shorter_module",api.called.filter(r=>r.source.git_blob==="7dfcda0b81c99572f343cf1578e2a3a2abf4e2f5").every(r=>r.module==="P196.W20ScalarT240.Terminal22Selected16ShorterGuardSupport"));
  const saved=JSON.parse(c.lookup.text),rows=saved.records.filter(r=>r.covered===false);
  add("saved87_roots",input.roots.length===87&&input.roots.every((r,i)=>r.query_index===rows[i].query_index&&JSON.stringify(r.prefix)===JSON.stringify(rows[i].row)));
  add("same87_contexts",input.context_table.length===87&&input.context_table.every((r,i)=>r.root===i&&r.query_index===input.roots[i].query_index&&r.code===1&&r.phase===45&&JSON.stringify(r.prefix)===JSON.stringify(input.roots[i].prefix)));
  add("domain_counts",JSON.stringify(Object.values(input.terminal_domains).map(r=>r.length))==="[97,58,22,31,8,8,7,7,2]");
  add("pair53_count",input.pair53_domain.length===10);
  add("boundary_pins",same(boundary.input,c.input.pin)&&same(boundary.evaluator,c.program.pin)&&same(boundary.complete_api,c.api.pin));
  add("limits_exact",JSON.stringify(input.limits)===JSON.stringify(boundary.limits));
  add("binary_bounds",input.limits.max_nodes===87*511&&input.limits.max_bit_obligations===87*510&&input.limits.max_context_witnesses===87*256);
  for(const [n,d]of [["program",c.program],["runner",c.runner],["input_builder",c.input_builder]]){
    try{Function(d.text);add("V8_SYNTAX_ONLY:"+n,true);}catch(e){add("V8_SYNTAX_ONLY:"+n,false,String(e));}
  }
  return {schema:"p196-residual87-source-api-static-comparison-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAIL_SOURCE_ONLY",counts:{checks:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},checks,invocations:{query:0,runner:0,input_builder_replay:0,transition:0,guard:0,provider_membership:0,finite_proof:0,Lean:0,host:0},syntax_qualification:"V8 Function constructors parse text only; no subject evaluator or returned function is called."};
}
