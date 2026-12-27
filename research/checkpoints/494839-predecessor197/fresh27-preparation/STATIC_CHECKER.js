function checkFreshResidual27Preparation(bundle) {
  const checks=[];
  const ck=(name,ok,detail=null)=>{checks.push({name,ok:!!ok,detail});if(!ok)throw Error(name);};
  const {program,baseline,inverse,input,originalResult,api,sources,boundary,driver,overlap}=bundle;
  let old=program;
  for(const op of inverse.operations.slice().reverse()){
    ck("inverse.count."+op.label,old.split(op.after).length-1===op.occurrences);
    old=old.split(op.after).join(op.before);
  }
  ck("whole.program.inverse",old===baseline);
  const start=baseline.indexOf("  const div ="),end=baseline.indexOf("  // This is the complete");
  const exactMath=baseline.slice(start,end);
  ck("exact.full.math.block",program.includes(exactMath));
  const edgeStart=baseline.indexOf("  const partialEdgeParts"),edgeEnd=baseline.indexOf("  const depth=",edgeStart);
  ck("exact.full.partialEdge.block",program.includes(baseline.slice(edgeStart,edgeEnd)));
  ck("only.nine.sources",program.includes("for(let s=27;s<36;s++){"));
  ck("guard.fixed.range",program.includes('ck(28<=t && t<=36,"GUARD_OUTSIDE_FROZEN_PHASES")'));
  ck("guard.no45.stub",!program.includes("terminal45_domain"));
  ck("guard.full.specialization",program.includes("value:head_ok&&fifth36_ok"));
  ck("inlets.both",program.includes("for(const eta of [0,1])"));
  ck("actual.raw.drop",program.includes("const raw=partialRaw(s,node.prefix,eta),dst=raw.slice(advance(s));"));
  ck("retained.physical.and.guard",program.includes("const carried=physical.value&&guard.value?before:[];"));
  ck("exact.depth.schedule",JSON.stringify(input.natural_depths)==="[12,12,11,11,11,11,10,10,10,10]");
  ck("exact.roots.saved.layer",JSON.stringify(input.roots.map(r=>r.prefix))===
    JSON.stringify(originalResult.layers.find(r=>r.phase===27).rows));
  ck("two.contexts",input.context_table.length===2 && input.roots.length===2);
  ck("context.no.code.choice",input.context_table.every(c=>c.code===null&&c.code_constraint==="code.val/2=1"));
  ck("limits",input.limits.wall_ms===15000&&input.limits.max_nodes===2046&&
    input.limits.max_bit_obligations===2044&&input.limits.max_context_witnesses===1024&&
    input.limits.max_output_bytes===8388608);
  ck("bound.nodes",2*(2**10-1)===2046);
  ck("bound.pairs",2*2*(2**9-1)===2044);
  ck("bound.witnesses",2*2**9===1024);
  ck("retention.pre",program.includes('retain({stage:"PRE_SERIALIZATION",result,text:null})'));
  ck("retention.serial",program.includes('retain({stage:"SERIALIZED_CANDIDATE",result,text})'));
  ck("retention.final_limit",program.includes('ck(text.length<=limits.max_output_bytes,"OUTPUT_LIMIT");\n    checkTime();'));
  ck("no.partial.promotion",program.includes("adoptable:complete && finalFailure===null"));
  ck("partial.status",program.includes('"UNKNOWN_PARTIAL"'));
  ck("no.provider.lookup",!/(?:\.visited|\.memo|providerContains|priorDead)/.test(program));
  ck("driver.exact.single.call",(driver.match(/const outcome=evaluator\(/g)||[]).length===1);
  ck("driver.no.retry.loop",!/(?:while\s*\(|for\s*\(.*retry)/.test(driver));
  ck("driver.parent.release",driver.includes('release.status==="PARENT_RELEASED_SINGLE_FIXED_EVALUATION"'));
  ck("driver.consumed",driver.includes('consumed.status==="CONSUMED_BEFORE_INVOCATION"'));
  ck("driver.remote.readbacks",driver.includes("bundle.activation_remote_full_readback===true")&&driver.includes("bundle.consumed_remote_full_readback===true"));
  ck("driver.driver.pin",driver.includes('"DRIVER_IDENTITY"')&&driver.includes('"RELEASE_DRIVER"'));
  ck("boundary.inert",boundary.status==="INERT_PARENT_SOURCE_CONTROL_REVIEW_AND_RELEASE_REQUIRED");
  ck("old.scope.separated",overlap.coordinate_check&&overlap.old_value===9&&overlap.new_value===7);
  ck("old4238.input.only",overlap.input_one_phase27_keys.length===0&&
    overlap.old4238_attempt==="CONSUMED_OUTCOME_UNOBSERVED_UNTOUCHED");
  const actual=sources.find(s=>s.module.endsWith("FreshResidual27Through36Consumer")).text;
  ck("actual.explicit.certificate",actual.includes("(cert : Certificate)"));
  ck("actual.no.instance",!/^def\s+\w+\s*:\s*Certificate/m.test(actual));
  ck("actual.nine.steps",(actual.match(/exact caps_forest_forward_mem/g)||[]).length===9);
  for(let s=27;s<36;s++){
    ck("actual.step."+s,actual.includes("cert.steps "+s+" (by decide) (by decide)"));
    ck("actual.guard."+(s+1),actual.includes("guards "+(s+1)+" (by decide) (by decide)"));
  }
  ck("actual.actual.code.preserved",actual.includes("code hcode hremaining hsrc"));
  ck("actual.empty.is.premise",actual.includes("(hempty : forestMembers (cert.forest 36)=[])"));
  ck("actual.parent.physical.import",actual.includes("import P196.W20ScalarT240.Terminal22Selected16FreshResidual27Actual"));
  for(const s of sources.filter(s=>s.role==="new")){
    for(const imp of s.imports)ck("new.import.resolved."+s.module+"."+imp,sources.some(r=>r.module===imp));
  }
  ck("api.own.count",api.own.length===7);
  ck("api.called.count",api.called.length===51);
  ck("no.native.tokens",!(/\bsorry\b|\badmit\b|native_decide|run_tac|unsafe/.test(actual)));
  return {schema:"p196-fresh27-static-preparation-comparison-v1",status:"STATIC_PASS",
    checks,counts:{checks:checks.length,pass:checks.filter(x=>x.ok).length},
    evaluation:{program_calls:0,transition_calls:0,native_calls:0,old4238_attempt_reads:0}};
}
