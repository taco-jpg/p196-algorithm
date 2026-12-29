function verify229TransportPublicationCorrection(beforeFiles, afterFiles, jsonDeltas, builder, H) {
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 const changes=Object.keys(beforeFiles).filter(k=>beforeFiles[k]!==afterFiles[k]);
 check("only six expected dependent bodies change",eq(changes.slice().sort(),["ACTIVATION.TEMPLATE.json","EXECUTED_BASELINE228.json","INPUT_BINDINGS.json","ACTIVATION_REQUIREMENTS.json","EXACT_CONTROLLER_DELTA.json","BUILD229_METADATA.js"].sort()));
 check("all other97 exact frozen bodies retained",Object.keys(beforeFiles).filter(k=>!changes.includes(k)).length===97&&Object.keys(beforeFiles).filter(k=>!changes.includes(k)).every(k=>beforeFiles[k]===afterFiles[k]));
 for(const d of jsonDeltas){
  const before=JSON.parse(beforeFiles[d.path]),after=JSON.parse(afterFiles[d.path]);let f=JSON.parse(beforeFiles[d.path]),r=JSON.parse(afterFiles[d.path]);
  for(const o of d.scalar_replacements){
   let x=f;for(const k of o.path.slice(0,-1))x=x[k];check(d.path+" exact scalar before "+o.path.join("."),eq(x[o.path.at(-1)],o.before));x[o.path.at(-1)]=o.after;
  }
  for(const o of [...d.scalar_replacements].reverse()){
   let x=r;for(const k of o.path.slice(0,-1))x=x[k];if(!eq(x[o.path.at(-1)],o.after))throw Error("Inverse scalar preimage");x[o.path.at(-1)]=o.before;
  }
  check(d.path+" complete narrow forward",JSON.stringify(f,null,2)+"\n"===afterFiles[d.path]);
  check(d.path+" complete narrow inverse",JSON.stringify(r,null,2)+"\n"===beforeFiles[d.path]);
 }
 check("builder exactly one provenance constant",beforeFiles[builder.path].split(builder.before).length-1===1&&afterFiles[builder.path].split(builder.after).length-1===1&&beforeFiles[builder.path].replace(builder.before,builder.after)===afterFiles[builder.path]&&afterFiles[builder.path].replace(builder.after,builder.before)===beforeFiles[builder.path]);
 const expected="b4c01d10969fdb29dc44b62874eb674b1fdd73a7",b=JSON.parse(afterFiles["EXECUTED_BASELINE228.json"]),a=JSON.parse(afterFiles["ACTIVATION.TEMPLATE.json"]),i=JSON.parse(afterFiles["INPUT_BINDINGS.json"]),r=JSON.parse(afterFiles["ACTIVATION_REQUIREMENTS.json"]);
 check("baseline actual transport publication",b.transport_publication===expected);
 check("template actual transport publication",a.executed_current_baseline228.transport_publication===expected);
 check("input actual transport publication",i.reused_control_baseline.transport_publication===expected);
 check("requirements actual transport publication",r.executed_baseline.transport_publication===expected);
 check("dependent input baseline pin",eq(i.pins.executed228_baseline,H.fingerprint(afterFiles["EXECUTED_BASELINE228.json"])));
 check("dependent input activation template pin",eq(i.pins.activation_template,H.fingerprint(afterFiles["ACTIVATION.TEMPLATE.json"])));
 check("runner workflow source audit providers byte-exact",["HOSTED_RUNNER.py","HOSTED_WORKFLOW.yml.txt","CLOSED_ACCEPTED_OBJECT_MANIFEST.json","ACCEPTED_OBJECT_IDENTITIES_52.json","SOURCE_IMPORT_CLOSURE.json","source/OneEightLow111MatchedEightSecondSuccessor.lean.txt","source/OneEightLow111MatchedEightSecondSuccessorAudit.lean.txt"].every(k=>beforeFiles[k]===afterFiles[k]));
 check("old controller operations remain exact",eq(JSON.parse(beforeFiles["EXACT_CONTROLLER_DELTA.json"]).runner_operations,JSON.parse(afterFiles["EXACT_CONTROLLER_DELTA.json"]).runner_operations)&&eq(JSON.parse(beforeFiles["EXACT_CONTROLLER_DELTA.json"]).workflow_operations,JSON.parse(afterFiles["EXACT_CONTROLLER_DELTA.json"]).workflow_operations));
 check("historical failure and peer references untouched",["failure_bootstrap429/ROOT_BOOTSTRAP_FAILURE.json","failure_bootstrap429/ACTUAL_JOB.log","reference/transport02/INDEPENDENT_CURRENT_CONTROL_REVIEW.json","reference/transport02/TRANSPORT02_DELTA.json","history/FROZEN229_DRAFT_CARRIER.json"].every(k=>beforeFiles[k]===afterFiles[k]));
 check("fresh authority and operative accounting remain unset",a.enabled===false&&a.task===null&&a.activation_id===null&&a.current_control_review_pin===null&&a.prior_accounting.all_column50_known_lower_bound_seconds===null&&Object.values(i.authority).every(x=>x===null));
 return {schema:"p196-sole229-transport-publication-focused-checks-v1",status:"PASS_NARROW_AUTHOR_METADATA_CORRECTION",checks,total:checks.length,passed:checks.filter(x=>x.pass).length,old236_or158_suites_rerun:0,native_execution:0};
}