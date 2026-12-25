function validateSourcePacket(files, manifest, registry, bindings, acceptedCore, priorReview, sha256, utf8) {
  const results=[];
  function check(name,ok){results.push({name,passed:!!ok});if(!ok)throw Error(name);}
  const by=new Map(files.map(f=>[f.path,f])),accepted=new Map(acceptedCore.pairs.map(r=>[r.module,r]));
  check("all18 unique files",by.size===18&&files.length===18);
  for(const f of files){check("SHA "+f.path,sha256(f.text)===f.sha256);check("UTF8 "+f.path,utf8(f.text).length===f.bytes);}
  check("source-only2/5",manifest.module_count===2&&manifest.endpoint_count===5&&manifest.outside_frozen_completion30===true);
  const endpoints=[];
  for(const row of manifest.modules){
    const f=by.get(row.source_path);
    check("selected source "+row.module,f.sha256===row.source_sha256&&f.bytes===row.bytes);
    check("imports "+row.module,JSON.stringify([...f.text.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]))===JSON.stringify(row.imports));
    check("explicit options "+row.module,f.text.includes("set_option autoImplicit false")&&f.text.includes("set_option Elab.async false"));
    check("no placeholder/unsafe proof commands "+row.module,!/(^|\n)\s*(axiom |unsafe |sorry\b|admit\b|#eval\b|run_tac\b)/m.test(f.text)&&!(/\b(?:native_decide|by_contra|conv_lhs)\b/.test(f.text)));
    for(const ep of row.endpoints){const short=ep.split(".").pop();check("endpoint "+ep,f.text.includes("theorem "+short+"\n")&&f.text.includes("#print axioms "+short));endpoints.push(ep);}
  }
  check("registry exactly5",Object.keys(registry).length===5&&endpoints.every(e=>JSON.stringify(registry[e])===JSON.stringify(["propext","Classical.choice","Quot.sound"])));
  for(const dep of bindings){
    const f=by.get(dep.file);check("dependency source "+dep.module,f.sha256===dep.source_sha256);
    if(dep.status.startsWith("ACCEPTED439"))check("accepted tuple "+dep.module,JSON.stringify({module:dep.module,source_sha256:dep.source_sha256,object_sha256:dep.object_sha256,imports:dep.imports})===JSON.stringify({module:accepted.get(dep.module)?.module,source_sha256:accepted.get(dep.module)?.source_sha256,object_sha256:accepted.get(dep.module)?.object_sha256,imports:accepted.get(dep.module)?.imports}));
    else check("pending prerequisite remains pending "+dep.module,!accepted.has(dep.module)&&dep.review_sha256==="5ba307166a53ef51e0d2f5ec2b2f5c3c205f2005da560812d8de72f2e405c8eb");
  }
  check("adopted full review unchanged",sha256(by.get("adopted_penultimate_review.json").text)==="5ba307166a53ef51e0d2f5ec2b2f5c3c205f2005da560812d8de72f2e405c8eb");
  const raw=by.get("RootEightPhaseThirtyFourInterior.lean").text,old=by.get("history/raw_initial_unexecuted.lean.txt").text;
  check("unexecuted raw simplifier delta reversible",raw.replace("List.nil_append,List.cons_append,digits","List.nil_append,digits").replace("List.nil_append,List.cons_append,exitCarry","List.nil_append,exitCarry")===old);
  check("no own failure invented",JSON.parse(by.get("history/raw_simp_delta.json").text).own_compile_failure===false);
  check("correct physical Accounting namespace",by.get("RootEightPhaseThirtyFiveTerminal.lean").text.includes("open N76UniformCapAccounting UniformCapLeftTailDomains"));
  return {schema:"p196-phase33-thirty-five-terminal-independent-data-checks/v1",status:"PASS_CLOUD_SOURCE_BINDINGS_AND_API_SHAPES",checks:results.length,assertions:results,python_or_lean_executed:false,compiler_calls:0,checker_calls:0,numeric_queries:0,intake_calls:0,object_reads:0};
}
