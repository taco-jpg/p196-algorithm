function checkStagedNativeInputs(input, hashText) {
  const checks=[];
  const check=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const R=input.records;
  check("this is input staging, not a native candidate",input.status==="STAGED_INPUTS_ONLY_NO_CURRENT_CORE");
  check("actual current outcome and future base remain unset",input.current_native.acceptance===null&&input.future_base===null&&input.future_accepted_count===null);
  check("no activation or production operation",Object.values(input.operations).every(x=>x===0));
  check("baseline exact frozen source core",input.baseline.core==="86d5a95bac1b5ca1f0f87df55ad2e5c14c12b885"&&input.baseline.final==="ee2a452e69449b1f39aaa65cf1063e159b0ae76d");
  for(const [key,r] of Object.entries(R)) {
    const h=hashText(r.content);
    check("full text pin "+key,equal(h,r.pin)&&(!r.reported_git||r.reported_git===h.git_blob));
  }
  const scope=JSON.parse(R["scope.json"].content),project=JSON.parse(R["PROJECT_CLOSURE.json"].content),contract=JSON.parse(R["CONTROL_REVIEW_CONTRACT.json"].content);
  const lineage=JSON.parse(R["NATIVE_ATTEMPT_LINEAGE.json"].content),peer=JSON.parse(R.baseline_peer.content),root=JSON.parse(R.baseline_root.content),ancestry=JSON.parse(R.baseline_ancestry.content);
  check("baseline scope is FIVE full9 with old6",scope.new_module_count===5&&scope.new_endpoint_count===9&&scope.new_native_stages===15&&scope.old_module_count===6);
  check("confirmed prior exclusions remain 34 without future prediction",lineage.known_accepted_targets_excluded.length===34&&new Set(lineage.known_accepted_targets_excluded).size===34);
  check("baseline old import topology retained",project.old_modules.length===6&&input.original_member_subtree==="62b1b5611cee8407d8cb129424e0f6cb4cfefdfc");
  for(const [name,r] of [["independent",peer],["root",root]]) {
    check("actual baseline "+name+" schema and status",r.schema===contract.required_schema&&r.status===contract.required_status&&r.checks_failed===0&&r.blockers.length===0);
    check("actual baseline "+name+" core",r.reviewed_commit===input.baseline.core&&r.source_snapshot===input.baseline.core);
    for(const [role,p] of Object.entries(contract.roles)) {
      const a=r[role];
      check("actual baseline "+name+" role "+role,a.bytes===p.bytes&&a.sha256===p.sha256&&(a.git_blob||a.git_blob_sha1)===p.git_blob);
    }
  }
  check("measured ancestry repair is separate",ancestry.schema==="p196-native-report-ancestry-repair-independent-review-v1"&&ancestry.status==="ANCESTRY_AND_FROZEN_BYTES_PASS_NATIVE_PENDING"&&ancestry.checks_failed===0&&ancestry.blockers.length===0);
  check("current running candidate is actual ancestry successor",ancestry.candidate===input.current_native.head&&ancestry.unchanged_required_source_core===input.baseline.core);
  const APIs=[];
  for(const [key,n] of [["ten",13],["nine",9]]) {
    const s=R[key+"_source"],a=R[key+"_audit"],p=JSON.parse(R[key+"_peer"].content);
    check("genuine current source review "+key,p.schema==="p196-independent-source-api-review-v1"&&p.status==="SOURCE_API_PASS_NATIVE_PENDING"&&p.checks_failed===0&&p.blockers.length===0&&p.native_acceptance===false);
    check("both exact source origins "+key,p.reviewed_commit===s.commit&&p.source.commit===s.commit&&p.audit.commit===a.commit);
    for(const [role,r] of [["source",s],["audit",a]]) {
      const q=p[role];
      check("current peer "+key+" "+role+" path and pin",q.path===r.path&&q.bytes===r.pin.bytes&&q.sha256===r.pin.sha256&&(q.git_blob_sha1||q.git_blob)===r.pin.git_blob);
    }
    const imports=[...s.content.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
    check("Foundation only "+key,equal(imports,["P196.Foundations.LychrelDigitSums"])&&equal(imports,p.imports||p.direct_imports));
    check("audit exact sole module import "+key,equal([...a.content.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[p.module]));
    const pubs=[...s.content.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],ex=[...a.content.matchAll(/^example\b/gm)];
    check("full1 source and audit "+key,pubs.length===1&&ex.length===1&&p.endpoints.length===1);
    const pub=pubs[0],example=ex[0],fqn=p.module+"."+pub[1];
    const raw=s.content.slice(pub.index+pub[0].length,s.content.indexOf(":=",pub.index+pub[0].length));
    const rawAudit=a.content.slice(example.index+example[0].length,a.content.indexOf(":=",example.index+example[0].length));
    check("complete raw source/audit type "+key,raw===rawAudit);
    check("complete type matches genuine maps "+key,raw.trim()===p.full_public_types[fqn]&&rawAudit.trim()===p.full_expanded_types[fqn]&&p.full_expanded_audit_matches_public_type_byte_for_byte===true);
    const groups=[];let depth=0,start=-1;
    for(let i=0;i<raw.length;i++){
      if(raw[i]===":"&&depth===0)break;
      if(raw[i]==="("){if(depth===0)start=i;depth++;}
      else if(raw[i]===")"){depth--;if(depth===0)groups.push(raw.slice(start+1,i));}
    }
    const names=groups.flatMap(g=>g.slice(0,g.indexOf(":")).trim().split(/\s+/));
    check("literal caller count "+key,names.length===n,{names,expected:n});
    check("full axiom output "+key,equal([...a.content.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),p.endpoints)&&equal([...s.content.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1].includes(".")?m[1]:p.module+"."+m[1]),p.endpoints));
    check("no proof escape "+key,!/\b(?:sorry|admit|native_decide|run_tac)\b/.test(s.content)&&!/^\s*(?:axiom|unsafe|opaque)\b/m.test(s.content));
    APIs.push({key,module:p.module,endpoint:fqn,raw_type:raw,expanded_type:rawAudit,caller_names:names,source:s.pin,audit:a.pin,review:R[key+"_peer"].pin});
  }
  const old=input.original_builder,current=input.two_builder_draft;
  let forward=old;
  for(const [i,f] of input.adaptation_frames.entries()) {
    const count=forward.split(f.before).length-1,expected=f.mode==="all"?f.occurrences:1;
    check("complete preparer forward frame "+i,count===expected);
    forward=f.mode==="all"?forward.split(f.before).join(f.after):forward.replace(f.before,f.after);
  }
  check("whole preparer forward exact",forward===current);
  let inverse=current;
  for(const [i,f] of input.adaptation_frames.slice().reverse().entries()) {
    const count=inverse.split(f.after).length-1,expected=f.mode==="all"?f.occurrences:1;
    check("complete preparer inverse frame "+i,count===expected);
    inverse=f.mode==="all"?inverse.split(f.after).join(f.before):inverse.replace(f.after,f.before);
  }
  check("whole preparer inverse exact",inverse===old);
  const controller=R["prepare_affine_nine_consumers_gate.py"].content;
  check("closed topological guard already present",controller.includes('assert set(deps)<=seen')&&controller.includes('seen.add(node["module"])'));
  check("prior new module must complete expanded audit",controller.includes('assert module in self.accepted, "new import has not completed its own expanded audit"')&&controller.includes('result[module]=self.produced[module]'));
  check("pending third is not yet a supplied source",input.reserved_consumer.source_pair===null&&input.reserved_consumer.genuine_source_review===null&&input.reserved_consumer.status==="RESERVED_PENDING_ACTUAL_PAIR_AND_GENUINE_REVIEW");
  check("source-review finals will be direct candidate ancestors",input.required_source_final_parents.includes("b776981b7906fddcf6ddd60f993e6e3fcc1a96f3")&&input.required_source_final_parents.includes("62f8f688e1d0a423abc957ad3b3fdda1ce951586"));
  check("current controls need future activation ancestry",input.future_activation_requires_both_current_control_final_ancestors===true);
  return {schema:"p196-native-input-staging-static-checks-v1",status:checks.every(x=>x.pass)?"STAGED_INPUT_CHECKS_PASS_NO_NATIVE_READINESS":"STAGED_INPUT_CHECKS_FAIL",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,APIs,native_readiness:false,core_published:false,operations:input.operations};
}
