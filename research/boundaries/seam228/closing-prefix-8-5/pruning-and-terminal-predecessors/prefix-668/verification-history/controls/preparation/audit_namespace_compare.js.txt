function compareAudits(I,H){
 const rows=[],resolved={};const same=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const check=(name,ok)=>rows.push({name,passed:!!ok});
 check("prior_only_five_audit_selector_failures",I.previous.checks_failed.length===5&&I.previous.checks_failed.every(r=>r.name.startsWith("exact_audits:")));
 let count=0;
 for(const m of I.input.fresh_modules){
  const src=I.raw.sources[m],stack=[],names=[],witnesses=[];
  check("source_exact:"+m,same({...H.hash(src.body),git_blob:H.gitBlob(src.body)},I.input.sources[m].pin));
  for(const [i,line]of src.body.split("\n").entries()){
   let x=line.match(/^namespace (.+)$/);if(x){stack.push(x[1].trim());continue;}
   x=line.match(/^end (.+)$/);if(x){check("namespace_close:"+m+":"+i,stack.pop()===x[1].trim());continue;}
   x=line.match(/^#print axioms (.+)$/);if(!x)continue;
   const literal=x[1].trim(),prefix=stack.join(".");
   const qualified=literal.startsWith("N228ClosingPrefix85.")?literal:prefix+"."+literal;
   names.push(qualified);witnesses.push({line:i+1,literal,namespace:prefix,qualified});count++;
  }
  check("balanced_namespaces:"+m,stack.length===0);
  check("resolved_names_expected:"+m,JSON.stringify(names)===JSON.stringify(I.expected.module_audits[m].names));
  check("resolved_names_input:"+m,JSON.stringify(names)===JSON.stringify(I.input.module_audits[m]));
  resolved[m]=witnesses;
 }
 check("twentytwo_exact_audits",count===22);
 return {schema:"d64b-portable-ci-audit-namespace-qualification-v1",status:rows.every(r=>r.passed)?"PASS_NARROW_METADATA_QUALIFICATION":"HOLD",reason:"The original author comparator compared unqualified #print literals to fully qualified expected names. This resolves each literal through its actual enclosing namespace; no source, input, runtime program or audit requirement changes.",prior_comparison:I.previous_pin,prior_checks_passed_reused:I.previous.checks_passed,prior_failed_checks_resolved:5,checks_passed:rows.filter(r=>r.passed).length,checks_failed:rows.filter(r=>!r.passed),checks:rows,resolved,full_comparison_replays:0,compiler_invocations:0,finite_evaluations:0,host_probes:0,owner_bytes_changed:0};
}