function verifyGuard18Repairs(input, H) {
  const checks=[];
  function check(label, condition) { checks.push({label,pass:!!condition}); if (!condition) throw Error(label); }
  function pin(x) { return {git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}; }
  function lines(s,re) {return s.split("\n").filter(x=>re.test(x));}
  function translate(pos, ops) {let p=pos;for(const x of ops){if(p>=x.before_start_utf16+x.before.length)p+=x.after.length-x.before.length;else if(p>x.before_start_utf16)throw Error("Interior coordinate");}return p;}
  for (const key of ["even","cofinal"]) {
    const x=input.subjects[key],old=x.old_source,fresh=x.fresh_source,api=x.old_api;
    const decls=api.own_declarations||api.declarations;
    check(key+": original source identity",H.equal(H.textPin(old),pin(api.subject.source)));
    check(key+": fresh source identity",H.equal(H.textPin(fresh),pin(x.fresh_pin)));
    check(key+": fresh hash differs",x.fresh_pin.git_blob!==api.subject.source.git_blob);
    check(key+": inverse before exact",x.inverse.before_text===old);
    check(key+": inverse after exact",x.inverse.after_text===fresh);
    check(key+": one edit",x.inverse.operations.length===1);
    let f=old;
    for(const op of x.inverse.operations){
      check(key+": forward literal",f.slice(op.before_start_utf16,op.before_start_utf16+op.before.length)===op.before);
      f=f.slice(0,op.before_start_utf16)+op.after+f.slice(op.before_start_utf16+op.before.length);
    }
    check(key+": whole forward",f===fresh);
    let r=fresh;
    for(const op of [...x.inverse.operations].reverse()){
      check(key+": reverse literal",r.slice(op.after_start_utf16,op.after_start_utf16+op.after.length)===op.after);
      r=r.slice(0,op.after_start_utf16)+op.before+r.slice(op.after_start_utf16+op.after.length);
    }
    check(key+": whole reverse",r===old);
    check(key+": imports literal",H.equal(lines(old,/^import /),lines(fresh,/^import /)));
    check(key+": options literal",H.equal(lines(old,/^set_option /),lines(fresh,/^set_option /)));
    check(key+": ordered audit commands literal",H.equal(lines(old,/^#print axioms /),lines(fresh,/^#print axioms /)));
    check(key+": no new proof placeholders",!/\b(sorry|admit|axiom|native_decide)\b/.test(x.inverse.operations[0].after));
    check(key+": one measured declaration",x.inverse.changed_declaration===x.changed_declaration);
    for(let i=0;i<decls.length;i++){
      const d=decls[i],p=d.source_utf16_start??d.source_start_utf16;
      const q=i+1<decls.length?(decls[i+1].source_utf16_start??decls[i+1].source_start_utf16):old.length;
      const np=translate(p,x.inverse.operations),nq=translate(q,x.inverse.operations);
      check(key+": old header "+d.name,old.startsWith(d.header,p));
      check(key+": new header "+d.name,fresh.startsWith(d.header,np));
      if(d.name!==x.changed_declaration)check(key+": entire untouched segment "+d.name,old.slice(p,q)===fresh.slice(np,nq));
      else check(key+": changed segment "+d.name,old.slice(p,q)!==fresh.slice(np,nq));
    }
    const oldDriver=api.public_type_audit||api.public_type_driver;
    check(key+": exact unchanged driver",x.driver===oldDriver.source_text);
    check(key+": driver identity",H.equal(H.textPin(x.driver),pin(oldDriver.source)));
    check(key+": examples count",(x.driver.match(/^example\b/gm)||[]).length===x.type_rows.length);
    for(const row of x.type_rows){
      check(key+": full example "+row.name,x.driver.includes(row.example.trimEnd()));
      check(key+": full source type "+row.name,fresh.includes(row.complete_type_header));
    }
    check(key+": original rejection",x.receipt.status==="REJECTED"&&x.receipt.exit_code===1&&x.receipt.adoptable_object===false);
    check(key+": original receipt source",H.equal(pin(x.receipt.source),H.textPin(old)));
    check(key+": exact stdout hash",H.textPin(x.stdout).sha256===x.receipt.stdout.sha256);
    check(key+": exact stdout size",H.textPin(x.stdout).bytes===x.receipt.stdout.bytes);
    check(key+": failed theorem audit",x.stdout.includes(x.changed_declaration+"' depends on axioms:")&&x.stdout.split("\n").find(z=>z.includes(x.changed_declaration+"' depends on axioms:")).includes("sorryAx"));
    check(key+": consumption denies reentry",x.consumed.reentry_allowed===false);
    check(key+": qualifier rejected",x.qualified.status==="REJECTED"&&x.qualified.usable_fresh_object===false);
    check(key+": batch exact rejection",input.batch.results.some(z=>z.module===api.subject.module&&z.status==="REJECTED"&&z.source.git_blob===api.subject.source.git_blob));
  }
  for(const dep of input.readiness.dependencies){
    const r=input.cache.restored_rows.find(z=>z.module===dep.module);
    check("provider source "+dep.module,!!r&&H.equal(pin(r.source),pin(dep.source)));
    check("provider object "+dep.module,!!r&&H.equal(pin(r.object),pin(dep.object)));
    check("provider prior scope "+dep.module,dep.verification_scope.kind==="EXACT_NATIVE_RECEIPT_SCOPE_RETAINED"||dep.verification_scope.full_public_type_audits_granted===0);
  }
  check("no recurrent collar dependencies",!input.readiness.dependencies.some(z=>z.module.endsWith("RecurrentCollars")));
  check("83 prior objects copied",input.cache.restored_rows.length===83);
  check("no provider compilation",input.cache.restored_provider_compiler_invocations===0);
  check("two fresh sources",input.readiness.counts.subjects===2);
  check("source bytes 30443",input.readiness.counts.source_bytes===30443);
  check("44 types",input.readiness.counts.full_public_types===44);
  check("29 audits",input.readiness.counts.ordered_source_audits===29);
  for(const contract of input.contracts.sdk_contracts){
    const raw=input.sdk_sources[contract.source.git_blob];
    check("SDK literal "+contract.name,typeof raw==="string"&&raw.includes(contract.literal));
    check("SDK identity "+contract.name,H.equal(H.textPin(raw),pin(contract.source)));
  }
  for(const contract of input.contracts.qualified_project_contracts){
    const raw=input.project_sources[contract.source.git_blob];
    check("qualified literal "+contract.name,typeof raw==="string"&&raw.includes(contract.literal));
    check("qualified identity "+contract.name,H.equal(H.textPin(raw),pin(contract.source)));
  }
  return {schema:"P196_GUARD18_TWO_PROOF_REPAIR_STATIC_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass).length,checks,execution:{lean_source:0,providers:0,drivers:0,original_endpoints:0}};
}