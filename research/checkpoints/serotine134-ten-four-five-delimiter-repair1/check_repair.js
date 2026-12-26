function checkDelimiterRepair(input, hash, parser) {
  const checks=[], assert=(id,ok,detail)=>checks.push({id,passed:!!ok,...(detail===undefined?{}:{detail})});
  const scan=text=>{const stack=[],mismatch=[],pairs={")":"(","]":"[","}":"{"};for(let i=0;i<text.length;i++){const c=text[i];if("([{".includes(c))stack.push({character:c,offset:i});else if(")]}".includes(c)){const p=stack.pop();if(!p||p.character!==pairs[c])mismatch.push({offset:i,character:c,opening:p||null});}}return{unmatched_openings:stack,mismatched_closings:mismatch};};
  const count=(text,frame)=>text.split(frame).length-1;
  for(const role of ["source","audit"]){
    const f=input[role],b=f.before.content,a=f.after.content;
    assert(role+":actual-old-pin",JSON.stringify(hash(b))===JSON.stringify(f.before.pin));
    assert(role+":current-pin",JSON.stringify(hash(a))===JSON.stringify(f.after.pin));
    assert(role+":unique-before",count(b,input.frame.before)===1);
    assert(role+":unique-after",count(a,input.frame.after)===1);
    assert(role+":complete-forward",b.replace(input.frame.before,input.frame.after)===a);
    assert(role+":complete-inverse",a.replace(input.frame.after,input.frame.before)===b);
    assert(role+":one-byte-addition",hash(a).bytes===hash(b).bytes+1);
    assert(role+":single-parenthesis-insertion",input.frame.after===input.frame.before.slice(0,-1)+") ");
  }
  const before=parser.declarations(input.source.before.content),after=parser.declarations(input.source.after.content);
  assert("declaration-count-preserved",before.length===after.length);
  for(let i=0;i<before.length;i++){
    const b=before[i],a=after[i];
    assert("declaration-name:"+b.name,b.name===a.name&&b.private===a.private&&b.kind===a.kind);
    assert("proof-body-exact:"+b.name,b.body===a.body);
    if(b.name!==input.endpoint)assert("other-declaration-exact:"+b.name,b.whole===a.whole);
    else assert("public-header-only-delimiter",b.raw_type.replace(input.frame.before,input.frame.after)===a.raw_type);
  }
  const b=before.find(x=>x.name===input.endpoint),a=after.find(x=>x.name===input.endpoint);
  const be=parser.auditExamples(input.audit.before.content),ae=parser.auditExamples(input.audit.after.content);
  assert("one-audit-example",be.length===1&&ae.length===1);
  assert("audit-body-exact",be[0].body===ae[0].body);
  assert("old-source-audit-raw-identical",b.raw_type===be[0].raw_type);
  assert("current-source-audit-raw-identical",a.raw_type===ae[0].raw_type);
  const argsBefore=parser.explicitArguments(b.raw_type),argsAfter=parser.explicitArguments(a.raw_type);
  assert("thirteen-callers",argsBefore.length===13&&argsAfter.length===13);
  assert("caller-order-exact",JSON.stringify(argsBefore)===JSON.stringify(argsAfter));
  assert("all-non-parenthesis-type-tokens-preserved",b.raw_type.replace(/[()]/g,"")===a.raw_type.replace(/[()]/g,""));
  const oldScan=scan(b.raw_type),newScan=scan(a.raw_type),oldAuditScan=scan(be[0].raw_type),newAuditScan=scan(ae[0].raw_type);
  assert("old-single-opening-at-500",oldScan.unmatched_openings.length===1&&oldScan.unmatched_openings[0].offset===500&&oldScan.unmatched_openings[0].character==="("&&oldScan.mismatched_closings.length===0,oldScan);
  assert("old-audit-same-static-defect",JSON.stringify(oldScan)===JSON.stringify(oldAuditScan));
  assert("current-header-balanced",newScan.unmatched_openings.length===0&&newScan.mismatched_closings.length===0,newScan);
  assert("current-audit-balanced",newAuditScan.unmatched_openings.length===0&&newAuditScan.mismatched_closings.length===0);
  assert("no-native-failure-claimed",input.finding.original_or_native_failure===false);
  assert("no-production-actions",Object.values(input.operations).every(x=>x===0));
  const failures=checks.filter(x=>!x.passed);
  return {schema:"p196-one-delimiter-source-audit-repair-checks-v1",status:failures.length?"FAIL":"PASS",checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,failures,original_source_snapshot:input.source.before.commit,current_source_snapshot:input.source.after.commit||null,old_delimiter_scan:oldScan,current_delimiter_scan:newScan,declaration_count:before.length,explicit_arguments:argsAfter,current_raw_type:a.raw_type,current_trimmed_type:a.raw_type.trim(),current_raw_type_pin:hash(a.raw_type),current_trimmed_type_pin:hash(a.raw_type.trim()),native_execution:false,lean_parser_execution:false,scalar_reexecution:false};
}
