return function reproduce(H,sourceRaw,externalByRole,mode="check"){
 const source=JSON.parse(sourceRaw),F={},checks=[],need=(v,m)=>{checks.push({label:m,pass:!!v});if(!v)throw Error(m);};
 const equalPin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 need(source.schema==="p196.ledger-append.runtime.SOURCE.v1","DIRECT_RUNTIME_SOURCE_SCHEMA");
 for(const r of source.records){
  need(typeof r.role==="string"&&!Object.hasOwn(F,r.role)&&typeof r.raw==="string","COMPLETE_UNIQUE_INLINE_RECORD:"+r.role);
  need(equalPin(H.pin(r.raw),r.identity),"WHOLE_INLINE_IDENTITY:"+r.role);F[r.role]=r.raw;
 }
 const externalModes=["check","data","package"];
 for(const r of source.external_records){
  need(typeof r.role==="string"&&!Object.hasOwn(F,r.role),"UNIQUE_EXTERNAL_ROLE:"+r.role);
  if(externalModes.includes(mode)){
   const raw=externalByRole[r.role];need(typeof raw==="string"&&equalPin(H.pin(raw),r.identity),"WHOLE_EXTERNAL_IDENTITY:"+r.role);F[r.role]=raw;
  }
 }
 const required=source.required_roles.slice().sort(),actual=source.records.concat(source.external_records).map(r=>r.role).sort();
 need(JSON.stringify(required)===JSON.stringify(actual)&&new Set(actual).size===actual.length,"EXACT_COMPLETE_ROLE_DOMAIN");
 const R=new Function(F["helpers/regions.js"])(),T=new Function(F["helpers/tree.js"])();
 const packageResult={schema:"p196.hydration-repair.package.check.v1",source:H.pin(sourceRaw),conditions:checks.length,checks,records:actual.length,inline:source.records.length,external:source.external_records.length};
 if(mode==="package")return packageResult;
 if(mode.startsWith("record:")){const role=mode.slice(7);need(Object.hasOwn(F,role),"EXACT_REQUESTED_RECORD");return{role,identity:H.pin(F[role]),raw:F[role]};}
 const sourceCheck=()=>new Function(F["checks/source.js"])()(H,R,source,F);
 const pairCheck=()=>{
  const P=JSON.parse(F["proof/correspondence.json"]),result=[],names=new Set();
  for(const pair of P.pairs){
   need(!names.has(pair.role),"UNIQUE_WHOLE_PAIR");names.add(pair.role);
   need(equalPin(H.pin(pair.before.raw),pair.before.identity)&&equalPin(H.pin(pair.after.raw),pair.after.identity),"WHOLE_PAIR_IDENTITIES");
   let a=pair.before.raw,b=pair.after.raw;
   let prevA=-1,prevB=-1;
   for(const s of pair.spans){
    need(s.before_utf16>prevA&&s.after_utf16>prevB,"ORDERED_NONOVERLAPPING_SPANS");
    need(H.utf8(pair.before.raw.slice(0,s.before_utf16)).length===s.before_offset&&H.utf8(pair.after.raw.slice(0,s.after_utf16)).length===s.after_offset,"EXACT_UTF8_SPAN_COORDINATES");
    need(pair.before.raw.slice(s.before_utf16,s.before_utf16+s.before_text.length)===s.before_text&&pair.after.raw.slice(s.after_utf16,s.after_utf16+s.after_text.length)===s.after_text,"EXACT_SPAN_BEFORE_AND_AFTER");
    prevA=s.before_utf16+s.before_text.length-1;prevB=s.after_utf16+s.after_text.length-1;
   }
   for(const s of pair.spans.slice().reverse()){
    a=a.slice(0,s.before_utf16)+s.after_text+a.slice(s.before_utf16+s.before_text.length);
    b=b.slice(0,s.after_utf16)+s.before_text+b.slice(s.after_utf16+s.after_text.length);
   }
   need(a===pair.after.raw&&b===pair.before.raw,"COMPLETE_WHOLE_FORWARD_AND_INVERSE");
   const key={"integration_controller.py":["before/controller.py","current/controller.py"],"test_integration_controller.py":["before/tests.py","current/tests.py"],"runtime-spec.json":["before/spec.json","current/spec.json"]}[pair.role];
   need(key&&pair.before.raw===F[key[0]]&&pair.after.raw===F[key[1]],"SELECTED_RUNTIME_PAIR_JOIN");
   result.push({role:pair.role,before:pair.before.identity,after:pair.after.identity,spans:pair.spans.length,whole_inverse:true});
  }
  need(names.size===3,"EXACT_THREE_WHOLE_PAIRS");
  return{pairs:result,total_spans:result.reduce((n,r)=>n+r.spans,0),conditions:checks.length-packageResult.conditions};
 };
 const dataCheck=()=>{
  const result=new Function(F["checks/diagnosis.js"])()(H,T,F["DATA/complete-failure.json"]);
  const out=JSON.stringify(result,null,2)+"\n";
  need(out===F["DATA/complete-failure-result.json"],"EXACT71586_DATA_REPRODUCTION");
  return{result:H.pin(out),conditions:result.conditions,baseline:result.baseline,missing_blobs:result.missing_blobs,missing_paths:result.missing_paths,source_suite_cases:result.source_suite_cases,publication_guard_cases:result.publication_guard_cases};
 };
 if(mode==="source")return sourceCheck();
 if(mode==="pairs")return pairCheck();
 if(mode==="data")return dataCheck();
 need(mode==="check","FINITE_REPRODUCTION_MODE");
 return{schema:"p196.hydration-repair.complete-reproduction.v1",status:"PASS_SOURCE_AND_ACTUAL_FAILURE_DATA_CURRENT94_UNRUN",package:packageResult,source:sourceCheck(),correspondence:pairCheck(),data:dataCheck(),current_Python:null,current_Git_fixture_outcomes:null,current_runtime:null,native_acceptance:null};
};