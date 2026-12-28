"use strict";
module.exports=function runReturned(inputs,loadText){
  const modules={};const local=name=>{
    if(modules[name])return modules[name];
    const m={exports:{}};Function("module","exports",loadText(name))(m,m.exports);modules[name]=m.exports;return m.exports;
  };
  const {hashText}=local("hash_runtime.cjs");
  const memo=new Map(),hash=t=>{if(!memo.has(t))memo.set(t,hashText(t));return memo.get(t);};
  const result=local("check_source.cjs").checkRepair(inputs,hash);
  const saved=JSON.parse(loadText("CHECKS.json"));
  if(JSON.stringify(result)!==JSON.stringify(saved))throw Error("Returned author checks differ from saved checks");
  return {schema:"p196-r134-returned-task30-wrapper-repair-author-v1",checks_passed:result.checks_passed,checks_failed:result.checks_failed,complete_references:inputs.references.length,complete_reference_bytes:inputs.references.reduce((n,r)=>n+r.bytes,0),lean_executions:0,scalar_enumerations:0,old_suite_replays:0,native_acceptance:false};
};
