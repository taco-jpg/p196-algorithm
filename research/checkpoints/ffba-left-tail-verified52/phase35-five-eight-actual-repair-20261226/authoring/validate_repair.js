return function validate(docs,H) {
 const checks=[];const check=(n,b)=>{checks.push({name:n,pass:!!b});if(!b)throw Error(n);};
 const original=docs["original/source.lean"],current=docs["RootEightPhaseThirtyFiveFiveEightExclusion.lean"];
 const repair=JSON.parse(docs["repair.json"]),receipt=JSON.parse(docs["original/receipt.json"]),reg=JSON.parse(docs["registry.json"]);
 for(const [name,text] of [["original",original],["current",current]]) {
  check(name+" source SHA",H.sha256(text)===repair[name].sha256);
  check(name+" source bytes",H.utf8(text).length===repair[name].bytes);
  check(name+" source Git",H.gitBlobOfText(text,H.utf8)===repair[name].git_blob);
 }
 const {before,after}=repair.replacement;
 check("unique original site",original.split(before).length===2);
 check("unique current site",current.split(after).length===2);
 check("exact forward replacement",original.replace(before,after)===current);
 check("exact inverse replacement",current.replace(after,before)===original);
 const oi=H.inspectLeanSource(original),ni=H.inspectLeanSource(current);
 const headers=x=>Object.fromEntries(Object.entries(x.declarations).map(([k,v])=>[k,v.header]));
 check("all eight headers exact",Object.keys(oi.declarations).length===8&&JSON.stringify(headers(oi))===JSON.stringify(headers(ni)));
 check("imports exact",JSON.stringify(oi.imports)===JSON.stringify(ni.imports));
 check("three audits exact",oi.audits.length===3&&JSON.stringify(oi.audits)===JSON.stringify(ni.audits));
 for(const ep of reg.endpoints)check("full endpoint "+ep.name,ni.declarations[ep.name]?.header===ep.header);
 check("receipt source SHA",receipt.source_sha256===repair.original.sha256);
 check("actual compile failure",receipt.passed===false&&receipt.steps.length===1&&receipt.steps[0].name==="compile"&&receipt.steps[0].exit_code===1);
 check("full log SHA",H.sha256(docs["original/compile.log"])===receipt.steps[0].log_sha256&&receipt.steps[0].log_sha256===repair.failure.compile_log.sha256);
 check("actual lambda diagnostic",docs["original/compile.log"].includes("fun X => X.tail.headD 0")&&docs["original/compile.log"].includes("did not find instance"));
 check("failed original audit retained",docs["original/compile.log"].includes("sorryAx"));
 check("prior peer source exact",JSON.parse(docs["adopted_prior_review/cap_review.json"]).subject.source.sha256===repair.original.sha256);
 check("prior review retained",H.sha256(docs["adopted_prior_review/cap_review.json"])===repair.prior_static_review.sha256);
 check("current registry source exact",reg.source.sha256===repair.current.sha256&&reg.endpoints.length===3);
 check("new source no sorry",!/\bsorry\b/.test(current));
 return {schema:"p196-text-data-validation/v1",status:"PASS",execution_context:"CLOUD_V8_TEXT_DATA_ONLY",checks:checks.length,results:checks,compiler_calls:0,checker_calls:0,proof_replays:0,object_reads:0};
};