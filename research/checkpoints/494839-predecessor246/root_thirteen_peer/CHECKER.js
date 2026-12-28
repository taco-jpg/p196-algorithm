function reviewRootD13(api,facts,history,H){
 const out=[]; const ck=(name,pass,detail)=>out.push({name,pass:!!pass,...(detail??{})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pe=(a,b)=>a?.git_blob===b?.git_blob&&a?.bytes===b?.bytes&&a?.sha256===b?.sha256;
 const sources=Object.fromEntries(api.whole_sources.map(s=>[s.module,s]));
 for(const s of api.whole_sources) ck("whole-source:"+s.module,pe(H.pin(s.source_text),s.pin));
 for(const r of [...api.own,...api.called]){
  const s=sources[r.module],sp=r.span??{},start=sp.byte_start??sp.start_byte??r.start_byte,end=sp.byte_end??sp.end_byte??r.end_byte;
  const a=H.utf8(s?.source_text??"").slice(start,end),b=H.utf8(r.full),id=r.module+"."+r.name;
  ck("source-pin:"+id,pe(r.source,s?.pin));ck("path:"+id,r.source_file===s?.path);
  ck("span:"+id,Number.isInteger(start)&&Number.isInteger(end)&&a.length===b.length&&a.every((v,i)=>v===b[i]));
  ck("type-body:"+id,r.full===r.type+r.separator+r.body);
  for(const k of ["full","type","body"])ck(k+"-pin:"+id,pe(H.pin(r[k]),r[k+"_pin"]));
 }
 ck("counts",api.own.length===16&&api.called.length===24&&api.whole_sources.length===17&&api.prints.length===6);
 for(const f of facts){
  const r=f.module?sources[f.module]:[...api.own,...api.called].find(r=>r.name===f.name);
  const value=r?.[f.field??"source_text"];
  let pass=false;
  if(f.kind==="includes")pass=typeof value==="string"&&value.includes(f.value);
  else if(f.kind==="excludes")pass=typeof value==="string"&&!value.includes(f.value);
  else if(f.kind==="equals")pass=eq(value,f.value);
  else if(f.kind==="imports")pass=eq(Array.from(value.matchAll(/^import ([^\n]+)$/gm)).map(m=>m[1]),f.value);
  ck(f.id,pass,{kind:f.kind});
 }
 for(const s of api.whole_sources.filter(s=>s.path.startsWith("source/"))){
  ck("no-holes:"+s.module,!/\b(sorry|admit|sorryAx|axiom)\b/.test(s.source_text.replace(/^#print axioms.*$/gm,"")));
  ck("no-evaluator:"+s.module,!/\b(native_decide|#eval|implemented_by|extern)\b/.test(s.source_text));
  ck("typed-getD:"+s.module,!/have h := congrArg \(fun q : List Nat => q\.getD/.test(s.source_text));
 }
 const receipt=JSON.parse(history["thirteen_direct_cf5653/RECEIPT.json"]),stdout=history["thirteen_direct_cf5653/STDOUT.txt"];
 const alg=sources["P196.W20ScalarT240.Terminal76FifthThirteenDirectAlgebra"];
 ck("accepted-algebra-source",receipt.source_git_blob===alg.pin.git_blob&&receipt.source_sha256===alg.pin.sha256&&H.pin(history["thirteen_direct_cf5653/SOURCE.lean.txt"]).git_blob===alg.pin.git_blob);
 ck("accepted-algebra-original",receipt.status==="PASS"&&receipt.exit_code===0&&receipt.original_invocations===1&&receipt.axiom_prints===5);
 ck("accepted-algebra-logs",H.pin(stdout).sha256===receipt.stdout_sha256&&H.pin(history["thirteen_direct_cf5653/STDERR.txt"]).sha256===receipt.stderr_sha256);
 const audits=Array.from(stdout.matchAll(/'([^']+)' depends on axioms: \[([\s\S]*?)\]/g));
 ck("accepted-algebra-clean-audits",audits.length===5&&audits.every(m=>m[2].split(",").map(x=>x.trim()).every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
 const failed=JSON.parse(history["thirteen_direct_be8bba/RECEIPT.json"]);
 ck("failed-algebra-source",failed.source_git_blob==="be8bbacf2dabe4de3eddc75c099800b3296a8dc5"&&H.pin(history["thirteen_direct_be8bba/SOURCE.lean.txt"]).git_blob===failed.source_git_blob);
 ck("failed-algebra-rejected",failed.exit_code===1&&failed.object_sha256===null&&history["thirteen_direct_be8bba/STDOUT.txt"].includes("sorryAx"));
 return {schema:"p196-root-arbitrary-d13-independent-static-comparison-v1",status:out.every(c=>c.pass)?"PASS":"FAIL",count:out.length,passed:out.filter(c=>c.pass).length,failed:out.filter(c=>!c.pass),checks:out,operations:{source_changes:0,native_invocations:0,physical_evaluations:0,query_calls:0,raw_object_reads_or_installs:0}};
}
