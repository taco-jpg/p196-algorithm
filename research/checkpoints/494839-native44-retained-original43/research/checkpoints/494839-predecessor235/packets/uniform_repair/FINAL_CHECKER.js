function checkFinalArithmeticPacket(input,H){
 const checks=[],add=(id,ok)=>checks.push({id,pass:!!ok});
 const eq=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const api=input.api,S=input.source.text,bytes=H.utf8(S);
 add("source.current-pin",eq(H.pin(S),input.source.pin));
 add("api.six-own",api.own.length===6);add("api.six-prints",api.prints.length===6);
 add("api.Std-only",S.match(/^import .+$/gm)?.join("\n")==="import Std");
 add("source.no-placeholder",!/\b(?:sorry|admit|native_decide)\b|^\s*axiom\s/m.test(S));
 for(const r of api.own){
  add(r.name+".source-pin",eq(r.source,input.source.pin));
  add(r.name+".source-file",r.source_file===input.source.path);
  add(r.name+".reconstruction",r.type+r.separator+r.body===r.full);
  for(const k of ["full","type","body"])add(r.name+"."+k+"-pin",eq(H.pin(r[k]),r[k+"_pin"]));
  add(r.name+".exact-byte-span",JSON.stringify(Array.from(bytes.slice(r.span.byte_start,r.span.byte_end)))===JSON.stringify(Array.from(H.utf8(r.full))));
  for(const [i,previous]of input.previous_declarations.entries()){
   const old=previous.find(x=>x.name===r.name);add(r.name+".prior"+i+".type",r.type===old?.type);
   if(!["phase78_second_cover","phase76_third_cover"].includes(r.name))add(r.name+".prior"+i+".unchanged-full",r.full===old?.full);
  }
 }
 for(const [label,inv]of Object.entries(input.inverses)){
  let f=inv.original_text;
  for(const [i,e]of inv.edits.entries()){add(label+"."+i+".before",f.slice(e.start_before,e.start_before+e.old.length)===e.old);f=f.slice(0,e.start_before)+e.new+f.slice(e.start_before+e.old.length);}
  add(label+".forward",f===inv.current_text);add(label+".before-pin",eq(H.pin(inv.original_text),inv.original));add(label+".after-pin",eq(H.pin(inv.current_text),inv.current));
  let b=inv.current_text;
  for(const [i,e]of inv.edits.slice().reverse().entries()){add(label+"."+i+".after",b.slice(e.start_before,e.start_before+e.new.length)===e.new);b=b.slice(0,e.start_before)+e.old+b.slice(e.start_before+e.new.length);}
  add(label+".reverse",b===inv.original_text);
 }
 const result=input.process.value,out=input.stdout.text;
 add("process.identity",eq(H.pin(input.process.text),input.process.pin));
 add("stdout.identity",eq(H.pin(out),input.stdout.pin));
 add("process.stdout-binding",eq(result.execution.stdout,input.stdout.pin));
 add("process.current-source",eq(result.source,input.source.pin));
 add("process.success",result.status==="LOCAL_OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS");
 add("process.exit-zero",result.execution.returncode===0);
 add("process.single-invocation",result.compiler_invocations===1);
 add("process.no-replay",result.old_source_replays===0&&result.original_endpoint_requests===0&&result.predicate_query_invocations===0);
 add("process.time-bound",result.execution.elapsed_seconds<=1200&&result.execution.wall_limit_seconds===1200);
 add("process.memory-bound",result.execution.address_space_limit_bytes===6442450944);
 add("process.clean-stderr",result.execution.stderr.bytes===0);
 add("process.no-sorry",!out.includes("sorryAx"));
 add("process.print-order",JSON.stringify(result.printed_axioms.map(x=>x.declaration))===JSON.stringify(api.prints.map(x=>x.qualified_name)));
 for(const [i,a]of result.printed_axioms.entries())add("audit."+i+".standard",a.axioms.every(x=>["propext","Classical.choice","Quot.sound"].includes(x)));
 add("object.binding",eq(result.object,input.transport.value.raw));
 add("transport.exact-result",input.transport.value.original_result_git_blob===input.process.pin.git_blob);
 add("transport.exact-source",input.transport.value.source_git_blob===input.source.pin.git_blob);
 add("transport.four-parts",input.transport.value.parts.length===4);
 for(const [i,p]of input.parts.entries())add("object.part."+i+".pin",eq(H.pin(p.text),p.pin));
 add("transport.join-pin",eq(H.pin(input.parts.map(p=>p.text).join("")),input.transport.value.base64_logical));
 add("history.source02-failed",input.failed_local.value.status==="LOCAL_OFFICIAL_COMPILE_FAILED"&&input.failed_local.value.execution.returncode===1&&input.failed_local.value.object===null);
 add("history.source02-single",input.failed_local.value.compiler_invocations===1);
 add("history.source01-failed",input.failed_hosted.value.subjects.find(x=>x.module===input.source.module)?.status==="OFFICIAL_COMPILE_FAILED");
 add("qualification.native-success-specific",api.status==="LOCAL_OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS");
 return {schema:"p196-final-arithmetic-repair-and-original-custody-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",counts:{total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},checks,source:input.source.pin,result:input.process.pin,object:result.object,scope:"Source/API/inverse and already-completed original process/transport metadata only; checker performs no compilation, predicate evaluation, or query."};
}
