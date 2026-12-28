function checkStdArithmeticRepair(input,H){
 const checks=[],add=(id,ok)=>checks.push({id,pass:!!ok});
 const eq=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const S=input.source.text,O=input.original.text,I=input.inverse,A=input.api;
 for(const [name,r] of [["source",input.source],["original",input.original],["stdout",input.stdout],["result",input.result]])add(name+".identity",eq(H.pin(r.text),r.pin));
 add("inverse.old-whole",I.original_text===O);add("inverse.new-whole",I.current_text===S);
 add("inverse.old-pin",eq(I.original,input.original.pin));add("inverse.new-pin",eq(I.current,input.source.pin));add("inverse.two-regions",I.edits.length===2);
 let f=O;for(const [i,e]of I.edits.entries()){add("inverse."+i+".interval",f.slice(e.start_before,e.start_before+e.old.length)===e.old);add("inverse."+i+".old-pin",eq(H.pin(e.old),e.old_pin));add("inverse."+i+".new-pin",eq(H.pin(e.new),e.new_pin));f=f.slice(0,e.start_before)+e.new+f.slice(e.start_before+e.old.length);}add("inverse.forward",f===S);
 let b=S;for(const [i,e]of I.edits.slice().reverse().entries()){add("inverse.reverse."+i+".interval",b.slice(e.start_before,e.start_before+e.new.length)===e.new);b=b.slice(0,e.start_before)+e.old+b.slice(e.start_before+e.new.length);}add("inverse.reverse",b===O);
 const list=(t,re)=>t.split("\n").filter(x=>re.test(x));
 for(const [n,re]of [["import",/^import /],["namespace",/^namespace /],["options",/^set_option /],["prints",/^#print /],["end",/^end /]])add(n+".unchanged",JSON.stringify(list(S,re))===JSON.stringify(list(O,re)));
 add("imports.Std-only",JSON.stringify(list(S,/^import /))===JSON.stringify(["import Std"]));
 add("source.no-admitted-proof",!/\b(?:sorry|admit|native_decide)\b|^\s*axiom\s/m.test(S));
 add("source.one-final-LF",S.endsWith("\n")&&!S.endsWith("\n\n"));
 add("api.six-own",A.own.length===6);add("api.no-external-project-calls",A.called.length===0);add("api.six-prints",A.prints.length===6);
 const bytes=H.utf8(S);
 for(const r of A.own){
  const old=input.prior_own.find(x=>x.name===r.name);
  add(r.name+".prior-record",!!old);
  add(r.name+".type-unchanged",old?.type===r.type);
  add(r.name+".separator-unchanged",old?.separator===r.separator);
  add(r.name+".source-pin",eq(r.source,input.source.pin));
  add(r.name+".source-path",r.source_file===input.source.path);
  add(r.name+".reconstruct",r.type+r.separator+r.body===r.full);
  for(const k of ["full","type","body"])add(r.name+"."+k+"-pin",eq(H.pin(r[k]),r[k+"_pin"]));
  add(r.name+".byte-span",JSON.stringify(Array.from(bytes.slice(r.span.byte_start,r.span.byte_end)))===JSON.stringify(Array.from(H.utf8(r.full))));
  if(["phase78_second_cover","phase76_third_cover"].includes(r.name))add(r.name+".proof-only-amended",old?.body!==r.body);
  else add(r.name+".whole-declaration-unchanged",old?.full===r.full);
 }
 const newBounds=[
 "  have hyq : y / 10 ≤ 1 := by omega\n",
 "  have hycq : (y + c) / 10 ≤ 1 := by omega\n",
 "  have htq : t / 10 ≤ 1 := by omega\n",
 "  have htaq : (t + a) / 10 ≤ 1 := by omega\n"];
 let stripped=S;for(const [i,t]of newBounds.entries()){add("bound."+i+".exactly-once",stripped.split(t).length===2);stripped=stripped.replace(t,"");}add("only-four-derived-bounds-added",stripped===O);
 add("bounds.y-input",S.includes("(hy : y ≤ 18) (hc : c ≤ 1)"));
 add("bounds.t-input",S.includes("(ht : t ≤ 18) (ha : a ≤ 1)"));
 const errors=[...input.stdout.text.matchAll(/\.lean:(\d+):\d+: error:/g)].map(x=>Number(x[1]));
 add("diagnostic.two-failed-lines",JSON.stringify(errors)===JSON.stringify([27,42]));
 add("diagnostic.y-quotient-atoms",input.stdout.text.includes("b := ↑y / 10")&&input.stdout.text.includes("d := ↑(y + c) / 10"));
 add("diagnostic.t-quotient-atoms",input.stdout.text.includes("c := ↑t / 10")&&input.stdout.text.includes("d := ↑(t + a) / 10"));
 const subject=input.result.value.subjects.find(s=>s.module===input.source.module);
 add("result.subject-found",!!subject);add("result.failed",subject?.status==="OFFICIAL_COMPILE_FAILED");add("result.returncode-one",subject?.execution?.returncode===1);add("result.old-source",eq(subject?.source,input.original.pin));add("result.stdout",eq(subject?.execution?.stdout,input.stdout.pin));
 add("result.both-original-subjects-failed",input.result.value.subjects.length===2&&input.result.value.subjects.every(s=>s.status==="OFFICIAL_COMPILE_FAILED"));
 add("api.current-uninvoked",A.status==="SOURCE_ONLY_NOT_INVOKED");
 for(const [k,v]of Object.entries(A.invocations))add("invocations."+k,v===0);
 return {schema:"p196-next-base-arithmetic-repair-static-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",counts:{total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},checks,source:input.source.pin,old_source:input.original.pin,qualification:"Text/API/inverse/diagnostic binding only; no current Lean execution or mathematical predicate evaluation."};
}
