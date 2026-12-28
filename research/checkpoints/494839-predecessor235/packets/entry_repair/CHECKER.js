function checkTrapEntryRepair(input,H) {
 const checks=[]; const add=(id,ok,detail)=>checks.push({id,pass:!!ok,detail});
 const pinEqual=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const S=input.source.text,O=input.original.text,api=input.api,inv=input.inverse;
 add("source.identity",pinEqual(H.pin(S),input.source.pin));
 add("history.identity",pinEqual(H.pin(O),input.original.pin));
 add("stdout.identity",pinEqual(H.pin(input.stdout.text),input.stdout.pin));
 add("result.identity",pinEqual(H.pin(input.result.text),input.result.pin));
 add("inverse.before-pin",pinEqual(inv.original,input.original.pin));
 add("inverse.after-pin",pinEqual(inv.current,input.source.pin));
 add("inverse.whole-before",inv.original_text===O);
 add("inverse.whole-after",inv.current_text===S);
 add("inverse.exactly-three-regions",inv.edits.length===3);
 let fw=O;
 for(const [i,e] of inv.edits.entries()){
  add("inverse."+i+".old-interval",fw.slice(e.start_before,e.start_before+e.old.length)===e.old);
  add("inverse."+i+".old-pin",pinEqual(H.pin(e.old),e.old_pin));
  add("inverse."+i+".new-pin",pinEqual(H.pin(e.new),e.new_pin));
  fw=fw.slice(0,e.start_before)+e.new+fw.slice(e.start_before+e.old.length);
 }
 add("inverse.forward-whole",fw===S);
 let rev=S;
 for(const [i,e] of inv.edits.slice().reverse().entries()){
  add("inverse.reverse."+i+".new-interval",rev.slice(e.start_before,e.start_before+e.new.length)===e.new);
  rev=rev.slice(0,e.start_before)+e.old+rev.slice(e.start_before+e.new.length);
 }
 add("inverse.reverse-whole",rev===O);
 const lines=(s,p)=>s.split("\n").filter(x=>p.test(x));
 for(const [id,p] of [["imports",/^import /],["options",/^set_option /],["namespace",/^namespace /],["open",/^open /],["prints",/^#print /],["end",/^end /]]){
  add("unchanged."+id,JSON.stringify(lines(S,p))===JSON.stringify(lines(O,p)));
 }
 add("source.no-admitted-proof",!/\b(?:sorry|admit|native_decide)\b|^\s*axiom\s/m.test(S));
 add("source.one-final-LF",S.endsWith("\n")&&!S.endsWith("\n\n"));
 add("own.count-four",api.own.length===4);
 add("called.count-twenty-one",api.called.length===21);
 add("sources.count-four",api.whole_sources.length===4);
 add("prints.count-three",api.prints.length===3);
 const map=Object.fromEntries(api.whole_sources.map(s=>[s.module,s]));
 for(const [i,r] of [...api.own,...api.called].entries()){
  const s=map[r.module],b=s&&H.utf8(s.source_text),fullBytes=H.utf8(r.full);
  add("api."+i+".source-present",!!s);
  add("api."+i+".source-pin",pinEqual(r.source,s?.pin));
  add("api."+i+".source-path",r.source_file===s?.path);
  add("api."+i+".reconstruction",r.type+r.separator+r.body===r.full);
  for(const field of ["full","type","body"])add("api."+i+"."+field+"-pin",pinEqual(H.pin(r[field]),r[field+"_pin"]));
  const start=r.span.byte_start??r.span.start_byte,end=r.span.byte_end??r.span.end_byte;
  add("api."+i+".byte-span",Number.isInteger(start)&&Number.isInteger(end)&&b&&JSON.stringify(Array.from(b.slice(start,end)))===JSON.stringify(Array.from(fullBytes)));
  add("api."+i+".declared-name",new RegExp("\\b(?:def|theorem|structure)\\s+"+r.name+"\\b").test(r.full));
 }
 for(const [i,s] of api.whole_sources.entries()){
  add("whole."+i+".pin",pinEqual(H.pin(s.source_text),s.pin));
  const imported=[...s.source_text.matchAll(/^import\s+(\S+)$/gm)].map(x=>x[1]);
  for(const m of imported)add("whole."+i+".import."+m,m==="Std"||!!map[m]);
 }
 for(const r of api.own){
  const old=input.prior_own.find(x=>x.name===r.name);
  add("own."+r.name+".prior",!!old);
  add("own."+r.name+".type-exact",old?.type===r.type);
  add("own."+r.name+".separator-exact",old?.separator===r.separator);
  add("own."+r.name+".visibility-exact",old?.visibility===r.visibility);
  if(["take_getD","run_eighteen_hiC_zero"].includes(r.name))add("own."+r.name+".full-unchanged",old?.full===r.full);
  else add("own."+r.name+".proof-only-change",old?.body!==r.body);
 }
 add("prefix.eight-explicit-type",S.includes("have h : (B.take 3).getD 2 0 = 8 :=\n      congrArg"));
 add("prefix.seventeen-explicit-type",S.includes("have h : (B.take 3).getD 2 0 = 17 :=\n      congrArg"));
 add("column.two-normalized",S.includes("have h2 : Column (trace 2) (trace 3)\n      (A.getD 2 0) (B.getD 2 0) (C.getD 1 0) :=\n    columns 2 (by decide) (by omega)"));
 add("column.three-normalized",S.includes("have h3 : Column (trace 3) (trace 4)\n      (A.getD 3 0) (B.getD 3 0) (C.getD 2 0) :=\n    columns 3 (by decide) (by omega)"));
 add("column.closed-index-identities",2+1===3&&3+1===4&&2-1===1&&3-1===2);
 add("column.width-premise",S.includes("(hrun : Run base width A B C trace) (hw : 4 ≤ width)"));
 add("trap.same-words",S.includes("run_no_trap base width A B C trace hrun 4"));
 const diag=input.stdout.text;
 const errLines=[...diag.matchAll(/\.lean:(\d+):\d+: error:/g)].map(x=>Number(x[1]));
 add("diagnostic.exact-nine-error-lines",JSON.stringify(errLines)===JSON.stringify([36,39,63,64,65,67,68,69,71]));
 add("diagnostic.lambda-form",diag.includes("(fun q => q.getD 2 0) (List.take 3 B)"));
 add("diagnostic.unreduced-next-two",diag.includes("(trace (2 + 1))"));
 add("diagnostic.unreduced-next-three",diag.includes("(trace (3 + 1))"));
 add("diagnostic.unreduced-list-index",diag.includes("(C.getD (3 - 1) 0)"));
 add("diagnostic.three-sorry-audits",diag.split("\n").filter(x=>x.startsWith("'W20ScalarT240.")&&x.includes("sorryAx")).length===3);
 const subjects=input.result.value.subjects;
 const expected=[
 ["P196.W20ScalarT240.Terminal73WholeIncomingDefs","11a350ce563d08f8fbbf0bb869311969849cb8ad","OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"],
 ["P196.W20ScalarT240.Terminal73IncomingTrap","cc6b9428a5cf1ec537fb3ae3490677baf48bdfa9","OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"],
 ["P196.W20ScalarT240.Terminal73IncomingTrapEntry","41bdc6410637cb0818d6a4e754ab25b649a39da9","OFFICIAL_COMPILE_FAILED"],
 ["P196.W20ScalarT240.Terminal73IncomingDualTrap",null,"BLOCKED_BY_FAILED_SUBJECT"]];
 for(const [i,[module,sha,status]] of expected.entries()){
  const r=subjects.find(s=>s.module===module);
  add("result."+i+".module",!!r);
  add("result."+i+".status",r?.status===status);
  if(sha)add("result."+i+".source",r?.source?.git_blob===sha);
 }
 const failure=subjects.find(s=>s.module.endsWith(".Terminal73IncomingTrapEntry"));
 add("result.failed-return-code",failure.execution.returncode===1);
 add("result.failed-stdout-pin",pinEqual(failure.execution.stdout,input.stdout.pin));
 add("result.success-count-two",input.result.value.successful_subjects.length===2);
 add("qualification.no-current-native-result",api.status==="SOURCE_ONLY_NOT_INVOKED");
 for(const [k,v] of Object.entries(api.invocations))add("invocations."+k,v===0);
 return {schema:"p196-trap-entry-repair-static-comparison-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",checks,counts:{total:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length},subject:input.source.pin,old_subject:input.original.pin,scope:"Exact text, declaration API, whole inverse, diagnostic/result binding, and normalized proof-interface checks only. No Lean/physical/fixture execution."};
}
