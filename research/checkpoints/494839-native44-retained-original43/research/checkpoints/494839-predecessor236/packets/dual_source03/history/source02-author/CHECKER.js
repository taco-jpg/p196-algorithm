function checkDualRepair(I,H) {
 const checks=[],add=(id,pass,detail)=>checks.push({id,pass:!!pass,detail});
 const eq=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const O=I.original.text,S=I.current.text,A=I.api,V=I.inverse,R=I.result.value;
 add("original-identity",eq(H.pin(O),I.original.pin));
 add("current-identity",eq(H.pin(S),I.current.pin));
 add("stdout-identity",eq(H.pin(I.stdout.text),I.stdout.pin));
 add("result-identity",eq(H.pin(I.result.text),I.result.pin));
 add("one-inverse-region",V.regions.length===1);
 const d=V.regions[0],at=O.indexOf(d.before);
 add("unique-original-region",at>=0&&O.split(d.before).length===2);
 add("byte-start",H.utf8(O.slice(0,at)).length===d.start_byte);
 add("whole-forward",O.replace(d.before,d.after)===S);
 add("whole-reverse",S.replace(d.after,d.before)===O);
 add("one-observed-failure",R.status==="FAILURE"&&R.compiler_invocations===1&&R.returncode===1);
 add("failed-source-binding",eq(R.source,I.original.pin));
 add("failed-stdout-binding",eq(R.stdout,I.stdout.pin));
 add("failure-no-adoptable-object",R.object===null&&R.adoptable_object===false&&R.standard_axioms_only===false);
 add("exact-retained-limits",R.limits.wall_seconds_per_source===1200&&R.limits.address_space_bytes===6442450944&&R.limits.threads===1);
 const errorLines=[...I.stdout.text.matchAll(/\.lean:(\d+):\d+: error:/g)].map(m=>+m[1]);
 add("eight-retained-error-groups",JSON.stringify(errorLines)===JSON.stringify([89,89,92,93,94,96,97,98]),errorLines);
 for(const n of [2,3,4]){
  add("observed-unreduced-trace-"+n,I.stdout.text.includes("trace ("+n+" + 1)"));
  const expected="  have h"+n+" : Column (trace "+n+") (trace "+(n+1)+")\n      (A.getD "+n+" 0) (B.getD "+n+" 0) (C.getD "+(n-1)+" 0) :=\n    columns "+n+" (by decide) (by omega)\n";
  add("normalized-column-"+n,S.includes(expected));
 }
 add("five-owned-declarations",A.own.length===5&&I.priorOwn.length===5);
 for(const r of A.own){
  const p=I.priorOwn.find(x=>x.name===r.name);
  add("same-type:"+r.name,p&&p.type===r.type);
  add("same-separator:"+r.name,p&&p.separator===r.separator);
  if(r.name!=="run_seventeen_eight_entry")add("unchanged-full:"+r.name,p&&p.full===r.full);
 }
 const header=t=>t.slice(0,t.indexOf("/-- The symmetric"));
 add("header-options-imports-exact",header(O)===header(S));
 add("same-four-print-selectors",JSON.stringify([...O.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]))===JSON.stringify([...S.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]))&&A.prints.length===4);
 add("no-new-axiom-or-admission",!/(^|\s)(axiom|sorry|admit|unsafe|native_decide)\b/m.test(S));
 const sources=new Map(A.whole_sources.map(w=>[w.module,w]));
 for(const w of A.whole_sources){
  add("whole-source:"+w.module,eq(H.pin(w.source_text),w.pin));
  add("source-path:"+w.module,w.path.endsWith(w.module.replaceAll(".","/")+".lean.txt"));
 }
 for(const r of [...A.own,...A.called]){
  const w=sources.get(r.module),label=r.qualified_name,p=r.span;
  const a=p.byte_start??p.start_byte,b=p.byte_end??p.end_byte;
  const at=w?.source_text.indexOf(r.full)??-1;
  add("record-source:"+label,w&&eq(w.pin,r.source));
  add("record-path:"+label,w&&w.path===r.source_file);
  add("record-span:"+label,w&&at>=0&&H.utf8(w.source_text.slice(0,at)).length===a&&H.utf8(w.source_text.slice(0,at+r.full.length)).length===b);
  add("record-reconstruction:"+label,r.type+r.separator+r.body===r.full);
  add("record-full-pin:"+label,eq(H.pin(r.full),r.full_pin));
  add("record-type-pin:"+label,eq(H.pin(r.type),r.type_pin));
  add("record-body-pin:"+label,eq(H.pin(r.body),r.body_pin));
 }
 add("current-not-invoked",A.native_status.current==="NOT_INVOKED");
 add("inverse-current-bound",eq(V.current_source,I.current.pin)&&eq(V.old_source,I.original.pin));
 return {schema:"p196-dual-observed-repair-static-comparison-v1",scope:"SOURCE_AND_METADATA_ONLY",checks,
 counts:{passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},
 invocations:{native:0,physical:0,fixture:0,original_endpoint:0}};
}
