function checkDualBranchRepair(I,H) {
 const checks=[],add=(id,pass,detail)=>checks.push({id,pass:!!pass,detail});
 const eq=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const old=I.old.text,cur=I.current.text,d=I.inverse.regions[0],A=I.api;
 add("old-pin",eq(H.pin(old),I.old.pin));add("current-pin",eq(H.pin(cur),I.current.pin));
 add("single-region",I.inverse.regions.length===1);
 add("exact-forward",old.replace(d.before,d.after)===cur);
 add("exact-reverse",cur.replace(d.after,d.before)===old);
 add("exact-start",H.utf8(old.slice(0,old.indexOf(d.before))).length===d.start_byte);
 add("one-failed-source02-call",I.result.value.compiler_invocations===1&&I.result.value.returncode===1&&I.result.value.status==="FAILURE");
 add("source02-binding",eq(I.result.value.source,I.old.pin));
 add("source02-no-object",I.result.value.object===null&&!I.result.value.adoptable_object);
 add("source02-stdout",eq(I.result.value.stdout,I.stdout.pin)&&eq(H.pin(I.stdout.text),I.stdout.pin));
 add("source02-result",eq(H.pin(I.result.text),I.result.pin));
 add("two-only-error-branches",JSON.stringify([...I.stdout.text.matchAll(/\.lean:(\d+):\d+: error:/g)].map(m=>+m[1]))==="[95,95]");
 const bits=[["l2Cases","(trace 2).loB","lb2"],["h3Cases","(trace 3).hiB","hb3"],["h4Cases","(trace 4).hiB","hb4"]];
 for(const [n,t,b] of bits)add("existing-binary-split:"+n,cur.includes("have "+n+" : "+t+" = 0 ∨ "+t+" = 1 := by omega")&&old.includes("have "+b+" :="));
 add("unchanged-bounded-entry-call",d.after.includes("rcases prefix_B_third A B C trace hp with b8 | b17"));
 add("all-four-prior-prints-exact",JSON.stringify([...old.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]))===JSON.stringify([...cur.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1])));
 add("unchanged-header-options",old.slice(0,old.indexOf("def DualTrap"))===cur.slice(0,cur.indexOf("def DualTrap")));
 add("no-admissions-or-axiom-definitions",!/(^|\s)(sorry|admit|axiom|unsafe|native_decide)\b/m.test(cur));
 const wm=new Map(A.whole_sources.map(w=>[w.module,w]));
 for(const w of A.whole_sources)add("whole-source:"+w.module,eq(H.pin(w.source_text),w.pin));
 for(const r of A.own){
  const p=I.priorOwn.find(x=>x.name===r.name);
  add("same-type:"+r.name,p&&p.type===r.type);
  if(r.name!=="run_seventeen_eight_entry")add("same-full:"+r.name,p&&p.full===r.full);
 }
 for(const r of [...A.own,...A.called]){
  const w=wm.get(r.module),at=w?.source_text.indexOf(r.full)??-1,sp=r.span;
  add("source-binding:"+r.qualified_name,w&&eq(r.source,w.pin)&&r.source_file===w.path);
  add("span:"+r.qualified_name,w&&at>=0&&H.utf8(w.source_text.slice(0,at)).length===(sp.byte_start??sp.start_byte)&&H.utf8(w.source_text.slice(0,at+r.full.length)).length===(sp.byte_end??sp.end_byte));
  add("full-reconstruct:"+r.qualified_name,r.type+r.separator+r.body===r.full);
  add("full-pin:"+r.qualified_name,eq(H.pin(r.full),r.full_pin));
  add("type-pin:"+r.qualified_name,eq(H.pin(r.type),r.type_pin));
  add("body-pin:"+r.qualified_name,eq(H.pin(r.body),r.body_pin));
 }
 return {schema:"p196-dual-branch-repair-static-comparison-v1",checks,counts:{passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},invocations:{native:0,physical:0,fixture:0,original_endpoint:0}};
}
