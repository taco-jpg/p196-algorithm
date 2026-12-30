function review281repair(H,R,old,cur,audit,log,delta,carrier,index,readback,descriptor){
 const checks=[];const add=(name,pass,details)=>{checks.push({name,pass:!!pass,details});if(!pass)throw Error(name);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),fp=H.fingerprint;
 for(const [name,raw,p]of [["baseline",old,delta.baseline],["current",cur,delta.current],["audit",audit,delta.unchanged_full_literal_audit],["log",log,delta.actual_complete_failure_log]])add("whole "+name,eq(fp(raw),p));
 for(const [path,f]of Object.entries(carrier.files)){
  add("whole carrier "+path,eq(fp(f.text),f.pin));
  const e=index.entries.find(e=>e.path===path),r=readback.members.find(e=>e.path===path);
  add("origin and readback "+path,!!e&&!!r&&eq(e.pin,f.pin)&&eq(r.pin,f.pin)&&e.whole_read&&r.whole_read);
 }
 add("four exact groups",delta.groups.length===4);
 let forward=old;
 for(const g of delta.groups){add("exact forward offset "+g.original_line,old.slice(g.old_start,g.old_start+g.before.length)===g.before);}
 for(const g of [...delta.groups].sort((a,b)=>b.old_start-a.old_start))forward=forward.slice(0,g.old_start)+g.after+forward.slice(g.old_start+g.before.length);
 add("whole forward reconstruction",forward===cur);
 let inverse=cur;
 for(const g of delta.groups)add("exact inverse offset "+g.original_line,cur.slice(g.new_start,g.new_start+g.after.length)===g.after);
 for(const g of [...delta.groups].sort((a,b)=>b.new_start-a.new_start))inverse=inverse.slice(0,g.new_start)+g.before+inverse.slice(g.new_start+g.after.length);
 add("whole inverse reconstruction",inverse===old);
 const ds=s=>[...s.matchAll(/^(?:private )?(?:def|theorem)\s+(\w+)/gm)].map(x=>x[1]),names=ds(old);
 add("all37 original declarations",names.length===37&&eq(names,ds(cur)));
 const changed=delta.groups.map(g=>g.declaration);
 add("all37 declaration headers exact",names.every(n=>R.declaration(old,n).header===R.declaration(cur,n).header));
 add("all33 other bodies exact",names.filter(n=>!changed.includes(n)).every(n=>R.declaration(old,n).body===R.declaration(cur,n).body));
 for(const g of delta.groups){const a=R.declaration(old,g.declaration),b=R.declaration(cur,g.declaration);add("only exact current body edit "+g.declaration,a.body.replace(g.before.trim(),g.after.trim())===b.body);}
 const publicName="same_selected_five_three_three_two_residual",a=R.declaration(old,publicName),b=R.declaration(cur,publicName);
 add("original22/full result retained",a.groups.length===22&&eq(a.groups,b.groups)&&a.result===b.result);
 const queries=s=>s.split("\n").filter(l=>/^#(?:check|print axioms) /.test(l));
 add("source2 unchanged",queries(cur).length===2&&eq(queries(old),queries(cur)));add("full audit2 unchanged body",queries(audit).length===2);
 add("imports options namespace unchanged",old.slice(0,old.indexOf("private theorem"))===cur.slice(0,cur.indexOf("private theorem")));
 const closed=[
 ["low011_high010_cut",["rcases seven_to_nine_cases","rcases bit_cases a","rcases bit_cases b","rcases bit_cases c","cases tRow","cases rRow"]],
 ["low011_high101_Qnine",["rcases nine_eighteen_cases","rcases bit_cases a","rcases bit_cases b","rcases bit_cases c","cases tRow","cases rRow"]],
 ["four_future_C_nine",["rcases bit_cases e","rcases bit_cases f","cases row"]]
 ];
 for(const[n,need]of closed){const d=R.declaration(cur,n);add("all scalar variables closed before decide "+n,need.every(x=>d.body.includes(x))&&d.body.endsWith("first | omega | decide"));add("only kernel decide fallback "+n,delta.groups.find(g=>g.declaration===n).after===delta.groups.find(g=>g.declaration===n).before.replace("<;> omega","<;> first | omega | decide"));}
 add("existing p is same m+1",cur.includes("  let p := m+1\n"));
 const left=R.normalizer({})(R.parse("let p := m+1\nU (m+1)+1=9")),right=R.normalizer({})(R.parse("let p := m+1\nU p+1=9"));
 add("emission alias definitionally exact",eq(left,right));
 add("new emission uses actual lower fact",cur.includes("have emission : U p+1=9 := lower.2\n        have clash : 13+1=9 := by simpa only [uThirteen] using emission"));
 const errors=[...log.matchAll(/Core\.lean:(\d+):(\d+): error:/g)].map(m=>+m[1]);
 add("complete exact4 actual locations",eq(errors,[162,230,241,658]));
 for(const line of errors)add("actual error mapped "+line,delta.groups.filter(g=>g.original_line===line).length===1);
 add("descriptor current pins exact",eq(descriptor.source,fp(cur))&&eq(descriptor.full_audit,fp(audit))&&eq(descriptor.original_full_log,fp(log)));
 add("no new admission or caller premise",descriptor.current_genuine_peer===null&&descriptor.native_admission===null&&a.header===b.header);
 add("no trust-bypass tactic inserted",delta.groups.every(g=>!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(g.after)));
 return{schema:"p196-source281repair01-genuine-focused-comparisons-v1",passed:checks.length,failed:0,checks,old_suites_rerun:0,author_suite_rerun:0,native:0,candidate_changes:0};
}
