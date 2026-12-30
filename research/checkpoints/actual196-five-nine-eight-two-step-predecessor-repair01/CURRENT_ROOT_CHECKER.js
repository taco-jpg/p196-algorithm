function reviewRepair296(H){
 const fp=H.fingerprint,eq=(a,b)=>H.canon(a)===H.canon(b),fs=load("source296r1_files"),get=p=>fs.find(f=>f.path===p).content,source=get("source/Actual196FiveNineEightTwoStepPredecessorCore.lean.txt"),old=load("source296"),audit=load("audit296"),delta=JSON.parse(get("EXACT_SOURCE_DELTA.json")),checks=[];
 const C=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);};
 C("Five exact current repair artifacts",fs.length===5&&fs.every(f=>eq(fp(f.content),f.pin)));
 C("Original source and complete actual compiler log",eq(fp(old),delta.original)&&eq(fp(load("owner296_compiler_log")),delta.actual_failure_log));
 C("Complete unchanged full audit",eq(fp(audit),delta.unchanged_full_audit));
 let forward=old;for(const c of delta.changes){C("Exact forward occurrence "+c.label,forward.split(c.before).length-1===c.occurrences);forward=forward.split(c.before).join(c.after);}
 C("Whole exact repair and current source pin",forward===source&&eq(fp(source),delta.current));
 let inverse=source;for(const c of [...delta.changes].reverse()){if(inverse.split(c.after).length-1!==c.occurrences)throw Error("Inverse occurrence "+c.label);inverse=inverse.split(c.after).join(c.before);}
 C("Whole inverse exactly original failed source",inverse===old&&delta.changes.length===9);
 const types=s=>[...s.matchAll(/^theorem\s+(\w+)/gm)].map(m=>{const end=s.indexOf(" := by",m.index);if(end<0)throw Error("Unbounded public type");return{name:m[1],type:s.slice(m.index,end)};});
 C("Both complete public statements literal unchanged",eq(types(source),types(old))&&types(source).length===2);
 C("All source query commands unchanged",eq([...source.matchAll(/^#(?:check|print axioms) .+$/gm)].map(m=>m[0]),[...old.matchAll(/^#(?:check|print axioms) .+$/gm)].map(m=>m[0])));
 C("All imports and Lean options unchanged",eq(source.split("\n").filter(l=>/^(import|set_option) /.test(l)),old.split("\n").filter(l=>/^(import|set_option) /.test(l))));
 const names=["actual_width_four_positive","nongrowing_prefix","prefix_four","growing_four_frame","prefix_two"],api=load("source296_structure");
 C("Every selected qualified API is defined in actual accepted structure source",fp(api).git_blob_sha1==="618e22904cdfe5b1c7b977622368ec87ecc10c6d"&&api.includes("namespace Actual196FourteenSourceEighteenZeroReturn")&&names.every(n=>new RegExp("^(?:(?:private|protected) )?(?:theorem|def|abbrev|lemma) "+n+"\\b","m").test(api)));
 C("Exactly six intended qualified API calls",names.reduce((n,x)=>n+source.split("Actual196FourteenSourceEighteenZeroReturn."+x).length-1,0)===6);
 C("No holes, new axioms or native decision shortcut",!/\b(sorry|admit|native_decide)\b/.test(source)&&!/^\s*axiom\s/m.test(source));
 const result={schema:"p196-source296-repair01-genuine-root-comparisons-v1",status:"PASS_CURRENT_EXACT_SYNTAX_AND_API_REPAIR_REQUIRES_NATIVE",checks,comparisons:checks.length,source:fp(source),full_audit:fp(audit),original:fp(old),actual_failure_log:fp(load("owner296_compiler_log")),retained_source_peer:fp(load("peer296")),public_interfaces:[10,6],source_queries:4,audit_queries:4,literal_declarations:2,old_suites_repeated:0,native_execution:0};
 store("source296r1",source);store("audit296r1",audit);store("source296r1_delta",delta);store("source296r1_root_evidence",result);return result;
}