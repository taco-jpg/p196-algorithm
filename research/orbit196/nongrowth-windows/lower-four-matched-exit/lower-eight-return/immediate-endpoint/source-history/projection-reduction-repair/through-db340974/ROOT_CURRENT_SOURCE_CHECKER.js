function reviewProjectionRepair(old,current,audit,delta,H){
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[],C=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);},e=delta.edits[0];
 C("Exact old source",H.fingerprint(old).git_blob_sha1===delta.before.git_blob_sha1);C("Exact repaired source",H.fingerprint(current).git_blob_sha1===delta.after.git_blob_sha1);C("Exactly one span",delta.edits.length===1&&e.occurrences===1&&old.split(e.before).length===2&&current.split(e.after).length===2);
 C("Complete forward equality",old.replace(e.before,e.after)===current);C("Complete inverse equality",current.replace(e.after,e.before)===old);
 C("Only definitional projection reduction inserted",e.after.replace("    dsimp only <;>\n","")===e.before&&e.before==="    unfold ImmediateEndpointPattern <;>\n    decide\n");
 C("Complete full literal audit unchanged",H.fingerprint(audit).git_blob_sha1==="3ff61be0771ec278e40f1f080b2179411f7bbd5f");
 const commands=s=>s.split("\n").filter(x=>x.startsWith("#"));C("All nine source commands unchanged",eq(commands(old),commands(current))&&commands(current).length===9);
 const headers=s=>[...s.matchAll(/^(?:private )?(?:theorem|def) \w+[\s\S]*?(?::=| where)/gm)].map(x=>x[0]);C("All complete declaration headers unchanged",eq(headers(old),headers(current)));
 C("All imports unchanged",eq(old.match(/^import .+$/gm),current.match(/^import .+$/gm)));
 C("No new proof hole",!/\b(sorry|admit|native_decide)\b|^\s*axiom\s/m.test(current.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
 return{schema:"p196-root-focused-fin-projection-source-review-checks-v1",status:"PASS_CURRENT_EXACT_SOURCE_REPAIR",checks,comparison_count:checks.length,old_closed128_tests_repeated:false,native_execution:0};
}