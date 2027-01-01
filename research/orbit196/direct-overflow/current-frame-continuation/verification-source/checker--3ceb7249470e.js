return function check(input,H){
const checks=[]; const ck=(name,ok)=>checks.push({name,ok:!!ok});
const r=input.refs,b=input.bodies;
for(const [k,p] of Object.entries(r)){const q=H.pin(b[p.git_blob]);ck("whole:"+k,q.git_blob===p.git_blob&&q.sha256===p.sha256&&q.bytes===p.bytes);}
const old=b[r.old_source.git_blob],s=b[r.source.git_blob],op=JSON.parse(b[r.old_plan.git_blob]),p=JSON.parse(b[r.plan.git_blob]);
const anchor="    have shortC := congrArg (fun w : List Nat => w.take 3) headC\n",add="    change (wordPrefix (columnSum c C) 7).take 3 = [1,15,5] at shortC\n";
ck("single measured insertion",old.split(anchor).length===2&&s===old.replace(anchor,anchor+add));
ck("exact inverse",s.split(add).length===2&&s.replace(add,"")===old);
ck("failure at intended proof",b[r.failure.git_blob].includes(":235:8: error: tactic 'rewrite' failed")&&b[r.failure.git_blob].includes("shortC : (fun w => List.take 3 w)"));
ck("old source entered and failed",JSON.parse(b[r.completion.git_blob]).accepted===false);
const t=p.targets[0],ot=op.targets[0];
ck("target pin",t.source.git_blob===r.source.git_blob);
for(const k of ["imports","audit","imported_audit","theorem_endpoints","definition_endpoints","query_names","full_theorem_count","predicate_bodies","full_literal_declarations","contracts"])ck("unchanged target:"+k,JSON.stringify(t[k])===JSON.stringify(ot[k]));
for(const k of ["providers","pending_providers","graph","topological_order","standard_roots","provider_count","node_count","project_import_edges","ordered_native_events"])ck("unchanged plan:"+k,JSON.stringify(p[k])===JSON.stringify(op[k]));
ck("literal public claim retained",s.includes(ot.contracts[0].header));
ck("no forbidden admission",!(/\b(?:sorry|admit|axiom|native_decide)\b/).test(s));
ck("native entries zero",p.parents.measured_queue4_rewrite_repair.new_source_native_entries===0);
return {checks,passed:checks.filter(x=>x.ok).length,failed:checks.filter(x=>!x.ok).length,native_calls:0,qualification:"Static exact repair review only; Lean compilation remains required."};};