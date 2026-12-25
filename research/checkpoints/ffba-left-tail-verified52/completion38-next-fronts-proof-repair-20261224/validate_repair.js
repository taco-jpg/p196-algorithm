function validate(p,H){
const c=[],ck=(n,b)=>c.push({name:n,pass:!!b});
const a=p["history/source.lean"],b=p["RootEightPhaseSevenNextFronts.lean"],d=JSON.parse(p["exact_delta.json"]),r=JSON.parse(p["history/receipt.json"]),h=JSON.parse(p["all_headers.json"]),deps=JSON.parse(p["dependency_bindings.json"]);
ck("original_pin",H.sha256(a)==="7ccad4c52da71fd670bf62b59e294b17e7e91912ce4a8ddbffa8df43d4738289"&&H.utf8(a).length===11579);
ck("successor_pin",H.sha256(b)==="9a7356fc435f68528fb5a0b65a282493bffcd4259b8c13d8afa2f749d909df95"&&H.utf8(b).length===13031);
ck("receipt_source",r.source_sha256===H.sha256(a)&&r.source_unchanged===true);
ck("receipt_log",r.steps[0].log_sha256===H.sha256(p["history/compile.log"]));
ck("full_log",p["history/compile.log"]==="INTERNAL PANIC: out of memory\n");
ck("compile_only_failure",!r.passed&&r.steps.length===1&&r.steps[0].name==="compile"&&r.steps[0].exit_code===1);
ck("actual_seconds",r.steps[0].seconds===401.78627596);
ck("actual_maxrss",r.steps[0].maxrss_kib===7864596);
ck("runtime_lean",r.lean_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023");
ck("runtime_checker",r.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
ck("four_sites",d.changes.length===4);let f=a;
for(const x of d.changes){ck("unique_before:"+x.site,f.split(x.before).length===2);f=f.replace(x.before,x.after);}ck("forward_exact",f===b);
let inv=b;for(const x of [...d.changes].reverse()){ck("unique_after:"+x.site,inv.split(x.after).length===2);inv=inv.replace(x.after,x.before);}ck("inverse_exact",inv===a);
const ai=H.inspectLeanSource(a),bi=H.inspectLeanSource(b);
ck("imports_exact",JSON.stringify(ai.imports)===JSON.stringify(bi.imports));
ck("audits_exact",bi.audits.length===5&&JSON.stringify(ai.audits)===JSON.stringify(bi.audits));
ck("five_headers",Object.keys(bi.declarations).length===5);
for(const[n,x]of Object.entries(ai.declarations))ck("header:"+n,x.header===bi.declarations[n]?.header&&h.current[n]===x.header&&h.original[n]===x.header);
for(const[n,t]of Object.entries(h.unchanged_predicates))ck("predicate:"+n,a.includes(t)&&b.includes(t));
ck("options_exact",JSON.stringify(a.match(/^set_option .+$/gm))===JSON.stringify(b.match(/^set_option .+$/gm)));
ck("no_resource_increase",b.match(/maxHeartbeats 4000000/g)?.length===2&&b.match(/maxRecDepth 10000/g)?.length===2);
ck("no_global_simp",!(/^\s*simp[^\n]*at\s+\*/m.test(b)));
ck("no_omega",!(/\bomega\b/.test(b)));
ck("no_admission_or_native",!(/(^|\s)(sorry|admit|axiom|unsafe|native_decide|run_tac|evalTactic)(\s|$)/m.test(b)));
ck("same_B_supplier",b.match(/returning_phase10_two_early_branch_complete_sources/g)?.length===1);
ck("same_Q_transports",b.match(/simpa only \[h7word,hUword,List.tail_cons,List.headD_cons\] using hpair/g)?.length===2);
const expected=[
["keep_b10_three","exact Or.inl h10"],["keep_b10_fourteen","exact Or.inr (Or.inl h14)"],
["keep_b10_twelve","exact Or.inr (Or.inr h12)"],["exclude_b10_seventeen","¬ ((17:Nat)≤14)"],
["keep_b12_first","exact Or.inl h3"],["b12_actual_h11","using h11 hu"],["b12_actual_h13","using h13 hu"],
["exclude_b12_sixteen","¬ ((16:Nat)≤14)"],["exclude_b12_seventeen","¬ ((17:Nat)≤16)"],
["b10_pair_only","rcases hthree with h10|h14|h12"],["b12_pair_only","rcases hfour with h3|h8|h15"]];
for(const[n,t]of expected)ck(n,b.includes(t));
for(const x of deps.direct_sources)ck("API:"+x.module,H.sha256(p[x.path])===x.sha256&&H.utf8(p[x.path]).length===x.utf8_bytes);
for(const x of [deps.original_source,deps.original_log,deps.original_receipt])ck("original:"+x.path,H.sha256(p[x.path])===x.sha256&&H.utf8(p[x.path]).length===x.utf8_bytes);
ck("prior_review",H.sha256(p[deps.original_source_review.path])===deps.original_source_review.sha256);
function apply(original,diff,rev){const input=original.split("\n"),dl=diff.split("\n"),out=[];let cur=0;
for(let i=0;i<dl.length;i++){const m=dl[i].match(/^@@ -(\d+),(\d+) \+(\d+),(\d+) @@$/);if(!m)continue;const at=Number(rev?m[3]:m[1])-1;if(at<cur)throw Error("overlap");out.push(...input.slice(cur,at));cur=at;let used=0,emitted=0;
while(i+1<dl.length&&!dl[i+1].startsWith("@@ ")){const line=dl[++i];if(line==="")continue;const tag=rev?(line[0]==="+"?"-":line[0]==="-"?"+":line[0]):line[0],body=line.slice(1);
if(tag===" "||tag==="-"){if(input[cur++]!==body)throw Error("context");used++;}if(tag===" "||tag==="+"){out.push(body);emitted++;}}
if(used!==Number(rev?m[4]:m[2])||emitted!==Number(rev?m[2]:m[4]))throw Error("counts");}
out.push(...input.slice(cur));return out.join("\n");}
ck("diff_forward",apply(a,p["proof_only.diff"],false)===b);ck("diff_inverse",apply(b,p["proof_only.diff"],true)===a);
return{schema:"p196-repair-author-data-validation/v1",status:c.every(x=>x.pass)?"PASS":"FAIL",check_count:c.length,passed:c.filter(x=>x.pass).length,checks:c,execution:{native:0,lean:0,proof:0,intake:0,object_reads:0,numerical_queries:0,ref_mutations:0},limitation:"Text/hash/header/delta validation only. Original log has no source line. No precise panic-site attribution or successor runtime acceptance."};
}
