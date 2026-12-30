module.exports = function verify(input,H) {
const checks=[],failures=[];
function check(name,ok){checks.push({name,ok:!!ok});if(!ok)failures.push(name);}
const api=input.api,c=input.closure;
check("exact source pin",H(input.source).git_blob===api.source.git_blob);
check("exact audit pin",H(input.audit).git_blob===api.audit.git_blob);
const ep=api.endpoints[0];
check("complete public type",input.source.includes("theorem "+ep.name+ep.raw_type+" := by"));
check("complete imported caller",input.audit.includes(ep.raw_type+" := by"));
check("nineteen original inputs",ep.explicit_callers.join(" ")==="k K f j z q r v L M h e u vv dd cc N i history");
check("entire old result retained",input.source.includes(api.entire_parent_conclusion));
check("complete old audit retained",input.audit.startsWith(input.parent_audit.replace("import P196.Actual196NongrowthAdjacency.S9ZeroBranchFivePairNinthAttachment","import "+api.module)));
check("no proof placeholders",! /\b(sorry|admit|native_decide)\b/.test(input.source));
check("no custom axiom",! /\baxiom\s+\w/.test(input.source));
check("no new canonical witness selection",! /previous_columns|actual_seven_predecessor|Classical.choose/.test(input.source));
check("original admissibility parity",input.source.includes("ad.2.2.2.2 7")&&input.source.includes("ad.2.2.2.2 8"));
const all=c.accepted_providers.concat(c.pending_dependencies),map=new Map(all.map(x=>[x.module,x]));
const holes=[],cycles=[],seen=new Set(),active=new Set();let edges=0;
for(const n of all)for(const i of n.imports||[])if(i.startsWith("P196.")){edges++;if(!map.has(i))holes.push([n.module,i]);}
function visit(n){if(active.has(n)){cycles.push(n);return;}if(seen.has(n))return;seen.add(n);active.add(n);for(const i of map.get(n)?.imports||[])if(map.has(i))visit(i);active.delete(n);}
for(const r of c.direct_imports)visit(r);
check("complete exact import graph",all.length===131&&edges===214&&seen.size===131&&holes.length===0&&cycles.length===0);
check("accepted/pending separation",c.accepted_providers.length===108&&c.pending_dependencies.length===23&&c.pending_dependencies.every(x=>x.status==="SOURCE_ONLY_UNCOMPILED"));
const guards=[...input.tenth_source.matchAll(/\| (?:\d+|_) => ⟨([67]),(\d+),(\d+)⟩/g)].map(m=>m.slice(1).map(Number));
const part=input.tenth_source.slice(input.tenth_source.indexOf("def tenthAllowed"),input.tenth_source.indexOf("private theorem checked_tenth_table"));
const allowed=[...part.matchAll(/\| (?:\d+|_) => (\[[\d,]+\])/g)].map(m=>JSON.parse(m[1]));
check("literal original guard table",JSON.stringify(guards)===JSON.stringify(input.overlap.triples));
check("literal original tenth table",JSON.stringify(allowed)===JSON.stringify(input.overlap.allowed));
function compatible(N,q){return q.every((v,j)=>{const k=N-1-j;return k>=q.length||(v===q[k]&&(k!==j||v%2===0));});}
for(const r of input.overlap.report){const nr=[],tr=[];guards.forEach(([i,a,b],row)=>{const q=input.overlap.profiles[i].concat(a,b);if(compatible(r.N,q))nr.push([row,i,a,b]);allowed[row].forEach(d=>{if(compatible(r.N,q.concat(d)))tr.push([row,i,a,b,d]);});});check("literal overlap width "+r.N,JSON.stringify([nr,tr])===JSON.stringify([r.ninth,r.tenth]));}
function bigStep(q){let n=0n,p=1n;for(const a of q){n+=BigInt(a)*p;p*=10n;}const d=n.toString().split("").reverse().map(Number);return d.map((a,j)=>a+d[d.length-1-j]);}
for(const r of input.full.results){let q=r.initial;for(const t of r.trace){q=bigStep(q);check("full width "+r.N+" guard "+r.guard+" step "+t.step,JSON.stringify(q)===JSON.stringify(t.word));}}
return {schema:"ROOT95_SMALL_WIDTH_SOURCE_PREPARATION_V1",status:"SOURCE_ONLY_UNCOMPILED",checks,passed:checks.length-failures.length,failed:failures.length,failures,native_invocations:0,accepted_provider_replays:0,source_pin:H(input.source),audit_pin:H(input.audit)};
};
