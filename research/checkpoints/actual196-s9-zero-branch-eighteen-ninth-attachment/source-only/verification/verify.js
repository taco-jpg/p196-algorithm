module.exports=function verify(input,H){
 const checks=[],failures=[];function ck(name,ok){checks.push({name,ok:!!ok});if(!ok)failures.push(name);}
 const a=input.api,s=input.source,u=input.audit,c=input.closure,ep=a.endpoints[0];
 ck("source identity",H(s).git_blob===a.source.git_blob);ck("audit identity",H(u).git_blob===a.audit.git_blob);
 ck("complete public type in source",s.includes("theorem "+ep.name+ep.raw_type+" := by"));
 ck("complete public type in imported audit",u.includes("example"+ep.raw_type+" := by"));
 ck("nineteen original inputs",ep.explicit_callers.join(" ")==="k K f j z q r v L M h e u vv dd cc N i history");
 ck("no extra public guard",!ep.raw_type.includes("(final_live :")&&a.extra_caller_premises===0);
 for(const p of a.entire_parent_conclusions)ck("entire parent result "+p.name,ep.raw_type.includes(p.body));
 for(const p of a.imported_interfaces)ck("full imported interface "+p.name,u.includes(p.raw_type));
 ck("same canonical clock/map cut",s.includes("(k-9-1) N cc (by omega) can actualDead"));
 ck("original history used for final guard",s.includes("k K f j z q r v L M h e u vv dd cc N i history removed"));
 ck("no proof placeholders",! /\b(sorry|admit|native_decide)\b/.test(s));
 ck("no custom axioms",! /\baxiom\s+\w/.test(s));
 ck("no replacement predecessor",! /previous_columns|Classical.choose|actual_seven_predecessor/.test(s));
 for(const d of a.definitions){ck("full local definition "+d.name,s.includes(d.declaration));ck("definition pin "+d.name,H(d.declaration).git_blob===d.declaration_pin.git_blob);}
 const all=c.accepted_providers.concat(c.pending_dependencies),map=new Map(all.map(x=>[x.module,x])),holes=[],cycles=[],seen=new Set(),active=new Set();let edges=0;
 function walk(n){if(active.has(n)){cycles.push(n);return;}if(seen.has(n))return;seen.add(n);active.add(n);for(const im of map.get(n)?.imports||[])if(im.startsWith("P196.")){edges++;if(!map.has(im))holes.push([n,im]);else walk(im);}active.delete(n);}
 for(const n of c.direct_imports)walk(n);
 ck("exact closed import graph",seen.size===134&&edges===220&&!holes.length&&!cycles.length);
 ck("accepted and pending remain distinct",c.accepted_providers.length===108&&c.pending_dependencies.length===26&&c.pending_dependencies.every(x=>x.status==="SOURCE_ONLY_UNCOMPILED"));
 function body(d){if(!d)throw Error("Missing declaration record");if(d.full_body||d.body)return d.full_body||d.body;const text=d.declaration||d.complete;if(typeof text!=="string")throw Error("Unknown declaration schema");return text.slice(text.indexOf(":=")+2).trim();} function tuples(t){return JSON.parse(t.split("(").join("[").split(")").join("]"));}
 function lists(t,n){const fallback=t.match(/\| _ => (\[[\d,]*\])/);const rows=Array.from({length:n},()=>fallback?JSON.parse(fallback[1]):[]);for(const m of t.matchAll(/\| (\d+) => (\[[\d,]*\])/g))rows[+m[1]]=JSON.parse(m[2]);return rows;}
 const ap=input.parentApi,fp=input.finalApi,ip=input.inverseApi;
 const pairText=body(ap.correlated_definitions.find(x=>x.name==="ninthPair")),pair=[];
 for(const m of pairText.matchAll(/\| (\d+|_) => ⟨⟨(\d+),by decide⟩,(\d+)⟩/g))pair[m[1]==="_"?8:+m[1]]=[+m[2],+m[3]];
 const prior=lists(body(ap.definitions.find(x=>x.name==="survivingNinth")),9),actual=lists(body(a.definitions.find(x=>x.name==="eighteenNinth")),9),four=lists(body(a.definitions.find(x=>x.name==="retainedFourEighth")),9);
 const profileText=body(ap.inherited_definitions.find(x=>x.name==="convergenceProfile")),prefix=[];
 for(const line of profileText.split("\n")){const id=line.match(/\| (\d+|_) =>/);if(!id)continue;const words=[...line.matchAll(/\[[\d,]+\]/g)].map(x=>JSON.parse(x[0]));if(words.length===4)prefix[id[1]==="_"?8:+id[1]]=words[3];}
 const deadWords=JSON.parse(body(ip.definitions.find(x=>x.name==="deadProfileSevenNinthWords")));
 const deadTriples=tuples(body(fp.definitions.find(x=>x.name==="removedGuardTriples")));
 ck("same literal final-dead guard",JSON.stringify(deadTriples)===JSON.stringify(tuples(body(a.definitions.find(x=>x.name==="finalEdgeDeadTriples")))));
 const expected=[],observed=[];let before=0;
 for(let r=0;r<9;r++){const [i,x]=pair[r];for(const b of prior[r]){before++;if(!deadTriples.some(t=>JSON.stringify(t)===JSON.stringify([i,x,b]))&&!deadWords.some(t=>JSON.stringify(t)===JSON.stringify(prefix[i].concat(x,b))))expected.push([i,x,b]);}for(const b of actual[r]){observed.push([i,x,b]);ck("four-pair membership "+r+"/"+b,four[i].includes(x));}}
 ck("twenty-five original cases",before===25);ck("exact eighteen join",JSON.stringify(expected)===JSON.stringify(observed)&&observed.length===18);
 ck("published exact triples",JSON.stringify(observed)===JSON.stringify(input.data.remaining_triples));
 const guards=fp.whole_previous_api.definitions.find(x=>x.name==="tenthGuard").declaration;
 const guard=[...guards.matchAll(/\| (?:\d+|_) => ⟨([67]),(\d+),(\d+)⟩/g)].map(m=>m.slice(1).map(Number));
 const final=lists(body(fp.definitions.find(x=>x.name==="finalTenthAllowed")),25),pairs=[];
 guard.forEach((t,r)=>{if(observed.some(x=>JSON.stringify(x)===JSON.stringify(t)))for(const y of final[r])pairs.push([r,y]);});
 ck("twenty-five original tenth guards",guard.length===25);ck("exact213 tenth join",pairs.length===213&&JSON.stringify(pairs)===JSON.stringify(input.data.remaining_tenth_pairs));
 ck("three finite Lean versions",["exact_eighteen","exact_tenth_pairs","exact_tenth_count"].every(n=>input.combination.includes("theorem "+n)));
 return {schema:"ROOT95_SAME_EIGHTEEN_PREPARATION_V1",status:"SOURCE_ONLY_UNCOMPILED",checks,passed:checks.length-failures.length,failed:failures.length,failures,source:H(s),audit:H(u),native_invocations:0,original_forward_evaluations:0,inverse_evaluations:0,accepted_provider_replays:0};
};
