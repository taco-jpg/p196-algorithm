function verifyCriticalAncestryFirstPrefixRepairSource(I,U) {
"use strict";
const checks=[];function c(ok,label){if(!ok)throw new Error(label);checks.push({label,status:"PASS"});}
const id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function whole(x,label){c(typeof x.body==="string",label+" complete body");const r=id(x.body);U.assertIdentity(r,x.record,label);c(true,label+" exact identity");return x.body;}
c(I.schema==="p196-critical-ancestry3-first-prefix-proof-repair-source-input-v1","input schema");
const before=whole(I.before,"old e573 source"),after=whole(I.after,"selected f9b source"),audit=whole(I.audit,"literal imported audit");
whole(I.utility,"byte utility");
c(I.before.record.computed_git_blob==="e5731216bd821564a1c704d19e0362e6a25922c5","literal old source");
c(I.after.record.computed_git_blob==="f9b3159c7701e5cb7d22c544ad09976e1a33ad6b","literal selected source");
c(I.audit.record.computed_git_blob==="6b2ed1b2d33c7bc79eb0ec06e1021a803f1b80b0","literal audit");
const V=I.inverse;c(V.counts.pairs===1&&V.counts.stages===3&&V.counts.positions===67,"one pair / three stages / sixty-seven positions");
let carried=before,positions=0;
for(let n=0;n<V.stages.length;n++){
 const s=V.stages[n];whole(s.before,"stage "+n+" before");whole(s.after,"stage "+n+" after");c(carried===s.before.body,"stage "+n+" exact predecessor");
 let f=s.before.body;const es=s.edits.slice().sort((a,b)=>b.offset_utf16-a.offset_utf16);
 let prior=f.length+1;
 for(const e of es){c(Number.isSafeInteger(e.offset_utf16)&&e.offset_utf16>=0&&e.offset_utf16+e.removed.length<=prior,"stage "+n+" nonoverlapping position "+e.offset_utf16);c(f.slice(e.offset_utf16,e.offset_utf16+e.removed.length)===e.removed,"stage "+n+" removed bytes "+e.offset_utf16);f=f.slice(0,e.offset_utf16)+e.inserted+f.slice(e.offset_utf16+e.removed.length);prior=e.offset_utf16;positions++;}
 c(f===s.after.body,"stage "+n+" complete forward inverse");
 let delta=0;const rev=s.edits.slice().sort((a,b)=>a.offset_utf16-b.offset_utf16).map(e=>{const x={at:e.offset_utf16+delta,...e};delta+=e.inserted.length-e.removed.length;return x;}).sort((a,b)=>b.at-a.at);
 for(const e of rev){c(f.slice(e.at,e.at+e.inserted.length)===e.inserted,"stage "+n+" inserted bytes "+e.offset_utf16);f=f.slice(0,e.at)+e.removed+f.slice(e.at+e.inserted.length);}
 c(f===s.before.body,"stage "+n+" complete reverse inverse");carried=s.after.body;
}
c(positions===67&&carried===after,"all positioned changes close exactly");
const first="theorem nongrowing_predecessor_prefix";
c(before.slice(0,before.indexOf(first))===after.slice(0,after.indexOf(first)),"entire imports/options/private-helper prefix unchanged");
const declarations=s=>Array.from(s.matchAll(/^theorem\s+(\w+)/gm),m=>m[1]);
c(same(declarations(before),declarations(after))&&declarations(after).length===2,"two unchanged public declarations");
c(I.types.full_statements.length===2&&same(I.api.argument_counts,[6,6])&&I.api.explicit_arguments===12,"two full-six endpoints and twelve arguments");
for(const t of I.types.full_statements){
 c(before.includes(t.public_header+" := by")&&after.includes(t.public_header+" := by"),t.endpoint+" exact public header");
 c(audit.includes(t.full_block),t.endpoint+" complete unchanged imported caller");
 c(t.audit_git_blob===I.audit.record.computed_git_blob&&t.explicit_arguments===6,t.endpoint+" audit identity and arity");
 const name=t.endpoint.split(".").pop(),startB=before.indexOf("theorem "+name),startA=after.indexOf("theorem "+name);
 const tailB=before.indexOf("\n  exact ⟨",startB),tailA=after.indexOf("\n  exact ⟨",startA);
 const endB=before.indexOf("\n\n",tailB+1),endA=after.indexOf("\n\n",tailA+1);
 c(tailB>startB&&tailA>startA&&before.slice(tailB,endB)===after.slice(tailA,endA),t.endpoint+" final construction unchanged");
}
const prints=s=>s.split("\n").filter(x=>x.startsWith("#print "));
c(same(prints(before),prints(after))&&prints(after).length===2,"both literal axiom queries preserved");
c(!/^\s*(?:axiom|opaque|constant)\b/m.test(after)&&!/\b(?:sorry|admit|sorryAx)\b/.test(after),"no placeholder or added axiom");
c(!/\b(?:clear_except|set_option)\b/.test(after.slice(after.indexOf(first))),"no special clearing tactic or public-body option change");
c(V.stages[0].edits.length===2,"two list-decomposition changes");
for(const e of V.stages[0].edits){c((e.inserted.match(/^  clear hp\d?$/gm)||[]).length===6,"each superseded list equality cleared");c((e.inserted.match(/List\.cons\.inj/g)||[]).length===6,"six scalar extractions retained");}
c(V.stages[1].edits.length===48,"forty-eight direct guard sites");
for(const e of V.stages[1].edits){
 c(e.removed.includes("by omega")&&!e.inserted.includes("omega"),"guard removes ambient omega "+e.offset_utf16);
 const ms=Array.from(e.inserted.matchAll(/by decide : (\d+) ([<≤]) 6/g));
 c(ms.length===1,"one explicit finite width witness "+e.offset_utf16);
 const v=Number(ms[0][1]);c(ms[0][2]==="<"?v<6:v<=6,"valid finite guard "+e.offset_utf16);
 c(e.inserted.includes(" hL)")&&e.inserted.replace(/\(by decide\)/g,"").includes("Nat."),"width proof uses hL directly "+e.offset_utf16);
}
c((before.match(/\bomega\b/g)||[]).length===74&&(after.match(/\bomega\b/g)||[]).length===21,"omega calls seventy-four to twenty-one");
c(V.stages[2].edits.length===17&&V.retained_local_contexts.length===17,"seventeen isolated scalar goals");
const seen=new Set();
for(const x of V.retained_local_contexts){
 const key=x.theorem+":"+x.local_goal;c(!seen.has(key),"unique isolated goal "+key);seen.add(key);
 c(new Set(x.original_context).size===x.original_context.length,"unshadowed local context "+key);
 c(new Set(x.retained).size===x.retained.length&&new Set(x.cleared).size===x.cleared.length,"unique retained and cleared names "+key);
 c(x.retained.includes("q")&&x.retained.includes("L")&&x.retained.length<=12,"at most ten scalar hypotheses plus q/L "+key);
 c(x.retained.every(z=>x.original_context.includes(z))&&x.cleared.every(z=>x.original_context.includes(z)),"all proof names exist "+key);
 c(x.retained.every(z=>!x.cleared.includes(z))&&same(x.original_context.filter(z=>!x.cleared.includes(z)).slice().sort(),x.retained.slice().sort()),"exact local-context partition "+key);
 const p=after.indexOf("theorem "+x.theorem),g=after.indexOf("have "+x.local_goal+" :",p),stop=after.indexOf("\n  ",g+1);
 c(g>p,"named scalar goal exists "+key);
 const omega=after.indexOf("    omega",g),block=after.slice(g,omega);
 const names=Array.from(block.matchAll(/^    clear (.+)$/gm)).flatMap(m=>m[1].split(" "));
 c(same(names,x.cleared),"literal reverse-order clear list "+key);
 c(omega>g&&!block.includes("\n  exact")&&!block.includes("\n  rcases"),"clearing is inside one subproof "+key);
}
c(I.root_supplied_failure.stderr.body==="INTERNAL PANIC: out of memory\n","genuine Root-supplied diagnostic text");
whole(I.root_supplied_failure.stderr,"Root-supplied stderr");
c(I.root_supplied_failure.accepted_objects===0&&I.root_supplied_failure.accepted_endpoints===0,"failed attempt receives no accepted result");
c(I.root_supplied_failure.process_wall_original_lexeme==="153.95206555099998"&&I.root_supplied_failure.process_cpu_original_lexeme==="140.23218999999997","process cost lexemes retained without total inference");
c(Object.values(I.operations).every(x=>x===0),"source-only operation boundary");
return {schema:"p196-critical-ancestry3-first-prefix-repair-source-checks-v1",status:"PASS_SOURCE_ONLY_NATIVE_UNVERIFIED",check_count:checks.length,checks,selected_source:I.after.record,unchanged_audit:I.audit.record,public_endpoints:2,explicit_arguments:12,inverse:{pairs:1,stages:3,positions:67},operations:{source_gate_invocations:1,native_runs:0,Lean_compilations:0,provider_original_requests:0,old_source_gate_reruns:0},qualification:"The source/inverse/interface checks validate the focused repair construction. They do not execute Lean or establish native proof acceptance or successful memory behavior."};
}