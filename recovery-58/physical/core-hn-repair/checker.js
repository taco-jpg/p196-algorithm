return function(H,inputRaw,rawByRole){
"use strict";
const I=JSON.parse(inputRaw),checks=[];
function check(name,condition){if(!condition)throw Error(name);checks.push(name);}
function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function whole(name,raw,pin){const p=H.pin(raw);check(name+":bytes",p.bytes===pin.bytes);check(name+":SHA256",p.sha256===pin.sha256);check(name+":Git",p.git_blob===pin.git_blob);}
function tree(entries){
 const cmp=(a,b)=>{for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;};
 const list=entries.slice().sort((a,b)=>cmp(H.utf8(a.path+(a.type==="tree"?"/":"\0")),H.utf8(b.path+(b.type==="tree"?"/":"\0")))),parts=[];let len=0;const seen=new Set();
 for(const e of list){if(seen.has(e.path)||e.path.includes("/")||!/^[0-9a-f]{40}$/.test(e.sha))throw Error("TREE_DOMAIN");seen.add(e.path);const a=H.utf8(e.mode.replace(/^0+/,"")+" "+e.path+"\0"),b=new Uint8Array(20);for(let k=0;k<20;k++)b[k]=parseInt(e.sha.slice(k*2,k*2+2),16);parts.push(a,b);len+=a.length+20;}
 const h=H.utf8("tree "+len+"\0"),bytes=new Uint8Array(h.length+len);bytes.set(h);let at=h.length;for(const p of parts){bytes.set(p,at);at+=p.length;}return H.sha1(bytes);
}
const expectedRoles=["pair","plan","tree-proof","stdout","prior_cores","prior_overflow","current_overflow"];
check("exact seven external roles",same(Object.keys(I.roles),expectedRoles)&&same(Object.keys(rawByRole).sort(),expectedRoles.slice().sort()));
for(const role of expectedRoles)whole("whole:"+role,rawByRole[role],I.roles[role]);
const P=JSON.parse(rawByRole.pair),plan=JSON.parse(rawByRole.plan),N=JSON.parse(rawByRole["tree-proof"]);
whole("source before",P.before.body,P.before);whole("source after",P.after.body,P.after);
check("exact physical path",P.path==="lean/P196/DigitCarry/RunDynamics/BandBudgets/Cores.lean");
check("exact before",P.before.git_blob==="61921fa4f83adc74567ffb894a1c3e5790b0d94e"&&P.before.bytes===6951);
check("exact after",P.after.git_blob==="9d7a078f192f2da0fce36bbc02acaa6cbab96ebc"&&P.after.bytes===6966);
const anchor="theorem F_regular (s : Nat) (hs : s≤18) (hn : s≠9) :\n    F s≤18 ∧ F s≠9 ∧ F s%2=0 := by\n",added="  have _ := hn\n";
check("unique unchanged public header",P.before.body.split(anchor).length===2&&P.after.body.split(anchor).length===2);
const pos=P.before.body.indexOf(anchor)+anchor.length;
check("exact one byte span",P.spans.length===1&&same(P.spans[0],{offset:911,unit:"UTF-8 byte",before:"",after:added,anchor_before:anchor}));
check("correct UTF-8 offset",H.utf8(P.before.body.slice(0,pos)).length===911);
check("exact forward source",P.after.body===P.before.body.slice(0,pos)+added+P.before.body.slice(pos));
check("exact inverse source",P.after.body.slice(0,pos)+P.after.body.slice(pos+added.length)===P.before.body);
check("exact inverse declaration",same(P.inverse,{offset:911,unit:"UTF-8 byte",before:added,after:""}));
check("15 byte delta",P.after.bytes-P.before.bytes===15&&H.utf8(added).length===15);
check("prior09ba Cores literal current5518",rawByRole.prior_cores===P.before.body);
check("prior repair not applied here",!P.before.body.slice(pos,P.before.body.indexOf("\ntheorem ",pos)).includes("have _ := hn"));
const heads=s=>Array.from(s.matchAll(/^(?:abbrev|theorem) ([A-Za-z0-9_']+)/gm)).map(m=>({name:m[1],header:s.slice(m.index,s.indexOf(":=",m.index))}));
const oldHeads=heads(P.before.body),newHeads=heads(P.after.body);
check("14 public declaration headers",oldHeads.length===14&&newHeads.length===14);
for(let i=0;i<oldHeads.length;i++)check("literal public header:"+oldHeads[i].name,same(oldHeads[i],newHeads[i]));
const lines=(s,rx)=>s.split("\n").filter(x=>rx.test(x));
check("imports literal",same(lines(P.before.body,/^import /),lines(P.after.body,/^import /)));
check("three imports",lines(P.after.body,/^import /).length===3);
check("no option introduced",lines(P.after.body,/^set_option /).length===0);
check("no sorry admit new axiom or native_decide",!/\b(sorry|admit|native_decide)\b|^axiom /m.test(P.after.body));
check("no linter warning policy mutation",!/warningAsError|linter\.|set_option/.test(added));
const queries=lines(P.before.body,/^#print axioms /);
check("five queries literal",queries.length===5&&same(queries,lines(P.after.body,/^#print axioms /)));
check("all other source bytes literal",P.after.body.replace(anchor+added,anchor)===P.before.body);
check("literal current/prior Overflow",rawByRole.prior_overflow===rawByRole.current_overflow);
check("exact prior Overflow source",H.pin(rawByRole.current_overflow).git_blob==="502da8ce407a4f69aa06945845cca902eb38f0a7");
check("prior demonstrated syntax",rawByRole.current_overflow.includes("    (he : s%2=0) (hx : Companion (base s) x) (hxs : x≠s) : x%2=1 := by\n"+added+"  unfold Companion base kap at hx"));
const out=rawByRole.stdout.split("\n");
const diagnostics=out.filter(x=>/^error: .*\.lean:\d+:\d+:/.test(x));
check("one source compiler diagnostic",diagnostics.length===1&&diagnostics[0]==="error: ././././P196/DigitCarry/RunDynamics/BandBudgets/Cores.lean:21:41: unused variable \x60hn\x60");
check("generic child exit preserved",out.includes("error: Lean exited with code 1"));
check("earlier repaired Overflow built",out.includes("✔ [181/190] Built P196.DigitCarry.Centres.CompanionRuns.Overflow"));
check("pinned Lean trace",out.some(x=>x.startsWith("trace: .> LEAN_PATH=")&&x.includes("leanprover--lean4---v4.19.0/bin/lean")&&x.includes("BandBudgets/Cores.lean")&&x.endsWith(" --json")));
const axiomRows=out.filter(x=>/^info: .*BandBudgets\/Cores\.lean:.*depends on axioms:/.test(x));
check("all five original axiom rows",axiomRows.length===5);
for(const q of queries){const name=q.slice("#print axioms ".length),rows=axiomRows.filter(x=>x.includes("'"+name+"'"));check("original query present:"+name,rows.length===1);const m=rows[0].match(/depends on axioms: \[([^\]]*)\]$/);check("original allowed axiom set:"+name,!!m&&m[1].split(", ").every(a=>["propext","Classical.choice","Quot.sound"].includes(a)));}
const tuple=p=>({mode:"100644",type:"blob",git_blob:p.git_blob,bytes:p.bytes});
check("one exact typed modification",same(plan.operations,[{op:"M",path:P.path,before:tuple(P.before),after:tuple(P.after)}]));
check("no decorated tuple",plan.operations.every(o=>["before","after"].every(k=>same(Object.keys(o[k]),["mode","type","git_blob","bytes"]))));
check("source5518",plan.source_commit===I.selected_source_commit&&plan.source_commit==="5518c0d50beba086a443b3970cd4ec26315ba402");
check("source root and Lean",plan.source_tree==="8455ca0d7d8f756bdab262949eb78062acfc4b47"&&plan.source_lean_tree==="5fa6e4f639ddea7b55ff360eb034c0b1af605d3f");
check("target not fabricated",plan.target_commit===null&&N.actual_created===false);
check("fixed physical leaf count",plan.file_count_before===124129&&plan.file_count_after===124129);
check("pair pin binding",same(plan.source_pair,H.pin(rawByRole.pair)));
check("native operations identical",same(plan.operations,N.operations));
check("fresh source commit provider",N.source_commit_provider.sha===plan.source_commit&&N.source_commit_provider.tree.sha===plan.source_tree);
const paths=["","lean","lean/P196","lean/P196/DigitCarry","lean/P196/DigitCarry/RunDynamics","lean/P196/DigitCarry/RunDynamics/BandBudgets"];
check("six exact complete native providers",same(N.changed_directories.map(d=>d.path),paths)&&same(N.source_native_providers.map(d=>d.path),paths));
let literal=0;
for(let i=0;i<paths.length;i++){
 const d=N.changed_directories[i],provider=N.source_native_providers[i].provider;
 check("whole source native provider:"+d.path,provider.truncated===false&&provider.sha===d.before&&same(provider.tree,d.entries_before)&&tree(provider.tree)===d.before);
 check("after native hash:"+d.path,tree(d.entries_after)===d.after);
 check("entry domains literal:"+d.path,same(d.entries_before.map(e=>e.path),d.entries_after.map(e=>e.path)));
 const changed=d.entries_before.filter((e,j)=>!same(e,d.entries_after[j]));check("one changed child:"+d.path,changed.length===1);
 const name=i===paths.length-1?"Cores.lean":paths[i+1].split("/").pop();
 const b=d.entries_before.find(e=>e.path===name),a=d.entries_after.find(e=>e.path===name);
 check("changed exact child:"+d.path,changed[0].path===name&&a.mode===b.mode&&a.type===b.type);
 check("child before join:"+d.path,b.sha===(i===paths.length-1?P.before.git_blob:N.changed_directories[i+1].before));
 check("child after join:"+d.path,a.sha===(i===paths.length-1?P.after.git_blob:N.changed_directories[i+1].after));
 const inverse=d.entries_after.map(e=>e.path===name?b:e);check("whole native inverse:"+d.path,tree(inverse)===d.before&&same(inverse,d.entries_before));literal+=d.entries_before.length-1;
}
check("literal boundary accounting",literal===N.literal_sibling_entries);
check("complete root inverse joins",N.source===plan.source_tree&&N.target===plan.target_tree&&N.changed_directories[0].after===plan.target_tree);
check("derived root identity",plan.target_tree==="39a7c73e586088587aa0d7737fc0f1bbc42e5053");
check("derived Lean identity",plan.target_lean_tree==="c154d92877929cb4a7dfe4d5ce849cf256568096"&&N.changed_directories[1].after===plan.target_lean_tree);
check("no current native claim",I.source_only===true&&I.native_execution===false&&I.original_endpoint_requests===0&&plan.guards.native_success===false);
return JSON.stringify({schema:"p196-bandbudgets-warning-repair-source-result-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",condition_count:checks.length,checks,input:H.pin(inputRaw),external_roles:I.roles,source_pair:H.pin(rawByRole.pair),source_plan:H.pin(rawByRole.plan),native_proposal:H.pin(rawByRole["tree-proof"]),public_declarations:oldHeads,original_failure:{run:I.original_failed_run,job:I.original_failed_job,stdout:I.roles.stdout,source_diagnostics:diagnostics,axiom_rows:axiomRows},source_delta:{before:P.before.git_blob,after:P.after.git_blob,bytes:15},proposed_tree:plan.target_tree,proposed_lean_tree:plan.target_lean_tree,literal_sibling_entries:literal,qualifications:["Only source/interface/native-tree calculations ran in JavaScript.","No Lean or Python execution; no actual repaired commit or focused/full native success is claimed.","The failed run and its full stdout remain preserved; a successful earlier Overflow module is evidence for the same syntax form, not acceptance of this new source.","Root owns physical materialization, focused strict CI and ref authority; Union owns continuation."]},null,2)+"\n";
};