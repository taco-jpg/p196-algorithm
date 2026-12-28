"use strict";
function checkCurrent(input,H){
 const source=input.source,original=input.original,audit=input.audit,g=input.baseline_genuine,checks=[],ok=(id,pass)=>checks.push({id,pass:!!pass});
 function decl(s,name){const m=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m").exec(s);if(!m)throw Error("missing "+name);const rest=s.slice(m.index),n=/\n(?:(?:private )?(?:theorem|def) |\/--|#print|end )/.exec(rest);return(n?rest.slice(0,n.index):rest).trim();}
 const matches=[...original.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z0-9_]+)/gm)].map(m=>m[1]),changed=new Set(input.patches.map(x=>x.declaration));let inverse=source;
 for(const p of [...input.patches].reverse()){ok("inverse-unique:"+p.declaration,inverse.split(p.after).length===2);inverse=inverse.replace(p.after,p.before);}ok("complete-source-inverse",inverse===original);
 for(const name of matches){const before=decl(original,name),after=decl(source,name);ok("declaration-header:"+name,before.slice(0,before.indexOf(":="))===after.slice(0,after.indexOf(":=")));if(!changed.has(name))ok("unchanged-declaration:"+name,before===after);}
 ok("exact-four-wrappers",input.patches.length===4&&(original.match(/\bby_contra\b/g)||[]).length===4&&(source.match(/\bby_contra\b/g)||[]).length===0);
 for(const [id,rx]of [["four-decidable-cases",/by_cases hnot :/g],["four-positive-identities",/· exact hnot/g],["four-negative-false-goals",/· exfalso/g]])ok(id,(source.match(rx)||[]).length===(original.match(rx)||[]).length+4);
 ok("source-byte-delta",H(source).bytes-H(original).bytes===300);ok("literal-original-audit",H(audit).git_blob==="734f5df53c5bfe64b2530515a7093ac33d10cedc");
 ok("no-proof-holes",!/\b(sorry|admit|axiom)\b/.test(source.replace(/--[^\n]*/g,"").replace(/\/-[\s\S]*?-\//g,"")));
 for(const ep of g.endpoints){const name=ep.split(".").at(-1),d=decl(source,name),raw=d.slice(("theorem "+name).length,d.indexOf(":="));ok("raw-public-interface:"+ep,raw===g.raw_public_types[ep]);ok("raw-audit-interface:"+ep,audit.includes("example"+g.raw_expanded_types[ep]+":="));ok("literal-caller-vector:"+ep,audit.replace(/\s+/g," ").includes(ep+" "+g.argument_order[ep].join(" ")));ok("trimmed-type-equality:"+ep,g.full_public_types[ep]===g.full_expanded_types[ep]);}
 return{schema:"p196-task21-wrapper-repair-current-checks-v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length};
}
module.exports={checkCurrent};
