function(source,delta,log,pin){
const checks=[],ck=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
const eq=(a,b)=>["blob","sha256","bytes"].every(k=>a[k]===b[k]);
let old=source;
for(const e of [...delta.edits].reverse()){ck(e.id+" current text at sequential offset",old.slice(e.sequential_offset,e.sequential_offset+e.after.length)===e.after);old=old.slice(0,e.sequential_offset)+e.before+old.slice(e.sequential_offset+e.after.length);}
ck("current triple pin",eq(pin(source),delta.current));ck("reconstructed original triple pin",eq(pin(old),delta.original));
let forward=old;
for(const e of delta.edits){ck(e.id+" original offset",old.slice(e.original_offset,e.original_offset+e.before.length)===e.before);ck(e.id+" sequential offset",forward.slice(e.sequential_offset,e.sequential_offset+e.before.length)===e.before);forward=forward.slice(0,e.sequential_offset)+e.after+forward.slice(e.sequential_offset+e.before.length);}
ck("whole forward reconstruction",forward===source);ck("482 added bytes",pin(source).bytes-pin(old).bytes===482);
function decls(s){const ms=[...s.matchAll(/^(?:private )?(?:theorem|def|abbrev|structure)\s+(\w+)/gm)];return ms.map((m,i)=>{const end=i+1<ms.length?ms[i+1].index:s.indexOf("\n#print",m.index);const body=s.slice(m.index,end<0?s.length:end),h=body.indexOf(":=");return {name:m[1],body,header:h<0?body:body.slice(0,h)};});}
const od=decls(old),cd=decls(source);ck("twenty original/current declarations",od.length===20&&cd.length===20);
const changed=["forced_early","forced_fifth","forced_sixth_alternatives"];
for(const d of od){const c=cd.find(x=>x.name===d.name);ck(d.name+" unchanged header",c&&d.header===c.header);if(!changed.includes(d.name))ck(d.name+" unchanged full declaration",c&&c.body===d.body);}
for(const n of changed){const d=cd.find(x=>x.name===n);ck(n+" bounded carry2 in unchanged context",d.body.includes("have hlb2 := DecimalDigits.carry_bounded q L ha.2.2.1 2 (by omega)")&&d.body.includes("show DecimalDigits.carry q 2 = 0 ∨\n"));ck(n+" exact binary split conclusion",d.body.includes("DecimalDigits.carry q 2 = 1 by omega) with hbit2 | hbit2 <;>"));}
ck("forced early carry1 bound",cd.find(x=>x.name==="forced_early").body.includes("have hlb1 := DecimalDigits.carry_bounded q L ha.2.2.1 1 (by omega)")&&cd.find(x=>x.name==="forced_early").body.includes("DecimalDigits.carry q 1 = 1 by omega) with hbit1 | hbit1 <;>"));
for(const [name,re] of [["imports",/^import .+$/gm],["options",/^set_option .+$/gm],["prints",/^#print axioms .+$/gm]])ck(name+" unchanged",JSON.stringify(old.match(re))===JSON.stringify(source.match(re)));
const diagnostics=[...log.matchAll(/Actual196AZeroEarlierClock\.lean:(\d+):(\d+): error: omega/g)].map(x=>[+x[1],+x[2]]);
ck("four original omega diagnostics",JSON.stringify(diagnostics)===JSON.stringify([[149,36],[149,36],[177,4],[206,4]]));
const lines=old.split("\n");
ck("original149 target",lines[148].trim()==="thirdCoefficient] at hp <;> omega");
ck("original177 target",lines[176].trim()==="omega");ck("original206 target",lines[205].trim()==="omega");
ck("failed original print remains labeled failure evidence",(log.match(/sorryAx/g)||[]).length===2);
ck("no source proof escape",!/\b(?:sorry|admit|axiom|unsafe)\b|native_decide/.test(source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
return {schema:"p196-history03-root-earlier-repair-data-v1",source:pin(source),original:pin(old),checks,passed:checks.filter(x=>x.pass).length,total:checks.length,pass:checks.every(x=>x.pass)};
}
