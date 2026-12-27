function v1TypeReview(source,audit,parent,H){
const checks=[];const ck=(name,pass,details=null)=>checks.push({name,pass:!!pass,details});
const names=["actual196_nine_sixteen_twelve_incoming_profile","actual196_two_fourteen_fourteen_one_branch_incoming"],module="P196.Actual196NongrowthAdjacency.TwoFourteenFourteenOneBranchIncoming";
function rawType(text,name){const marker="theorem "+name,begin=text.indexOf(marker);if(begin<0)throw Error("Missing declaration "+name);const start=begin+marker.length,end=text.indexOf(":=",start);if(end<0)throw Error("Missing proof separator "+name);return text.slice(start,end);}
function argumentsOf(raw){const out=[];let depth=0,start=-1;for(let j=0;j<raw.length;j++){const c=raw[j];if(c==="("){if(depth===0)start=j+1;depth++;}else if(c===")"){depth--;if(depth===0){const block=raw.slice(start,j),colon=block.indexOf(":");if(colon<0)throw Error("Untyped binder");out.push(...block.slice(0,colon).trim().split(/\s+/));}}else if(depth===0&&c===":")break;}return out;}
const types=names.map(n=>rawType(source,n)),auditTypes=[...audit.matchAll(/^example([\s\S]*?):= by/gm)].map(m=>m[1]),args=types.map(argumentsOf),actualNames=[...source.matchAll(/^theorem (\S+)/gm)].map(m=>m[1]);
ck("exact two public endpoints",JSON.stringify(actualNames)===JSON.stringify(names));
ck("full explicit imported examples preserve both raw public types",auditTypes.length===2&&types.every((t,j)=>t===auditTypes[j]));
ck("eleven and nine explicit caller arguments",JSON.stringify(args.map(x=>x.length))===JSON.stringify([11,9]),args);
for(let j=0;j<2;j++)ck("full imported application "+names[j],audit.includes("  exact "+module+"."+names[j]+" "+args[j].join(" ")+"\n"));
const p=rawType(parent,"actual196_two_fourteen_fourteen_zero_branch_width"),start=types[1].indexOf("      (v = 1 →"),end=types[1].indexOf("      Canonical (orbit 196 (k-1)) p W",start),stripped=types[1].slice(0,start)+types[1].slice(end);
ck("conditional insertion has exact checked boundaries",start>0&&end>start);
ck("all parent type bytes preserved",stripped===p);
ck("only1664 new type bytes",H(types[1]).bytes-H(p).bytes===1664);
ck("exact raw type bytes1704 and4376",H(types[0]).bytes===1704&&H(types[1]).bytes===4376);
const expectedImports=["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Actual196NongrowthAdjacency.TwoFourteenFourteenZeroBranchWidth"];
ck("exact three direct imports",JSON.stringify([...source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]))===JSON.stringify(expectedImports));
const printLines=t=>[...t.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);ck("source and imported audit print both selected endpoints",JSON.stringify(printLines(source))===JSON.stringify(names.map(n=>module+"."+n))&&JSON.stringify(printLines(audit))===JSON.stringify(names.map(n=>module+"."+n)));
let cleaned=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
ck("no holes custom axioms unsafe or native decide",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(cleaned));
ck("implicit variables and async elaboration disabled",source.includes("set_option autoImplicit false\n")&&source.includes("set_option Elab.async false\n"));
return {schema:"p196-v1-independent-full-type-review-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,source:H(source),audit:H(audit),module,endpoints:names,argument_order:args,raw_public_types:Object.fromEntries(names.map((n,j)=>[n,types[j]])),type_pins:types.map(H),parent_type_pin:H(p),inserted_bytes:1664,qualification:"Source/API binding only; native Lean compilation, same-object replay and expanded-type/axiom audits remain pending."};
}
