function reviewNongrowing(I) {
const {files:F,integrity:U,oldBridge,acceptedY}=I,get=n=>F[Object.keys(F).find(k=>k.endsWith("/"+n))],checks=[],ck=(n,p,d)=>checks.push({name:n,pass:!!p,...(d===undefined?{}:{detail:d})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim();
const source=get("NongrowingPostBoundaryChoices.lean.txt"),audit=get("NongrowingPostBoundaryChoices.full4.audit.lean.txt"),refs=JSON.parse(get("dependencies.json")),types=JSON.parse(get("public_types.json")),data=JSON.parse(get("saved_cycle_bridges.json")),table=JSON.parse(get("saved_row0_table.json"));
ck("sole original accepted Y import",eq((source.match(/^import .+$/gm)||[]),["import P196.Direct196Overflow.BGrowingYEightObstruction"]));
ck("Y source matches existing accepted source authority",U.sha256(get("reference/BGrowingYEightObstruction.lean.txt"))===acceptedY);
ck("no proof placeholders or added axioms",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(source));
ck("exact original post-boundary state literal",source.includes("⟨0,low,high,-1,true⟩"));
ck("original Transition supplier binds all fields",get("reference/Agent107TransducerDefs.lean.txt").includes("q ≤ 18 ∧ (s.started = false → 0 < q) ∧ t.high ≤ 1 ∧")&&get("reference/Agent107TransducerDefs.lean.txt").includes("(q + t.high) / 10 = s.high ∧ t = nextState s q t.high"));
for(const r of refs.references)ck("selected provider bytes and both hashes: "+r.key,U.bytes(get("reference/"+r.file))===r.bytes&&U.sha256(get("reference/"+r.file))===r.sha256&&U.git(get("reference/"+r.file))===r.git);
const choice=get("reference/AZeroProductChoiceCompleteness.lean.txt"),member=get("reference/BGrowingYEightObstruction.lean.txt");
ck("productStep_complete exact original column API",choice.includes("(ss ts : List State) (xs : List Nat) (y : Nat)")&&choice.includes("(h : ProductColumn ss xs ts y)")&&choice.includes("(xs,ts) ∈ productStep ss y"));
ck("literal prefix API carries the original product step",member.includes("(xs (j+i),p (j+i+1))∈productStep (p (j+i)) (word.getD i 0)")&&member.includes("p (j+word.length)∈runOutputs word ss"));
ck("new singleton theorem uses accepted completeness",source.includes("productStep_complete _ _ _ _ column"));
ck("new bridge theorem uses accepted prefix theorem",source.includes("literal_product_prefix_member (bridgeStates p) (bridgeInputs p)"));
const headers=[...source.matchAll(/^theorem ([A-Za-z0-9_]+)([\s\S]*?) := by/gm)],examples=[...audit.matchAll(/^example([\s\S]*?) :=\n/gm)];
ck("four complete public headers and audit examples",headers.length===4&&examples.length===4&&types.theorems.length===4);
for(let i=0;i<types.theorems.length;i++){const t=types.theorems[i],h=headers[i],e=examples[i];ck("whole public type and audit: "+t.name,!!h&&!!e&&h[1]===t.name.split(".").pop()&&norm(h[2])===norm(t.audit_type)&&norm(e[1])===norm(t.audit_type)&&norm("theorem "+h[1]+h[2])===norm(t.source_header));}
const ends=types.theorems.map(t=>t.name);
ck("all four source and imported audit axiom commands",eq((source.match(/^#print axioms .+$/gm)||[]).map(x=>x.slice(14)),ends)&&eq((audit.match(/^#print axioms .+$/gm)||[]).map(x=>x.slice(14)),ends));
function literal(name){const marker=new RegExp("(?:private )?def "+name+"[^:]*:[^=]*:=\\s*");const m=marker.exec(source);if(!m)throw Error(name);let at=m.index+m[0].length,start=at,depth=0;for(;at<source.length;at++){if(source[at]==="[")depth++;if(source[at]==="]"&&!--depth)return JSON.parse(source.slice(start,at+1));}throw Error("unterminated "+name);}
ck("cycle source equals supplied exact data",eq(literal("fixedCycle"),data.cycle)&&data.cycle.length===32);
const historical=typeof oldBridge==="string"?JSON.parse(oldBridge):oldBridge;
const prior=historical.results.find(r=>r.growth===0);
ck("saved cycle agrees with668c original supplied words",eq(prior.cycleWord,data.cycle));
for(const b of data.bridges){const old=prior.cycles.find(c=>c.from===b.from)?.paths.find(z=>z.code===b.to);ck("saved bridge unchanged from668c "+b.from+" to "+b.to,!!old&&eq(old.inputs,b.inputs)&&eq(old.states,b.states));}
const manifest=JSON.parse(get("manifest.json"));
ck("all17 actual source packet bodies available",Object.keys(F).length===17&&manifest.file_count_excluding_manifest===16);
for(const f of manifest.files)ck("manifest whole body "+f.path,typeof F[f.path]==="string"&&U.bytes(F[f.path])===f.bytes&&U.sha256(F[f.path])===f.sha256&&U.git(F[f.path])===f.git);

ck("all four source input lists equal supplied exact data",eq(literal("bridgeInputData"),data.bridges.map(b=>b.inputs)));
ck("all four source state lists equal supplied exact data",eq(literal("bridgeCodeData"),data.bridges.map(b=>b.states)));
ck("table is original four-state nongrowing table",table.h===0&&table.count===4&&table.offset===64);
const candidates=[],empty=[];let originalPairChecks=0,interior=0;
for(let l=0;l<2;l++)for(let h=0;h<2;h++)for(let y=0;y<19;y++){
 const choices=[];for(let x=0;x<19;x++)for(let b=0;b<2;b++){originalPairChecks++;if(Math.floor((x+b)/10)===h&&(x+l)%10+(x+b)%10===y)choices.push({input:x,next:2*Math.floor((x+l)/10)+b});}
 const exceptional=(l===1&&h===0&&y===0)||(l===0&&h===1&&y===18);
 ck("original76 row query "+l+","+h+","+y,eq(choices,table.table[2*l+h][y])&&(choices.length===0)===exceptional);
 if(!choices.length)empty.push({low:l,high:h,y});
 if(y>=1&&y<=17){interior++;ck("interior original state closure "+l+","+h+","+y,choices.length>0&&choices.every(c=>c.input<=18&&c.next>=0&&c.next<=3));}
 candidates.push({low:l,high:h,y,choices});
}
for(let j=0;j<4;j++){const b=data.bridges[j];ck("macro endpoints "+j,b.from===64+j&&b.to===[64,64,67,67][j]&&b.states[0]===b.from&&b.states[32]===b.to&&b.inputs.length===32&&b.states.length===33);for(let i=0;i<32;i++){const s=b.states[i]-64,t=b.states[i+1]-64,l=s>>1,h=s&1,x=b.inputs[i],hi=t&1;ck("macro original Transition and emit "+j+","+i,s>=0&&s<4&&t>=0&&t<4&&x>=0&&x<=18&&Math.floor((x+hi)/10)===h&&Math.floor((x+l)/10)===(t>>1)&&(x+l)%10+(x+hi)%10===data.cycle[i]);}}
ck("all original state/output pairs checked exactly",originalPairChecks===2888&&interior===68);
return {schema:"p196.root-nongrowing-post-boundary-source-review.v1",status:"SOURCE_API_PASS_NATIVE_PENDING",checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),original_pair_checks:originalPairChecks,original_row_queries:76,interior_queries:68,supplied_macro_transitions:128,empty,full_graph_loaded:false,graph_enumerated:false,Lean_executed:false,P196:"UNDECIDED"};
}
