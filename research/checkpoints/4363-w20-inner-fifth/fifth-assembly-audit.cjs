"use strict";
/* Source/array identity audit only. The core function was executed in V8;
   this filesystem CLI adapter was preserved without a separate rerun. */
function auditFifthAssembly(input) {
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const checks=[];
  const check=(name,ok,detail=null)=>{checks.push({name,pass:!!ok,detail});if(!ok)throw new Error(name);};
  function literal(source,name) {
    const start=source.indexOf("def "+name+" ");
    if(start<0)throw new Error("missing literal "+name);
    const begin=source.indexOf("[",source.indexOf(":=",start));
    let depth=0,end=-1;
    for(let i=begin;i<source.length;i++){if(source[i]==="[")depth++;else if(source[i]==="]"&&--depth===0){end=i+1;break;}}
    const text=source.slice(begin,end);
    if(!/^[0-9,\[\]\s]+$/.test(text))throw new Error("nonliteral "+name);
    return JSON.parse(text);
  }
  const fourthStages=literal(input.fourthSource,"fourthStages");
  const seed=fourthStages[8];
  check("all retained Fourth stages match archived input",equal(fourthStages,input.fourthInput.stages));
  check("twelve seed phases",seed.length===12);
  const full=literal(input.fifthDataSource,"fifthFinalTable");
  const fourth=literal(input.fifthDataSource,"fifthFourthTable");
  const pairs=literal(input.fifthDataSource,"fifthPairTable");
  check("full final table equals saved graph final stage",equal(full,input.graph.stages.at(-1)));
  check("Fourth projection table equals saved graph projection",equal(fourth,input.graph.projectedFourth));
  check("pair projection table equals saved graph projection",equal(pairs,input.graph.projectedPairs));
  const uniq=xs=>Array.from(new Set(xs));
  check("division19 literal projection preserves table order",equal(full.map(xs=>uniq(xs.map(a=>Math.floor(a/19)))),fourth));
  check("second division19 literal projection preserves table order",equal(fourth.map(xs=>uniq(xs.map(a=>Math.floor(a/19)))),pairs));
  check("all final arrays duplicate-free", [full,fourth,pairs].every(tab=>tab.every(xs=>uniq(xs).length===xs.length)));
  let fiberCount=0;
  const fibers=[];
  for(let p=0;p<12;p++){
    const source=input.certificates[p];
    const rx=/private theorem node_(\d+) : ∀ w : Fin 19,\s*fifthNodeCertified (\d+) \(19\*(\d+)\+w\.val\)=true := by decide \+kernel/g;
    const matches=Array.from(source.matchAll(rx));
    const values=matches.map(m=>Number(m[1]));
    check("phase"+p+" all fiber declarations retain universal19 and kernel decision",matches.length===(source.match(/private theorem node_/g)||[]).length);
    check("phase"+p+" fiber phase and code literals match",matches.every(m=>Number(m[2])===p&&m[1]===m[3]));
    check("phase"+p+" fibers exactly equal retained seed",equal(values,seed[p]));
    const changed=source.match(/change a∈(\[[0-9,\s]*\]) at ha/);
    check("phase"+p+" explicit seed membership unchanged",!!changed&&equal(JSON.parse(changed[1]),seed[p]));
    const uses=Array.from(source.matchAll(/· exact node_(\d+)/g)).map(m=>Number(m[1]));
    check("phase"+p+" branch applications cover seed in order",equal(uses,seed[p]));
    check("phase"+p+" seed premise retains stage8",source.includes("(ha : a∈fourthDomain 8 "+p+")"));
    const signature="theorem seed_checked (a : Nat) (ha : a∈fourthDomain 8 "+p+") :\n    ∀ w : Fin 19, fifthNodeCertified "+p+" (19*a+w.val)=true := by";
    check("phase"+p+" full seed theorem signature preserved",source.includes(signature));
    const split=source.match(/rcases ha with ([^\n]+)/);
    check("phase"+p+" seed split has one rfl per coefficient",!!split&&split[1].split("|").every(x=>x.trim()==="rfl")&&split[1].split("|").length===seed[p].length);
    fiberCount+=values.length;fibers.push({phase:p,count:values.length});
  }
  check("exact561 full seed fibers",fiberCount===561);
  check("literal totals2067,469,120",[full,fourth,pairs].map(tab=>tab.reduce((s,xs)=>s+xs.length,0)).join(",")==="2067,469,120");
  return {status:"PASS",scope:"Source and saved-array binding only; no graph enumeration, pruning, Lean compiler, replay, or solver.",checks,fibers,fullPhaseCounts:full.map(xs=>xs.length),fourthPhaseCounts:fourth.map(xs=>xs.length),pairPhaseCounts:pairs.map(xs=>xs.length),fiberCount,coveredCoefficientValues:19*fiberCount};
}

if (require.main === module) {
  const fs=require("node:fs");
  const path=require("node:path");
  const [repo,graphFile,fourthFile]=process.argv.slice(2);
  if (!repo || !graphFile || !fourthFile) throw new Error("usage: node fifth-assembly-audit.cjs REPO SAVED_FIFTH_GRAPH_JSON SAVED_FOURTH_INPUT_JSON");
  const read=(p)=>fs.readFileSync(path.join(repo,"lean/P196/W20ScalarT240",p),"utf8");
  const input={fourthSource:read("FourthData.lean"),fifthDataSource:read("FifthFiniteData.lean"),certificates:Array.from({length:12},(_,p)=>read("FifthCertificates/P"+p+".lean")),graph:JSON.parse(fs.readFileSync(graphFile,"utf8")),fourthInput:JSON.parse(fs.readFileSync(fourthFile,"utf8"))};
  process.stdout.write(JSON.stringify(auditFifthAssembly(input),null,2)+"\n");
}
module.exports={auditFifthAssembly};
