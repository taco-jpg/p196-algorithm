function verify15915(I,pin) {
  "use strict";
  const checks=[];
  const check=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const ws=s=>s.replace(/\s+/g,"").trim();
  const imports=s=>[...s.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
  const same=(body,p)=>{const q=pin(body);return q.bytes===p.bytes&&q.sha256===p.sha256&&q.blob===(p.git_blob||p.blob);};
  const m=JSON.parse(I.path_map),F=I.files;
  check("exact original author map",pin(I.path_map).blob==="e6826a6248a7048e3ec502918ba0be0645bebab5");
  check("complete eighteen author payloads",m.file_count===18&&m.files.length===18&&Object.keys(F).length===18);
  for(const r of m.files)check("whole payload "+r.relative_path,typeof F[r.relative_path]==="string"&&same(F[r.relative_path],r));
  const S=F["BOneFiveNineFifteenReturn.lean"],A=F["BOneFiveNineFifteenReturn.full1.audit.lean"];
  const P=JSON.parse(F["dependency_plan.json"]),O=JSON.parse(I.old124_plan),D=JSON.parse(F["recovery_and_delta.json"]);
  const C=JSON.parse(F["public_contracts.json"]),old=F["original/BOneFiveNineFifteenReturn.lean"];
  const mod="P196.Direct196Overflow.BOneFiveNineFifteenReturn",ns="Direct196Overflow.BOneFiveNineFifteenReturn";
  const theorem="previous_one_five_nine_fifteen",predicate="OneFiveNineFifteenEarlierAt";
  check("selected source exact",pin(S).blob==="0a944bde0bef3bb96a0cb46d6d15f4622ae7cccb");
  check("selected audit exact",pin(A).blob==="5540e6fabc976b1a1a33dee65d75dcd26ab8ed2f");
  check("selected plan exact",pin(F["dependency_plan.json"]).blob==="d6946946b8061a8252443cfab4ab8a998860e1e8");
  check("literal old124 plan",pin(I.old124_plan).blob===P.old124_plan_blob);
  check("source-only statuses",m.status==="SOURCE_ONLY_UNCOMPILED"&&P.status==="SOURCE_ONLY_UNCOMPILED"&&D.status==="SOURCE_ONLY_UNCOMPILED");
  check("no native/rebuild/replay claim",m.native_actions===0&&m.accepted_provider_rebuilds===0&&m.accepted_provider_replays===0&&P.native_actions===0&&P.accepted_dependency_rebuilds===0&&P.accepted_dependency_replays===0);
  check("source imports exact",eq(imports(S),["Lean","P196.Direct196Overflow.BTenEighteenZeroNineReturn"]));
  check("audit imports target only",eq(imports(A),[mod]));
  check("source namespace exact",S.includes("namespace "+ns+"\n")&&S.includes("\nend "+ns+"\n"));
  check("audit namespace exact",A.includes("namespace "+ns+"\n")&&A.includes("\nend "+ns+"\n"));
  check("one public theorem",eq([...S.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]),[theorem]));
  check("one public predicate",eq([...S.matchAll(/^def\s+(\w+)/gm)].map(x=>x[1]),[predicate]));
  check("one new private scalar",eq([...S.matchAll(/^private theorem\s+(\w+)/gm)].map(x=>x[1]),["saturated_fifteen_cell"]));
  check("no holes/custom axioms/native_decide",!/\b(sorry|admit|native_decide)\b|^\s*(axiom|opaque|unsafe)\s/m.test(S+A));
  check("strict source options",S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false")&&S.includes("set_option maxHeartbeats 1000000"));
  check("three accepted private references",eq([...new Set([...S.matchAll(/accepted15915Ten\[([A-Za-z0-9_]+)\]/g)].map(x=>x[1]))].sort(),["actual_room_five_of_three","growing_emission","growing_next_cut"]));
  check("absolute private module identity",S.includes("let supplier := \x60P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&S.includes("let space := \x60Direct196Overflow.BTenEighteenZeroNineReturn")&&S.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"));
  const header=S.split("theorem "+theorem)[1].split(":= by")[0].trim();
  const expected="(t n : Nat) (d : Nat → Nat)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 4=[1,5,9,15]) :\n    OneFiveNineFifteenEarlierAt t n d";
  check("complete public contract only canonical/head",header===expected);
  check("author full type matches source",C.header===header);
  check("full theorem type in audit",ws(A).includes(ws("example "+header+":= previous_one_five_nine_fifteen t n d can head")));
  const rhs=S.split("def "+predicate)[1].split(":=")[1].split("\ntheorem ")[0].trim();
  check("author expanded body matches whole source",rhs===C.rhs);
  check("complete predicate equality audit",ws(A).includes(ws(predicate+" t n d = ("+rhs+")) := rfl")));
  check("predicate full signature audited",A.includes("#check (OneFiveNineFifteenEarlierAt : Nat → Nat → (Nat → Nat) → Prop)"));
  check("audit example count two",([...A.matchAll(/^example\b/gm)]).length===2);
  check("audit one predicate body assertion",([...A.matchAll(/\)\) := rfl/g)]).length===1);
  const endpoints=[ns+"."+theorem,ns+"."+predicate];
  check("source all two endpoint prints",eq([...S.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),endpoints));
  check("audit all two endpoint prints",eq([...A.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),endpoints));
  check("plan counts and endpoints",P.target.module===mod&&P.target.full_theorem_count===1&&P.target.definition_count===1&&eq(P.target.theorem_endpoints,[endpoints[0]])&&eq(P.target.definition_endpoints,[endpoints[1]]));
  check("plan source/audit identity",same(S,P.target.source)&&same(A,P.target.audit));
  check("five-byte exact forward delta",old.split(D.delta.old).length===2&&old.replace(D.delta.old,D.delta.new)===S&&pin(old).bytes-pin(S).bytes===5);
  check("five-byte exact inverse",S.split(D.delta.new).length===2&&S.replace(D.delta.new,D.delta.old)===old);
  check("delta public type literal",old.split("theorem "+theorem)[1].split(":= by")[0].trim()===header);
  check("delta predicate body literal",old.split("def "+predicate)[1].split(":=")[1].split("\ntheorem ")[0].trim()===rhs);
  check("delta retains no invented failure",D.native_actions===0&&D.qualification.includes("No compiler failure is imputed"));
  const modules=Object.keys(P.providers),nodes=Object.keys(P.graph),top=P.topological_order,pos=new Map(top.map((x,i)=>[x,i]));
  check("exact124/125 cardinality",modules.length===124&&nodes.length===125&&top.length===125&&new Set(top).size===125&&P.accepted_provider_count===124&&P.pending_provider_count===0&&P.node_count===125);
  check("literal complete inherited provider dictionary",eq(P.providers,O.providers));
  check("exact Lean and Std runtime roots",eq(P.standard_runtime_roots,["Lean","Std"]));
  for(const n of modules){
    const r=P.providers[n];
    check("literal inherited record "+n,eq(r,O.providers[n]));
    check("record/import/topology "+n,eq(P.graph[n],r.imports)&&r.imports.every(x=>x==="Lean"||x==="Std"||pos.has(x)&&pos.get(x)<pos.get(n)));
  }
  check("target actual imports and topology",eq(P.graph[mod],imports(S))&&P.graph[mod].every(x=>x==="Lean"||pos.get(x)<pos.get(mod)));
  const seen=new Set();function visit(n){if(seen.has(n))return;seen.add(n);for(const x of P.graph[n]||[])if(x.startsWith("P196."))visit(x);}visit(mod);
  check("minimal actual closure from selected target",seen.size===125&&nodes.every(n=>seen.has(n)));
  const providerEdges=modules.reduce((n,k)=>n+P.graph[k].filter(x=>x.startsWith("P196.")).length,0);
  const targetEdges=P.graph[mod].filter(x=>x.startsWith("P196.")).length;
  check("192 inherited and193 total project edges",providerEdges===192&&targetEdges===1);
  for(const file of Object.keys(F).filter(x=>x.startsWith("references/")&&x.endsWith(".lean"))){
    const n=file.slice(11,-5).replaceAll("/",".");
    check("reference authority "+n,!!P.providers[n]&&same(F[file],P.providers[n].source));
    check("reference actual imports "+n,eq(imports(F[file]),P.providers[n].imports));
  }
  const ten=F["references/P196/Direct196Overflow/BTenEighteenZeroNineReturn.lean"];
  for(const n of ["actual_room_five_of_three","growing_emission","growing_next_cut"])check("exact private supplier declaration "+n,ten.includes("private theorem "+n+"\n"));
  const apiSpecs=[
    ["Actual196BSecondNongrowingRootOneLowFourStepMode","actual_head_one_growing_predecessor","(ht : 0 < t) (hL : 2 ≤ L)"],
    ["Actual196FourteenSourceNineReturnSlice01","image_four","(hL : 4 ≤ L)"],
    ["Actual196FourteenSourceNineReturnSlice01","actual_width_four_positive",": 0 < t := by"],
    ["Actual196FourteenSourceNineReturnSlice01","growing_four_frame","OverflowTail [a,b,c] (segment q 1 3) (v+9) 1 1"],
    ["Actual196FourteenSourceNineReturnSlice02","actual_width_five_three",": 3 ≤ t := by"],
    ["Actual196FourteenSourceNineReturnSlice03","growing_actual_interior_balance","q i = B+9*DecimalDigits.carry q (K-i)"]
  ];
  for(const [file,n,want]of apiSpecs){const text=F["references/P196/"+file+".lean"];const z=text.slice(text.indexOf("theorem "+n));check("public API "+n,text.includes("theorem "+n+"\n")&&z.slice(0,1800).includes(want));}
  const foundation=F["references/P196/Foundations/LychrelDigitSums.lean"];
  check("admissibility exact reflection/center contract",foundation.includes("q i = q (L - 1 - i)")&&foundation.includes("i = L - 1 - i → q i % 2 = 0"));
  check("reflected transition literal",foundation.includes("carry q (L - i) = (q i + carry q (L - 1 - i)) / 10"));
  check("only one actual predecessor selection",(S.match(/obtain ⟨r,R,canR,next,maps,one⟩/g)||[]).length===1);
  check("first accepted balance exact",S.includes("growing_actual_interior_balance q R 1 1 4 1 ad"));
  check("second accepted balance exact",S.includes("growing_actual_interior_balance q R 2 4 5 a ad"));
  check("same row in full map and canonical",rhs.includes("Canonical (orbit 196 (t-1)) r R")&&rhs.includes("(∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i)"));
  check("same row source and overflow tail",rhs.includes("wordPrefix (columnSum r R) 4=[10,4+9*a,5,9]")&&rhs.includes("OverflowTail [5,9,15] (segment (columnSum r R) 1 3) 10 1 1"));
  check("all four lower ports",["1=1","2=a","3=0","4=0"].every(z=>rhs.includes("carry (columnSum r R) "+z)));
  check("all four far ports",["(R-1)=a","(R-2)=0","(R-3)=1","(R-4)=1"].every(z=>rhs.includes("carry (columnSum r R) "+z)));
  const cuts=["1=⟨1,1,a,Int.ofNat a,true⟩","2=⟨1,a,0,Int.ofNat ((4+9*a)%10),true⟩","3=⟨1,0,1,6,true⟩","4=⟨1,0,1,0,true⟩"];
  for(let i=0;i<4;i++)check("complete physical cut "+(i+1),rhs.includes("actualState R (columnSum r R) "+cuts[i]));
  check("width9/10 fifth retained",rhs.includes("((R=9 ∨ R=10) → 10≤columnSum r R 4)"));
  check("width9 middle parity retained",rhs.includes("(R=9 → columnSum r R 4%2=0)"));
  check("derived widths and clocks",rhs.includes("10≤n ∧ 4≤t")&&rhs.includes("R+1=n ∧ 9≤R ∧ 3≤t-1"));
  const solutions=[];
  for(let b=0;b<=1;b++)for(let c=0;c<=1;c++)for(let f=0;f<=1;f++)for(let x=0;x<=18;x++){
    const premise=Math.floor((x+f)/10)===c&&15===(x+b)%10+(5+9*b+c)%10;
    if(premise)solutions.push({b,c,x,f});
    check("bounded saturation "+[b,c,f,x].join(","),!premise||(b===0&&c===1&&x===9&&f===1));
  }
  check("saturated solution nonvacuous and unique",eq(solutions,[{b:0,c:1,x:9,f:1}]));
  for(let a=0;a<2;a++){
    check("width4 reflection contradiction a"+a,10!==9);
    check("width5 reflection contradiction a"+a,4+9*a!==9);
    check("width6 reflection contradiction a"+a,5!==9);
    check("width7 odd center contradiction a"+a,9%2!==0);
    check("width8 coincident carry contradiction a"+a,0!==1);
    check("cut1 delay a"+a,(10+a)%10===a);
    check("cut2 delay a"+a,(4+9*a)%10===4-a);
    check("cut3 delay a"+a,(5+1)%10===6);
    check("cut4 delay a"+a,(9+1)%10===0);
  }
  for(let x=0;x<=18;x++){
    check("width9 fifth carry bound "+x,Math.floor(x/10)!==1||x>=10);
    check("width10 fifth carry bound "+x,Math.floor((x+Math.floor(x/10))/10)!==1||x>=10);
  }
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196.15915.distinct-static-checks.v1",passed:checks.length-failed.length,failed:failed.length,checks,solutions,graph:{providers:124,nodes:125,provider_project_edges:providerEdges,target_project_edges:targetEdges,total_project_edges:providerEdges+targetEdges},native_actions:0,accepted_provider_rebuilds:0,accepted_provider_replays:0,old_author_checker_executed:false,scope:"Independent source/text/graph and bounded scalar checks; no Lean elaboration or kernel execution."};
}
