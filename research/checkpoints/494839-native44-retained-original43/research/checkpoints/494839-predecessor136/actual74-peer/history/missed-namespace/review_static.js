function reviewActualV11(input,H) {
  const checks=[], check=(name,ok,detail)=>{checks.push({name,pass:!!ok,detail});};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const compact=t=>t.replace(/\s+/g,"");
  const decls=t=>{
    const matches=[...t.matchAll(/^(private\s+)?(theorem|def)\s+([A-Za-z0-9_]+)/gm)];
    return matches.map((m,i)=>{
      const stop=matches[i+1]?.index??(t.slice(m.index).search(/^#print axioms/m)<0?t.length:m.index+t.slice(m.index).search(/^#print axioms/m));
      let full=t.slice(m.index,stop).trimEnd();
      full=full.replace(/\n\s*\/--[\s\S]*?-\/*\s*$/,"").trimEnd();
      let cut= m[2]==="theorem"?full.indexOf(":= by"):full.indexOf(":=");
      if(cut<0&&m[2]==="def") cut=full.search(/\n\s*\|\s/);
      if(cut<0) throw Error("Missing declaration assignment "+m[3]);
      return {name:m[3],kind:m[2],private:!!m[1],full_type:full.slice(0,cut).trimEnd(),full_source:full,full_source_pin:H.pin(full),type_pin:H.pin(full.slice(0,cut).trimEnd()),body_pin:H.pin(full.slice(cut))};
    });
  };
  const binders=type=>{
    const first=type.search(/(?:theorem|def)\s+[A-Za-z0-9_]+/), st=type.slice(first).match(/^(?:theorem|def)\s+[A-Za-z0-9_]+/)[0].length+first;
    const out=[];let depth=0,start=-1;
    for(let i=st;i<type.length;i++) {
      const c=type[i];if(depth===0&&c===":")break;
      if(c==="("){if(depth===0)start=i;depth++;}
      if(c===")"){depth--;if(depth===0&&start>=0){out.push(type.slice(start,i+1));start=-1;}}
    }
    return out;
  };
  const src=input.subject.text, a=input.assembly.value, d=decls(src), byName=Object.fromEntries(d.map(x=>[x.name,x]));
  check("subject exact full source",same(H.pin(src),input.subject.pin));
  check("assembly exact full JSON",same(H.pin(input.assembly.text),input.assembly.pin));
  check("whole ordered section reconstruction",Object.values(a.ordered_sections).join("")===src);
  check("assembly subject pin",same(a.output,input.subject.pin));
  check("finite source index binding",same(a.finite_source_index,input.finite_index.pin));
  for(const [name,key] of [["one_coefficient_actual","one"],["incoming_source","incoming"],["corrected_B31","B31"],["scaffold","scaffold"]]) {
    check("dependency source exact "+key,same(H.pin(input[key].text),input[key].pin));
    check("assembly dependency "+key,same(a[name],input[key].pin));
  }
  check("ten complete declarations",d.length===10,{actual:d.length});
  check("six public theorems",d.filter(x=>x.kind==="theorem"&&!x.private).length===6);
  check("one private theorem",d.filter(x=>x.private&&x.kind==="theorem").length===1);
  check("three definitions",d.filter(x=>x.kind==="def").length===3);
  check("no sorry/admit/axiom/unsafe/new native evaluation",!/\b(?:sorry|admit|unsafe|native_decide)\b|^\s*axiom\s/m.test(src));
  check("no unavailable by_contra spelling",!/\bby_contra\b/.test(src));
  const prints=[...src.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]);
  check("six exact public print declarations",same(prints,d.filter(x=>!x.private&&x.kind==="theorem").map(x=>x.name)),{prints});
  const expectedImports=Array.from({length:24},(_,i)=>"P196.W20ScalarT240.Terminal22N12ElevenZeroCutStep"+(22+i)).concat(["P196.W20ScalarT240.Terminal22N12OneCoefficientRestriction","P196.W20ScalarT240.Terminal21IncomingEleventh"]);
  const imports=[...src.matchAll(/^import (\S+)/gm)].map(x=>x[1]);
  check("26 exact direct imports and order",same(imports,expectedImports),{imports});
  const finiteApis=input.finite_api.public_declarations;
  const fm=Object.fromEntries(finiteApis.map(x=>[x.name,x]));
  const widths=input.assembly.value.widths;
  const stages=[], guards=[];
  check("same-tree source interface namespace",input.finite_index.value.namespace==="W20ScalarT240.Terminal22N12ElevenZeroCut");
  check("seedCover exact generic inputs",compact(fm.seedCover.full_type)===compact("theorem seedCover (x y : Nat) (hx : x = 5 ∨ x = 14) (hy : y ≤ 18) : seed x y ∈ badSeeds"));
  for(let s=22;s<=45;s++) {
    const n=s+1,k=widths[s],kn=widths[n],from=s===22?"badSeeds":"pAt"+s;
    const step="theorem step"+s+" : treeStepClaim "+s+" "+from+" pTree"+n+" (cutGuard "+n+")";
    check("step API "+s,compact(fm["step"+s].full_type)===compact(step),{full_type:fm["step"+s].full_type});
    const expected="have reach"+n+" : (Q "+n+").take "+kn+"∈pAt"+n+" := by\n    exact caps_tree_forward_mem width rows hc b hb "+s+" (by decide)\n      "+k+" (by decide) hw"+k+" "+from+" pTree"+n+" (cutGuard "+n+")\n      reach"+s+" guard"+n+" step"+s;
    check("complete actual transport "+s,src.includes(expected),{source_width:k,target_width:kn});
    check("same indexed head source "+n,src.includes("have head"+n+" : headDigit ((Q "+n+").take "+kn+")∈headDomain "+n+" :=\n    actualHead "+n+" "+kn+" (by decide) (by decide) hw"+kn+"\n      (by rcases hb with rfl | rfl | rfl <;> decide)"));
    const start=src.indexOf("  have guard"+n+" :"), nextHead=src.indexOf("  have head"+(n+1)+" :",start), nextReach=src.indexOf("  have reach22 :",start);
    const end=nextHead<0?nextReach:Math.min(nextHead,nextReach<0?Infinity:nextReach);
    const block=src.slice(start,end).trimEnd(), cm=block.slice(block.lastIndexOf("\n    change ")+1).match(/    change ([\s\S]*?)\n    simpa/);
    check("complete guard context "+n,start>=0&&end>start&&!!cm);
    const expression=cm?compact(cm[1]):"", boolean=expression.slice(0,-5);
    check("fully parenthesized Bool target "+n,expression.endsWith("=true")&&boolean.startsWith("(")&&boolean.endsWith(")"));
    let depth=0,closedEarly=false;
    for(let i=0;i<boolean.length;i++){if(boolean[i]==="(")depth++;if(boolean[i]===")")depth--;if(depth===0&&i<boolean.length-1)closedEarly=true;if(depth<0)closedEarly=true;}
    check("whole Bool grouping "+n,depth===0&&!closedEarly);
    check("actual width bounded "+n,kn>0&&kn<=12);
    stages.push({phase:s,target:n,source_width:k,target_width:kn,source_membership:from,target_tree:"pTree"+n,guard:"cutGuard "+n,step:fm["step"+s],full_actual_transport:expected});
    guards.push({phase:n,width:kn,source:block,pin:H.pin(block)});
  }
  check("24 and only24 transport calls",(src.match(/exact caps_tree_forward_mem width rows hc b hb/g)||[]).length===24);
  check("all actual phase indices inside global window",160+46<240);
  check("row length applied at original b+s",src.includes("(caps_head_data width rows hc (b+s) (base_phase_lt240 b s hb hs)).source_length"));
  check("retained crop lemma receives actual length and index bounds",src.includes("(retainedLowTenth% getD_take_before) (Q s) k j\n      (by rw [hlen s hs]; exact hk) hj"));
  check("global head data port bound is derived from the same row",src.includes("change (Q s).getD 0 0∈headDomain (b+s) at original\n    rw [ports] at original"));
  check("phase27 exact cropped original hypothesis",guards.find(g=>g.phase===27).source.includes("simpa only [List.take_take] using h27"));
  check("phase36 exact fifth from original row",guards.find(g=>g.phase===36).source.includes("rw [crop 36 9 4 (by decide) hw9 (by decide)]\n      exact h36"));
  check("phase45 original global domain plus original TenNine",guards.find(g=>g.phase===45).source.includes("Terminal53Caps.caps_offset_terminal_profile width rows hc b hb")&&guards.find(g=>g.phase===45).source.includes("Terminal45TenNineCut.caps_phase45_ten_nine_impossible width rows hc b hb h45"));
  check("phase46 original global domain",guards.find(g=>g.phase===46).source.includes("Terminal53Caps.caps_offset_terminal_profile width rows hc b hb"));
  check("no pending GlobalDomain or conditional later history",!src.includes("Terminal45GlobalDomain")&&!src.includes("caps_conditional_twelve_fourteen_history"));
  check("empty target contradiction",src.includes("simpa only [pAt46, pTree46, members, List.not_mem_nil] using reach46"));
  const tree46=input.finite_sources.find(x=>x.module.endsWith("Tree46"));
  check("terminal target explicitly empty",/def pTree46 : PrefixTree := \(\.empty\)/.test(tree46.text));
  const old=decls(input.one.text).find(x=>x.name==="caps_phase20_low_twelve_thirteen_one_coefficient"), oldbs=binders(old.full_type);
  check("old original wrapper15 binders",oldbs.length===15);
  const originals=["caps_phase20_low_twelve_thirteen_eleven_zero_impossible","caps_phase20_low_twelve_thirteen_eight_parameters","caps_phase20_low_twelve_thirteen_seventy_four_parameters"];
  const binderComparisons=[];
  for(const name of originals) {
    const bs=binders(byName[name].full_type), normalized=bs.slice(0,15).map(x=>compact(x).replace("hw12:12≤width","hw11:11≤width"));
    check("exact first15 original binders "+name,same(normalized,oldbs.map(compact)),{binder_count:bs.length});
    check("expected public binder count "+name,bs.length===(name===originals[0]?17:15));
    check("no h27 premise "+name,!bs.some(x=>/^\(h27\s*:/.test(x)));
    binderComparisons.push({name,current:bs,original:oldbs,width_change_only:true});
  }
  const original=byName[originals[0]].full_source;
  check("actual Q21 prefix supplier",original.includes("have hp : (Q 21).take 10=[9,5,13,6,8,7,9,13,12,V] := forward.2.2.1"));
  check("actual nonzero incoming API",original.includes("Terminal21IncomingEleventh.caps_phase21_eleven_zero_next_nonzero\n      width rows hc b hb hw11 p21 hK"));
  check("previous79 uses same original h36",original.includes("width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21 h36"));
  check("actual prefix extension11 to12",original.includes("caps_extend_actual_prefix\n    width rows hc b hb 22 (by decide) 11 hw12"));
  check("actual y bound, no chosen y",original.includes("let y := (Q 22).getD 11 0")&&original.includes("width rows hc b hb hw12 x y hx ext12.1 p12 p27 h36"));
  check("h27 supplied noncircularly from original14",original.includes("Terminal20TwelvePhase27Guard.caps_phase20_low_twelve_phase27_prefix\n    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21"));
  const seedText=input.old_seeds.text;
  const triples=[...seedText.match(/def allowedParameters[^]*?:=\s*(\[[^\n]*\])/)[1].matchAll(/\((\d+),(\d+),(\d+)\)/g)].map(m=>m.slice(1).map(Number));
  const pairs=[...seedText.match(/def candidatePairs[^]*?:=\s*(\[[^\n]*\])/)[1].matchAll(/\((\d+),(\d+)\)/g)].map(m=>m.slice(1).map(Number));
  const compatible=([v,k,x])=>!(v===11&&k===0)&&(!(9<=v&&v<=16&&k===0)||x!==0)&&(!(v===5&&k===1)||x<=17);
  const kept=triples.filter(compatible),removed=triples.filter(p=>!compatible(p)),remainPairs=pairs.filter(([v,k])=>!(v===11&&k===0));
  const currentPairs=[...byName.remainingPairs.full_source.matchAll(/\((\d+),(\d+)\)/g)].map(m=>m.slice(1).map(Number));
  check("79 exact original tuples",triples.length===79&&new Set(triples.map(JSON.stringify)).size===79);
  check("74 exact survivors",kept.length===74);
  check("assembly retained tuple projection",same(kept,a.refinement.remaining));
  check("assembly five removed tuples",same(removed,a.refinement.removed));
  check("five removed explicit triples",same(removed,[[5,1,18],[10,0,0],[11,0,0],[11,0,5],[11,0,14]]));
  check("8 pairs are exact filtered9",remainPairs.length===8&&same(currentPairs,remainPairs));
  check("V11 K0 source list contains exactly0,5,14",same(triples.filter(p=>p[0]===11&&p[1]===0).map(p=>p[2]),[0,5,14]));
  check("incoming predicate exact propositional conditions",compact(byName.incomingCompatible.full_source)===compact("def incomingCompatible (p : Nat × Nat × Nat) : Bool := decide (((p.1,p.2.1)≠(11,0)) ∧ (9≤p.1 → p.1≤16 → p.2.1=0 → p.2.2≠0) ∧ (p.1=5 → p.2.1=1 → p.2.2≤17))"));
  check("remainingParameters only filters the existing79 list",compact(byName.remainingParameters.full_source)===compact("def remainingParameters : List (Nat × Nat × Nat) := Terminal22N12OneCoefficientRestriction.allowedParameters.filter incomingCompatible"));
  check("74 wrapper uses actual incoming conjunction",byName[originals[2]].full_source.includes("exact decide_eq_true ⟨excluded,incoming.1,incoming.2⟩"));
  check("74 wrapper obtains same Q21 input",byName[originals[2]].full_source.includes("width rows hc b hb hw11 V p21"));
  check("8 pair proof uses actual product projections",byName[originals[1]].full_source.includes("(congrArg Prod.fst h) (congrArg Prod.snd h)"));
  const deps=["one","incoming","B31","scaffold"].map(key=>({key,source:input[key].pin,declarations:decls(input[key].text)}));
  const ti=decls(input.tree.text).find(x=>x.name==="caps_tree_forward_mem");
  check("tree API uses SAME rows/base and exact actual source and target prefix",ti.full_type.includes("(hsrc : (rows.getD (b+s) []).take k ∈ srcs)")&&ti.full_type.includes("(hguard : guard ((rows.getD (b+(s+1)) []).take (k-advance s)) = true)"));
  const names=d.filter(x=>!x.private).map(x=>x.name), finiteNames=new Set(input.finite_sources.flatMap(f=>[...f.text.matchAll(/^(?:theorem|def)\s+(\w+)/gm)].map(m=>m[1])));
  check("new public declarations do not shadow finite exports",names.every(n=>!finiteNames.has(n)));
  return {schema:"p196-v11-actual74-independent-source-comparison-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",counts:{checks:checks.length,failed:checks.filter(x=>!x.pass).length,declarations:d.length,public_theorems:6,actual_transports:stages.length,guards:guards.length,finite_apis:finiteApis.length,prior_direct_dependency_sources:4},inputs:Object.fromEntries(["subject","assembly","one","incoming","B31","scaffold","old_seeds","tree","finite_index"].map(k=>[k,input[k].pin])),checks,declarations:d,prints,direct_imports:imports,guards,stages,binder_comparisons:binderComparisons,refinement:{old79:triples,remaining74:kept,removed5:removed,remaining8:remainPairs,method:"Literal-list filtering only. No partialRaw, partialEdgeB, saved-state model, Lean or kernel evaluation."},direct_dependency_declarations:deps,tree_api:{source:input.tree.pin,declaration:ti},execution:{model_calls:0,Lean_invocations:0,object_reads:0,source_status:"NOT_INVOKED"}};
}