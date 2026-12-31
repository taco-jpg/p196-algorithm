
/* Distinct source/API/metadata checks; not a Lean elaborator or native proof gate.
 * No original profile enumeration or accepted provider execution.
 */
function reviewLowSeventh(I,H){
  const checks=[];
  const norm=s=>s.replace(/\s+/g,"");
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function check(name,ok,detail={}){checks.push({name,pass:!!ok,...detail});}
  function pin(text,p,label){const q=H.pin(text);check(label+" full identity",q.bytes===p.bytes&&q.sha256===p.sha256&&q.git_blob===p.git_blob,{expected:p,observed:q});}
  const files=I.selected;
  for(const [path,f]of Object.entries(files))pin(f.text,f.pin,path);
  pin(I.inherited_parent_plan.text,I.inherited_parent_plan.pin,"literal original parent plan");
  for(const [module,f]of Object.entries(I.called_api_sources))pin(f.text,f.pin,"called API "+module);
  const P=JSON.parse(files["dependency_plan.json"].text),B=JSON.parse(I.inherited_parent_plan.text);
  const inherited=Object.keys(P.providers),pending=Object.keys(P.pending_providers),targets=P.targets.map(x=>x.module);
  check("exact128/196 closure headline",P.node_count===128&&P.project_import_edges===196);
  check("exact124 inherited +3 pending +1 target",inherited.length===124&&pending.length===3&&targets.length===1);
  check("unchanged whole inherited module set",same(inherited.sort(),Object.keys(B.providers).sort()));
  check("source-only zero native and zero accepted replay",P.status==="SOURCE_ONLY_UNCOMPILED"&&P.native_actions===0&&P.accepted_provider_replays===0);
  check("exact immutable parent plan identity",P.parent_plan===I.inherited_parent_plan.pin.git_blob&&P.parent_plan==="6f672be6df376831c4ee6ae2ecd457e7f2c14d16");
  for(const m of inherited){
    check("literal complete inherited row "+m,same(P.providers[m],B.providers[m]));
    check("literal inherited import graph "+m,same(P.graph[m],B.graph[m])&&same(P.graph[m],P.providers[m].imports));
  }
  const rows={...P.providers,...P.pending_providers,...Object.fromEntries(P.targets.map(r=>[r.module,r]))};
  const nodes=Object.keys(rows),roots=new Set(P.standard_roots),order=P.topological_order,index=new Map(order.map((m,i)=>[m,i]));
  check("standard roots exactly Lean and Std",same(P.standard_roots,["Lean","Std"]));
  check("graph exact nodes",same(Object.keys(P.graph).sort(),nodes.slice().sort()));
  check("unique full topological order",order.length===128&&new Set(order).size===128&&same(order.slice().sort(),nodes.slice().sort()));
  let edges=0;
  for(const m of nodes){
    check("row exact module "+m,rows[m].module===m);
    check("graph literal import list "+m,same(P.graph[m],rows[m].imports));
    for(const d of P.graph[m]){
      check("resolved import "+m+" -> "+d,!!rows[d]||roots.has(d));
      if(rows[d]){edges++;check("topological import "+m+" -> "+d,index.get(d)<index.get(m));}
    }
  }
  check("derived project edge count",edges===196,{observed:edges});
  const reached=new Set();function visit(m){if(reached.has(m)||roots.has(m))return;reached.add(m);for(const d of P.graph[m])visit(d);}
  targets.forEach(visit);check("minimal reachable project closure",same([...reached].sort(),nodes.slice().sort()));
  const specs=[
    {stem:"SelectedXLowSeventhScalar",arity:[49],fresh:true},
    {stem:"SelectedLowSeventhFlatScalar",arity:[45],fresh:true},
    {stem:"SelectedHighSeventhFlatScalar",arity:[46],fresh:false},
    {stem:"SelectedXLowSeventhPhysical",arity:[41,42],fresh:true}
  ];
  function binders(header){
    let i=0,out=[];
    while(i<header.length){
      while(/\s/.test(header[i]??"")&&i<header.length)i++;
      if(header[i]!=="(")break;
      const start=++i;let depth=1;
      while(i<header.length&&depth){if(header[i]==="(")depth++;else if(header[i]===")")depth--;i++;}
      if(depth)throw Error("Unbalanced binder");
      const inside=header.slice(start,i-1),colon=inside.indexOf(":");
      if(colon<1)throw Error("Missing binder type");
      const names=inside.slice(0,colon).trim().split(/\s+/),type=inside.slice(colon+1).trim();
      for(const name of names)out.push({name,type});
    }
    if(header.slice(i).trim()[0]!==":")throw Error("Missing full conclusion");
    return out;
  }
  function declarations(text,kind){
    const re=kind==="theorem"?/^theorem\s+(\w+)/gm:/^example\b/gm,out=[];let m;
    while((m=re.exec(text))){
      const start=m.index+m[0].length,eq=text.indexOf(":=",start);
      if(eq<0)throw Error("Missing declaration assignment");
      const header=text.slice(start,eq);
      const later=/\n(?:theorem\s|example\b|#print\s|end\s)/g;later.lastIndex=eq+2;const end=later.exec(text)?.index??text.length;
      out.push({name:m[1]??null,header,binders:binders(header),body:text.slice(eq+2,end).trim()});
    }
    return out;
  }
  function args(text){
    const out=[];let i=0;
    while(i<text.length){
      while(i<text.length&&/\s/.test(text[i]))i++;
      if(i===text.length)break;
      const start=i;
      if(text[i]==="("){
        let depth=0;do{if(text[i]==="(")depth++;if(text[i]===")")depth--;i++;}while(i<text.length&&depth);
        if(depth)throw Error("Unbalanced call term");
      }else{while(i<text.length&&!/\s/.test(text[i]))i++;}
      out.push(text.slice(start,i));
    }
    return out;
  }
  const contracts=[];
  for(const sp of specs){
    const module="P196.Direct196Overflow."+sp.stem,namespace="Direct196Overflow."+sp.stem,row=rows[module];
    const s=files[sp.stem+".lean"],a=files[sp.stem+".full"+sp.arity.length+".audit.lean"],imp=files[sp.stem+".imported.lean"];
    check("module source pin "+sp.stem,same(s.pin,row.source));
    check("module full audit pin "+sp.stem,same(a.pin,row.audit));
    check("module imported audit pin "+sp.stem,same(imp.pin,row.imported_audit));
    check("pending or target status stays uncompiled "+sp.stem,row.status==="SOURCE_ONLY_UNCOMPILED"&&!Object.hasOwn(row,"object"));
    const imports=[...s.text.matchAll(/^import\s+([^\n]+)/gm)].map(m=>m[1].trim());
    check("exact lexical source imports "+sp.stem,same(imports,row.imports));
    check("namespace exact "+sp.stem,s.text.includes("namespace "+namespace+"\n")&&s.text.includes("end "+namespace));
    const clean=s.text.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
    check("no holes or custom axioms/evaluation "+sp.stem,!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|constant|#eval|run_elab)\b/m.test(clean));
    check("explicit autoImplicit false "+sp.stem,/^set_option autoImplicit false$/m.test(s.text));
    const ds=declarations(s.text,"theorem"),as=declarations(a.text,"example");
    check("exact full theorem/definition counts "+sp.stem,ds.length===sp.arity.length&&row.full_theorem_count===ds.length&&row.definition_count===0&&row.definition_endpoints.length===0&&as.length===ds.length);
    const full=ds.map(d=>namespace+"."+d.name);
    check("complete endpoint list "+sp.stem,same(full,row.theorem_endpoints));
    const sourcePrint=[...s.text.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1].includes(".")?m[1]:namespace+"."+m[1]);
    const auditPrint=[...a.text.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]);
    const importedPrint=[...imp.text.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]);
    check("all source axiom queries "+sp.stem,same(sourcePrint,full));
    check("all full-audit axiom queries "+sp.stem,same(auditPrint,full));
    check("all imported axiom queries "+sp.stem,same(importedPrint,full));
    check("separate imported audit only import+queries "+sp.stem,imp.text.trim().split("\n").length===1+full.length&&imp.text.startsWith("import "+module+"\n"));
    for(let j=0;j<ds.length;j++){
      check("full header literal "+full[j],norm(ds[j].header)===norm(as[j].header));
      check("full argument count "+full[j],ds[j].binders.length===sp.arity[j],{observed:ds[j].binders.length});
      const terms=args(as[j].body);
      check("audit direct theorem call "+full[j],terms[0]===full[j]);
      check("audit all quantified arguments in order "+full[j],same(terms.slice(1),ds[j].binders.map(b=>b.name)));
      contracts.push({module,endpoint:full[j],argument_count:ds[j].binders.length,header:ds[j].header.trim(),argument_names:ds[j].binders.map(b=>b.name),source:s.pin,audit:a.pin,imported_audit:imp.pin,new_source_in_this_review:sp.fresh});
    }
  }

  const S=files["SelectedXLowSeventhPhysical.lean"].text,NS=norm(S);
  const byEndpoint=new Map(contracts.map(c=>[c.endpoint,c]));
  function block(start,end){const a=S.indexOf(start);if(a<0)throw Error("Missing block "+start);const b=S.indexOf(end,a+start.length);if(b<0)throw Error("Missing end "+end);return S.slice(a+start.length,b);}
  function call(name,text,expected,contract){
    const got=args(text);
    check("exact supplier call head "+name,got[0]===name);
    check("complete supplier argument count "+name,got.length-1===expected.length&&contract.argument_count===expected.length);
    for(let i=0;i<expected.length;i++)check("same-row call "+name+" argument "+(i+1)+" "+contract.argument_names[i],norm(got[i+1]??"")===norm(expected[i]),{expected:expected[i],observed:got[i+1]??null});
  }
  const prefix="Direct196Overflow.";
  const firstArgs=[
    "(x 6)","(x 7)","(w 5)","(w 6)","(w 7)","(v 5)","(v 6)","(v 7)","(u 5)","(u 6)","(u 7)",
    "(carry x (J-7))","(carry x (J-8))","(carry w (J-6))","(carry w (J-7))","(carry w (J-8))",
    "(carry v (J+1-6))","(carry v (J+1-7))","(carry v (J+1-8))","(carry u (J+2-7))","(carry u (J+2-8))",
    "xSeventhLower","xSeventhUpper","xEighth","xFar7Bit","xFar8Bit","wFar6Bit","wFar7Bit","wFar8Bit","vFar6Bit","vFar7Bit","vFar8Bit","uFar7Bit","uFar8Bit",
    "xFar7","xw6","xw7","xw8","wFar6","wFar7","wv6","wv7","wv8","vFar6","vFar7","vu6","vu7","vu8","uFar7"
  ];
  call("three_steps_x_fifteen_low_seventh_scalar",block("have xThree :=","  have uLow6"),firstArgs,byEndpoint.get(prefix+"SelectedXLowSeventhScalar.three_steps_x_fifteen_low_seventh_scalar"));
  const flatValues=["(u 6)","(r3 4)","(r3 5)","(r3 6)","(r2 4)","(r2 5)","(r2 6)","(r1 4)","(r1 5)","(r1 6)","(d 4)","(d 5)",
    "(carry u (J+2-6))","(carry u (J+2-7))","(carry r3 (J+2-6))","(carry r3 (J+2-7))","(carry r2 (J+2-6))","(carry r2 (J+2-7))","(carry r1 (J+2-6))","(carry r1 (J+2-7))"];
  const flatBits=["uFar6Bit","uFar7Bit","r3Far6Bit","r3Far7Bit","r2Far6Bit","r2Far7Bit","r1Far6Bit","r1Far7Bit"];
  const flatEquations=["uFar6","ur3f","ur3s","ur3t","r3Far6","r3r2f","r3r2s","r3r2t","r2Far6","r2r1f","r2r1s","r2r1t","r1Far6","r1df","r1ds"];
  const lowStart="have answer := four_flat_low_seventh_scalar";
  const lowText="four_flat_low_seventh_scalar"+block(lowStart,"    exact");
  call("four_flat_low_seventh_scalar",lowText,[...flatValues,"low.1","low.2",...flatBits,...flatEquations],byEndpoint.get(prefix+"SelectedLowSeventhFlatScalar.four_flat_low_seventh_scalar"));
  const highStart="have answer := four_flat_high_seventh_scalar";
  const highText="four_flat_high_seventh_scalar"+block(highStart,"    exact");
  call("four_flat_high_seventh_scalar",highText,[...flatValues,"(by omega)","high.2",...flatBits,"highPort",...flatEquations],byEndpoint.get(prefix+"SelectedHighSeventhFlatScalar.four_flat_high_seventh_scalar"));
  const main=byEndpoint.get(prefix+"SelectedXLowSeventhPhysical.seven_physical_steps_x_fifteen_low_seventh");
  call("seven_physical_steps_x_fifteen_low_seventh",block("have propagated :=","  have selected"),main.argument_names,main);
  const wrapper=byEndpoint.get(prefix+"SelectedXLowSeventhPhysical.selected_thirteen_port_x_fifteen_low_seventh_impossible");
  const ds=declarations(S,"theorem");
  check("wrapper retains all original41 binder types",same(ds[0].binders,ds[1].binders.slice(0,41)));
  check("explicit selected13 conditional; no hidden caller inference",ds[1].binders[41].name==="selectedPort"&&norm(ds[1].binders[41].type)==="d4=13→d5=5∨d5=14");
  check("first public endpoint is a restriction, not False",norm(ds[0].header).endsWith(":d4=13∧d5≠5∧d5≠14"));
  check("conditional wrapper applies original selected port",NS.includes("haveselected:=selectedPortpropagated.1")&&NS.includes("exactpropagated.2.1five")&&NS.includes("exactpropagated.2.2fourteen"));
  check("high14 uses same-row reflected seventh consequence",NS.includes("havehighPort:u6≤14→carryu(J+2-7)=1:=byintroupperexactxThree.2.2(byomega)"));
  const reflectRows=[
    ["x","J","ax",[6,7]],["w","J","aw",[5,6,7]],
    ["v","J+1","av",[5,6,7]],["u","J+2","au",[5,6,7]],
    ["r3","J+2","a3",[5,6]],["r2","J+2","a2",[5,6]],["r1","J+2","a1",[5,6]]
  ];
  let nReflect=0;
  for(const[row,L,adm,indices]of reflectRows)for(const i of indices){
    const name=row+"Far"+i;
    check("physical reflected carry origin "+name,NS.includes(norm("have "+name+" := (folded_carry_transition "+row+" ("+L+") "+i+" (by omega) "+adm+".2.2.2.1).2")));
    check("exact reflected subtraction "+name,NS.includes(norm("rw [show "+L+"-1-"+i+"="+L+"-"+(i+1)+" by omega] at "+name)));
    check("reflected original room at minimum J "+name,8+(L==="J"?0:L==="J+1"?1:2)>i);
    nReflect++;
  }
  check("all17 reflected transitions accounted for",(S.match(/:= \(folded_carry_transition/g)||[]).length===nReflect&&nReflect===17);
  const boundRows=[
    ["x","J","ax",[7,8]],["w","J","aw",[6,7,8]],["v","J+1","av",[6,7,8]],["u","J+2","au",[6,7,8]],
    ["r3","J+2","a3",[6,7]],["r2","J+2","a2",[6,7]],["r1","J+2","a1",[6,7]]
  ];
  let nBounds=0;
  for(const[row,L,adm,indices]of boundRows)for(const i of indices){
    check("original carry bound "+row+" far"+i,NS.includes(norm("carry_bounded "+row+" ("+L+") "+adm+".2.2.1 ("+L+"-"+i+") (by omega)")));
    nBounds++;
  }
  check("all17 actual carry bounds accounted for",(S.match(/carry_bounded /g)||[]).length===nBounds&&nBounds===17);
  const flatCalls=[
    ["xw6","x","J",5,"ax","zx","mx"],["xw7","x","J",6,"ax","zx","mx"],["xw8","x","J",7,"ax","zx","mx"],
    ["ur3f","u","J+2",4,"au","zu","mu"],["ur3s","u","J+2",5,"au","zu","mu"],["ur3t","u","J+2",6,"au","zu","mu"],
    ["r3r2f","r3","J+2",4,"a3","z3","m3"],["r3r2s","r3","J+2",5,"a3","z3","m3"],["r3r2t","r3","J+2",6,"a3","z3","m3"],
    ["r2r1f","r2","J+2",4,"a2","z2","m2"],["r2r1s","r2","J+2",5,"a2","z2","m2"],["r2r1t","r2","J+2",6,"a2","z2","m2"],
    ["r1df","r1","J+2",4,"a1","z1","m1"],["r1ds","r1","J+2",5,"a1","z1","m1"]
  ];
  for(const[name,row,L,i,adm,mode,map]of flatCalls){
    check("NG emission original row/mode "+name,NS.includes(norm("have "+name+" := folded_emission_no_overflow "+row+" ("+L+") "+i+" (by omega) "+adm+".2.2.2.1 "+mode)));
    const line=S.split("\n").find(x=>x.trim().startsWith("rw [")&&x.endsWith("at "+name));
    check("NG emission same map and reflected index "+name,!!line&&norm(line).startsWith(norm("rw ["+map+" "+i+" (by omega),show "+L+"-1-"+i+"="+L+"-"+(i+1)+" by omega,")));
  }
  check("all14 NG emissions accounted for",(S.match(/:= folded_emission_no_overflow/g)||[]).length===14);
  for(const[row,L,adm,mode,map,label]of[["w","J","aw","gw","mw","wv"],["v","J+1","av","gv","mv","vu"]])for(const i of[5,6,7]){
    const name=label+(i+1);
    check("G emission original row/mode "+name,NS.includes(norm("have "+name+" := xLowSeventhGrowingEmission "+row+" ("+L+") "+i+" "+adm+" (by decide) (by omega) "+mode)));
    const line=S.split("\n").find(x=>x.trim().startsWith("rw [")&&x.endsWith("at "+name));
    check("G emission same map "+name,!!line&&norm(line).startsWith(norm("rw ["+map+" "+i+" (by omega),")));
  }
  check("all6 G emissions accounted for",(S.match(/:= xLowSeventhGrowingEmission/g)||[]).length===6);

  const foundation=I.called_api_sources["P196.Foundations.LychrelDigitSums"],ten=I.called_api_sources["P196.Direct196Overflow.BTenEighteenZeroNineReturn"];
  for(const [m,f]of Object.entries(I.called_api_sources)){
    const q=P.providers[m].source;
    check("called original source pin "+m,f.pin.bytes===q.bytes&&f.pin.sha256===q.sha256&&f.pin.git_blob===q.git_blob);
  }
  check("original private growing API exact scope",norm(ten.text).includes(norm("private theorem growing_emission (p : Nat → Nat) (L i : Nat) (ha : Admissible L p) (hi : 0 < i) (hfit : i < L) (hg : carry p L = 1) : nextColumns p L i = (p i + carry p i)%10 + (p (i-1) + carry p (L-i))%10 := by")));
  const tick=String.fromCharCode(96);
  check("private alias exact defining module",S.includes("let supplier := "+tick+"P196.Direct196Overflow.BTenEighteenZeroNineReturn"));
  check("private alias exact declared name",S.includes("let name := "+tick+"Direct196Overflow.BTenEighteenZeroNineReturn.growing_emission"));
  check("official private-name constructor",S.includes("(Lean.mkIdent (Lean.mkPrivateNameCore supplier name)).raw"));
  check("original Admissible projections provide bound+reflection",norm(foundation.text).includes(norm("def Admissible (L : Nat) (q : Nat → Nat) : Prop := 0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧ (∀ i, i < L → q i = q (L - 1 - i)) ∧ (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)")));
  check("original folded transition full reflected cut",norm(foundation.text).includes(norm("carry q (L - i) = (q i + carry q (L - 1 - i)) / 10")));
  check("original nongrowing emission formula",norm(foundation.text).includes(norm("(hc : carry q L = 0) : nextColumns q L i = (q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10")));
  const prefixCases=[
    ["x",[4,9,15,5,11,15],{5:1,6:1}],
    ["w",[9,9,10,12,3],{5:0}],["v",[10,9,0,4,6],{5:0}],
    ["u",[1,0,10,4,10],{4:0,5:1}],["r3",[2,1,0,10],{4:1}],
    ["r2",[4,2,1,0],{4:0}],["r1",[8,4,2,0],{4:0}]
  ];
  const prefixEvidence=[];
  for(const[row,word,wanted]of prefixCases){
    const carries=[0];for(const q of word)carries.push(Math.floor((q+carries[carries.length-1])/10));
    for(const[i,c]of Object.entries(wanted)){
      check("fixed-prefix carry normalization "+row+i,carries[Number(i)]===c);
      check("source retains corresponding carry equality "+row+i,NS.includes(norm("have "+row+"Low"+i+" : carry "+row+" "+i+"="+c)));
    }
    prefixEvidence.push({row,word,carries});
  }
  check("x seventh incoming carry derived with both bounds",NS.includes(norm("have xLow7 : carry x 7=0 := by change (x 6+carry x 6)/10=0 rw [xLow6] omega")));
  check("reflected xFar6 zero derives from original seventh",NS.includes("havexFar6Zero:carryx(J-6)=0:=byomega")&&NS.includes("xSeventhUpper:x6≤5"));
  check("u sixth low carry normalization has no standalone tactic after closed numeral rw",!S.includes("rw [uLow5,xThree.1]\n    decide"));
  check("source scalar proof keeps exact neutral-nine split",files["SelectedLowSeventhFlatScalar.lean"].text.includes("by_cases cZero : c=0")&&files["SelectedLowSeventhFlatScalar.lean"].text.includes("have cOne : c=1"));
  check("first scalar preserves eighth lower bound",norm(files["SelectedXLowSeventhScalar.lean"].text).includes("(xLower:3≤x8)"));
  check("first scalar preserves conditional u7=14 physical carry",norm(files["SelectedXLowSeventhScalar.lean"].text).includes("(u7=14→uf7=1)"));
  check("shared high scalar guard retained",norm(files["SelectedHighSeventhFlatScalar.lean"].text).includes("(uPort:t≤14→uf7=1)"));
  return{
    schema:"p196.low-seventh.distinct-source-checks.v1",
    status:checks.every(c=>c.pass)?"PASS_SOURCE_METADATA_ONLY":"SOURCE_READINESS_FINDING",
    checked_inputs:I.selected["dependency_plan.json"].pin,
    checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,
    contracts,fixed_prefix_arithmetic:prefixEvidence,
    scope:{native_or_Lean_execution:0,accepted_provider_replays:0,old_profile_enumerations:0,provider_objects_read:0},
    qualification:"Executed source/contract/graph/API-binding checks only. Proof-body mathematics is assessed separately. No elaboration, axiom output or compiled-object acceptance is claimed."
  };
}
return reviewLowSeventh;
