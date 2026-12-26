return function verify(input,pin) {
 const {source,audit,module,names,donors,types,raw,args,profiles,scalar}=input;
 const checks=[];const check=(name,pass)=>checks.push({name,pass:!!pass});
 const decls=[...source.matchAll(/^(private )?(def|theorem)\s+([A-Za-z0-9_']+)/gm)];
 check("57 declarations",decls.length===57);
 check("declaration names unique",new Set(decls.map(m=>m[3])).size===decls.length);
 check("exact two public endpoints",JSON.stringify(decls.filter(m=>!m[1]).map(m=>m[3]))===JSON.stringify(names));
 check("exact accepted imports",JSON.stringify(source.match(/^import .+$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums","import P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal"]));
 check("no placeholders or unsafe/native evaluators",!/\b(sorry|admit|native_decide|unsafe|implemented_by)\b/.test(source));
 check("no extra axiom declaration",!/^axiom\b/m.test(source));
 check("single namespace",source.match(/^namespace /gm)?.length===1&&source.match(/^end P196/gm)?.length===1);
 check("strict options",source.includes("set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n"));
 for(const d of donors){check("verbatim private donor "+d.name,source.includes(d.text));check("private donor unique "+d.name,decls.filter(m=>m[3]===d.name).length===1);}
 const examples=[...audit.matchAll(/^example\b/gm)];
 check("exact two audit examples",examples.length===2);
 for(let i=0;i<names.length;i++){
  const fqn=module+"."+names[i],start=examples[i].index+"example".length,end=audit.indexOf(":=",start),at=audit.slice(start,end);
  check("full literal raw type "+names[i],at===raw[fqn]);
  check("trimmed full type "+names[i],at.trim()===types[fqn]);
  check("nine audit arguments "+names[i],audit.includes(fqn+" "+args[fqn].join(" ")+"\n"));
  check("source print inside namespace "+names[i],source.indexOf("#print axioms "+fqn)>source.indexOf("namespace "+module)&&source.indexOf("#print axioms "+fqn)<source.lastIndexOf("end "+module));
  check("audit print "+names[i],audit.includes("#print axioms "+fqn));
 }
 check("seven-time exclusion guard",types[module+"."+names[0]].includes("(hk : 7 ≤ k)"));
 check("eight-time growing-selection guard",types[module+"."+names[1]].includes("(hk : 8 ≤ k)"));
 check("no stronger caller width",Object.values(types).every(t=>t.includes("(hW : 5 ≤ W)")));
 check("two actual growth width reflections plus final selection reflection",(source.match(/have hL5 : 5 ≤ L := by/g)||[]).length===3);
 check("all six nongrowing profiles retain low/high cut lists",profiles.every(o=>source.includes("[carry p 0,carry p 1,carry p 2,carry p 3] = ["+o.low.join(",")+"]")&&source.includes("["+o.high.join(",")+"] := by")));
 check("all actual nongrowing links retain full nextColumns relation",profiles.every(o=>source.includes("private theorem actual_"+o.name)));
 check("complete scalar diagnostic has no failures",scalar.failures.length===0);
 check("no new scalar census is claimed as native",scalar.qualification.includes("not Lean acceptance"));
 return {checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,source:pin(source),audit:pin(audit),public_type_bytes:Object.fromEntries(Object.entries(types).map(([n,t])=>[n,pin(t).bytes])),native_acceptance:false};
};