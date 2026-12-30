export function run(I) {
  const pin=new Function(I.integrity_source+";return pin;")();
  const checks=[],add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g,"");
  const exact=(s,p)=>{const q=pin(s);return q.blob===(p.git_blob??p.blob??p.sha)&&
    (p.bytes===undefined||q.bytes===p.bytes)&&(p.sha256===undefined||q.sha256===p.sha256);};
  const strip=s=>{let out="",depth=0,line=false,quote=false,escape=false;
    for(let i=0;i<s.length;i++){const c=s[i],n=s[i+1];
      if(line){if(c==="\n"){line=false;out+="\n";}else out+=" ";continue;}
      if(depth){if(c==="/"&&n==="-"){depth++;out+="  ";i++;}
        else if(c==="-"&&n==="/"){depth--;out+="  ";i++;}else out+=c==="\n"?"\n":" ";continue;}
      if(quote){out+=" ";if(escape)escape=false;else if(c==="\\")escape=true;else if(c==='"')quote=false;continue;}
      if(c==="-"&&n==="-"){line=true;out+="  ";i++;continue;}
      if(c==="/"&&n==="-"){depth=1;out+="  ";i++;continue;}
      if(c==='"'){quote=true;out+=" ";continue;}out+=c;
    }return out;};
  const balanced=s=>{const stack=[],closes={")":"(","]":"[","}":"{","⟩":"⟨"};
    for(const c of strip(s)){if("([{⟨".includes(c))stack.push(c);else if(c in closes){if(stack.pop()!==closes[c])return false;}}
    return stack.length===0;};
  const imports=s=>[...strip(s).matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
  const decl=(s,name)=>{const m=new RegExp("^(?:private\\s+)?(?:def|theorem|lemma)\\s+"+name+"\\b","m").exec(s);
    if(!m)return null;const begin=m.index,end=s.indexOf(":=",begin);return end<0?null:s.slice(begin,end).trim();};
  const defBody=(s,name)=>{const m=new RegExp("^def "+name+"\\b","m").exec(s);if(!m)return null;
    const b=s.indexOf(":=",m.index)+2,rest=s.slice(b),end=rest.search(/\n\n(?:theorem|end)\b/);
    return rest.slice(0,end<0?rest.length:end).replace(/^\n/,"").trimEnd();};

 const B=Object.fromEntries(Object.entries(I.bodies).map(([k,v])=>[k,v.body]));
 for(const [k,v]of Object.entries(I.bodies))add("whole identity "+k,exact(v.body,v.pin),v.pin);
 const P=JSON.parse(B.plan),O=JSON.parse(B.parent_plan),S=strip(B.source),A=strip(B.audit),Q=JSON.parse(B.static_lookup);
 add("exact selected source",I.bodies.source.pin.blob==="355143fb187ed2f2dea878b3986fbcef904c6548");
 add("exact selected audit",I.bodies.audit.pin.blob==="63a8130cfb8a03a8c821c63d08d33b157c63c6fb");
 add("exact selected plan",I.bodies.plan.pin.blob==="a48f8d0f522a203da36bdf24590665e51ae4bf02");
 add("balanced source and audit",balanced(S)&&balanced(A));
 add("target source and audit pins",exact(B.source,P.target.source)&&exact(B.audit,P.target.audit));
 add("actual source import",eq(imports(S),["P196.Direct196Overflow.ForwardPrefix"]));
 add("actual audit import",eq(imports(A),[P.target.module]));
 add("one public theorem zero predicates",eq([...S.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),["actual_late_eight_prefixes_excluded"])&&!/^def\s/m.test(S));
 add("one private theorem",eq([...S.matchAll(/^private theorem\s+(\w+)/gm)].map(m=>m[1]),["eight_lookup_none"]));
 add("no admissions native_decide unsafe or custom axiom",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(S));
 const heads=I.expected_heads.map(h=>"["+h.join(",")+"]"),pc=heads.map(h=>"wordPrefix (columnSum d L) 3 ≠ "+h).join(" ∧ "),lc=heads.map(h=>"Agent124.CodeCert.lookupC Agent124.FwdW3.fset (wordCode "+h+") = none").join(" ∧ ");
 add("entire public type",norm(decl(S,"actual_late_eight_prefixes_excluded"))===norm("theorem actual_late_eight_prefixes_excluded (t L : Nat) (d : Nat → Nat) (hcan : Canonical (orbit 196 t) d L) (ht : 100 ≤ t) : "+pc));
 add("entire private lookup type",norm(decl(S,"eight_lookup_none"))===norm("private theorem eight_lookup_none : "+lc));
 const ep="Direct196Overflow.BFwdW3LateEightExclusions.actual_late_eight_prefixes_excluded";
 add("entire full-type audit",norm(A.slice(A.indexOf("#check"),A.indexOf("#print")).trim())===norm("#check ("+ep+" : ∀ (t L : Nat) (d : Nat → Nat), Canonical (orbit 196 t) d L → 100 ≤ t → "+pc+")"));
 add("full1 zero predicates", (A.match(/#check\b/g)||[]).length===1&&!/\bexample\b|\bIff\.rfl\b/.test(A)&&P.target.full_theorem_assertions===1&&P.target.definition_signatures===0&&P.target.definition_body_assertions===0);
 add("all exact axiom endpoints",eq([...S.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]),["actual_late_eight_prefixes_excluded"])&&eq([...A.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]),[ep])&&eq(P.target.axiom_endpoints,[ep]));

 add("complete accepted coverage API",norm(decl(B.forward_prefix,"late_prefix_mem"))===norm("theorem late_prefix_mem (t L : Nat) (d : Nat → Nat) (hcan : Canonical (orbit 196 t) d L) (ht : 100 ≤ t) : 3 ≤ L ∧ Mem Agent124.FwdW3.fset (wordPrefix (columnSum d L) 3)"));
 add("accepted Mem definition",norm(B.forward).includes(norm("def Mem (t : CodeTree) (w : List Nat) : Prop := (lookupC t (wordCode w)).isSome = true")));
 add("absolute coverage call same row guard",S.includes("(_root_.Direct196Overflow.ForwardPrefix.late_prefix_mem t L d hcan ht).2"));
 add("membership rewritten by prefix and none",norm(S).includes(norm("have hm' := hm unfold Agent124.Forward.Mem at hm' rw [h, hn] at hm' exact Bool.false_ne_true hm'")));
 add("eight kernel decision goals present but not executed",norm(S).includes(norm("refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel")));
 add("eight lookup facts used in order",norm(S).includes(norm("obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := eight_lookup_none"))&&norm(S).includes(norm("exact ⟨avoid _ h1, avoid _ h2, avoid _ h3, avoid _ h4, avoid _ h5, avoid _ h6, avoid _ h7, avoid _ h8⟩")));
 add("frozen report requests exactly eight",eq(Q.queries.map(x=>x.head),I.expected_heads));
 add("frozen report reports eight absences; no fresh lookup",Q.queries.length===8&&Q.queries.every(x=>x.present===false));
 for(const r of Q.source_identities)add("frozen table source identity "+r.module,eq([P.providers[r.module].source.bytes,P.providers[r.module].source.sha256,P.providers[r.module].source.git_blob],[r.pin.bytes,r.pin.sha256,r.pin.blob]));
 add("same provider set",Object.keys(P.providers).length===26&&eq(Object.keys(P.providers).sort(),Object.keys(O.providers).sort()));
 for(const[m,r]of Object.entries(P.providers)){
   add("literal accepted row "+m,eq(r,O.providers[m]));
   add("retained row graph "+m,eq(P.graph[m],r.imports));
 }
 add("target graph from actual source",eq(P.graph[P.target.module],imports(S)));
 const mods=Object.keys(P.graph),pos=new Map(P.topological_order.map((m,i)=>[m,i]));
 add("exact27 graph nodes",mods.length===27&&eq(mods.slice().sort(),[...Object.keys(P.providers),P.target.module].sort()));
 add("exact27 topo nodes",P.topological_order.length===27&&pos.size===27&&mods.every(m=>pos.has(m)));
 let edges=0,topo=true,external=true;for(const[m,ds]of Object.entries(P.graph))for(const d of ds){if(d.startsWith("P196.")){edges++;topo&&=pos.has(d)&&pos.get(d)<pos.get(m);}else external&&=["Lean","Std"].includes(d);}
 add("42 actual retained project edges in dependency order",edges===42&&topo&&external);
 const reached=new Set();function visit(m){if(reached.has(m))return;reached.add(m);for(const d of P.graph[m]||[])if(d.startsWith("P196."))visit(d);}visit(P.target.module);
 add("minimal closure27",reached.size===27&&mods.every(m=>reached.has(m)));
 add("old late1213 target absent",!Object.keys(P.providers).includes(O.target.module)&&!Object.values(P.graph).flat().includes(O.target.module));
 add("declared counts and zero action fields",P.accepted_provider_count===26&&P.pending_provider_count===0&&P.node_count===27&&P.project_import_edges===42&&P.native_actions===0&&P.accepted_dependency_rebuilds===0&&P.accepted_dependency_replays===0);
 add("no native tree or orbit evaluation",I.native_actions===0&&I.table_evaluations===0&&I.orbit_evaluations===0);
 return{schema:"p196.late-eight.independent-static-checks.v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,native_actions:0,table_evaluations:0,orbit_evaluations:0};
}
