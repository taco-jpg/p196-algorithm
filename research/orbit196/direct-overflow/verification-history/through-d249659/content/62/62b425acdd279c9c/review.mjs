function review1763(I,pin) {
  const checks=[];
  const check=(id,pass,evidence=null)=>checks.push({id,pass:!!pass,evidence});
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const stable=x=>x===null||typeof x!=="object"?x:Array.isArray(x)?x.map(stable):Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])]));
  const same=(a,b)=>equal(stable(a),stable(b));
  const identity=(b,p)=>{const q=pin(b);return q.bytes===p.bytes&&q.sha256===p.sha256&&q.blob===(p.git_blob||p.blob);};
  const noComments=s=>{
    let out="",i=0,depth=0,line=false,string=false;
    while(i<s.length){
      const c=s[i],n=s[i+1];
      if(line){if(c==="\n"){line=false;out+="\n";}else out+=" ";i++;continue;}
      if(depth){if(c==="/"&&n==="-"){depth++;out+="  ";i+=2;continue;}if(c==="-"&&n==="/"){depth--;out+="  ";i+=2;continue;}out+=c==="\n"?"\n":" ";i++;continue;}
      if(string){out+=c;if(c==="\\"){out+=s[++i]||"";}else if(c==='"')string=false;i++;continue;}
      if(c==="/"&&n==="-"){depth=1;out+="  ";i+=2;continue;}
      if(c==="-"&&n==="-"){line=true;out+="  ";i+=2;continue;}
      if(c==='"')string=true;out+=c;i++;
    }
    return out;
  };
  const imports=s=>[...noComments(s).matchAll(/^\s*import[ \t]+([^\n]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/));
  const decl=(s,name)=>{
    const re=new RegExp("^(?:(?:private|protected)\\s+)?(?:def|theorem)\\s+"+name+"\\b","m");
    const m=re.exec(s);if(!m)return null;
    const rest=s.slice(m.index);
    const next=/\n(?=(?:(?:private|protected)\s+)?(?:def|theorem|macro|end|#print|#check|namespace)\b)/.exec(rest);
    return rest.slice(0,next?next.index:undefined).trimEnd()+"\n";
  };
  const rhs=(s,name)=>{const d=decl(s,name);return d?d.slice(d.indexOf(":=")+2).trimEnd():null;};
  const M=JSON.parse(I.author_map),F=I.files;
  const s=F["BOneSevenSixThreeSelectedReturn.lean"],a=F["BOneSevenSixThreeSelectedReturn.full4.audit.lean"];
  const P=JSON.parse(F["dependency_plan.json"]);
  const ns="Direct196Overflow.BOneSevenSixThreeSelectedReturn";
  const module="P196."+ns;
  const th=["refine_one_seven_six_three_history","previous_one_seven_six_three_selected","refine_two_fourteen_twelve_six_history","previous_two_fourteen_twelve_six_selected"];
  const defs=["OneSevenSixThreeSelectedAt","TwoFourteenTwelveSixSelectedAt"];
  check("author map fixed Git",pin(I.author_map).blob==="7c3ad4dd12408253c4b3bb71dac9805ca5655cd9");
  check("all31 author payloads present",Object.keys(M.files).length===31&&Object.keys(F).length===31);
  for(const[n,p]of Object.entries(M.files))check("complete author payload "+n,typeof F[n]==="string"&&identity(F[n],p));
  check("selected source fixed",pin(s).blob==="a93f4c9c9ff5ae9f2c0bd10cc74f57004f77262a"&&identity(s,P.target.source));
  check("selected audit fixed",pin(a).blob==="72d7617d5a69cf82083fed736f5b5575ae8c7804"&&identity(a,P.target.audit));
  check("selected plan fixed",pin(F["dependency_plan.json"]).blob==="a4de4829686bd5cbc88f7583aad78d82e3bf7462");
  const parents=Object.fromEntries(["1763","1060","10150"].map(k=>[k,JSON.parse(F["references/"+k+".plan.json"])]));
  check("140 accepted rows remain literal",same(P.accepted_providers,parents["1060"].providers));
  check("accepted140 pending3 nodes144",Object.keys(P.accepted_providers).length===140&&Object.keys(P.pending_providers).length===3&&P.accepted_provider_count===140&&P.pending_provider_count===3&&P.node_count===144);
  check("all140 provider source bodies available",Object.keys(I.provider_sources).length===140);
  const graph={},sourcePins={};
  for(const[n,r]of Object.entries(P.accepted_providers)){
    const b=I.provider_sources[n];
    check("provider source full identity "+n,typeof b==="string"&&identity(b,r.source));
    graph[n]=imports(b);
    check("provider actual import list "+n,equal(graph[n],r.imports),graph[n]);
    check("provider original record "+n,same(r,parents["1060"].providers[n]));
    sourcePins[n]=pin(b);
  }
  for(const[label,q]of Object.entries(parents)){
    const n=q.target.module,r=P.pending_providers[n];
    check("parent original full target "+label,same(r.original_target,q.target));
    check("parent pending status "+label,r.status==="SOURCE_ONLY_NATIVE_PENDING_AT_COMPOSITION_FREEZE"&&!r.object&&!r.acceptance);
    check("parent full source "+label,identity(F[r.reference_source_path],r.source));
    check("parent full audit "+label,identity(F[r.reference_audit_path],r.audit));
    check("parent original plan "+label,identity(F["references/"+label+".plan.json"],r.original_plan));
    check("parent original map "+label,identity(F["references/"+label+".map.json"],r.original_map));
    graph[n]=imports(F[r.reference_source_path]);
    check("parent actual imports "+label,equal(graph[n],r.imports));
    const rows=q.providers||q.accepted_providers;
    for(const[m,row]of Object.entries(rows))check("whole original overlap "+label+" "+m,same(row,P.accepted_providers[m]));
  }
  graph[module]=imports(s);
  check("target actual three parent imports",equal(graph[module],P.target.imports)&&same([...graph[module]].sort(),Object.keys(P.pending_providers).sort()));
  check("whole graph from actual source imports",same(graph,P.graph));
  const keys=Object.keys(graph),order=P.topological_order,pos=new Map(order.map((n,i)=>[n,i]));
  check("topological list exact node set",order.length===144&&new Set(order).size===144&&same([...order].sort(),keys.sort()));
  for(const[n,ds]of Object.entries(graph))check("actual imports precede "+n,ds.every(d=>!d.startsWith("P196.")||pos.get(d)<pos.get(n)),ds);
  const seen=new Set(),visit=n=>{if(seen.has(n))return;seen.add(n);for(const d of graph[n]||[])if(d.startsWith("P196."))visit(d);};visit(module);
  check("exact minimal transitive closure",seen.size===144&&Object.keys(graph).every(n=>seen.has(n)));
  const roots=[...new Set(Object.values(graph).flat().filter(n=>!n.startsWith("P196.")))].sort();
  check("standard Lean Std roots only",equal(roots,["Lean","Std"])&&equal(roots,P.standard_runtime_roots));
  const acceptedEdges=Object.entries(graph).filter(([n])=>n in P.accepted_providers).reduce((z,[,ds])=>z+ds.filter(n=>n.startsWith("P196.")).length,0);
  const edges=Object.values(graph).reduce((z,ds)=>z+ds.filter(n=>n.startsWith("P196.")).length,0);
  check("210 accepted214 provider217 total project edges",acceptedEdges===210&&edges-graph[module].length===214&&edges===217);
  check("target source-only freeze explicit",P.status==="SOURCE_ONLY_UNCOMPILED_PENDING_THREE_PARENTS"&&P.target.status==="SOURCE_ONLY_UNCOMPILED");
  check("no proof execution claimed",["native_actions","accepted_proof_replays","raw_object_reads","restoration_actions","original_transition_queries"].every(k=>P[k]===0));
  const clean=noComments(s),cleanA=noComments(a);
  const publics=[...clean.matchAll(/^(def|theorem)\s+([A-Za-z0-9_]+)/gm)].map(m=>[m[1],m[2]]);
  check("exact public four theorems two predicates",same(publics.map(x=>x.join(":")).sort(),[...th.map(x=>"theorem:"+x),...defs.map(x=>"def:"+x)].sort()));
  check("no candidate helpers or private aliases",!/\b(?:private|macro|mkPrivateNameCore|elab|unsafe|axiom)\b/.test(clean));
  check("no admissions or native tactic",!/\b(?:sorry|admit|native_decide|by_contra)\b/.test(clean));
  check("no accepted scalar or transition proof copy",!/\b(?:nongrowing_inverse|growing_source_balance|previous_columns|actual_nongrowing_four_relation)\b/.test(clean));
  check("absolute parent namespace opener",clean.includes("open _root_.Direct196Overflow.BTwoFourteenTwelveSixReturn\n  (OneSevenSixThreeEarlierAt TwoFourteenTwelveSixEarlierAt)"));
  check("no ambiguous bare sibling selective opener",!/^open B[A-Z]/m.test(clean)&&!/^open B[A-Z]/m.test(cleanA));
  check("audit imports only subject",equal(imports(a),[module]));
  check("six audit examples two typed checks",([...cleanA.matchAll(/^example\b/gm)].length===6)&&([...cleanA.matchAll(/^#check\b/gm)].length===2));
  check("source namespace exact",clean.includes("namespace "+ns+"\n")&&clean.includes("end "+ns+"\n"));
  const contracts=JSON.parse(F["public_contracts.json"]);
  check("public contract inventory counts",contracts.theorems.length===4&&contracts.definitions.length===2);
  for(const r of contracts.theorems){
    const name=r.name.split(".").pop(),d=decl(s,name),header=d.slice(0,d.indexOf(":=")).trimEnd();
    check("independent full theorem body "+name,d===r.complete_declaration);
    check("complete header metadata "+name,header===r.header);
    check("complete theorem audit "+name,a.includes(header.replace("theorem "+name,"example")+" :="));
    check("entry contract no extra binders "+name,!/\((?:room|clock|wide|positive|age|fourth|bit)\b/.test(header));
  }
  const additions=[
    "a=b ∧ b=c ∧\n    ((a=0 ∧ b=0 ∧ c=0) ∨ (a=1 ∧ b=1 ∧ c=1)) ∧\n    (a=0 → _root_.Direct196Overflow.BTenSixZeroFourthReturn.TenSixZeroThreeEarlierAt (t-1) R r)",
    "OneSevenSixThreeSelectedAt (t-1) R r"
  ];
  const oldNames=["OneSevenSixThreeEarlierAt","TwoFourteenTwelveSixEarlierAt"],oldSource=F["references/1763.source.lean"];
  const authorInverse=JSON.parse(F["definition_inverse.json"]).inverses;
  const independentInverses=[];
  for(let i=0;i<2;i++){
    const old=rhs(oldSource,oldNames[i]),current=rhs(s,defs[i]);
    const k=old.indexOf("    Canonical (orbit 196 (t-1))"),prefix=old.slice(0,k),body=old.slice(k);
    const expected=prefix+"    (\n"+body+"\n    ) ∧ "+additions[i];
    check("complete original existential body literal "+defs[i],current===expected);
    const reconstructed=current.slice(0,prefix.length)+current.slice(prefix.length+6,current.length-("\n    ) ∧ "+additions[i]).length);
    check("independent exact reverse of wrappers "+defs[i],reconstructed===old);
    const ai=authorInverse[i];
    check("author inverse binds actual whole definitions "+defs[i],ai.old_rhs===old&&ai.selected_rhs===current&&ai.inverse_rhs===old&&ai.literal_prefix===prefix&&ai.literal_existential_body===body&&ai.addition===additions[i]&&ai.literal_inverse===true);
    const r=contracts.definitions.find(x=>x.name===ns+"."+defs[i]);
    check("complete predicate contract "+defs[i],r.expanded_body===current.trim()&&r.complete_declaration===decl(s,defs[i]));
    check("entire expanded predicate rfl audit "+defs[i],a.includes(defs[i]+" t n d = (\n"+current.trim()+") := rfl"));
    check("typed predicate signature "+defs[i],a.includes("#check ("+defs[i]+" : Nat → Nat → (Nat → Nat) → Prop)"));
    independentInverses.push({old_name:oldNames[i],new_name:defs[i],old_rhs:old,selected_rhs:current,literal_prefix:prefix,literal_existential_body:body,addition:additions[i],reconstructed_rhs:reconstructed,exact:reconstructed===old});
  }
  const endpoints=[...th,...defs].map(x=>ns+"."+x);
  for(const [name,b]of [["source",s],["audit",a]]){
    const prints=[...noComments(b).matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]);
    check(name+" six exact axiom endpoints",equal(prints,endpoints));
  }
  const one=decl(s,th[0]),two=decl(s,th[2]);
  check("1763 supplied tuple opened once and whole body retained",one.includes("obtain ⟨can,head,room,clock,r,R,a,b,c,f,body⟩ := history")&&one.includes("have kept := body")&&one.split("f,kept").length-1===2);
  check("low branch uses correct bit order",one.includes("ba,bc,")&&one.includes("have b0 : b=0 := by omega"));
  check("1060 call same row width time and cbit",one.split("BTenSixZeroFourthReturn.previous_ten_six_zero_three_or_twelve").length-1===1&&one.includes("(t-1) R c r cbit canR lowHead"));
  check("10150 exclusion same row width time and cbit",one.split("BTenFifteenZeroFourth.actual_ten_fifteen_zero_three_family_impossible").length-1===1&&one.includes("(t-1) R c r cbit canR highZero"));
  check("whole low history returned unprojected",one.includes("obtain ⟨c0,deeper⟩")&&one.includes("fun _ => deeper"));
  check("both disjunction constructors correct",one.includes("Or.inl ⟨a0,b0,c0⟩")&&one.includes("Or.inr ⟨a1,b1,c1⟩"));
  check("high branch conditional uses a1 contradiction only",one.includes("fun impossible => False.elim (by omega)"));
  check("outer supplied body and same r R retained",two.includes("obtain ⟨can,head,room,clock,r,R,body⟩ := history")&&two.includes("have kept := body")&&two.includes("⟨can,head,room,clock,r,R,kept,selected⟩"));
  check("outer consumes supplied inner not new selection",two.includes("_cut1,_cut2,_cut3,_cut4,_raw,inner")&&two.includes("refine_one_seven_six_three_history (t-1) R r inner")&&!two.includes("previous_one_seven_six_three"));
  check("old entry theorem called once per wrapper",decl(s,th[1]).split("BTwoFourteenTwelveSixReturn.previous_one_seven_six_three").length-1===1&&decl(s,th[3]).split("BTwoFourteenTwelveSixReturn.previous_two_fourteen_twelve_six").length-1===1);
  check("no new Nat clock normalization or rebasing",!/\b(?:Nat\.sub_sub|subst t|set t|let t)\b/.test(clean));
  const uses=JSON.parse(F["used_parent_declarations.json"]);
  check("seven complete supplier declarations",Object.keys(uses).length===7);
  for(const[k,r]of Object.entries(uses)){
    const[label,name]=k.split("."),b=F["references/"+label+".source.lean"];
    check("whole public supplier body "+k,decl(b,name)===r.complete_declaration&&!r.complete_declaration.startsWith("private "));
    check("supplier source exact and pending "+k,identity(b,r.source)&&r.status==="SOURCE_ONLY_NATIVE_PENDING_AT_FREEZE"&&r.new_credit===0);
  }
  const parent1060=decl(F["references/1060.source.lean"],"previous_ten_six_zero_three_or_twelve");
  check("1060 complete required public contract",parent1060.startsWith("theorem previous_ten_six_zero_three_or_twelve\n    (t n c : Nat) (d : Nat → Nat) (bit : c<2)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 4=[10,6,0,3+9*c]) :\n    c=0 ∧ TenSixZeroThreeEarlierAt t n d := by"));
  const parent10150=decl(F["references/10150.source.lean"],"actual_ten_fifteen_zero_three_family_impossible");
  check("10150 complete exclusion contract",parent10150.startsWith("theorem actual_ten_fifteen_zero_three_family_impossible\n    (t n c : Nat) (d : Nat → Nat) (cbit : c<2)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 4=[10,15,0,3+9*c]) : False := by"));
  const before=[],after=[];
  for(let A=0;A<2;A++)for(let B=0;B<2;B++)for(let C=0;C<2;C++)if(B<=A&&B<=C){
    before.push([A,B,C]);const impossibleLow=A===0&&C===1,impossibleHigh=A===1&&B===0;
    if(!impossibleLow&&!impossibleHigh)after.push([A,B,C]);
    check("finite bit selection "+A+B+C,(impossibleLow||impossibleHigh)||(A===B&&B===C));
  }
  check("exact surviving bit triples000111",equal(after,[[0,0,0],[1,1,1]])&&before.length===5);
  check("free final reflected bit retained",rhs(s,defs[0]).includes("(R a b c f : Nat)")&&rhs(s,defs[0]).includes("f<2")&&rhs(s,defs[0]).includes("(R=7 → c=1 ∧ f=b) ∧ (R=8 → f=c)"));
  check("explicit nested witness interface limitation",F["README.md"].includes("does not separately equate variables obtained by")&&F["README.md"].includes("independently unpacking"));
  check("author independence and contribution disclosed",F["README.md"].includes("Root authored the original1763/214126 source and10150 obstruction")&&JSON.parse(F["author_assessments.json"]).independent===false);
  const author=JSON.parse(F["author_checks.json"]);
  check("author493 separate from independent review",author.passed===493&&author.failed===0&&author.source_author_is_independent_reviewer===false);
  return {schema:"p196.1763-selected.independent-static-checks.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_NATIVE_PENDING":"FINDINGS",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,graph:{accepted_providers:140,pending_providers:3,nodes:144,accepted_project_edges:acceptedEdges,provider_project_edges:edges-3,total_project_edges:edges,standard_roots:roots,actual_imports:graph,topological_order:order},inverses:independentInverses,bit_selection:{before,after},native_actions:0,provider_replays:0,provider_builds:0};
}
