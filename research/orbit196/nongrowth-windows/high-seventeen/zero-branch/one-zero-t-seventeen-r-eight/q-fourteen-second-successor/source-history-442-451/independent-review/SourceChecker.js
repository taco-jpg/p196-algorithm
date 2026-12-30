function reviewQ14SecondSource433(I,U){
  "use strict";
  const checks=[];
  const ok=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
  const norm=s=>String(s).replace(/\s+/g,"").trim();
  const pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
  const same=(a,b)=>JSON.stringify(pin(a))===JSON.stringify(pin(b));
  const identity=s=>U.rawIdentity(U.utf8Encode(s,33554432));
  const wrapper=(name,w)=>{const r=identity(w.body);ok(name,same(r,w.record),r);return w.body;};
  const opens="([{⟨", closes=")]}⟩";
  function splitTop(s,t){
    const parts=[];let depth=0,start=0;
    for(let j=0;j<s.length;j++){
      if(opens.includes(s[j]))depth++;
      else if(closes.includes(s[j]))depth--;
      if(depth===0&&s.startsWith(t,j)){parts.push(s.slice(start,j).trim());start=j+t.length;j+=t.length-1;}
      if(depth<0)throw Error("Unbalanced source expression");
    }
    if(depth!==0)throw Error("Unbalanced source expression");
    parts.push(s.slice(start).trim());return parts;
  }
  function strip(s){
    s=s.trim();
    while(s.startsWith("(")&&s.endsWith(")")){
      let dep=0,whole=true;
      for(let j=0;j<s.length;j++){if(s[j]==="(")dep++;else if(s[j]===")")dep--;if(dep===0&&j<s.length-1){whole=false;break;}}
      if(!whole)break;s=s.slice(1,-1).trim();
    }
    return s;
  }
  function groups(s){
    const out=[];let start=-1,dep=0;
    for(let j=0;j<s.length;j++){if(s[j]==="("){if(dep===0)start=j;dep++;}else if(s[j]===")"){dep--;if(dep===0)out.push(s.slice(start,j+1));}}
    if(dep!==0)throw Error("Unbalanced header");return out;
  }
  function audits(body,parse){
    const marks=[...body.matchAll(/^example\b/gm)];
    return marks.map((m,j)=>{
      let end=j+1<marks.length?marks[j+1].index:body.length;
      const tail=body.slice(m.index,end),stop=tail.search(/^(?:\/--|#print)/m);
      if(stop>=0)end=m.index+stop;
      return parse(body.slice(m.index,end).replace(/^example\b/,"theorem peer_audit_"+j),"peer_audit_"+j);
    });
  }
  const A=JSON.parse(wrapper("complete authored input whole identity",I.author_input));
  const IX=JSON.parse(wrapper("author index whole identity",I.author_index));
  const AR=JSON.parse(wrapper("author review whole identity",I.author_review));
  const AC=JSON.parse(wrapper("author checks whole identity",I.author_checks));
  ok("selected source pin",A.refs.source===I.expected.source);
  ok("selected audit pin",A.refs.audit===I.expected.audit);
  ok("exact complete pool size",Object.keys(A.pool).length===106&&A.whole_body_count===106);
  for(const [sha,w] of Object.entries(A.pool)){
    const r=identity(w.body);
    ok("complete body "+sha,same(r,w.record)&&r.computed_git_blob===sha,r);
  }
  const get=role=>{const sha=A.refs[role],w=A.pool[sha];if(!w)throw Error("Missing complete role "+role);return w.body;};
  const parse=Function(get("parser")+";return parseDH16Declaration;")();
  ok("parser identity",A.refs.parser==="b0fd4806d162a471dda75f282e739c6cc24b5cb8");
  ok("utility identity",A.refs.utility==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  const source=get("source"),audit=get("audit");
  const P=parse(source,A.endpoint),Parent=parse(get("parent_source"),A.parent_endpoint);
  const M=JSON.parse(get("map")),FC=JSON.parse(get("first_complete")),V=JSON.parse(get("inverse"));
  const results=splitTop(P.result,"∧"), branch=splitTop(strip(results[1]),"→");
  ok("original63 arity",P.args.length===63);
  ok("literal original63 parent header",P.header===Parent.header);
  ok("literal original63 argument order",JSON.stringify(P.args)===JSON.stringify(Parent.args));
  ok("two top-level result components",results.length===2);
  ok("whole parent conclusion retained",norm(strip(results[0]))===norm(Parent.result));
  const expectedInlets=[
    "d (i+7)=17","r (i+7)=8",
    "_root_.Direct196Nongrowth.DoubleLowGuard (s (i+7)) (carry s (i+7)+backCarry s (L+4) (i+8)) (carry v (i+7)+backCarry v (L+4) (i+8))",
    "q (i+8)=14",
    "_root_.Direct196Nongrowth.DoubleLowGuard (s (i+10)) (carry s (i+10)+backCarry s (L+4) (i+11)) (carry v (i+10)+backCarry v (L+4) (i+11))"
  ];
  ok("exact five returned inlets",branch.length===6);
  expectedInlets.forEach((x,j)=>ok("returned inlet "+(j+1),norm(strip(branch[j]))===norm(x)));
  const expectedFields=[
    "i+10<L","d (i+10)=9","u (i+10)=9","r (i+10)=18","q (i+10)=16","s (i+10)=16","e (i+10)=10",
    "((a (i+10)=7 ∧ carry a (i+11)=0 ∧ backCarry a (L+1) (i+10)=0) ∨ (a (i+10)=16 ∧ carry a (i+11)=1 ∧ backCarry a (L+1) (i+10)=1))",
    "v (i+10)=13+backCarry s (L+4) (i+11)",
    "2*backCarry s (L+4) (i+11)+backCarry v (L+4) (i+11)≤2",
    "v (i+9)=10","carry v (i+10)=1",
    "(backCarry q (L+3) (i+10)=1 ∧ backCarry s (L+4) (i+10)=1 ∧ backCarry v (L+4) (i+10)=1 ∧ backCarry e (L+2) (i+10)=1)",
    "(carry d (i+11)=1 ∧ backCarry d (L+3) (i+11)=0 ∧ carry u (i+11)=0 ∧ backCarry u (L+3) (i+11)=0 ∧ carry r (i+11)=1 ∧ backCarry r (L+3) (i+11)=0 ∧ carry q (i+11)=1 ∧ carry s (i+11)=1 ∧ carry v (i+11)=1 ∧ carry e (i+11)=1)"
  ];
  const fields=splitTop(branch[5],"∧");
  ok("exact fourteen new conclusion fields",fields.length===14);
  expectedFields.forEach((x,j)=>ok("new conclusion field "+(j+1),norm(strip(fields[j]))===norm(strip(x))));
  ok("map header and complete type",M.literal_header===P.header&&norm(M.complete_result)===norm(P.result));
  ok("map exact public proof",M.complete_public_proof===P.proof);
  ok("map ordered arguments",JSON.stringify(M.ordered_arguments)===JSON.stringify(P.args));
  ok("map returned conditional",norm(M.conditional)===norm(strip(results[1])));
  ok("map no new caller",M.new_caller_hypotheses===0||Array.isArray(M.new_caller_hypotheses)&&M.new_caller_hypotheses.length===0);
  const parentFQ=A.parent_module+"."+A.parent_endpoint;
  const parentCall=P.proof.slice(P.proof.indexOf(parentFQ)+parentFQ.length,P.proof.indexOf("  refine ⟨hWhole"));
  ok("one parent call",P.proof.split(parentFQ).length-1===1);
  ok("exact sixty-three parent operands",norm(parentCall)===norm(P.args.join(" ")));
  ok("whole parent proof retained",P.proof.includes("refine ⟨hWhole, ?_⟩")&&P.proof.includes("intro hDT hRT hGuardT hQX hGuardZ"));
  const parentBranch=splitTop(strip(splitTop(Parent.result,"∧")[1]),"→");
  const parentFields=splitTop(parentBranch[parentBranch.length-1],"∧");
  ok("parent has thirteen profile fields",parentFields.length===13);
  const expectedParentJoin=[
    ["parent E_Y8",parentFields[7],"e (i+9)=8"],
    ["parent Q_Y18",parentFields[4],"q (i+9)=18"],
    ["parent V_Y reflected relation",parentFields[6],"v (i+9)=9+backCarry s (L+4) (i+10)"],
    ["parent A_Y phase3/12",parentFields[8],"((a (i+9)=3 ∧ carry a (i+10)=0 ∧ backCarry a (L+1) (i+9)=0) ∨ (a (i+9)=12 ∧ carry a (i+10)=1 ∧ backCarry a (L+1) (i+9)=1))"],
    ["parent low-Y tuple",parentFields[10],"(carry d (i+9)=0 ∧ carry u (i+9)=0 ∧ carry r (i+9)=1 ∧ carry q (i+9)=1 ∧ carry s (i+9)=1 ∧ carry v (i+9)=0)"],
    ["parent reflected-Y tuple",parentFields[11],"(backCarry d (L+3) (i+9)=1 ∧ backCarry u (L+3) (i+9)=0 ∧ backCarry r (L+3) (i+9)=0 ∧ backCarry q (L+3) (i+9)=1 ∧ backCarry s (L+4) (i+9)=1 ∧ backCarry v (L+4) (i+9)=1)"],
    ["parent ten Z ports",parentFields[12],"(carry d (i+10)=1 ∧ backCarry d (L+3) (i+10)=0 ∧ carry u (i+10)=0 ∧ backCarry u (L+3) (i+10)=0 ∧ carry r (i+10)=0 ∧ backCarry r (L+3) (i+10)=1 ∧ carry q (i+10)=1 ∧ carry s (i+10)=1 ∧ carry e (i+10)=0 ∧ backCarry e (L+2) (i+9)=0)"]
  ];
  expectedParentJoin.forEach(([n,a,b])=>ok(n,norm(strip(a))===norm(strip(b))));
  const inlets=[
    ["thirteen profile projections","⟨hYRoom,_hDY,_hUY,_hRY,hQY,_hSY,hVY,hEY,hAY,_hGuardY,hLowY,hBackY,hZPorts⟩"],
    ["ten Z-port projections","⟨hLDZ,hBDZ,hLUZ,hBUZ,hLRZ,hBRZ,hLQZ,hLSZ,hLEZ,hBEY⟩"],
    ["six reflected-Y projections","⟨_hBDY,_hBUY,_hBRY,hBQY,_hBSY,hBVY⟩"],
    ["E balance current low and predecessor back","simpa only [hZPred,hEY,hLEZ,hBEY,Nat.add_zero,Nat.add_assoc] using h"],
    ["Q balance current low and predecessor back","simpa only [hZPred,hQY,hLQZ,hBQY,Nat.add_assoc] using h"],
    ["both A inherited phases","rcases hAY with hLow | hHigh"],
    ["high A uses the cancellation helper","apply q14_second_a_cancel (e (i+10)) (a (i+10))"],
    ["guard explicitly selects sixteen","(by simpa only [hLSZ] using hGuardZ)"],
    ["reflected S selects V_Y ten","simpa only [hSVZ.2.1] using hVY"],
    ["guard inlet carry rewrites","(by simpa only [hS16,hLSZ,hLVZ] using hGuardZ)"]
  ];
  inlets.forEach(([n,t])=>ok(n,norm(P.proof).includes(norm(t))));
  const equations=[
    ["E equation","have hEMap : d (i+10)+10*carry e (i+11)= e (i+10)+8+backCarry e (L+2) (i+10)"],
    ["A equation","have hAMap : e (i+10)+10*carry a (i+11)= a (i+10)+3+backCarry a (L+1) (i+10)"],
    ["D equation","have hDMap : u (i+10)+10*carry d (i+11)= 2*d (i+10)+1+backCarry d (L+3) (i+11)"],
    ["U equation","have hUMap : r (i+10)+10*carry u (i+11)= 2*u (i+10)+backCarry u (L+3) (i+11)"],
    ["R equation","have hRMap : q (i+10)+10*(carry r (i+11)+1)= 2*r (i+10)+backCarry r (L+3) (i+11)"],
    ["Q equation","have hQMap : s (i+10)+10*(carry q (i+11)+1)= q (i+10)+19+backCarry q (L+3) (i+10)"],
    ["S equation","have hSMap : v (i+10)+10*(carry s (i+11)+backCarry s (L+4) (i+10))= 2*s (i+10)+1+backCarry s (L+4) (i+11)"]
  ];
  equations.forEach(([n,t])=>ok(n,norm(P.proof).includes(norm(t))));
  const expectedHelpers=I.helper_assessments.map(h=>h.name);
  const actualHelpers=[...source.matchAll(/^private theorem (q14_second_\w+)\b/gm)].map(m=>m[1]);
  ok("exact nineteen small helper names",JSON.stringify(actualHelpers)===JSON.stringify(expectedHelpers)&&actualHelpers.length===19);
  for(const h of I.helper_assessments){
    const d=parse(source,h.name);
    const natNames=groups(d.header).filter(g=>/:\s*Nat\s*\)$/.test(g)).flatMap(g=>g.slice(1,g.indexOf(":")).trim().split(/\s+/));
    const authored=A.helper_assessments.find(x=>x.name===h.name);
    ok("helper "+h.name+" body",authored&&d.declaration===authored.body&&same(identity(d.declaration),authored.record));
    ok("helper "+h.name+" bounded Nat interface",natNames.length===h.nat_arguments&&natNames.length<=5);
  }
  const copyNames=["ScalarColumn","scalar_column_of_equations","scalar_nongrowing_index","scalar_growing_index","back_bit","nongrowing_balance","growing_balance","column_constraints","admissible_last","small_strict_room"];
  ok("exact ten copied declarations",JSON.stringify(M.copied_declarations.map(c=>c.name))===JSON.stringify(copyNames));
  M.copied_declarations.forEach(c=>{
    const donor=c.donor.computed_git_blob||c.donor.git_blob;
    const ds=parse(source,c.name).declaration,dd=parse(A.pool[donor].body,c.name).declaration;
    ok("literal copy "+c.name,ds===dd&&ds===c.body&&same(identity(ds),c.record));
  });
  const grow=parse(source,"growing_balance").result;
  ok("growing balance uses current carry",norm(grow)===norm("nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) = q i + q (i - 1) + carry q i + backCarry q L i"));
  const leadingName="three_growing_leading_columns",leading=parse(get("leading_source"),leadingName);
  const leadingFQ="P196.Direct196Nongrowth.GrowingLeadingColumns."+leadingName;
  const leadSlice=P.proof.slice(P.proof.indexOf(leadingFQ)+leadingFQ.length,P.proof.indexOf("  have hZNe"));
  ok("leading exact twelve operands",leading.args.length===12&&norm(leadSlice)===norm("f a e L hf ha he hFG hAG hEG hFA hAE"));
  ok("leading second field A zero nine",norm(splitTop(leading.result,"∧")[1])===norm("a 0=9"));
  ok("only enlarged column windows",["a (L+1) (i+10) ha hZ1","e (L+2) (i+10) he hZ2","d (L+3) (i+10) hd hZ3","u (L+3) (i+10) hu hZ3","r (L+3) (i+10) hr hZ3","q (L+3) (i+10) hq hZ3","s (L+4) (i+10) hs hZ4","v (L+4) (i+10) hv hZ4"].every(t=>norm(P.proof).includes(norm("column_constraints "+t))));
  ok("no F column at Z",!P.proof.includes("column_constraints f")&&!P.proof.includes("growing_balance f"));
  ok("A symmetry is used at the boundary",norm(P.proof).includes(norm("(congrArg a hLast).trans ((admissible_last a L ha).trans hLeading.2.1)")));
  ok("strict room follows non-equality",norm(P.proof).includes(norm("small_strict_room (i+10) L hZLe hZNe")));
  ok("strict bound derived after columns",P.proof.indexOf("have hZStrict")>P.proof.indexOf("have hVZPorts"));
  ok("public proof no solver or unfold",!/\b(?:omega|aesop|native_decide|decide|unfold|simp_all)\b/.test(P.proof));
  ok("selected source no admission placeholder",!/\b(?:sorry|admit|axiom)\b/.test(source));
  ok("exact imports",JSON.stringify([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify([A.parent_module,"P196.Direct196Nongrowth.GrowingLeadingColumns"]));
  ok("explicit source options",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false")&&source.includes("set_option maxHeartbeats 4000000"));
  const E=audits(audit,parse),extraNames=["hDT","hRT","hGuardT","hQX","hGuardZ"],baseGroups=groups(P.header);
  ok("six complete imported examples",E.length===6);
  E.forEach((e,j)=>{
    const gs=groups(e.header);
    ok("audit "+j+" full arity",e.args.length===63+j&&JSON.stringify(e.args)===JSON.stringify(P.args.concat(extraNames.slice(0,j))));
    ok("audit "+j+" unchanged original header",JSON.stringify(gs.slice(0,baseGroups.length).map(norm))===JSON.stringify(baseGroups.map(norm)));
    if(j===0){ok("audit zero complete type",norm(e.type)===norm(P.type));}
    else{
      ok("audit "+j+" branch binders",gs.length===baseGroups.length+j&&gs.slice(baseGroups.length).every((g,k)=>norm(g)===norm("("+extraNames[k]+" : "+strip(expectedInlets[k])+")")));
      ok("audit "+j+" exact remaining result",norm(strip(e.result))===norm(branch.slice(j).join(" → ")));
    }
    const fq=A.module+"."+A.endpoint,application=fq+" "+P.args.join(" ");
    const expectedProof=j===0?application:"("+application+").2 "+extraNames.slice(0,j).join(" ");
    ok("audit "+j+" exact complete application",norm(e.proof)===norm(expectedProof));
  });
  ok("source axiom query present once",source.split("#print axioms "+A.endpoint).length-1===1);
  ok("audit qualified axiom query present once",audit.split("#print axioms "+A.module+"."+A.endpoint).length-1===1);
  ok("first complete selected bodies",FC.source_body===source&&FC.audit_body===audit);
  ok("first complete selected pins",same(FC.selected.source,A.selected.source)&&same(FC.selected.audit,A.selected.audit));
  ok("first complete unexecuted",FC.native_result===null&&FC.object===null&&FC.observed_axioms===null);
  let stageCount=0,positionCount=0;
  for(const [sha,w] of Object.entries(V.pool)){
    ok("inverse complete body "+sha,identity(w.body).computed_git_blob===sha&&same(identity(w.body),w.record));
  }
  for(const p of V.pairs){
    let current=V.pool[p.before.computed_git_blob].body;
    for(const s of p.stages){
      stageCount++;ok("inverse "+p.role+" stage before",identity(current).computed_git_blob===s.before);
      const prev=current;let assembled="",cursor=0;
      for(const e of s.positions){
        positionCount++;ok("inverse "+p.role+" removed span",prev.slice(e.before_start,e.before_start+e.removed.length)===e.removed);
        assembled+=prev.slice(cursor,e.before_start);
        ok("inverse "+p.role+" inserted offset",assembled.length===e.after_start);
        assembled+=e.inserted;cursor=e.before_start+e.removed.length;
      }
      assembled+=prev.slice(cursor);
      ok("inverse "+p.role+" forward exact",identity(assembled).computed_git_blob===s.after&&assembled===V.pool[s.after].body);
      let reversed=assembled;
      for(const e of [...s.positions].reverse()){
        ok("inverse "+p.role+" reverse span",reversed.slice(e.after_start,e.after_start+e.inserted.length)===e.inserted);
        reversed=reversed.slice(0,e.after_start)+e.removed+reversed.slice(e.after_start+e.inserted.length);
      }
      ok("inverse "+p.role+" reverse exact",reversed===prev);
      current=assembled;
    }
    ok("inverse "+p.role+" selected final",same(identity(current),p.after)&&current===(p.role==="source"?source:audit));
  }
  ok("inverse exact2/2/2/3 counts",V.pairs.length===2&&stageCount===2&&positionCount===2&&Object.keys(V.pool).length===3&&JSON.stringify(V.counts)===JSON.stringify({pairs:2,stages:2,positions:2,pooled_bodies:3}));
  ok("inverse dependencies unchanged",V.dependency_edits===0&&V.selected_pair_changes_after_first_complete===0);
  ok("author208 retained read-only",AC.status==="PASS_SOURCE_ONLY_NATIVE_PENDING"&&AC.count===208&&AC.failures.length===0&&AC.checks.every(c=>c.pass===true));
  ok("author complete native-null qualification",A.native_result===null&&A.object===null&&A.observed_axioms===null&&AR.native_result===null&&AR.object===null);
  ok("parent Q14 peer closure held",A.refs.parent_peer_index==="44822152fdb1c00c8bc3e458db3f30607b57da50"&&A.refs.parent_peer_review==="1e7b059d9390f0d0dd7a94156ce2619e5f7db00d");
  ok("author assessment wording preserved",A.helper_assessments.find(h=>h.name==="q14_second_a_cancel").assessment===I.annotation.original);
  ok("external annotation identifies inherited3/12",I.annotation.correction.includes("Inherited A_Y values are3 and12")&&I.annotation.effect.includes("no selected Lean source"));
  ok("author index selected exact",same(IX.selected.source,A.selected.source)&&same(IX.selected.audit,A.selected.audit));
  ok("all ten author publication records recoverable",IX.publication_files.length===10&&IX.publication_files.every(f=>{
    const sha=f.record.computed_git_blob||f.record.git_blob;
    const w=A.pool[sha]||I.published_supplement[sha]||[I.author_input,I.author_review,I.author_checks].find(z=>pin(z.record).computed_git_blob===sha);return !!w&&same(identity(w.body),f.record);
  }));
  ok("independent manual review completeness",I.helper_assessments.length===19&&I.manual_topics.length===15);
  ok("independent scope operations zero",Object.values(I.operations).every(v=>v===0));
  const failures=checks.filter(c=>!c.pass);
  return {schema:"p196-currentgaps433-q14-second-independent-source-checks-v1",
    status:failures.length?"FAIL_SOURCE_COMPARISON":"PASS_SOURCE_ONLY_NATIVE_PENDING",
    selected:A.selected,checks,failures,count:checks.length,passed:checks.length-failures.length,
    original_arity:63,audit_arities:E.map(e=>e.args.length),new_helpers:19,max_new_nat_arguments:5,
    literal_copies:10,manual_topics:15,whole_author_pool_bodies:106,
    inverse_counts:{pairs:V.pairs.length,stages:stageCount,positions:positionCount,pooled_bodies:Object.keys(V.pool).length},
    annotation_correction:I.annotation,operations:{independent_source_comparison:1,author_gate:0,ancestor_gate:0,native:0,finite_search:0,fixture:0,actual_reader:0,decoder:0,provider_original:0},
    native_result:null,object:null,observed_axioms:null,
    qualification:"Only byte/source/interface comparisons ran. Mathematical helper implications were reviewed manually. This is not Lean compilation or native admission."};
}
