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
  const F=I.packet_files,M=JSON.parse(I.packet_map_body),B=JSON.parse(F["complete-inputs.json"]);
  const S=F["BFourFourteenFourteenFifthObstruction.lean"],A=F["BFourFourteenFourteenFifthObstructionAudit.lean"],
    U=F["BSixteenEightFourZeroSeventhRestricted.lean"],V=F["BSixteenEightFourZeroSeventhRestrictedAudit.lean"];
  const P=JSON.parse(F["core-provider-plan.json"]),Q=JSON.parse(F["combined-provider-plan.json"]),H=JSON.parse(B.parent_plan_text);
  const core=P.targets[0],thin=Q.targets[1],cs="Direct196Overflow.BFourFourteenFourteenFifthObstruction.",ts="Direct196Overflow.BSixteenEightFourZeroSeventhRestricted.";
  const t1="actual_two_seven_seven_fifth_bound",t2="actual_four_fourteen_fourteen_fifteen_fifteen_impossible",t3="actual_sixteen_eight_four_zero_seventh_restricted",pred="RestrictedLowBranchSeventhAt";
  add("exact complete packet identity",pin(I.packet_map_body).blob==="fae979ef269551eea83d97b68bb873006e67002b");
  add("complete17 packet files",M.files.length===17&&Object.keys(F).length===17);
  for(const r of M.files)add("whole packet identity: "+r.relative_path,typeof F[r.relative_path]==="string"&&exact(F[r.relative_path],r));
  add("source audit plan bindings in complete inputs",S===B.core_source.body&&A===B.core_audit.body&&U===B.thin_source.body&&V===B.thin_audit.body&&F["core-provider-plan.json"]===B.core_plan_text&&F["combined-provider-plan.json"]===B.combined_plan_text);
  const decls={};
  for(const [label,s,a,row,names,defs]of [["core",S,A,core,[t1,t2],[]],["thin",U,V,thin,[t3],[pred]]]){
    add(label+" complete source/audit pins",exact(s,row.source)&&exact(a,row.audit));
    add(label+" exact public theorem set",eq([...strip(s).matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),names));
    add(label+" exact public predicate set",eq([...strip(s).matchAll(/^def\s+(\w+)/gm)].map(m=>m[1]),defs));
    add(label+" exact import statements",eq(imports(s),row.imports)&&eq(imports(a),[row.module]));
    add(label+" public count metadata",row.full_theorem_count===names.length&&row.definition_count===defs.length);
    const space=label==="core"?cs:ts,ep=names.concat(defs).map(n=>space+n);
    add(label+" complete endpoint metadata",eq(row.theorem_endpoints,names.map(n=>space+n))&&eq(row.definition_endpoints,defs.map(n=>space+n)));
    for(const [k,text]of [["source",s],["audit",a]]){
      add(label+" "+k+" exact axiom prints",eq([...text.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),ep));
      add(label+" "+k+" balanced delimiters",balanced(text));
      add(label+" "+k+" no deferred or unchecked proof",!/\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac)\b/.test(strip(text)));
    }
    add(label+" no unavailable by_contra and strict options",!/\bby_contra\b/.test(strip(s))&&s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"));
    add(label+" no current acceptance imputed",row.status==="SOURCE_ONLY_UNCOMPILED"&&row.object===undefined);
    for(const n of names.concat(defs))decls[n]=decl(s,n);
  }
  const headers={
    [t1]:"theorem "+t1+" (t L b v : Nat) (d : Nat → Nat) (room : 6≤L) (bbit : b<2) (can : Canonical (orbit 196 t) d L) (head : wordPrefix (columnSum d L) 5=[2,7,7,5+2*b,v]) : v≤13+2*b",
    [t2]:"theorem "+t2+" (t L : Nat) (d : Nat → Nat) (room : 6≤L) (can : Canonical (orbit 196 t) d L) (head : wordPrefix (columnSum d L) 5=[4,14,14,15,15]) : False",
    [t3]:"theorem "+t3+" (t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 4=[16,8,4,0]) : RestrictedLowBranchSeventhAt t n d",
    [pred]:"def "+pred+" (t n : Nat) (d : Nat → Nat) : Prop"
  };
  for(const [n,h]of Object.entries(headers))add("complete public header: "+n,norm(decls[n])===norm(h));
  const auditTypes=[
    [A,"#check (@"+cs+t1+" : ∀ (t L b v : Nat) (d : Nat → Nat), 6≤L → b<2 → Canonical (orbit 196 t) d L → wordPrefix (columnSum d L) 5=[2,7,7,5+2*b,v] → v≤13+2*b)"],
    [A,"#check (@"+cs+t2+" : ∀ (t L : Nat) (d : Nat → Nat), 6≤L → Canonical (orbit 196 t) d L → wordPrefix (columnSum d L) 5=[4,14,14,15,15] → False)"],
    [V,"#check (@"+ts+t3+" : ∀ (t n : Nat) (d : Nat → Nat), Canonical (orbit 196 t) d n → wordPrefix (columnSum d n) 4=[16,8,4,0] → "+ts+pred+" t n d)"],
    [V,"#check (@"+ts+pred+" : Nat → Nat → (Nat → Nat) → Prop)"]
  ];
  for(let i=0;i<auditTypes.length;i++)add("whole imported type assertion "+i,norm(auditTypes[i][0]).includes(norm(auditTypes[i][1])));
  add("audit assertion counts exact",(A.match(/^#check \(@/gm)||[]).length===2&&(V.match(/^#check \(@/gm)||[]).length===2&&(V.match(/^example /gm)||[]).length===1&&!/^example /m.test(A));
  const parentBody=defBody(B.parent_source.body,"LowBranchSeventhAt"),restrictedBody=defBody(U,pred),parentTuple=parentBody.slice(parentBody.indexOf("  ∃"));
  const expectedRestricted="  LowBranchSeventhAt t n d ∧\n"+parentTuple+" ∧\n      b+e+h≤2";
  add("whole literal parent and SAME entire U V W X body",restrictedBody===expectedRestricted);
  add("complete literal predicate equality audit",V.includes("("+restrictedBody+") := rfl"));
  const delta=JSON.parse(F["source-correction.json"]),old=F["original/BFourFourteenFourteenFifthObstruction.lean"];
  add("source correction exact selected and original identity",delta.original_source===pin(old).blob&&delta.selected_source===pin(S).blob&&delta.unchanged_audit===pin(A).blob);
  add("exact12-byte forward namespace correction",old.split(delta.original_fragment).length===2&&old.replace(delta.original_fragment,delta.selected_fragment)===S&&pin(S).bytes-pin(old).bytes===12);
  add("exact inverse preserves every other source byte",S.split(delta.selected_fragment).length===2&&S.replace(delta.selected_fragment,delta.original_fragment)===old);
  for(const n of [t1,t2])add("namespace correction leaves complete public header "+n,decl(S,n)===decl(old,n));
  for(const [name,p,oldText]of [["core",P,F["original/core-provider-plan.json"]],["combined",Q,F["original/combined-provider-plan.json"]]]){
    const was=JSON.parse(oldText),undo=JSON.parse(JSON.stringify(p));
    delete undo.source_revision;undo.targets[0].source=was.targets[0].source;
    add(name+" plan exact inverse of source pin plus disclosure",eq(undo,was));
    add(name+" accepted rows unchanged by correction",eq(p.providers,was.providers));
    add(name+" pending rows unchanged by correction",eq(p.pending_providers,was.pending_providers));
    add(name+" audit record unchanged",eq(p.targets[0].audit,was.targets[0].audit));
  }
  add("author pre-native finding is not a Lean failure",delta.status==="SOURCE_ONLY_UNCOMPILED"&&delta.qualification.includes("before native invocation"));
  const AS={...B.accepted_sources,...I.extra_accepted_sources};
  for(const [m,s]of Object.entries(AS))add("complete accepted API source pin/import binding: "+m,exact(s,P.providers[m].source)&&eq(imports(s),P.providers[m].imports));
  const nine=AS["P196.Actual196TwoFourteenPZeroAOneNineNineEleven"];
  const nineType="private theorem actual_two_seven_seven_growing_predecessor (t L : Nat) (d : Nat → Nat) (ht : 2 ≤ t) (hL : 4 ≤ L) (hd : Canonical (orbit 196 t) d L) (hp : wordPrefix (columnSum d L) 3 = [2,7,7]) : ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧ nextWidth (columnSum e K) K = L ∧ (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧ DecimalDigits.carry (columnSum e K) K = 1";
  add("complete accepted actual277 predecessor contract",norm(decl(nine,"actual_two_seven_seven_growing_predecessor"))===norm(nineType));
  add("actual277 correct private module namespace",S.includes(String.fromCharCode(96)+"P196.Actual196TwoFourteenPZeroAOneNineNineEleven")&&S.includes(String.fromCharCode(96)+"Actual196TwoFourteenPZeroAOne")&&S.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"));
  add("Ten aliases exact private module namespace",S.includes(String.fromCharCode(96)+"P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&S.includes(String.fromCharCode(96)+"Direct196Overflow.BTenEighteenZeroNineReturn"));
  const G=AS["P196.Actual196BSecondNongrowingRootOneGrowingRestriction"];
  add("balance API requires next reverse carry",decl(G,"growing_source_balance").includes("(hreverse : carry a r = z)")&&decl(G,"growing_source_balance").includes("a = B+9*z ∧ carry a p = z"));
  add("output bound has exact A+10 conclusion",decl(G,"growing_output_bounds").includes("A ≤ v+1 ∧ v ≤ A+10"));
  const prefix=AS["P196.Agent104P620Witness.PrefixInverse"];
  add("overflowFirst2 is definitionally11",prefix.includes("def overflowFirst (v : Nat) : Nat := if v ≤ 9 then v + 9 else 9")&&S.includes("simpa only [SevenColumn.overflowFirst] using frame.2"));
  add("original carry digit definitions retained",prefix.includes("def carry (a x : Nat) : Nat := (a + x) / 10")&&prefix.includes("def lowDigit (a x : Nat) : Nat := (a + x) % 10"));
  const align=[
    ["actual277 clock from own width","actual_width_five_three t L d (by omega) can"],
    ["exact actual predecessor call","accepted41414Nine[actual_two_seven_seven_growing_predecessor]\n      t L d (by omega) (by omega) can head3"],
    ["growing frame at source width at least5","(by change 5≤K; omega) one image5"],
    ["same source whole fifth map","rw [image4,maps 4 (by omega),fifth]"],
    ["first balance includes second reverse carry","growing_source_balance 2 5 1 a z w\n    (by decide) (by decide) (by decide) ha hz hw hy1 hv1 hy2"],
    ["first nested incoming normalization","rw [low1,source1] at hv2"],
    ["second balance includes third reverse carry","growing_source_balance 5 2 z c w r\n    (by decide) (by decide) hz hc hw hr hy2 hv2 hy3"],
    ["second nested incoming normalization","rw [low1,low2,source2] at hv3"],
    ["third balance includes fourth reverse carry","growing_source_balance 2 (3+2*b) w d r u\n    (by omega) (by omega) hw hd hr hu hy3 emit3 hy4"],
    ["third nested incoming normalization","rw [low1,low2,low3,source3] at hv4"],
    ["last output exact bound","growing_output_bounds (3+2*b) r v f u hr hu hy4 hv4"],
    ["actual NG same-width selection","actual_nongrowing_four_relation t L 4 14 14 15 d (by omega) can head4 mode"],
    ["actual NG head2 call at previous time","actual_two_seven_seven_fifth_bound (t-1) L 1 17 x\n    room (by decide) canX source"]
  ];
  for(const [n,s]of align)add("core proof alignment: "+n,S.includes(s));
  add("five actual NG cell and unique inverse calls",(S.match(/accepted41414Ten\[ng_cell\]/g)||[]).length===5&&(S.match(/accepted41414Ten\[ng_old_inverse\]/g)||[]).length===5);
  add("five NG coefficients and port folds",[["0","2"],["1","7"],["2","7"],["3","7"],["4","17"]].every(([i,v])=>S.includes("change q "+i+"="+v+" at h"+i))&&S.includes("change carry q (L-4)=1 at f4")&&S.includes("change carry q 4=0 at l4"));
  add("all fifth output maps use same actual source",S.includes("(maps 4 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 4 0) head)"));
  const thinAlign=[
    "actual_sixteen_eight_four_zero_seventh_history t n d can head",
    "have parentKeep := parent",
    "x,e,canX,adX,nextX,mapsX,zeroX,rawX,ebit,headX,lowsX,farsX",
    "have b1 : b=1 := by omega","have e1 : e=1 := by omega","have h1 : h=1 := by omega",
    "simpa only [b1,e1,h1] using headX5",
    "(t-7) J x (by omega) canX bad",
    "headX5,lowX5,farX5,lowsX5,farsX5,cutX5,restricted⟩"
  ];
  for(let i=0;i<thinAlign.length;i++)add("SAME thin proof binding "+i,U.includes(thinAlign[i]));
  add("thin has no reselection operators",!/\b(?:choose|choose_spec|Classical\.choose)\b/.test(strip(U)));
  const parentReport=JSON.parse(I.parent_peer_report);
  add("retained exact seventh peer",pin(I.parent_peer_map).blob==="5108551acee496cb1e5ed368ffe483eee6744e38"&&pin(I.parent_peer_report).blob==="5bfe110b6685edc5e20c5ce8e3a517a4f50f8902"&&parentReport.actual_checks.passed===577&&parentReport.actual_checks.failed===0);
  add("parent full source audit plan unchanged",exact(B.parent_source.body,parentReport.subject.source)&&exact(B.parent_audit.body,parentReport.subject.audit)&&exact(B.parent_plan_text,parentReport.subject.plan));
  add("combined139 accepted rows exact parent set",eq(Object.keys(Q.providers).sort(),Object.keys(H.providers).sort())&&Object.keys(Q.providers).length===139);
  for(const [m,row]of Object.entries(H.providers))add("literal combined accepted row: "+m,eq(Q.providers[m],row));
  add("standalone136 literal accepted subset",Object.keys(P.providers).length===136&&Object.entries(P.providers).every(([m,r])=>eq(r,H.providers[m])));
  const pending={...H.pending_providers,[H.targets[0].module]:H.targets[0]};
  add("combined five pending rows literal",Object.keys(Q.pending_providers).length===5&&eq(Q.pending_providers,pending));
  for(const [m,r]of Object.entries(Q.pending_providers))add("pending qualification unchanged: "+m,r.status==="SOURCE_ONLY_UNCOMPILED"&&r.object===undefined&&eq(r,pending[m]));
  add("standalone has no pending provider",Object.keys(P.pending_providers).length===0);
  add("same core target in both exact plans",eq(core,Q.targets[0]));
  const graphResults=[];
  for(const [name,p,ncount,ecount]of [["core",P,137,208],["combined",Q,146,221]]){
    const nodes={...p.providers,...p.pending_providers,...Object.fromEntries(p.targets.map(t=>[t.module,t]))},graph=p.graph;
    add(name+" complete exact node set",Object.keys(nodes).length===ncount&&eq(Object.keys(nodes).sort(),Object.keys(graph).sort())&&p.node_count===ncount);
    const at=new Map(p.topological_order.map((m,i)=>[m,i]));
    add(name+" complete unique topological order",at.size===ncount&&p.topological_order.length===ncount&&eq([...at.keys()].sort(),Object.keys(nodes).sort()));
    for(const [m,r]of Object.entries(nodes)){
      add(name+" graph exact import record: "+m,eq(graph[m],r.imports));
      add(name+" graph dependency order: "+m,graph[m].every(d=>d.startsWith("P196.")?at.has(d)&&at.get(d)<at.get(m):["Lean","Std"].includes(d)));
    }
    const seen=new Set(),visit=m=>{if(seen.has(m))return;seen.add(m);for(const d of graph[m])if(d.startsWith("P196."))visit(d);};
    p.targets.forEach(t=>visit(t.module));
    add(name+" minimal union closure",seen.size===ncount);
    const edges=Object.values(graph).reduce((n,ds)=>n+ds.filter(d=>d.startsWith("P196.")).length,0);
    add(name+" exact project edge count",edges===ecount&&p.project_import_edges===ecount);
    add(name+" source-only zero execution qualification",p.status==="SOURCE_ONLY_UNCOMPILED"&&["native_actions","accepted_provider_rebuilds","accepted_provider_replays","object_acquisitions"].every(k=>p[k]===0));
    graphResults.push({name,accepted:Object.keys(p.providers).length,pending:Object.keys(p.pending_providers).length,targets:p.targets.length,nodes:ncount,project_edges:edges});
  }
  const scalar=new Function(I.enumerator_source.replace("export function enumerate","function enumerate")+";return enumerate();")();
  for(const g of scalar.growing){
    const productive=new Map();g.fourth_relaxation.forEach(s=>productive.set(JSON.stringify([s.source.slice(0,3),s.low.slice(0,4),s.far.slice(0,4)]),s));
    add("b"+g.b+" all 304 relaxed fourth choices",g.fourth_relaxation.length===304);
    add("b"+g.b+" all 160 terminal-admissible local choices",g.terminal.length===160);
    add("b"+g.b+" exact eight extendible first-three profiles",productive.size===8);
    add("b"+g.b+" bound in whole relaxation",g.fourth_relaxation.every(s=>s.output[3]<=13+2*g.b)&&g.max===13+2*g.b);
    add("b"+g.b+" sharp bound has terminal witness",g.terminal_max===13+2*g.b);
    let i=0;for(const s of productive.values()){
      add("b"+g.b+" complete source balance profile "+i,s.source[0]===5+9*s.far[1]&&s.source[1]===2+9*s.far[2]&&s.source[2]===3+2*g.b+9*s.far[3]&&s.low[1]===s.far[1]&&s.low[2]===s.far[2]&&s.low[3]===s.far[3]);i++;
    }
  }
  add("growing414 second14 impossible",scalar.impossible_growing_second.length===0);
  add("NG414141515 unique exact predecessor and cuts",scalar.nongrowing.length===1&&eq(scalar.nongrowing[0].source,[2,7,7,7,17])&&eq(scalar.nongrowing[0].lows,[0,0,0,0,0,1])&&eq(scalar.nongrowing[0].fars,[0,0,0,0,1,1]));
  add("NG required17 exceeds b1 bound15",scalar.nongrowing[0].source[4]>13+2);
  add("all eight parent bit profiles and exactly seven retained",scalar.bits.length===8&&scalar.bits.filter(r=>r.retained).length===7);
  for(const r of scalar.bits)add("only111 head and restriction "+[r.b,r.e,r.h].join(","),r.excluded_head===!r.retained&&r.excluded_head===(r.b===1&&r.e===1&&r.h===1));
  return {schema:"p196.low16840.direct_bit.independent_checks.v1",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,
    public_contracts:decls,predicate_body:restrictedBody,graphs:graphResults,scalar_profiles:scalar,
    native_actions:0,accepted_provider_replays:0,raw_object_reads:0,
    qualification:"Text/API/body/authority graph checks and exact finite scalar calculations, not Lean parsing or native proof acceptance."};
}
