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

  const F=I.packet_files,M=JSON.parse(I.packet_map_body),A=JSON.parse(F["complete-inputs.json"]);
  const S=A.joined_source.body,U=A.joined_audit.body,T=A.thin_source.body,V=A.thin_audit.body;
  const J=JSON.parse(A.joined_plan_text),P=JSON.parse(A.combined_plan_text),G=JSON.parse(A.growing_plan_text),N=JSON.parse(A.nongrowing_plan_text),B=JSON.parse(A.parent_plan_text);
  const joinedName="actual_four_nine_fifteen_one_low_fifth_impossible",thinName="actual_sixteen_eight_four_zero_five_cases";
  const joinedNS="Direct196Overflow.BFourNineFifteenOneFifthObstruction.",thinNS="Direct196Overflow.BSixteenEightFourZeroFiveCases.";
  add("author packet exact",exact(I.packet_map_body,{git_blob:"2ab49f01a28d18b67867b870a66e411828d6291c"}));
  add("complete thirteen original payloads",M.files.length===13&&eq(Object.keys(F).sort(),M.files.map(r=>r.relative_path).sort()));
  for(const row of M.files)add("whole original body "+row.relative_path,exact(F[row.relative_path],row));
  for(const[label,body,sha]of [
    ["joined source",S,"7ff6477cbcd08b1527a0d5046d5920c5ae16a06a"],
    ["joined audit",U,"33b4f527ba6d31c9016ccbd2c3f8586a3e77b94e"],
    ["consumer source",T,"2486a78e69e39ac5616d87042055be20e6a96a53"],
    ["consumer audit",V,"edaa0d85c0e4ca432b8416291f49bce6f59bee3d"],
    ["joined plan",A.joined_plan_text,I.selected_plan_pins.joined],
    ["combined plan",A.combined_plan_text,I.selected_plan_pins.combined],
    ["parent source",A.parent_source.body,"fd223e88db3e0190bade8bccf1866b3b82eb5b90"],
    ["parent audit",A.parent_audit.body,"ee814a750134f78de1ec4639af609b4fe5dd4fba"],
    ["parent plan",A.parent_plan_text,"a3a5538db590206364c6559ad8e969ee53afd6a9"],
    ["G source",A.growing_source.body,"620df451c47a3c9839fa3baec097e2dd909fdb88"],
    ["G audit",A.growing_audit.body,"790275131352ca24c4abea6f4e05a7344cef4a31"],
    ["G plan",A.growing_plan_text,"0e771f8e0b2a437a8a2d390d7f62fbb09470935e"],
    ["NG source",A.nongrowing_source.body,"93c0b6ba9f0b89b33424924190f842d7d05abca1"],
    ["NG audit",A.nongrowing_audit.body,"f2e0b1db9300d6191b91935074b4c782f0bc9ff0"],
    ["NG plan",A.nongrowing_plan_text,"252e67f8f68eef535bd4078d6217bb6529c2d0e9"]
  ])add("bound "+label,exact(body,{git_blob:sha}));
  add("joined source same input and separate leaf",S===F["source/BFourNineFifteenOneFifthObstruction.lean.txt"]);
  add("consumer source same input and separate leaf",T===F["source/BSixteenEightFourZeroFiveCases.lean.txt"]);
  add("joined audit same input and separate leaf",U===F["audit/joined-full-type.lean.txt"]);
  add("consumer audit same input and separate leaf",V===F["audit/five-cases-full-type.lean.txt"]);
  for(const[label,body]of [["joined source",S],["joined audit",U],["consumer source",T],["consumer audit",V]]){
    add(label+" delimiters",balanced(body));
    add(label+" no proof escape",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(strip(body)));
  }
  const cs=strip(S),ct=strip(T);
  add("joined public theorem only",eq([...cs.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),[joinedName]));
  add("consumer public theorem only",eq([...ct.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),[thinName]));
  add("joined no predicate or copied private proofs",!/^private\s+(theorem|def)\s|^def\s/m.test(cs));
  add("consumer one predicate and no private proofs",eq([...ct.matchAll(/^def\s+(\w+)/gm)].map(m=>m[1]),["FiveCaseLowBranchAt"])&&!/^private\s+(theorem|def)\s/m.test(ct));
  add("joined complete public type",norm(decl(S,joinedName)??"")===norm(I.expected_source_headers[joinedName]));
  add("consumer complete public type",norm(decl(T,thinName)??"")===norm(I.expected_source_headers[thinName]));
  add("predicate complete type",norm(decl(T,"FiveCaseLowBranchAt")??"")===norm("def FiveCaseLowBranchAt (t n : Nat) (d : Nat → Nat) : Prop"));
  const annotationBlocks=s=>{const a=strip(s),out=[];for(let i=0;i<a.length;i++)if(a.startsWith("#check (",i)){let depth=0,end=-1;for(let j=i+7;j<a.length;j++){if(a[j]==="(")depth++;if(a[j]===")"&&--depth===0){end=j;break;}}out.push(end<0?"":a.slice(i,end+1));if(end>=0)i=end;}return out;};
  const ua=annotationBlocks(U),va=annotationBlocks(V);
  add("joined exactly full1 audit",ua.length===1&&norm(ua[0])===norm("#check (@"+joinedNS+joinedName+" : "+I.expected_audit_types[joinedName]+")"));
  add("consumer exactly full1 plus predicate signature",va.length===2&&norm(va[0])===norm("#check (@"+thinNS+thinName+" : "+I.expected_audit_types[thinName]+")")&&norm(va[1])===norm("#check (@"+thinNS+"FiveCaseLowBranchAt : Nat → Nat → (Nat → Nat) → Prop)"));
  const parentBody=defBody(A.parent_source.body,"RestrictedLowBranchSeventhAt"),body=defBody(T,"FiveCaseLowBranchAt");
  add("input parent body literal source",parentBody===A.parent_definition);
  add("input new body literal source",body===A.thin_definition);
  add("entire parent retained and only lower-bit append",body===parentBody.replace("LowBranchSeventhAt t n d","RestrictedLowBranchSeventhAt t n d")+" ∧\n      1≤b+e");
  add("first conjunct complete parent predicate",body.split("\n")[0].trim()==="RestrictedLowBranchSeventhAt t n d ∧");
  const oldTail=parentBody.slice(parentBody.indexOf("\n")+1),newTail=body.slice(body.indexOf("\n")+1);
  add("complete existential body preserved byte-for-byte",newTail===oldTail+" ∧\n      1≤b+e");
  const ast=V.indexOf("=\n  ("),aen=V.indexOf(") := rfl",ast);
  add("whole expanded predicate audit",ast>=0&&aen>ast&&norm(V.slice(ast+5,aen).trim())===norm(body));
  add("single definitional body assertion",([...V.matchAll(/\) := rfl/g)]).length===1&&V.includes(thinNS+"FiveCaseLowBranchAt t n d ="));
  add("joined complete axiom labels",eq([...cs.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]),[joinedNS+joinedName])&&eq([...U.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]),[joinedNS+joinedName]));
  add("consumer complete axiom labels",eq([...ct.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]),[thinNS+thinName,thinNS+"FiveCaseLowBranchAt"])&&eq([...V.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]),[thinNS+thinName,thinNS+"FiveCaseLowBranchAt"]));
  add("same actual predecessor selected once",S.includes("⟨x,K,canX,same,_next,maps,zero,_raw⟩")&&S.includes("actual_four_nine_fifteen_one_nongrowing_history t L d room can head4")&&S.includes("subst K"));
  add("fifth output mapped through same predecessor",S.includes("(image_four q L L d (by omega) maps).trans head4")&&S.includes("rw [image4,maps 4 (by omega),fifth]"));
  add("source-oriented NG API correct time and row",S.includes("actual_nongrowing_to_four_nine_fifteen_one_low_fifth_impossible\n    (t-1) L h x room hbit canX zero image5"));
  add("parent obtained once before strengthening",T.includes("have parent := actual_sixteen_eight_four_zero_seventh_restricted t n d can head")&&T.includes("have parentKeep := parent"));
  const destruct=T.match(/obtain ⟨([\s\S]*?)⟩ := parent/),construct=T.match(/exact ⟨([\s\S]*?)⟩\n\nend/);
  const ds=(destruct?.[1]??"").split(",").map(s=>s.trim()),xs=(construct?.[1]??"").split(",").map(s=>s.trim());
  add("all58 old witness fields reused in order",ds.length===59&&xs.length===60&&ds[0]==="_old"&&xs[0]==="parentKeep"&&eq(ds.slice(1),xs.slice(1,-1))&&xs.at(-1)==="lowerBit");
  add("same earlier X used for contradiction",T.includes("(t-7) J h x (by omega) hbit canX bad"));
  add("own J guard already at least8",body.includes("8≤J")&&body.includes("Canonical (orbit 196 (t-7)) x J"));
  add("only b=e=0 removed",T.includes("have b0 : b=0 := by omega")&&T.includes("have e0 : e=0 := by omega")&&T.includes("simpa only [b0,e0] using headX5"));
  add("h both alternatives retained",T.includes("rcases (show h=0 ∨ h=1 by omega) with rfl | rfl"));
  add("prior111 upper restriction retained",body.includes("b+e+h≤2")&&xs.includes("priorBit"));

  const gname="actual_four_nine_fifteen_one_nongrowing_history",nname="actual_nongrowing_to_four_nine_fifteen_one_low_fifth_impossible",pname="actual_sixteen_eight_four_zero_seventh_restricted";
  add("G parent complete public API",norm(decl(A.growing_source.body,gname)??"")===norm("theorem "+gname+" (t L : Nat) (d : Nat → Nat) (room : 6≤L) (can : Canonical (orbit 196 t) d L) (head : wordPrefix (columnSum d L) 4=[4,9,15,1]) : ∃ x K, Canonical (orbit 196 (t-1)) x K ∧ K=L ∧ nextWidth (columnSum x K) K=L ∧ (∀ i,i<L → nextColumns (columnSum x K) K i=columnSum d L i) ∧ carry (columnSum x K) K=0 ∧ NoOverflow [4,9,15,1] (wordPrefix (columnSum x K) 4) 0 0"));
  add("NG parent complete source-oriented API",norm(decl(A.nongrowing_source.body,nname)??"")===norm("theorem "+nname+" (t L h : Nat) (d : Nat → Nat) (room : 6≤L) (hbit : h<2) (can : Canonical (orbit 196 t) d L) (zero : carry (columnSum d L) L=0) (head : wordPrefix (nextColumns (columnSum d L) L) 5=[4,9,15,1,1+5*h]) : False"));
  add("restricted parent complete public API",norm(decl(A.parent_source.body,pname)??"")===norm("theorem "+pname+" (t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 4=[16,8,4,0]) : RestrictedLowBranchSeventhAt t n d"));
  const slice=A.accepted_sources["P196.Actual196FourteenSourceNineReturnSlice01"];
  add("image_four full accepted API",norm(decl(slice,"image_four")??"")===norm("theorem image_four (q : Nat → Nat) (K L : Nat) (d : Nat → Nat) (hL : 4 ≤ L) (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) : wordPrefix (nextColumns q K) 4 = wordPrefix (columnSum d L) 4"));
  for(const[m,s]of Object.entries(A.accepted_sources)){
    add("complete retained API body identity "+m,exact(s,P.providers[m].source));
    add("retained API actual imports "+m,eq(imports(s),P.providers[m].imports));
  }
  add("standalone136 accepted key set",Object.keys(J.providers).length===136&&eq(Object.keys(J.providers).sort(),Object.keys(N.providers).sort())&&eq(Object.keys(J.providers).sort(),Object.keys(G.providers).sort()));
  for(const[m,row]of Object.entries(J.providers))add("standalone literal accepted row "+m,eq(row,N.providers[m])&&eq(row,G.providers[m]));
  add("combined139 accepted key set",Object.keys(P.providers).length===139&&eq(Object.keys(P.providers).sort(),Object.keys(B.providers).sort()));
  for(const[m,row]of Object.entries(P.providers))add("combined literal accepted row "+m,eq(row,B.providers[m]));
  const oldPending={...B.pending_providers,...Object.fromEntries(B.targets.map(r=>[r.module,r]))};
  add("seven original pending names",Object.keys(P.pending_providers).length===7&&eq(Object.keys(P.pending_providers).sort(),Object.keys(oldPending).sort()));
  for(const[m,row]of Object.entries(P.pending_providers))add("complete original pending row "+m,eq(row,oldPending[m]));
  const componentRows=[G.targets[0],N.targets[0]];
  add("standalone two pending exact source rows",Object.keys(J.pending_providers).length===2&&componentRows.every(r=>eq(J.pending_providers[r.module],r)));
  add("combined G and NG target rows literal",componentRows.every(r=>eq(P.targets.find(x=>x.module===r.module),r)));
  add("combined joined target row literal standalone",eq(P.targets[2],J.targets[0]));
  const sourceByModule={
    [G.targets[0].module]:A.growing_source.body,[N.targets[0].module]:A.nongrowing_source.body,
    [J.targets[0].module]:S,[P.targets[3].module]:T
  },auditByModule={
    [G.targets[0].module]:A.growing_audit.body,[N.targets[0].module]:A.nongrowing_audit.body,
    [J.targets[0].module]:U,[P.targets[3].module]:V
  };
  for(const r of P.targets){
    add("actual target source pin "+r.module,exact(sourceByModule[r.module],r.source));
    add("actual target audit pin "+r.module,exact(auditByModule[r.module],r.audit));
    add("actual target imports "+r.module,eq(imports(sourceByModule[r.module]),r.imports));
    add("target remains pending native "+r.module,r.status==="SOURCE_ONLY_UNCOMPILED"&&!Object.hasOwn(P.providers,r.module));
  }
  add("combined full7 predicate1 metadata",P.targets.reduce((s,r)=>s+r.full_theorem_count,0)===7&&P.targets.reduce((s,r)=>s+r.definition_count,0)===1);
  add("new joined full1 no predicate metadata",J.targets[0].full_theorem_count===1&&J.targets[0].definition_count===0);
  add("new consumer full1 predicate1 metadata",P.targets[3].full_theorem_count===1&&P.targets[3].definition_count===1);
  add("joined actual imports and audit import",eq(imports(S),J.targets[0].imports)&&eq(imports(U),[J.targets[0].module]));
  add("consumer actual imports and audit import",eq(imports(T),P.targets[3].imports)&&eq(imports(V),[P.targets[3].module]));
  const graphResults={};
  for(const[label,Q,ac,pc,tc,nc,ec]of [["joined",J,136,2,1,139,212],["combined",P,139,7,4,150,229]]){
    const rows={...Q.providers,...Q.pending_providers,...Object.fromEntries(Q.targets.map(r=>[r.module,r]))},keys=Object.keys(Q.graph),positions=Object.fromEntries(Q.topological_order.map((m,i)=>[m,i]));
    add(label+" exact disjoint node union",Object.keys(rows).length===nc&&eq(Object.keys(rows).sort(),keys.slice().sort())&&Object.keys(Q.providers).length+Object.keys(Q.pending_providers).length+Q.targets.length===nc);
    add(label+" count metadata",Q.accepted_provider_count===ac&&Q.pending_provider_count===pc&&Q.target_count===tc&&Q.node_count===nc&&Q.project_import_edges===ec);
    add(label+" complete unique topological order",Q.topological_order.length===nc&&new Set(Q.topological_order).size===nc&&eq(Q.topological_order.slice().sort(),keys.slice().sort()));
    let edgeCount=0;const external=new Set();
    for(const[m,deps]of Object.entries(Q.graph)){
      add(label+" exact module imports "+m,eq(deps,rows[m].imports));
      for(const d of deps)if(d.startsWith("P196.")){edgeCount++;add(label+" import edge "+m+" <- "+d,d in rows&&positions[d]<positions[m]);}else external.add(d);
    }
    add(label+" project edge total",edgeCount===ec);
    add(label+" exact standard roots",eq([...external].sort(),["Lean","Std"]));
    const seen=new Set();const visit=m=>{if(seen.has(m))return;seen.add(m);for(const d of Q.graph[m]??[])if(d.startsWith("P196."))visit(d);};
    Q.targets.forEach(r=>visit(r.module));add(label+" minimal transitive union",seen.size===nc&&keys.every(m=>seen.has(m)));
    add(label+" no native or accepted replay",Q.native_actions===0&&Q.accepted_provider_rebuilds===0&&Q.accepted_provider_replays===0&&Q.object_acquisitions===0);
    graphResults[label]={accepted:ac,pending:pc,targets:tc,nodes:nc,project_edges:edgeCount,standard_roots:[...external].sort(),reachable:seen.size};
  }
  const cases=[];for(let b=0;b<2;b++)for(let e=0;e<2;e++)for(let h=0;h<2;h++)cases.push({b,e,h,x:[4,9+5*e,15-e,1+4*b+10*e,10*b+Math.floor(Math.max(0,3+9*h-e)/2)],priorAllowed:b+e+h<=2,selectedAllowed:b+e+h<=2&&1<=b+e,newlyExcluded:b+e+h<=2&&b+e===0});
  add("all eight independent exact bit cases",eq(cases,I.bit_cases));
  add("five retained assignments exactly",eq(cases.filter(r=>r.selectedAllowed).map(({b,e,h})=>[b,e,h]),[[0,1,0],[0,1,1],[1,0,0],[1,0,1],[1,1,0]]));
  add("only two new excluded assignments",eq(cases.filter(r=>r.newlyExcluded).map(({b,e,h,x})=>({b,e,h,x})),[{b:0,e:0,h:0,x:[4,9,15,1,1]},{b:0,e:0,h:1,x:[4,9,15,1,6]}]));
  add("previous111 remains excluded",cases.find(r=>r.b===1&&r.e===1&&r.h===1).priorAllowed===false);
  add("Nat numerator never negative in bit domain",cases.every(r=>3+9*r.h-r.e>=2));

  const PM=JSON.parse(I.retained_parent_peer_map),NM=JSON.parse(I.retained_ng_peer_map),GM=JSON.parse(I.retained_g_peer_map),GR=JSON.parse(I.retained_g_peer_report);
  add("retained parent peer identity",exact(I.retained_parent_peer_map,{git_blob:"1e15bbaf8c4edcf45138156cd2fbf696524d621a"}));
  add("retained NG peer identity",exact(I.retained_ng_peer_map,{git_blob:"4117267421cd4c71b90de36c40e07f973706e284"}));
  add("retained G whole peer identity",exact(I.retained_g_peer_map,{git_blob:"651d638c15569e94a9422648ac0696d63e3ee709"}));
  add("retained G complete report identity",exact(I.retained_g_peer_report,GM.files.find(r=>r.relative_path==="review.json")));
  add("prior peers remain native-pending",[PM,NM,GM,GR].every(x=>x.status==="PASS_SOURCE_REVIEW_NATIVE_PENDING"));
  add("parent exact source/audit bound by prior peer",exact(A.parent_source.body,PM.subject.thin.source)&&exact(A.parent_audit.body,PM.subject.thin.audit));
  add("NG exact source/audit bound by prior peer",exact(A.nongrowing_source.body,NM.subject.source)&&exact(A.nongrowing_audit.body,NM.subject.audit));
  add("G exact source/audit bound by prior peer",exact(A.growing_source.body,{git_blob:GM.subject.source})&&exact(A.growing_audit.body,{git_blob:GM.subject.audit}));
  add("Root original G mathematics contribution preserved",GM.independence===GR.independence&&GM.independence.includes("Root proposed the mathematical backward chain"));
  add("separate bounded G review remains additive",exact(I.retained_g_bounded_map,{git_blob:"f4fb79ceeda4e01e9640687d5e062cc59fd1c5a2"}));
  const old=F["preserved/author-checker-original.mjs"],selected=F["author-checker.mjs"];
  const edits=[
    ['.replace(/^LowBranchSeventhAt t n d/,"RestrictedLowBranchSeventhAt t n d")','.replace("LowBranchSeventhAt t n d","RestrictedLowBranchSeventhAt t n d")'],
    ['a+x.length,0)===edges','a+x.filter(d=>d.startsWith("P196.")).length,0)===edges'],
    ['every(d=>order.has(d)&&order.get(d)<order.get(m))','every(d=>(d==="Lean"||d==="Std")||(order.has(d)&&order.get(d)<order.get(m)))']
  ];
  let forward=old;for(const[a,b]of edits){add("unique author-checker old fragment "+a,forward.split(a).length===2);forward=forward.replace(a,b);}
  let inverse=selected;for(const[a,b]of edits.slice().reverse())inverse=inverse.replace(b,a);
  add("exact entire author-checker forward correction",forward===selected);
  add("exact entire author-checker inverse correction",inverse===old);
  const OR=JSON.parse(F["preserved/author-checks-original.json"]),SR=JSON.parse(F["author-checks.json"]),CR=JSON.parse(F["preserved/checker-correction.json"]);
  add("original22/3 result retained",OR.passed===22&&OR.failed===3&&OR.checks.length===25&&OR.checks.filter(x=>!x.pass).length===3);
  add("selected25/0 result retained",SR.passed===25&&SR.failed===0&&SR.checks.length===25&&SR.checks.every(x=>x.pass));
  add("old three failures were checker shape checks",eq(OR.checks.filter(x=>!x.pass).map(x=>x.name),["entire same-history definition retained","joined complete topological graph","combined complete topological graph"]));
  add("no source audit plan repair imputed",CR.kind==="AUTHOR_CHECKER_ONLY"&&CR.source_changes===0&&CR.audit_changes===0&&CR.plan_changes===0&&CR.native_actions===0);
  add("author retained profiles equal independent result",eq(SR.remaining_profiles,cases.filter(x=>x.selectedAllowed).map(({b,e,h,x})=>({b,e,h,prefix:x}))));
  add("packet counts and scope honest",M.counts.accepted===139&&M.counts.pending===7&&M.counts.targets===4&&M.counts.nodes===150&&M.counts.project_import_edges===229&&M.native_actions===0);
  return {schema:"p196.joined49151-fivecases.independent-checks.v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,check_count:checks.length,graphs:graphResults,complete_predicate_body:body,retained_existential_fields:58,bit_cases:cases,author_checker_edits:edits,qualification:"Two new source/API/whole-audit reviews. Component source reviews and historical provider qualifications retained; no native/compiler/checker invocation, object acquisition, accepted proof replay, host probe, source edit or ref mutation."};
}
