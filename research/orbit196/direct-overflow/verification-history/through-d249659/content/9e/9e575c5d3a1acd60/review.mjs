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
  const F=I.packet_files,M=JSON.parse(I.packet_map_body),AInput=JSON.parse(F["complete-inputs.json"]);
  const S=F["BSixteenEightFourZeroSeventh.lean"],A=F["BSixteenEightFourZeroSeventhAudit.lean"];
  const P=JSON.parse(F["provider-plan.json"]),Q=JSON.parse(AInput.parent_plan_text),C=JSON.parse(AInput.core_plan_text);
  const T=P.targets[0],space="Direct196Overflow.BSixteenEightFourZeroSeventh.";
  const thm="actual_sixteen_eight_four_zero_seventh_history",pred="LowBranchSeventhAt";
  add("complete packet map identity",pin(I.packet_map_body).blob===I.expected_subject.packet);
  add("seven complete source packet payloads",M.files.length===7&&Object.keys(F).length===7);
  for(const row of M.files)add("whole packet bytes: "+row.relative_path,typeof F[row.relative_path]==="string"&&exact(F[row.relative_path],row));
  add("exact target source identity",pin(S).blob===I.expected_subject.source&&exact(S,T.source));
  add("exact target audit identity",pin(A).blob===I.expected_subject.audit&&exact(A,T.audit));
  add("exact selected plan identity",pin(F["provider-plan.json"]).blob===I.expected_subject.plan);
  add("complete author inputs hold exact source audit plan",S===AInput.source.body&&A===AInput.audit.body&&F["provider-plan.json"]===AInput.plan_text);
  add("one target and exact module",P.targets.length===1&&T.module===I.expected_subject.module);
  add("only one public theorem",eq([...strip(S).matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]),[thm]));
  add("only one public predicate",eq([...strip(S).matchAll(/^def\s+(\w+)/gm)].map(x=>x[1]),[pred]));
  add("target endpoint lists exact",eq(T.theorem_endpoints,[space+thm])&&eq(T.definition_endpoints,[space+pred])&&T.full_theorem_count===1&&T.definition_count===1);
  const expectedHeader="theorem "+thm+" (t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 4=[16,8,4,0]) : LowBranchSeventhAt t n d";
  add("complete public theorem has exactly canonical and head premises",norm(decl(S,thm))===norm(expectedHeader));
  add("predicate complete public type",norm(decl(S,pred))===norm("def LowBranchSeventhAt (t n : Nat) (d : Nat → Nat) : Prop"));
  const expectedAudit="#check (@"+space+thm+" : ∀ (t n : Nat) (d : Nat → Nat), Canonical (orbit 196 t) d n → wordPrefix (columnSum d n) 4=[16,8,4,0] → "+space+pred+" t n d)";
  add("complete theorem annotation in audit",norm(A).includes(norm(expectedAudit)));
  add("complete predicate signature annotation in audit",norm(A).includes(norm("#check (@"+space+pred+" : Nat → Nat → (Nat → Nat) → Prop)")));
  add("two full annotations and one equality assertion",(A.match(/^#check \(@/gm)||[]).length===2&&(A.match(/^example /gm)||[]).length===1);
  const body=defBody(S,pred),oldBody=defBody(AInput.parent_source.body,"ExactLowBranchFifthsAt"),oldTuple=oldBody.slice(oldBody.indexOf("  ∃"));
  add("entire old parent is a literal first conjunct",body.startsWith("  ExactLowBranchFifthsAt t n d ∧\n"));
  add("complete same U V W tuple retained literally",body.startsWith("  ExactLowBranchFifthsAt t n d ∧\n"+oldTuple+" ∧\n    NineNineTenEarlierAt (t-6) J b w ∧"));
  add("whole new predicate literal rfl audit",A.includes("("+body+") := rfl"));
  const endpoints=[space+thm,space+pred];
  for(const [name,text] of [["source",S],["audit",A]]) {
    add(name+" exact axiom endpoints",eq([...text.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),endpoints));
    add(name+" balanced delimiters",balanced(text));
    add(name+" has no deferred proof or executable escape",!/\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac)\b/.test(strip(text)));
  }
  add("standard options and no unavailable by_contra",S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false")&&!/\bby_contra\b/.test(strip(S)));
  add("target imports exact declaration graph",eq(imports(S),T.imports)&&eq(imports(A),[T.module]));
  const critical=[
    ["preserve parent before unpack","have parentKeep := parent"],
    ["same original parent call","actual_sixteen_eight_four_zero_exact_fifths t n d can head"],
    ["same W actual core call","(t-6) J b w bbit canW headW"],
    ["preserve whole core before unpack","have earlierKeep := earlier"],
    ["canonical time rewritten only","simpa only [Nat.sub_sub,Nat.reduceAdd] using canX"],
    ["same X column definition","let q := columnSum x J"],
    ["actual q admissibility folded","change Admissible J q at adX"],
    ["actual q map folded","change ∀ i,i<J → nextColumns q J i=columnSum w J i at mapsX"],
    ["same actual W fifth image","(mapsX 4 (by omega)).trans w4"],
    ["actual cell arguments","acceptedSeventh16840Ten[ng_cell] q J 4 e b (3+9*h)"],
    ["actual inverse arguments","(q 4) e b (3+9*h) (carry q 5) (carry q (J-5)) cell"],
    ["existing bit guard on inverse","(by omega) (by omega) (by omega) ebit"],
    ["exact cut from actual carries","acceptedSeventh16840Ten[nongrowing_next_cut] q J 4 b ((3+9*h-e)%2) zeroX low5 far5"],
    ["entire same parent tuple constructor","exact ⟨parentKeep,u,v,w,R,J,b,h,canU,historyU,uFar4,canV,historyV,"],
    ["same X tuple and core constructor","headU5,headV5,headW5,earlierKeep,\n    x,e,canX7,adX,nextX,mapsX,zeroX,rawX,ebit,headX,lowsX,farsX,\n    headX5,low5,far5,lows5,fars5,cut5⟩"]
  ];
  for(const [n,s]of critical)add("proof alignment: "+n,S.includes(s));
  add("no witness-reselection operators",!/\b(?:choose|choose_spec|Classical\.choose)\b/.test(strip(S)));
  add("only three accepted private API references",eq([...S.matchAll(/acceptedSeventh16840Ten\[([A-Za-z0-9_]+)\]/g)].map(m=>m[1]),["ng_cell","ng_old_inverse","nongrowing_next_cut"]));
  add("private alias uses official exact module and namespace",S.includes(String.fromCharCode(96)+"P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&S.includes(String.fromCharCode(96)+"Direct196Overflow.BTenEighteenZeroNineReturn")&&S.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"));
  const AS={...AInput.accepted_sources,...I.extra_accepted_sources};
  for(const [m,s]of Object.entries(AS))add("accepted source identity and import list: "+m,exact(s,P.providers[m].source)&&eq(imports(s),P.providers[m].imports));
  const Ten=AS["P196.Direct196Overflow.BTenEighteenZeroNineReturn"];
  const apiTypes={
    ng_cell:"private theorem ng_cell (p : Nat → Nat) (L i lo hi y : Nat) (ha : Admissible L p) (hfit : i < L) (hng : carry p L = 0) (hl : carry p i = lo) (hh : carry p (L-i) = hi) (hy : nextColumns p L i = y) : NgCell (p i) lo hi y (carry p (i+1)) (carry p (L-(i+1)))",
    ng_old_inverse:"private theorem ng_old_inverse (x lo hi y a b : Nat) (h : NgCell x lo hi y a b) (positive : 1≤y) (bound : y≤17) (notNine : y≠9) (lobit : lo<2) : x=10*hi+(y-lo)/2 ∧ b=(y-lo)%2 ∧ a=hi",
    nongrowing_next_cut:"private theorem nongrowing_next_cut (q : Nat → Nat) (K i lo hi : Nat) (zero : carry q K=0) (low : carry q (i+1)=lo) (high : carry q (K-(i+1))=hi) : actualState K q (i+1)=⟨0,lo,hi,-1,true⟩"
  };
  for(const [n,h]of Object.entries(apiTypes))add("complete called private API type: "+n,norm(decl(Ten,n))===norm(h));
  add("NgCell exact reverse floor and balance",Ten.includes("a = (x + lo) / 10 ∧ hi = (x + b) / 10 ∧\n  y + 10 * (a + hi) = 2 * x + lo + b"));
  add("wordPrefix unfolds through exact segment",AS["P196.Agent104P620Witness.ActualPrefix"].includes("def wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k")&&AS["P196.Agent104P620Witness.ActualPrefix"].includes("| n + 1 => q start :: segment q (start + 1) n"));
  add("full public parent type matches reviewed source",norm(decl(AInput.parent_source.body,"actual_sixteen_eight_four_zero_exact_fifths"))===norm("theorem actual_sixteen_eight_four_zero_exact_fifths (t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 4=[16,8,4,0]) : ExactLowBranchFifthsAt t n d"));
  add("full public core type has no new width or clock guard",norm(decl(AInput.core_source.body,"actual_nine_nine_ten_three_twelve_nongrowing_history"))===norm("theorem actual_nine_nine_ten_three_twelve_nongrowing_history (t n b : Nat) (d : Nat → Nat) (bbit : b<2) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 4=[9,9,10,3+9*b]) : NineNineTenEarlierAt t n b d"));
  const rp=JSON.parse(I.retained.parent_peer_report),rc=JSON.parse(I.retained.core_peer_report);
  add("retained parent peer map and report bound",pin(I.retained.parent_peer_map).blob===I.expected_subject.parent_peer&&pin(I.retained.parent_peer_report).blob==="090a200f302423a305d2223bc4ea66e989962763");
  add("retained core peer map and report bound",pin(I.retained.core_peer_map).blob===I.expected_subject.core_peer&&pin(I.retained.core_peer_report).blob==="e2665924ba51037da452a168d2d69d58d45e4134");
  add("parent report source audit plan exact",exact(AInput.parent_source.body,rp.subject.source)&&exact(AInput.parent_audit.body,rp.subject.audit)&&exact(AInput.parent_plan_text,rp.subject.plan));
  add("core report corrected audit and unchanged source plan exact",exact(AInput.core_source.body,rc.subject.source)&&exact(AInput.core_audit.body,rc.subject.audit)&&exact(AInput.core_plan_text,rc.subject.plan));
  add("retained reviews are source-only and not repeated",rp.actual_checks.passed===636&&rp.actual_checks.failed===0&&rc.actual_checks.passed===600&&rc.actual_checks.failed===0&&rp.status==="PASS_SOURCE_REVIEW_NATIVE_PENDING"&&rc.status==="PASS_SOURCE_REVIEW_NATIVE_PENDING");
  add("core audit repair remains disclosed",rc.open_findings===0&&rc.resolved_findings===1);
  add("exact accepted provider count139",Object.keys(P.providers).length===139&&P.accepted_provider_count===139);
  for(const [m,row]of Object.entries(Q.providers))add("literal accepted provider row: "+m,eq(P.providers[m],row));
  add("no additional accepted rows outside literal parent",eq(Object.keys(P.providers).sort(),Object.keys(Q.providers).sort()));
  add("all124 core rows form literal subset",Object.keys(C.providers).length===124&&Object.entries(C.providers).every(([m,r])=>eq(P.providers[m],r)));
  const pending={...Q.pending_providers,[Q.targets[0].module]:Q.targets[0],[C.targets[0].module]:C.targets[0]};
  add("exact four pending provider set",eq(Object.keys(P.pending_providers).sort(),Object.keys(pending).sort()));
  for(const [m,row]of Object.entries(pending))add("literal pending row and status: "+m,eq(P.pending_providers[m],row)&&row.status==="SOURCE_ONLY_UNCOMPILED"&&row.object===undefined);
  add("target remains source only without object or acceptance",T.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===undefined&&P.status==="SOURCE_ONLY_UNCOMPILED");
  const N={...P.providers,...P.pending_providers,[T.module]:T},G=P.graph;
  add("complete graph node set",Object.keys(N).length===144&&eq(Object.keys(N).sort(),Object.keys(G).sort())&&P.node_count===144);
  const order=P.topological_order,at=new Map(order.map((m,i)=>[m,i]));
  add("complete duplicate-free topological list",order.length===144&&at.size===144&&eq([...at.keys()].sort(),Object.keys(N).sort()));
  for(const [m,r]of Object.entries(N)) {
    add("graph imports equal exact provider record: "+m,eq(G[m],r.imports));
    add("graph dependency order and standard roots: "+m,(G[m]??[]).every(d=>d.startsWith("P196.")?at.has(d)&&at.get(d)<at.get(m):["Lean","Std"].includes(d)));
  }
  const reached=new Set(),walk=m=>{if(reached.has(m))return;reached.add(m);for(const d of G[m])if(d.startsWith("P196."))walk(d);};walk(T.module);
  add("transitive graph is minimal for this target",reached.size===144);
  const edges=Object.values(G).reduce((n,ds)=>n+ds.filter(d=>d.startsWith("P196.")).length,0);
  add("exact project edge count217",edges===217&&P.project_import_edges===217);
  const pendingSources={[Q.targets[0].module]:AInput.parent_source.body,[C.targets[0].module]:AInput.core_source.body};
  for(const [m,s]of Object.entries(pendingSources))add("new pending source identity and actual imports: "+m,exact(s,P.pending_providers[m].source)&&eq(imports(s),G[m]));
  add("all zero-execution qualifications retained",["native_actions","accepted_provider_rebuilds","accepted_provider_replays","object_acquisitions"].every(k=>P[k]===0&&M[k]===0));
  const enumerated=new Function(I.enumerator_source.replace("export function enumerate","function enumerate")+";return enumerate();")();
  add("all eight b e h cases enumerated",enumerated.rows.length===8&&new Set(enumerated.rows.map(r=>[r.b,r.e,r.h].join(","))).size===8);
  for(const r of enumerated.rows) {
    const key=[r.b,r.e,r.h].join(",");
    add("unique full-domain fifth inverse "+key,r.solutions.length===1&&eq(r.solutions[0],r.expected));
    add("fifth inverse hypotheses "+key,r.y>=1&&r.y<=17&&r.y!==9&&r.y-r.e>=0);
    add("fifth bound and next cuts "+key,r.expected.x<=18&&r.expected.low5===r.b&&r.expected.far5===(3+9*r.h-r.e)%2);
    for(const c of r.cells)add("forward reverse emission cell "+key+"/"+c.i,c.range&&c.forward&&c.reverse&&c.emission);
  }
  add("closed inverse has no unsupported restriction on b e h",eq([...new Set(enumerated.rows.map(r=>r.b))],[0,1])&&eq([...new Set(enumerated.rows.map(r=>r.e))],[0,1])&&eq([...new Set(enumerated.rows.map(r=>r.h))],[0,1]));
  return {schema:"p196.low16840.seventh_history.independent_checks.v1",
    passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,
    public_contract:decl(S,thm),predicate_type:decl(S,pred),predicate_body:body,
    called_api_types:apiTypes,scalar_profiles:enumerated,graph:{accepted:139,pending:4,targets:1,nodes:144,project_edges:edges},
    native_actions:0,accepted_provider_replays:0,raw_object_reads:0,
    qualification:"V8 text identity, interface, graph and bounded scalar checks; not Lean parsing, elaboration, kernel proof acceptance or an actual occurrence claim."};
}
