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

  const F=I.packet_files, M=JSON.parse(I.author_map_body), A=JSON.parse(F["complete-inputs.json"]);
  const S=F["BTwoFourSeventeenTenFifthObstruction.lean"], U=F["BTwoFourSeventeenTenFifthObstructionAudit.lean"];
  const P=JSON.parse(F["provider-plan.json"]), B=JSON.parse(A.literal_provider_basis), target=P.targets[0];
  add("original author map exact",exact(I.author_map_body,I.author_map_pin));
  add("all twelve original payload names",eq(Object.keys(F).sort(),M.files.map(x=>x.relative_path).sort())&&M.files.length===12);
  for(const row of M.files)add("original whole payload "+row.relative_path,exact(F[row.relative_path],row));
  add("complete inputs selected source",A.source.body===S&&A.source.sha===target.source.git_blob);
  add("complete inputs selected audit",A.audit.body===U&&A.audit.sha===target.audit.git_blob);
  add("complete inputs selected plan",A.plan_text===F["provider-plan.json"]);
  add("selected source pin",exact(S,target.source));
  add("selected audit pin",exact(U,target.audit));
  add("selected plan pin",exact(F["provider-plan.json"],{git_blob:"252e67f8f68eef535bd4078d6217bb6529c2d0e9"}));
  add("literal136 parent plan exact",exact(A.literal_provider_basis,{git_blob:"bd339621580240b323d021dc4b6fc0c6ea49377a"}));
  add("plan points to retained basis",P.literal_parent_plan==="bd339621580240b323d021dc4b6fc0c6ea49377a");
  add("source delimiters",balanced(S));
  add("audit delimiters",balanced(U));
  const clean=strip(S),auditClean=strip(U),names=Object.keys(I.expected_headers),qualified=names.map(n=>I.full_namespace+n);
  add("three complete public names",eq([...clean.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),names));
  add("three private proof bodies",eq([...clean.matchAll(/^private theorem\s+(\w+)/gm)].map(m=>m[1]),["one_two_eight_fifteen_zero_growing_impossible","two_four_seventeen_ten_nongrowing_ports","four_nine_fifteen_one_nongrowing_ports"]));
  add("no predicate declarations",!/^(?:private\s+)?def\s/m.test(clean));
  add("no proof escape or unsupported by_contra",!/\b(sorry|admit|axiom|native_decide|unsafe|by_contra)\b/.test(clean));
  add("strict source option",clean.includes("set_option autoImplicit false")&&clean.includes("set_option Elab.async false"));
  add("public endpoint count",target.full_theorem_count===3&&target.definition_count===0&&eq(target.definition_endpoints,[]));
  add("full target endpoint identities",eq(target.theorem_endpoints,qualified));
  add("source imports exact plan",eq(imports(S),target.imports)&&eq(target.imports,["Lean","P196.Direct196Overflow.BTenEighteenZeroNineReturn","P196.Actual196TwoFourteenPZeroAOneNineNineEleven"]));
  add("audit imports target only",eq(imports(U),[target.module]));
  const blocks=[];for(let i=0;i<auditClean.length;i++)if(auditClean.startsWith("#check (",i)){
    const start=i+7;let depth=0,end=-1;
    for(let j=start;j<auditClean.length;j++){if(auditClean[j]==="(")depth++;if(auditClean[j]===")"&&--depth===0){end=j;break;}}
    blocks.push(end<0?"":auditClean.slice(i,end+1));if(end>=0)i=end;
  }
  add("exactly three complete audit annotations",blocks.length===3);
  for(const[n,h]of Object.entries(I.expected_headers)){
    const k=names.indexOf(n);
    add("whole public type "+n,norm(decl(S,n)??"")===norm(h));
    add("whole annotated audit "+n,norm(blocks[k]??"")===norm("#check (@"+I.full_namespace+n+" : "+I.expected_audit_types[n]+")"));
  }
  add("all three source axiom endpoints",eq([...clean.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]),qualified));
  add("all three audit axiom endpoints",eq([...auditClean.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]),qualified));
  for(const[m,s]of Object.entries(A.accepted_sources)){
    add("full called source pin "+m,exact(s,P.providers[m].source));
    add("actual called-source imports "+m,eq(imports(s),P.providers[m].imports));
  }
  for(const[n,a]of Object.entries(I.api_headers)){
    add("whole called API "+n,norm(decl(A.accepted_sources[a.module],n)??"")===norm(a.header)&&exact(A.accepted_sources[a.module],a.source_pin));
  }
  add("sixteen whole API headers retained",Object.keys(I.api_headers).length===16);
  const bt=String.fromCharCode(96);
  add("BTen exact official alias",S.includes("let supplier := "+bt+"P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&S.includes("let space := "+bt+"Direct196Overflow.BTenEighteenZeroNineReturn"));
  add("Nine exact official alias",S.includes("let supplier := "+bt+"P196.Actual196TwoFourteenPZeroAOneNineNineEleven")&&S.includes("let space := "+bt+"Actual196TwoFourteenPZeroAOne"));
  add("official alias constructor",([...S.matchAll(/Lean\.mkPrivateNameCore supplier \(space \+\+ n\.getId\)/g)]).length===2);
  const calledTen=[...S.matchAll(/accepted241710Ten\[([A-Za-z0-9_]+)\]/g)].map(m=>m[1]);
  add("only established BTen private APIs",eq([...new Set(calledTen)].sort(),["ng_cell","ng_old_inverse","ng_zero_zero_nine_bit"]));
  const calledNine=[...S.matchAll(/accepted241710Nine\[([A-Za-z0-9_]+)\]/g)].map(m=>m[1]);
  add("one established Nine private API",eq(calledNine,["two_four_seventeen_growing_impossible"]));
  add("actual head-one API uses own positive clock",S.includes("actual_width_five_three t L d (by omega) can")&&S.includes("actual_head_one_growing_predecessor t L d (by omega) (by omega) can first"));
  add("growing predecessor exact width increment",S.includes("have width : K+1=L := by simpa [nextWidth,one] using next"));
  add("five physical output columns mapped",S.includes("rw [image4,maps 4 (by omega),fifth]")&&S.includes("(by change 5≤K; omega) one image5"));
  add("correct overflowFirst namespace",S.includes("simpa only [SevenColumn.overflowFirst] using frame.2"));
  for(const[t,call]of [
    ["first balance","growing_source_balance 1 1 1 a z w"],
    ["second balance","growing_source_balance 1 7 z c w r"],
    ["third balance","growing_source_balance 7 8 w d r u"],
    ["terminal A8 bound","growing_output_bounds 8 r 0 f u hr hu hy4 hv4"]
  ])add("raw growing "+t,S.includes(call));
  add("all reverse carries supplied",S.includes("ha hz hw hy1 hv1 hy2")&&S.includes("hc hw hr hy2 hv2 hy3")&&S.includes("hd hr hu hy3 hv3 hy4"));
  add("nested low carries normalized in order",S.includes("rw [low1,low2,source2] at hv3")&&S.includes("rw [low1,low2,low3,source3] at hv4"));
  add("accepted2417 mode reused at fourth10",S.includes("(accepted241710Nine[two_four_seventeen_growing_impossible] 10)"));
  add("same actual NG predecessor",S.includes("actual_nongrowing_four_relation t L 2 4 17 10 d (by omega) can head4 mode")&&S.includes("subst K"));
  add("first inverse retains fifth port1/0",S.includes("wordPrefix q 4=[1,2,8,15] ∧ carry q 4=1 ∧ carry q (L-4)=0"));
  add("h0 uses complete NgCell equations",S.includes("⟨_bound,_alow,_bfar,lower,upper,balance⟩ := cell4"));
  add("h1 applies earlier actual false on same row",S.includes("actual_one_two_eight_fifteen_zero_impossible (t-1) L x room canX source"));
  add("exceptional9 actual0/0 ports",S.includes("q L 1 0 0 9 ad")&&S.includes("(q 1) (carry q 2) (carry q (L-2)) 1 (by decide) cell1"));
  add("exceptional9 tuple order low before far",S.includes("obtain ⟨h1,l2,f2⟩ := accepted241710Ten[ng_zero_zero_nine_bit]"));
  add("second inverse retains fifth port1/0",S.includes("wordPrefix q 4=[2,4,17,10] ∧ carry q 4=1 ∧ carry q (L-4)=0"));
  add("fifth inverse uses only1 or6",S.includes("(q 4) 1 0 (1+5*h) (carry q 5) (carry q (L-5)) cell")&&S.includes("(by omega) (by omega) (by omega) (by decide)"));
  add("final source orientation explicit",norm(I.expected_headers[names[2]]).includes("carry(columnSumdL)L=0")&&norm(I.expected_headers[names[2]]).includes("wordPrefix(nextColumns(columnSumdL)L)5"));
  add("final application same t,L,d",S.includes("actual_two_four_seventeen_ten_low_fifth_impossible t L h d room hbit can source"));

  add("exact136 accepted set",eq(Object.keys(P.providers).sort(),Object.keys(B.providers).sort())&&Object.keys(P.providers).length===136);
  for(const[m,row]of Object.entries(P.providers)){
    add("literal provider qualification "+m,eq(row,B.providers[m]));
    add("provider graph matches literal imports "+m,eq(P.graph[m],row.imports)&&eq(P.graph[m],B.graph[m]));
  }
  add("zero pending providers",Object.keys(P.pending_providers).length===0&&P.pending_provider_count===0);
  add("single source-only target",P.targets.length===1&&target.status==="SOURCE_ONLY_UNCOMPILED");
  add("graph target actual imports",eq(P.graph[target.module],imports(S)));
  const graphKeys=Object.keys(P.graph),expectedNodes=Object.keys(P.providers).concat(target.module);
  add("exact137 graph nodes",eq(graphKeys.slice().sort(),expectedNodes.slice().sort())&&graphKeys.length===137);
  add("unique complete topological order",P.topological_order.length===137&&new Set(P.topological_order).size===137&&eq(P.topological_order.slice().sort(),graphKeys.slice().sort()));
  const positions=Object.fromEntries(P.topological_order.map((m,i)=>[m,i]));let edges=0;const external=new Set();
  for(const[m,deps]of Object.entries(P.graph))for(const d of deps){
    if(d.startsWith("P196.")){edges++;add("project edge "+m+" <- "+d,d in P.graph&&positions[d]<positions[m]);}
    else external.add(d);
  }
  add("exact208 project import edges",edges===208&&P.project_import_edges===208);
  add("only established standard roots",eq([...external].sort(),["Lean","Std"]));
  const seen=new Set();const visit=m=>{if(seen.has(m))return;seen.add(m);for(const d of P.graph[m]??[])if(d.startsWith("P196."))visit(d);};visit(target.module);
  add("minimal transitive project closure",seen.size===137&&graphKeys.every(m=>seen.has(m)));
  add("count fields agree",P.accepted_provider_count===136&&P.target_count===1&&P.node_count===137);
  add("original provider qualifications unchanged",eq(P.providers,B.providers));
  add("no activation or accepted-proof action claimed",P.native_actions===0&&P.accepted_provider_rebuilds===0&&P.accepted_provider_replays===0&&P.object_acquisitions===0);
  const PM=JSON.parse(I.retained_provider_peer_map_body),PR=JSON.parse(I.retained_provider_peer_report_body);
  add("existing literal-basis whole peer map",exact(I.retained_provider_peer_map_body,{git_blob:"1e15bbaf8c4edcf45138156cd2fbf696524d621a"}));
  add("existing literal-basis whole peer report",exact(I.retained_provider_peer_report_body,PM.files.find(r=>r.relative_path==="report.json")));
  add("retained peer remains source-only",PR.status==="PASS_SOURCE_REVIEW_NATIVE_PENDING"&&PR.actual_checks.passed===881&&PR.actual_checks.failed===0);
  const E=new Function(I.independent_scalar_code.replace("export function","function")+";return enumerate();")();
  add("independent scalar execution matches saved complete data",eq(E,I.independent_scalar_result));
  add("NG241710 unique source and every carry",eq(E.ng241710,[{source:[1,2,8,15],lower:[0,0,0,1],far:[0,0,1,0]}]));
  add("incoming1/0 output0 impossible",eq(E.low1_far0_output0,[]));
  add("incoming1/0 output2 unique zero source",eq(E.low1_far0_output2,[{x:0,nextLow:0,nextFar:1}]));
  add("NG49151 unique source and every carry",eq(E.ng49151,[{source:[2,4,17,10],lower:[0,0,1,1],far:[0,1,1,0]}]));
  add("NG491511 complete five-cell profile",eq(E.ng491511,[{source:[2,4,17,10,0],lower:[0,0,1,1,0],far:[0,1,1,0,0]}]));
  add("NG491516 complete five-cell profile",eq(E.ng491516,[{source:[2,4,17,10,2],lower:[0,0,1,1,0],far:[0,1,1,0,1]}]));
  add("growing128150 no local chain even before terminal",eq(E.growing128150.relaxed_layers,[1,4,8,16,0])&&E.growing128150.terminal_rows.length===0);
  add("neutral-nine exact0/0 cell",eq(E.neutral_ng009,[{x:4,nextLow:0,nextFar:1}]));
  const AR=JSON.parse(F["author-checks.json"]),DR=JSON.parse(F["bounded-scalar-results.json"]);
  add("author21 preserved without peer credit",AR.passed===21&&AR.failed===0&&AR.checks.length===21&&AR.checks.every(x=>x.pass));
  add("author bounded6 preserved without peer credit",DR.passed===6&&DR.failed===0&&DR.checks.length===6&&DR.checks.every(x=>x.pass));
  for(const h of [0,1]){
    const own=h===0?E.ng491511:E.ng491516,claimed=DR.branches.find(r=>r.h===h).source;
    const normRows=claimed.map(r=>({source:r.source,lower:r.low_word,far:r.far_word}));
    add("independent h"+h+" full fifth agrees with preserved diagnostic",eq(own,normRows));
  }
  const D=JSON.parse(F["author-checker-correction.json"]),old=F["original/author-checker.mjs"],selected=F["author-checker.mjs"],failure=JSON.parse(F["original/construction-failure.json"]);
  add("author syntax forward exact",old.replace(D.original_fragment,D.selected_fragment)===selected);
  add("author syntax inverse exact",selected.replace(D.selected_fragment,D.original_fragment)===old);
  add("author-only one character change",pin(old).bytes-pin(selected).bytes===1&&D.net_character_delta===-1);
  add("original syntax failure zero phantom checks",failure.checks_executed===0&&failure.source_changed===false&&failure.audit_changed===false&&failure.native_actions===0);
  add("author correction did not change candidate",D.source===target.source.git_blob&&D.audit===target.audit.git_blob);
  return {schema:"p196.ng49151.independent-whole-peer-checks.v1",checks,check_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,counts:{accepted:136,pending:0,targets:1,nodes:137,project_edges:208,full_theorems:3,predicates:0,called_source_bodies:Object.keys(A.accepted_sources).length,full_api_headers:Object.keys(I.api_headers).length},scalar:E,qualification:"Pure source/data checks plus independent scalar equations. No Lean parse/typecheck, native action, provider rebuild/replay, object acquisition, host probe, or ref action."};
}
