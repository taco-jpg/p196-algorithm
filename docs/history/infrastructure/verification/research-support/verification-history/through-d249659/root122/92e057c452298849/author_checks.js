return function check(F,H,solve) {
 const checks=[],ck=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const S=F["BThreeFourTenSaturated.lean"],A=F["BThreeFourTenSaturated.full5.audit.lean"],P=JSON.parse(F["dependency_plan.json"]),B=JSON.parse(F["reference/qualified143_union.json"]),C=JSON.parse(F["public_contracts.json"]),U=JSON.parse(F["direct_utility_reuse.json"]),E=JSON.parse(F["scalar_evidence.json"]),N=JSON.parse(F["author_history/preselection_normalization.json"]),O=F["author_history/first_complete_source.lean.txt"];
 const pin=(b,p)=>H.utf8(b).length===p.bytes&&H.sha256(b)===p.sha256;
 ck("selected complete source pin",pin(S,P.target.source));
 ck("selected complete full5 audit pin",pin(A,P.target.audit));
 ck("source-only zero native",P.status==="SOURCE_ONLY_UNCOMPILED"&&P.native_actions===0);
 ck("129 selected accepted providers",Object.keys(P.providers).length===129&&P.accepted_provider_count===129&&P.pending_provider_count===0);
 ck("qualified143 original union count",Object.keys(B.providers).length===143);
 ck("original union whole pin",pin(F["reference/qualified143_union.json"],P.original_union143));
 ck("original qualification map whole pin",pin(F["reference/M203_qualification_map.json"],P.M203_qualification_map));
 ck("full5 and zero predicates",C.theorems.length===5&&C.definitions.length===0&&P.target.full_theorem_count===5&&P.target.definition_count===0);
 ck("no admission/custom axiom/by_contra",!(/\b(sorry|admit|axiom|by_contra)\b/).test(S));
 ck("literal direct imports",same([...S.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),P.target.imports));
 ck("audit imports exact target",A.startsWith("import "+P.target.module+"\n"));
 ck("source five axiom prints",[...S.matchAll(/^#print axioms /gm)].length===5);
 ck("audit five full-type examples",[...A.matchAll(/^example :/gm)].length===5);
 ck("audit five axiom prints",[...A.matchAll(/^#print axioms /gm)].length===5);
 for(const e of C.theorems){
  ck("complete source header "+e.local_name,S.includes(e.header+" := by"));
  ck("complete audit type "+e.local_name,A.includes(e.audit_header+" :=\n  "+e.audit_value));
  ck("same named full type "+e.local_name,e.audit_value==="_root_."+e.name);
  ck("source axiom print "+e.local_name,S.includes("#print axioms "+e.name+"\n"));
  ck("audit axiom print "+e.local_name,A.includes("#print axioms "+e.name+"\n"));
  ck("no width/age guard "+e.local_name,!/\((?:room|width|clock|hn|ht)\s*:/.test(e.raw_type)&&!/\b[3456789]≤n|\b[1234]≤t|0<t/.test(e.raw_type));
  ck("literal plan endpoint "+e.local_name,P.target.theorem_endpoints.some(x=>x.name===e.name&&x.raw_type===e.raw_type&&same(x.callers,e.callers)));
 }
 for(const [m,r]of Object.entries(P.providers)){
  ck("literal qualified row "+m,same(r,B.providers[m]));
  ck("literal declared imports "+m,same(P.graph[m],r.imports));
 }
 const active=[],seen=new Set(),cycles=[];function walk(m){if(active.includes(m)){cycles.push(m);return;}if(seen.has(m))return;active.push(m);for(const x of P.graph[m]||[])walk(x);active.pop();seen.add(m);}walk(P.target.module);
 ck("130 reachable project nodes",[...seen].filter(x=>x.startsWith("P196.")).length===130&&Object.keys(P.graph).length===130&&P.node_count===130);
 ck("acyclic graph",cycles.length===0);
 ck("all selected providers used",Object.keys(P.providers).every(m=>seen.has(m)));
 ck("only Lean/Std standard roots",same([...seen].filter(x=>!x.startsWith("P196.")).sort(),["Lean","Std"]));
 ck("unique complete topological order",P.topological_order.length===130&&new Set(P.topological_order).size===130);
 for(const [m,is]of Object.entries(P.graph))ck("topological order "+m,is.every(i=>!i.startsWith("P196.")||P.topological_order.indexOf(i)<P.topological_order.indexOf(m)));
 for(const [path,body]of Object.entries(F))if(path.startsWith("reference/P196.")&&path.endsWith(".lean.txt")){
  const m=path.slice(10,-9),r=P.providers[m];
  ck("whole directly read donor pin "+m,!!r&&pin(body,r.source));
  ck("whole directly read donor imports "+m,!!r&&same([...body.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),r.imports));
 }
 ck("24 direct utilities",U.entries.length===24&&U.private_count===10&&U.public_api_count===14);
 ck("zero accepted helper copies",U.accepted_proof_copies===0&&U.entries.every(x=>x.new_mathematical_credit===0&&!x.compiled_helper_body_copy));
 for(const u of U.entries){
  const b=F["reference/"+u.module+".lean.txt"];
  ck("exact donor header "+u.name,!!b&&b.includes(u.raw_declaration_header+" :="));
  ck("exact donor visibility "+u.name,u.raw_declaration_header.startsWith(u.private?"private theorem ":"theorem "));
  ck("candidate direct usage "+u.name,S.includes(u.private?u.name+"]":u.name));
 }
 ck("M203 exact private module/name pair",S.includes("let supplier := `P196.Actual196NongrowthAdjacency.ThreeFourUniformIncoming")&&S.includes("let space := `P196.Actual196NongrowthAdjacency.ThreeFourUniformIncoming"));
 ck("M203 public width-six contract retained",U.entries.find(x=>x.name==="actual196_three_four_growing_profile").raw_declaration_header.includes("(hW : 6 ≤ W)"));
 ck("private boundary establishes guard",S.includes("private theorem actual_three_four_ten_room_six")&&S.includes("head : wordPrefix (columnSum d n) 3=[3,4,10]) : 6≤n"));
 ck("old even-growing supplier only in boundary",S.split("actual_three_even_growing_predecessor").length===2&&S.indexOf("actual_three_even_growing_predecessor")<S.indexOf("theorem actual_six_five_nine_fourth_ge_nine"));
 ck("M203 actual profile direct once",S.split("actual196_three_four_growing_profile").length===2&&S.includes("t n d can room first second"));
 ck("M202 actual32 on source own width",S.includes("(t-1) R r canR roomR q0 q1"));
 ck("659 wrapped-nine case not excluded",E.tests.find(x=>x.label==="659_G_fourth_lower9").rows.some(x=>x.current_fourth===9&&x.head.join(",")==="15,9,9,9"&&x.low[3]===1&&x.far[3]===0));
 const specs=[
 ["659_NG_source32",[6,5,9],"NG",()=>true,r=>r.head[0]===3&&r.head[1]===2],
 ["659_G_fourth_lower9",[6,5,9],"G",()=>true,(r,v)=>v>=9&&r.head.slice(0,3).join(",")==="15,9,9"],
 ["121018_NG_after_source_lower9",[12,10,18],"NG",r=>r.head[3]>=9,(r,v)=>v===18&&r.head.join(",")==="6,5,9,9"&&r.far.join(",")==="0,0,0,0"],
 ["3410_G_after_M203_and_fourth18",[3,4,10],"G",r=>r.head.join(",")==="12,10,18,18",(r,v)=>v===18],
 ["690_G_empty",[6,9,0],"G",()=>true,()=>false],
 ["690_NG_reverse_excludes18",[6,9,0],"NG",()=>true,r=>r.head.slice(0,3).join(",")==="3,4,10"&&r.far[2]===0&&r.head[3]!==18]
 ];
 const summary=[];
 for(const [label,prefix,mode,premise,claim]of specs){
  const rows=[];for(let v=0;v<=18;v++)for(const r of solve([...prefix,v]))if(r.mode===mode&&premise(r))rows.push({current_fourth:v,...r,pass:claim(r,v)});
  ck("exact original scalar evidence "+label,same(rows,E.tests.find(x=>x.label===label).rows));
  ck("conditional scalar claim "+label,rows.every(x=>x.pass));
  summary.push({label,rows:rows.length});
 }
 const small=[0,1].map(v=>({v,rows:solve([12,18,v])}));
 ck("both small1218 modes reproduced",same(small,E.small_twelve_eighteen));
 ck("both small1218 same690",small.every(x=>x.rows.length===1&&x.rows[0].mode==="NG"&&x.rows[0].head.join(",")==="6,9,0"));
 ck("small1218 distinct final bits",small.every(x=>x.rows[0].far[2]===x.v));
 const corner=solve([3,4,10]).filter(r=>r.mode==="G").map(r=>({...r,reflected_width4:r.head[1]===r.head[2]}));
 ck("width-four original profiles reproduced",same(corner,E.width4_three_four_ten_growing));
 ck("all five raw G3410 profiles fail width4 reflection",corner.length===5&&corner.every(x=>!x.reflected_width4));
 ck("wide3410 final e0/e1 retained",same([...new Set(E.tests.find(x=>x.label==="3410_G_after_M203_and_fourth18").rows.map(x=>x.far[3]))].sort(),[0,1]));
 ck("690 reverse fourth uses same source",S.includes("change q 3=18 at fourth")&&S.includes("ad (by omega) zero low3 far3 (maps 3 (by omega))"));
 ck("no claimed691 exclusion",!S.includes("theorem actual_six_nine_one_impossible"));
 ck("no pending565 imports",P.target.imports.every(m=>!m.includes("BFiveSixFive")&&!m.includes("BFourteenOne")));
 ck("only original scalar evaluation",E.original_transition_queries===0&&E.native_actions===0);
 const fragments=JSON.parse(F["scripts/source_fragments.json"]);
 ck("literal source assembly",new Function(F["scripts/build_source.js"])()(fragments)===S);
 let forward=O;for(const d of N.changes)forward=forward.replace(d.old,d.new);
 let inverse=S;for(const d of [...N.changes].reverse())inverse=inverse.replace(d.new,d.old);
 ck("author draft original pin",pin(O,N.original));
 ck("author normalization selected pin",pin(S,N.selected));
 ck("exact preselection forward",forward===S&&N.forward_exact);
 ck("exact preselection inverse",inverse===O);
 ck("author normalization not a native failure",N.native_actions===0&&N.status==="UNCOMPILED_AUTHOR_DRAFT_NORMALIZATION");
 return {schema:"p196.executed_source_only_author_checks.v1",status:checks.every(x=>x.pass)?"PASS_AUTHOR_STATIC_NATIVE_PENDING":"AUTHOR_CHECK_FAILURE",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,original_scalar_summary:summary,native_actions:0,provider_rebuilds:0,provider_replays:0,object_reads:0,original_transition_queries:0};
};