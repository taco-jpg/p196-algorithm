function check(I,H){
 const C=[];const test=(name,ok,detail=null)=>C.push({name,pass:!!ok,detail});
 const at=path=>{const r=I.files.find(r=>r.path===path);if(!r)throw Error(path);return r.body;};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const r of I.files)test("whole input identity "+r.path,same(H.pin(r.body),r.pin));
 const base=JSON.parse(at("input/OLD124_PLAN.json"));
 const plans=["core","thin"].map(key=>[key,JSON.parse(at(key+"/SELECTED_DEPENDENCY_PLAN.json"))]);
 for(const [key,p]of plans){
  const t=p.targets[0],name=t.module.split(".").at(-1),src=at(key+"/source/"+t.module.replaceAll(".","/")+".lean.txt");
  const full=at(key+"/audits/"+name+"FullAudit.lean.txt"),imp=at(key+"/audits/"+name+"ImportedAxioms.lean.txt");
  test(key+" source identity",same(H.pin(src),t.source));test(key+" full identity",same(H.pin(full),t.audit));test(key+" imported identity",same(H.pin(imp),t.imported_audit));
  for(const [m,r]of Object.entries(base.providers)){test(key+" literal provider "+m,same(p.providers[m],r));test(key+" inherited adjacency "+m,same(p.graph[m],base.graph[m]));}
  test(key+" exact imports",same([...src.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),t.imports)&&same(p.graph[t.module],t.imports));
  const reachable=new Set;function visit(m){if(reachable.has(m))return;reachable.add(m);for(const dep of p.graph[m]||[])if(dep.startsWith("P196."))visit(dep);}visit(t.module);
  test(key+" minimal complete graph",reachable.size===Object.keys(p.graph).length&&reachable.size===p.node_count);
  test(key+" project edge count",Object.values(p.graph).reduce((s,rs)=>s+rs.filter(m=>m.startsWith("P196.")).length,0)===p.project_import_edges);
  test(key+" topological graph",Object.entries(p.graph).every(([m,ds])=>ds.filter(d=>d.startsWith("P196.")).every(d=>p.topological_order.indexOf(d)>=0&&p.topological_order.indexOf(d)<p.topological_order.indexOf(m))));
  for(const ep of t.theorem_endpoints){const name=ep.split(".").at(-1),i=src.indexOf("theorem "+name+"\n"),j=src.indexOf(" :=",i);test(key+" whole public type "+name,i>=0&&j>i&&full.includes(src.slice(i,j).replace("theorem "+name,"example")+" :="));}
  const ns=t.module.slice(5),eps=t.theorem_endpoints.concat(t.definition_endpoints);
  for(const [label,raw]of [["source",src],["full",full],["imported",imp]])test(key+" "+label+" whole query inventory",same([...raw.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1].includes(".")?x[1]:ns+"."+x[1]),eps));
  test(key+" no bypass",!/\b(sorry|admit|native_decide)\b|^\s*(axiom|constant)\s/m.test(src));
  test(key+" no accepted object",t.object===null&&t.status==="SOURCE_ONLY_UNCOMPILED"&&p.native_actions===0);
 }
 const core=plans[0][1],thin=plans[1][1];
 test("core124 no pending",Object.keys(core.providers).length===124&&Object.keys(core.pending_providers).length===0&&core.node_count===125&&core.project_import_edges===193);
 test("thin124 plus2 pending",Object.keys(thin.providers).length===124&&Object.keys(thin.pending_providers).length===2&&thin.node_count===127&&thin.project_import_edges===196);
 const bp=JSON.parse(at("input/base/SELECTED_DEPENDENCY_PLAN.json"));
 for(const original of [bp.targets[0],core.targets[0]]){const r=thin.pending_providers[original.module];for(const key of Object.keys(original))test("pending literal "+original.module+"/"+key,same(r[key],original[key]));test("pending status "+original.module,r.authority_status==="SOURCE_ONLY_UNCOMPILED");}
 const s=at("core/source/P196/Direct196Overflow/BOneSevenSevenEightNineSixthBound.lean.txt"),old=at("historical/original_core_source.lean.txt");
 const repair=JSON.parse(at("historical/SOURCE_READINESS_CORRECTION.json"));let inv=s;for(const e of [...repair.edits].reverse()){test("exact inverse unique "+e.replacement,inv.split(e.replacement).length===2);inv=inv.replace(e.replacement,e.old);}test("whole exact core inverse",inv===old&&same(H.pin(old),repair.original)&&same(H.pin(s),repair.selected));
 test("core initial/selected public declarations equal",JSON.stringify([...s.matchAll(/theorem (actual_\S+)[\s\S]*? :=/g)].map(x=>x[0]))===JSON.stringify([...old.matchAll(/theorem (actual_\S+)[\s\S]*? :=/g)].map(x=>x[0])));
 const thinS=at("thin/source/P196/Direct196Overflow/BTwoFourteenFourteenSeventeenNineSixthDiagonal.lean.txt"),baseS=at("input/base/whole_source.lean.txt");
 function predBody(raw,name){const st=raw.indexOf("def "+name+" "),nl=raw.indexOf("def "+name+"\n");const i=st>=0?st:nl,j=raw.indexOf("\ntheorem ",i),d=raw.slice(i,j);return d.slice(d.indexOf(": Prop :=")+9).trim();}
 const body=predBody(baseS,"TwoFourteenFourteenSeventeenNineSixthEarlierAt"),expanded=predBody(thinS,"TwoFourteenFourteenSeventeenNineSixthDiagonalAt");
 test("entire original predicate literal prefix",expanded===body+"\n    ∧ (c=1 → b=a)");
 test("expanded thin audit literal",at("thin/audits/BTwoFourteenFourteenSeventeenNineSixthDiagonalFullAudit.lean.txt").includes("("+expanded+") := rfl"));
 test("SAME one witness",(expanded.match(/∃ e a b,/g)||[]).length===1);
 test("thin old history consumed once",(thinS.match(/⟩ := history/g)||[]).length===1);
 test("no widened late guard",!/\(late\s*:|100≤t|102≤t/.test(s+thinS));
 test("core source room6",s.includes("(room : 6≤n)"));
 test("physical raw terminal",s.includes("SevenColumn.OverflowTail [7,7,8,9,v]")&&s.includes("carry (columnSum e K) (K-6)=k"));
 test("neutral equality exact source9",s.includes("[10,6+9*p,1+9*a,7+9*r,2,9]")&&s.includes("carry (columnSum e K) 6=0"));
 test("accepted head-one API once",(s.match(/LowFourStepMode\.actual_head_one_growing_predecessor/g)||[]).length===1);
 test("accepted interior balance four times",(s.match(/:= growing_actual_interior_balance/g)||[]).length===4);
 const rec=JSON.parse(at("arithmetic/ACTUAL_GROWING_SIX_CELLS.json")),rows=new Function(at("arithmetic/check_growing_six_cells.js"))();
 test("whole new scalar rows reproduced",same(rows,rec.rows)&&rows.length===608);
 for(let i=0;i<rows.length;i++){
  const r=rows[i],bits=r.far.slice(1),[p,a,b,s,z,k]=bits;
  test("growing source formula "+i,same(r.source.slice(0,5),[10,6+9*p,1+9*a,7+9*b,2+9*s])&&same(r.low.slice(1,6),[1,p,a,b,s]));
  const outs=[1,7,7,8,9,r.v];
  test("all original growing equations "+i,r.source[0]===10&&r.low[1]===1&&Array.from({length:5},(_,j)=>j+1).every(j=>Math.floor((r.source[j-1]+r.far[j])/10)===r.far[j-1]&&outs[j]===(r.source[j]+r.low[j])%10+(r.source[j-1]+r.far[j])%10&&r.low[j+1]===Math.floor((r.source[j]+r.low[j])/10))&&Math.floor((r.source[5]+k)/10)===z);
  test("bound/neutral boundary "+i,r.v>=1&&r.v<=12&&(r.v!==12||(s===0&&z===1&&k===1&&r.source[5]===9&&r.low[6]===0)));
 }
 test("eight neutral12 profiles",rows.filter(r=>r.v===12).length===8);
 const oldRows=JSON.parse(at("input/base/ACTUAL_FIVE_PROFILES.json")).profiles;
 const kept=oldRows.filter(r=>r.c!==1||r.a===r.b),removed=oldRows.filter(r=>r.c===1&&r.a!==r.b);
 test("exact one removed profile",removed.length===1&&same(removed[0].source,[1,7,7,8,9,14]));
 test("four original profiles retained",kept.length===4&&kept.filter(r=>r.c===0).length===2&&kept.filter(r=>r.c===1).length===2);
 const api=at("input/api/Actual196FourteenSourceNineReturnSlice03.lean.txt");
 test("exact accepted balance signature",api.includes("(hB : 1 ≤ B) (hB8 : B ≤ 8) (hp : p < 2)")&&api.includes("(hupper : DecimalDigits.carry q (K-i+1) = p)"));
 test("all four B values in accepted interior range",[6,1,7,2].every(b=>1<=b&&b<=8));
 return {schema:"p196-sixth-bound-author-result-v1",status:C.every(x=>x.pass)?"PASS_SOURCE_METADATA_AND_NEW_ARITHMETIC_ONLY":"AUTHOR_CHECK_FAILURE",passed:C.filter(x=>x.pass).length,failed:C.filter(x=>!x.pass).length,checks:C,native_actions:0,accepted_proof_replay:0,object_reads:0,python_execution:false,lean_execution:false};
}
return check;
