function review15915Selected(I,pin){
 const checks=[];const check=(id,pass,evidence=null)=>checks.push({id,pass:!!pass,evidence});
 const norm=x=>x===null||typeof x!=="object"?x:Array.isArray(x)?x.map(norm):Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])]));
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),same=(a,b)=>eq(norm(a),norm(b));
 const identity=(b,p)=>{const q=pin(b);return q.bytes===p.bytes&&q.sha256===p.sha256&&q.blob===(p.git_blob||p.blob);};
 const strip=s=>{let o="",i=0,depth=0,line=false,str=false;while(i<s.length){const c=s[i],n=s[i+1];if(line){o+=c==="\n"?"\n":" ";if(c==="\n")line=false;i++;continue;}if(depth){if(c==="/"&&n==="-"){depth++;o+="  ";i+=2;continue;}if(c==="-"&&n==="/"){depth--;o+="  ";i+=2;continue;}o+=c==="\n"?"\n":" ";i++;continue;}if(str){o+=c;if(c==="\\")o+=s[++i]||"";else if(c==='"')str=false;i++;continue;}if(c==="/"&&n==="-"){depth=1;o+="  ";i+=2;continue;}if(c==="-"&&n==="-"){line=true;o+="  ";i+=2;continue;}if(c==='"')str=true;o+=c;i++;}return o;};
 const imports=s=>[...strip(s).matchAll(/^\s*import[ \t]+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 const decl=(s,n)=>{const m=new RegExp("^(?:(?:private|protected)\\s+)?(?:theorem|def)\\s+"+n+"\\b","m").exec(s);if(!m)return null;const z=s.slice(m.index),end=/\n(?=(?:(?:private|protected)\s+)?(?:def|theorem|macro|end|#print|#check|namespace)\b)/.exec(z);return z.slice(0,end?end.index:undefined).trimEnd()+"\n";};
 const rhs=(s,n)=>{const d=decl(s,n);return d.slice(d.indexOf(":=")+2).trimEnd();};
 const M=JSON.parse(I.author_map),F=I.files,P=JSON.parse(F["dependency_plan.json"]);
 const ns="Direct196Overflow.BOneFiveNineFifteenSelectedReturn",module="P196."+ns;
 const s=F["BOneFiveNineFifteenSelectedReturn.lean"],a=F["BOneFiveNineFifteenSelectedReturn.full3.audit.lean"];
 const parentSources={
  "P196.Direct196Overflow.BOneFiveNineFifteenReturn":F["references/BOneFiveNineFifteenReturn.lean"],
  "P196.Direct196Overflow.BTenThirteenFiveNineExclusion":F["references/BTenThirteenFiveNineExclusion.lean"]
 };
 const parentAudits={
  "P196.Direct196Overflow.BOneFiveNineFifteenReturn":F["references/BOneFiveNineFifteenReturn.full1.audit.lean"],
  "P196.Direct196Overflow.BTenThirteenFiveNineExclusion":F["references/BTenThirteenFiveNineExclusion.full4.audit.lean"]
 };
 const q15915=JSON.parse(I.references["parent15915.plan.json"]),q101359=JSON.parse(I.references["parent101359.plan.json"]);
 const plans=[q15915,q101359],labels=["parent15915","parent101359"];
 const pins=["d6946946b8061a8252443cfab4ab8a998860e1e8","ca6ddc07c2b3bd89f851949725c9081ad8bc8955"];
 check("author exact map",pin(I.author_map).blob==="4d78579f0be7c94a6cbb0379d9d4a5ebac739a87");
 check("complete17 payloads",M.files.length===17&&Object.keys(F).length===17);
 for(const r of M.files)check("whole author payload "+r.relative_path,identity(F[r.relative_path],r));
 check("exact selected source",pin(s).blob==="56a0151f35d5a62455eacefc619d027339df37e0"&&identity(s,P.target.source));
 check("exact selected audit",pin(a).blob==="12005be1956568edd88306f052e709b748489c57"&&identity(a,P.target.audit));
 check("exact selected plan",pin(F["dependency_plan.json"]).blob==="e65240e4830515b69a2a2d81adbb89f98c44fad5");
 check("accepted138 pending2 total141",Object.keys(P.providers).length===138&&Object.keys(P.pending_providers).length===2&&P.accepted_provider_count===138&&P.pending_provider_count===2&&P.node_count===141);
 check("138 original101359 rows literal",same(P.providers,q101359.providers));
 for(let i=0;i<2;i++){
  const q=plans[i],label=labels[i],n=q.target.module,row=P.pending_providers[n];
  check("complete original plan "+label,pin(I.references[label+".plan.json"]).blob===pins[i]&&row.original_plan_blob===pins[i]);
  check("whole original pending target "+label,same(q.target,row.original_target));
  check("pending status "+label,row.status==="SOURCE_ONLY_NATIVE_PENDING_AT_COMPOSITION_FREEZE"&&!row.object&&!row.acceptance);
  check("exact parent source "+label,identity(parentSources[n],row.source));
  check("exact parent audit "+label,identity(parentAudits[n],row.audit));
  check("exact parent map "+label,pin(I.references[label+".map.json"]).blob===row.original_source_map);
  check("actual parent imports "+label,eq(imports(parentSources[n]),row.imports));
  for(const[m,r]of Object.entries(q.providers))check("whole literal overlap "+label+" "+m,same(P.providers[m],r));
 }
 const inputPlans=JSON.parse(F["author_inputs_plans.json"]),inputSources=JSON.parse(F["author_inputs_sources.json"]);
 check("complete author plan snapshot matches selected and originals",same(inputPlans.plan,P)&&same(inputPlans.parent15915Plan,q15915)&&same(inputPlans.parent101359Plan,q101359));
 check("complete author source snapshot matches",inputSources.source===s&&inputSources.audit===a&&inputSources.parent15915Source===parentSources[q15915.target.module]);
 const graph={};
 check("all138 complete provider sources present",Object.keys(I.provider_sources).length===138);
 for(const[n,r]of Object.entries(P.providers)){
  const b=I.provider_sources[n];check("whole provider source identity "+n,typeof b==="string"&&identity(b,r.source));
  graph[n]=imports(b);check("actual provider import list "+n,eq(graph[n],r.imports),graph[n]);
 }
 for(const[n,b]of Object.entries(parentSources))graph[n]=imports(b);
 graph[module]=imports(s);
 check("selected source direct parents only",eq(graph[module],P.target.imports)&&same([...graph[module]].sort(),Object.keys(P.pending_providers).sort()));
 check("graph equals actual imported source graph",same(graph,P.graph));
 const order=P.topological_order,pos=new Map(order.map((n,i)=>[n,i]));
 check("exact topological node set",order.length===141&&new Set(order).size===141&&same([...order].sort(),Object.keys(graph).sort()));
 for(const[n,ds]of Object.entries(graph))check("all actual imports earlier "+n,ds.every(d=>!d.startsWith("P196.")||pos.get(d)<pos.get(n)),ds);
 const reached=new Set(),visit=n=>{if(reached.has(n))return;reached.add(n);for(const d of graph[n]||[])if(d.startsWith("P196."))visit(d);};visit(module);
 check("no unused provider graph node",reached.size===141&&Object.keys(graph).every(n=>reached.has(n)));
 const roots=[...new Set(Object.values(graph).flat().filter(d=>!d.startsWith("P196.")))].sort();
 check("standard Lean Std only",eq(roots,["Lean","Std"])&&eq(roots,P.standard_runtime_roots));
 const acceptedEdges=Object.entries(P.providers).reduce((n,[,r])=>n+r.imports.filter(d=>d.startsWith("P196.")).length,0);
 const totalEdges=Object.values(graph).reduce((n,ds)=>n+ds.filter(d=>d.startsWith("P196.")).length,0);
 check("208 accepted211 provider213 total project edges",acceptedEdges===208&&totalEdges===213&&totalEdges-graph[module].length===211);
 check("pending candidate and zero action qualification",P.status==="SOURCE_ONLY_UNCOMPILED_PENDING_TWO_PARENTS"&&P.target.status==="SOURCE_ONLY_UNCOMPILED"&&P.native_actions===0&&P.accepted_dependency_rebuilds===0&&P.accepted_dependency_replays===0);
 const th=["refine_one_five_nine_fifteen_history","previous_one_five_nine_fifteen_selected","selected_preserves_one_five_nine_fifteen"],def="OneFiveNineFifteenSelectedAt";
 const publicNames=[...strip(s).matchAll(/^(def|theorem)\s+([A-Za-z0-9_]+)/gm)].map(m=>m[1]+":"+m[2]);
 check("three exact public theorems one predicate",same(publicNames.sort(),[...th.map(n=>"theorem:"+n),"def:"+def].sort()));
 check("no helpers aliases admissions or new transition selection",!/\b(?:private|macro|mkPrivateNameCore|sorry|admit|unsafe|native_decide|axiom|previous_columns|actual_nongrowing_four_relation|by_contra)\b/.test(strip(s)));
 check("absolute parent references and no selective sibling open",!/^open .*BOneFiveNineFifteenReturn|^open .*BTenThirteenFiveNineExclusion/m.test(strip(s))&&s.includes("_root_.Direct196Overflow.BOneFiveNineFifteenReturn.OneFiveNineFifteenEarlierAt")&&s.includes("_root_.Direct196Overflow.BTenThirteenFiveNineExclusion.actual_ten_thirteen_five_nine_impossible"));
 check("audit only target import",eq(imports(a),[module]));
 const c=JSON.parse(F["public_contracts_and_inverse.json"]);
 check("complete author contract snapshot",same(inputSources.contract,c)&&c.public_theorems===3&&c.predicates===1);
 for(const n of th){
  const d=decl(s,n),header=d.slice(("theorem "+n).length,d.indexOf(":=")).trimEnd();
  check("entire public header "+n,header===c.types[n]);
  check("full theorem type audit "+n,a.includes("example"+header+" :="));
  check("no new public width or time premise "+n,!/\((?:room|clock|wide|bit|age|source|fourth)\b/.test(header));
 }
 check("all4 audit examples and one typed signature",[...strip(a).matchAll(/^example\b/gm)].length===4&&[...strip(a).matchAll(/^#check\b/gm)].length===1);
 const old=rhs(parentSources[q15915.target.module],"OneFiveNineFifteenEarlierAt"),now=rhs(s,def);
 const k=old.indexOf("    Canonical (orbit 196 (t-1))"),prefix=old.slice(0,k),body=old.slice(k);
 const addition="a=0 ∧ wordPrefix (columnSum r R) 4=[10,4,5,9]",suffix="\n    ) ∧ "+addition;
 const expected=prefix+"    (\n"+body+suffix;
 const inverse=now.slice(0,prefix.length)+now.slice(prefix.length+6,now.length-suffix.length);
 check("whole original body and binders literal",now===expected);
 check("independent full inverse",inverse===old);
 check("all author inverse fields match actual source",c.oldRhs===old&&c.rhs===now&&c.literal_prefix===prefix&&c.literal_parent_body===body&&c.inverse===inverse);
 check("complete predicate body in rfl audit",a.includes(def+" t n d = ("+now+") := rfl"));
 check("complete typed predicate signature",a.includes("#check ("+def+" : Nat → Nat → (Nat → Nat) → Prop)"));
 const endpoints=[...th,def].map(n=>ns+"."+n);
 for(const[name,b]of [["source",s],["audit",a]])check(name+" exact4 axiom endpoints",eq([...strip(b).matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]),endpoints));
 const refine=decl(s,th[0]),previous=decl(s,th[1]),preserve=decl(s,th[2]);
 check("single supplied r R a destructuring",refine.includes("obtain ⟨can,head,room,clock,r,R,a,body⟩ := history")&&refine.includes("have kept := body"));
 check("returned same r R a and whole saved body",refine.includes("⟨can,head,room,clock,r,R,a,kept,zero,selectedHead⟩"));
 check("bit-only high branch derivation",refine.includes("abit,")&&refine.includes("by_cases selected : a=0")&&refine.includes("have one : a=1 := by omega"));
 check("high prefix exact normalization",refine.includes("wordPrefix (columnSum r R) 4=[10,13,5,9]")&&refine.includes("simpa only [one,Nat.mul_one,Nat.reduceAdd] using source"));
 check("exclusion applied once to same actual row",refine.split("BTenThirteenFiveNineExclusion.actual_ten_thirteen_five_nine_impossible").length-1===1&&refine.includes("(t-1) R r canR forbidden"));
 check("selected10459 exact normalization",refine.includes("wordPrefix (columnSum r R) 4=[10,4,5,9]")&&refine.includes("simpa only [zero,Nat.mul_zero,Nat.add_zero] using source"));
 check("old entry selected once",previous.split("BOneFiveNineFifteenReturn.previous_one_five_nine_fifteen").length-1===1&&previous.includes("t n d can head"));
 check("direct preservation projects literal old tuple",preserve.includes("obtain ⟨can,head,room,clock,r,R,a,body,_zero,_source⟩ := history")&&preserve.includes("exact ⟨can,head,room,clock,r,R,a,body⟩")&&!preserve.includes("previous_"));
 const supplier=decl(parentSources[q101359.target.module],"actual_ten_thirteen_five_nine_impossible");
 const supplierType="theorem actual_ten_thirteen_five_nine_impossible\n    (t n : Nat) (d : Nat → Nat)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 4=[10,13,5,9]) : False";
 check("complete public exclusion has no extra guard",supplier.startsWith(supplierType+" := by")&&parentAudits[q101359.target.module].includes(supplierType.replace("theorem actual_ten_thirteen_five_nine_impossible","example")+" :="));
 const entry=decl(parentSources[q15915.target.module],"previous_one_five_nine_fifteen");
 check("complete public parent entry has Canonical head only",entry.startsWith("theorem previous_one_five_nine_fifteen\n    (t n : Nat) (d : Nat → Nat)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 4=[1,5,9,15]) :\n    OneFiveNineFifteenEarlierAt t n d := by"));
 check("all original physical carries retained",(body.match(/\bcarry /g)||[]).length===9&&body.includes("(R-4)=1"));
 check("four exact original cuts retained",(body.match(/actualState/g)||[]).length===4&&body.includes("⟨1,0,1,6,true⟩")&&body.includes("⟨1,0,1,0,true⟩"));
 check("full map and OverflowTail retained",body.includes("(∀ i,i<n → nextColumns")&&body.includes("OverflowTail [5,9,15]"));
 check("width9 width10 fifth restrictions retained",body.includes("((R=9 ∨ R=10) → 10≤columnSum r R 4)")&&body.includes("(R=9 → columnSum r R 4%2=0)"));
 check("unchanged own width and time bounds",prefix.includes("10≤n ∧ 4≤t")&&body.includes("R+1=n ∧ 9≤R ∧ 3≤t-1"));
 check("no new clock rewriting",!/\b(?:Nat\.sub_sub|subst t|let t)\b/.test(strip(s)));
 const scalar=[0,1].map(bit=>({a:bit,head:[10,4+9*bit,5,9],excluded:bit===1}));
 check("exact binary head dichotomy",eq(scalar.map(x=>x.head),[[10,4,5,9],[10,13,5,9]]));
 const author=JSON.parse(F["author_checks.json"]);
 check("original author172 checks10 assessments separate",author.passed===172&&author.failed===0&&author.assessment_count===10&&author.native_actions===0);
 return {schema:"p196.15915-selected.independent-checks.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_NATIVE_PENDING":"FINDINGS",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,graph:{accepted_providers:138,pending_providers:2,nodes:141,accepted_project_edges:acceptedEdges,provider_project_edges:totalEdges-2,total_project_edges:totalEdges,standard_roots:roots,actual_imports:graph,topological_order:order},inverse:{old_rhs:old,selected_rhs:now,original_prefix:prefix,original_body:body,addition,reconstructed_rhs:inverse,exact:old===inverse},used_parent_declarations:{original_predicate:decl(parentSources[q15915.target.module],"OneFiveNineFifteenEarlierAt"),entry,exclusion:supplier},binary_head_dichotomy:scalar,native_actions:0,provider_replays:0};
}
