function reviewBounds(I,H){
 const rows=[],sz=s=>encodeURIComponent(s).replace(/%[A-F\d]{2}/g,"x").length,norm=s=>s.replace(/\s+/g," ").trim(),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const test=(id,pass)=>rows.push({id,pass:!!pass});const old=JSON.parse(I.old124Plan.body);let projects=0;
 for(const [key,nfull,nalias]of [["bound289",3,6],["bound1510",2,2]]){
  const s=I[key+"Source"].body,a=I[key+"Audit"].body,p=JSON.parse(I[key+"Plan"].body),T=p.target,M=T.module;
  for(const[k,b]of [["source",s],["audit",a]]){test(key+"."+k+".bytes",sz(b)===T[k].bytes);test(key+"."+k+".sha256",H(b)===T[k].sha256);test(key+"."+k+".git",I[key+(k==="source"?"Source":"Audit")].sha===T[k].git_blob);}
  test(key+".providers_literal",eq(p.providers,old.providers));test(key+".original_qualified_rows_literal",p.original_old124_plan.git_blob===I.frontierOld124Plan.sha&&p.original_old124_plan.bytes===sz(I.frontierOld124Plan.body)&&p.original_old124_plan.sha256===H(I.frontierOld124Plan.body)&&eq(p.providers,JSON.parse(I.frontierOld124Plan.body).providers));test(key+".old124only",Object.keys(p.providers).length===124&&p.accepted_provider_count===124&&p.pending_provider_count===0&&p.node_count===125);
  const idx=new Map(p.topological_order.map((n,i)=>[n,i]));test(key+".complete_order",idx.size===125&&eq([...idx.keys()].sort(),Object.keys(p.graph).sort()));
  let ne=0;for(const[n,v]of Object.entries(p.providers)){test(key+".literal."+n,eq(v,old.providers[n]));test(key+".graph."+n,eq(v.imports,p.graph[n]));const ds=v.imports.filter(x=>x.startsWith("P196."));test(key+".order."+n,ds.every(x=>idx.has(x)&&idx.get(x)<idx.get(n)));ne+=ds.length;}projects=ne;
  const imports=[...s.matchAll(/^import (\S+)$/gm)].map(x=>x[1]);test(key+".imports",eq(imports,T.imports)&&eq(imports,p.graph[M]));test(key+".target_order",imports.filter(x=>x.startsWith("P196.")).every(x=>idx.get(x)<idx.get(M)));test(key+".runtime_roots",Object.values(p.graph).flat().filter(x=>!x.startsWith("P196.")).every(x=>p.standard_runtime_roots.includes(x)));
  test(key+".full_contract_count",T.theorem_endpoints.length===nfull&&T.full_theorem_count===nfull&&T.definition_count===0&&T.definition_endpoints.length===0);
  for(const e of T.theorem_endpoints){const n=e.local_name||e.name.split(".").at(-1);test(key+".full_source."+n,norm(s).includes(norm("theorem "+n+e.raw_type+" := by")));test(key+".full_audit."+n,norm(a).includes(norm("example"+e.raw_type+" := _root_."+e.name+" "+e.callers.join(" "))));test(key+".only_actual_head."+n,!/\((?:room|width|clock|mode|wide)\w*\s*:/.test(e.raw_type)&&e.raw_type.includes("Canonical (orbit 196 t) d n"));}
  for(const[k,b]of [["source",s],["audit",a]]){const clean=b.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");test(key+"."+k+".no_holes_axioms_native",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(clean));test(key+"."+k+".axiom_endpoints",eq([...b.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),T.theorem_endpoints.map(e=>e.name)));}
  const aliases=[...new Set([...s.matchAll(/accepted(?:289|1510)Ten\[([A-Za-z0-9_]+)\]/g)].map(x=>x[1]))];test(key+".alias_count",aliases.length===nalias);test(key+".official_private_binding",s.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)")&&s.includes("let supplier := \u0060P196.Direct196Overflow.BTenEighteenZeroNineReturn"));
  for(const n of aliases){test(key+".private_api."+n,new RegExp("private theorem "+n+"\\b").test(I.tenSource.body));test(key+".no_private_copy."+n,!new RegExp("^private theorem "+n+"\\b","m").test(s));}
  test(key+".nested_incoming_normalization",[...s.matchAll(/rw \[alow,blow,bform\] at hv3/g)].length===(key==="bound289"?2:1));
 }
 const names={tenSource:"P196.Direct196Overflow.BTenEighteenZeroNineReturn",nineSliceSource:"P196.Actual196FourteenSourceNineReturnSlice01",eighteenStructure:"P196.Actual196FourteenSourceEighteenZeroReturnStructure",growingRestriction:"P196.Actual196BSecondNongrowingRootOneGrowingRestriction",headOneMode:"P196.Actual196BSecondNongrowingRootOneLowFourStepMode",zeroGapA:"P196.Direct196Overflow.ZeroGapASecondActual"};
 for(const[k,n]of Object.entries(names)){const t=old.providers[n].source;test("supplier."+k,I[k].sha===t.git_blob&&sz(I[k].body)===t.bytes&&H(I[k].body)===t.sha256);}
 const APIs={nineSliceSource:["prefix_three","first_three_of_four","image_four","overflow_uncons","growing_four_frame"],eighteenStructure:["actual_width_four_positive"],growingRestriction:["growing_source_balance","growing_output_bounds"],headOneMode:["actual_head_one_growing_predecessor"],zeroGapA:["previous_columns"]};
 for(const[k,ns]of Object.entries(APIs))for(const n of ns)test("public_api."+n,new RegExp("(?:^|\\n)theorem "+n+"\\b").test(I[k].body));
 const s289=I.bound289Source.body,s1510=I.bound1510Source.body;
 test("144.width3_reflection",s289.includes("actual_width_at_least_three")&&s289.includes("show n-1-0=2"));
 test("144.width4_preserved",s289.includes("by_cases four : n=4")&&s289.includes("show n-1-0=3")&&s289.includes("have room5 : 5≤n"));
 test("289.same_parent",s289.includes("ZeroGapASecondActual.previous_columns t n d positive can")&&s289.includes("actual_one_four_four_fourth_le_eleven (t-1) R r canR source"));
 test("289.both_modes",s289.includes("rcases modes with zero | one"));
 test("289.neutral_nine_exact",s289.includes("ng_zero_zero_nine_bit] _ _ _ 1")&&s289.includes("change carry q 3=0 at low3")&&s289.includes("change carry q (R-3)=1 at far3"));
 test("289.ng_bound_keeps_both_low4_bits",s289.includes("carry q 4=0 ∨ carry q 4=1")&&s289.includes("have stronger : columnSum d n 3≤9"));
 test("1510.own_width",s1510.includes("actual_room_five_of_three] t n 1 5 10"));
 test("1510.same_growing_parent",s1510.includes("actual_head_one_growing_predecessor t n d positive")&&s1510.includes("R+1=n"));
 function growing(first,y1,y2){const out=[];const prev=first+9;for(let a=0;a<19;a++)for(let z=0;z<2;z++){if(Math.floor((prev+z)/10)!==1||(a+1)%10+(prev+z)%10!==y1)continue;const alow=Math.floor((a+1)/10);for(let b=0;b<19;b++)for(let w=0;w<2;w++){if(Math.floor((a+w)/10)!==z||(b+alow)%10+(a+w)%10!==y2)continue;const blow=Math.floor((b+alow)/10);for(let c=0;c<19;c++)for(let f=0;f<2;f++){if(Math.floor((b+f)/10)!==w)continue;out.push({a,z,alow,b,w,blow,c,f,v:(c+blow)%10+(b+f)%10});}}}return out;}
 const g144=growing(1,4,4),g289=growing(2,8,9),g1510=growing(1,5,10);
 test("g144.complete_fourth_bound",g144.length>0&&g144.every(x=>x.a===3+9*x.z&&x.b===1+9*x.w&&x.alow===x.z&&x.blow===x.w&&x.v<=11));
 test("g289.complete_fourth_bound",g289.length>0&&g289.every(x=>x.a===6+9*x.z&&x.b===3+9*x.w&&x.alow===x.z&&x.blow===x.w&&x.v<=13));
 test("g1510.complete_fourth_lower",g1510.length>0&&g1510.every(x=>x.a===4+9*x.z&&x.b===6+9*x.w&&x.alow===x.z&&x.blow===x.w&&x.v>=5));
 let ng=[{q:[],lo:[0],hi:[0]}];for(const y of [2,8,9]){const out=[];for(const r of ng)for(let x=0;x<19;x++)for(let f=0;f<2;f++){const l=r.lo.at(-1),h=r.hi.at(-1);if(Math.floor((x+f)/10)===h&&(x+l)%10+(x+f)%10===y)out.push({q:r.q.concat(x),lo:r.lo.concat(Math.floor((x+l)/10)),hi:r.hi.concat(f)});}ng=out;}
 test("ng289.exact_parent_and_ports",eq(ng,[{q:[1,4,4],lo:[0,0,0,0],hi:[0,0,0,1]}]));
 const last=[];for(let x=0;x<=11;x++)for(let f=0;f<2;f++)if(Math.floor((x+f)/10)===1)last.push({x,f,low:Math.floor(x/10),v:x%10+(x+f)%10});
 test("ng289.fourth_at_most9",last.length>0&&last.every(x=>x.v<=9));
 return{schema:"p196.root.distinct2891510-source-review.v1",reviewer:"/root",source_author:"/root/issue_frontier",status:rows.every(x=>x.pass)?"SOURCE_REVIEW_PASS_NATIVE_PENDING":"SOURCE_REVIEW_FINDING",checks:rows,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,provider_project_edges:projects,target_project_edges_each:1,contracts:{bound289:3,bound1510:2,predicates:0},finite_controls:{g144,g289,g1510,ng289:ng,ng289_fourth:last},native_actions:0,accepted_provider_rebuilds:0,accepted_provider_replays:0,source_edits:0,mathematical_contribution:"No source proof contribution or correction; independent review of unchanged author files.",p196:"UNRESOLVED"};
}
