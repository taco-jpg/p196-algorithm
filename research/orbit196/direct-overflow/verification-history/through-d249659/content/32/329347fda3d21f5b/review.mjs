/* Independent source/API/static graph and finite scalar review. No Lean or native calls. */
function review687(I,pin) {
 const checks=[];const need=(ok,name,detail)=>checks.push({check:name,pass:!!ok,...(detail===undefined?{}:{detail})});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),normal=p=>({bytes:p.bytes,sha256:p.sha256,blob:p.git_blob||p.blob||p.sha});
 const exact=(v,name)=>need(typeof v.body==="string"&&same(pin(v.body),normal(v.pin)),"complete input identity "+name);
 for(const name of ["originalMap","selectedMap","originalSource","source","audit","originalPlan","plan","old124Plan","sourceDelta"])exact(I[name],name);
 const P=JSON.parse(I.plan.body),O=JSON.parse(I.originalPlan.body),B=JSON.parse(I.old124Plan.body),M=JSON.parse(I.selectedMap.body);
 const S=I.source.body,A=I.audit.body,orig=I.originalSource.body,mod="P196.Direct196Overflow.BSixEightSevenFourthBound",space="Direct196Overflow.BSixEightSevenFourthBound";
 need(I.originalSource.pin.git_blob==="6291178c476c063ad058ecb277101802ae4d2ddb"&&I.source.pin.git_blob==="c570ae0ef4ec6dda75464a1412847f1213eab4df","selected and original source pins");
 need(I.audit.pin.git_blob==="309e4ae67915e23e71d983d9e8afe43e33046e8e"&&I.plan.pin.git_blob==="ce2614bda42cf1e34e9692516b6ed32cb2a5a6b6","selected complete audit and plan");
 const before="  rw [blow,bform] at hv3\n",after="  rw [alow,blow,bform] at hv3\n";
 need(orig.split(before).length===2&&orig.replace(before,after)===S,"exact whole source correction forward");
 need(S.split(after).length===2&&S.replace(after,before)===orig,"exact whole source correction inverse");
 need(pin(S).bytes-pin(orig).bytes===5,"normalization correction is exactly five UTF8 bytes");
 const Pback=JSON.parse(JSON.stringify(P));Pback.target.source=O.target.source;need(same(Pback,O),"only target source pin changed in complete plan");
 need(S.slice(S.indexOf("\ntheorem actual_six_eight"))===orig.slice(orig.indexOf("\ntheorem actual_six_eight")),"complete public suffix literal");
 need(S.includes("rw [alow,aform] at hv2")&&S.includes("rw [alow,blow,bform] at hv3")&&S.includes("rw [bform] at hy3"),"both nested physical incoming carries normalized");
 const strip=s=>{let o="",depth=0,str=false;for(let i=0;i<s.length;i++){const c=s[i],d=s[i+1];if(depth){if(c==="/"&&d==="-"){depth++;i++;o+="  ";}else if(c==="-"&&d==="/"){depth--;i++;o+="  ";}else o+=c==="\n"?"\n":" ";continue;}if(str){o+=c;if(c==="\\"){o+=s[++i]||"";}else if(c==='"')str=false;continue;}if(c==="/"&&d==="-"){depth=1;i++;o+="  ";continue;}if(c==="-"&&d==="-"){while(i<s.length&&s[i]!=="\n"){o+=" ";i++;}o+="\n";continue;}if(c==='"')str=true;o+=c;}return o;};
 const imports=s=>[...strip(s).matchAll(/^\s*import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
 need(same(imports("/- hidden import Z /- nested -/ -/\nimport Std\n-- import X\nimport Lean\n"),["Std","Lean"]),"reviewer Lean nested-comment lexer fixture");
 need(strip("/- comment -/\nsorry\n").includes("sorry"),"reviewer lexer exposes code after block close");
 const names=Object.keys(P.providers),bodies={};need(names.length===124&&Object.keys(I.providers).length===124,"exact 124 complete inherited source bodies");
 need(P.accepted_provider_count===124&&P.pending_provider_count===0&&P.node_count===125,"124 accepted rows and single uncompiled target");
 const roots=new Set,edges=[],pos=new Map(P.topological_order.map((x,i)=>[x,i]));
 need(P.topological_order.length===125&&pos.size===125&&P.topological_order.at(-1)===mod,"unique complete topological order");
 for(const n of names){
  const row=P.providers[n],v=I.providers[n];exact(v,n);
  need(row.module===n&&same(row,B.providers[n]),"literal inherited whole source/object/authority row "+n);
  need(same(normal(v.pin),normal(row.source)),"selected source authority "+n);
  need(same(imports(v.body),row.imports),"complete-source parsed import list "+n);
  bodies[n]=v.body;
 }
 bodies[mod]=S;
 need(same(imports(S),["Lean","P196.Direct196Overflow.BTenEighteenZeroNineReturn","P196.Actual196BSecondNongrowingRootOneGrowingRestriction"]),"exact direct imports");
 need(same(P.target.imports,imports(S))&&same(normal(P.target.source),normal(I.source.pin))&&same(normal(P.target.audit),normal(I.audit.pin)),"target full source/audit/import identities");
 for(const [n,b]of Object.entries(bodies)){
  const ims=imports(b);need(same(ims,P.graph[n]),"literal graph edges from actual source "+n);
  for(const dep of ims){if(dep.startsWith("P196.")){edges.push([n,dep]);need(pos.has(dep)&&pos.get(dep)<pos.get(n),"dependency before dependent "+n+" -> "+dep);}else roots.add(dep.split(".")[0]);}
 }
 const reached=new Set;function visit(n){if(reached.has(n))return;reached.add(n);for(const d of P.graph[n]||[])if(d.startsWith("P196."))visit(d);}visit(mod);
 need(reached.size===125&&[...pos.keys()].every(x=>reached.has(x)),"exact minimal transitive project closure");
 need(edges.length===194&&same([...roots].sort(),["Lean","Std"])&&same(P.standard_runtime_roots,["Lean","Std"]),"194 actual project edges, only Lean/Std roots");
 const api=(module,name,priv=false)=>{
  const b=bodies[module],rx=new RegExp("^"+(priv?"private\\s+":"")+"(?:theorem|def)\\s+"+name+"\\b","m");const hit=rx.exec(b||"");
  need(!!hit,"actual declaration binding "+module+"."+name);if(!hit)return "";
  const rest=b.slice(hit.index),end=rest.indexOf(":=");return end>=0?rest.slice(0,end):rest;
 };
 const ten="P196.Direct196Overflow.BTenEighteenZeroNineReturn",nine="P196.Actual196FourteenSourceNineReturnSlice01",structure="P196.Actual196FourteenSourceEighteenZeroReturnStructure",gr="P196.Actual196BSecondNongrowingRootOneGrowingRestriction",prev="P196.Direct196Overflow.ZeroGapASecondActual",foundation="P196.Foundations.LychrelDigitSums";
 const aliases=[...new Set([...S.matchAll(/accepted687Ten\[([A-Za-z0-9_]+)\]/g)].map(x=>x[1]))].filter(x=>x!=="n");
 need(same(aliases.sort(),["actual_room_five_of_three","ng_cell","ng_old_inverse","prefix_three_four"].sort()),"exact four retained private aliases");
 const types={};
 for(const n of aliases)types[n]=api(ten,n,true);
 need(S.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)")&&S.includes("let supplier := \`"+ten)&&S.includes("let space := \`Direct196Overflow.BTenEighteenZeroNineReturn"),"private aliases use official module and namespace construction");
 for(const n of ["prefix_four","first_three_of_four","image_four","overflow_uncons","growing_four_frame","actual_width_four_positive","forward_head_gt_ten_nongrowing"])types[n]=api(nine,n);
 types.actual_nongrowing_four_relation=api(structure,"actual_nongrowing_four_relation");
 for(const n of ["growing_source_balance","growing_output_bounds"])types[n]=api(gr,n);
 types.previous_columns=api(prev,"previous_columns");
 types.canonical_admissible=api(foundation,"canonical_admissible");types.carry_bounded=api(foundation,"carry_bounded");
 const compact=s=>s.replace(/\s+/g,"");
 need(compact(types.ng_cell).includes("NgCell(pi)lohiy(carryp(i+1))(carryp(L-(i+1)))"),"ng_cell returns actual forward and reflected carry indices");
 need(compact(types.ng_old_inverse).includes("x=10*hi+(y-lo)/2∧b=(y-lo)%2∧a=hi"),"old inverse orientation and both returned carries");
 need(compact(types.actual_room_five_of_three).includes("(outer:a≠c)(middle:b≠c):5≤n"),"own width-five helper exact unequal guards");
 need(compact(types.growing_source_balance).includes("a=B+9*z∧carryap=z"),"growing balance forces physical source and incoming carry");
 need(compact(types.growing_output_bounds).includes("A≤v+1∧v≤A+10"),"growing output upper bound contract");
 need(compact(types.overflow_uncons).includes("OverflowTailpra(SevenColumn.carryax)z"),"uncons carries nested actual incoming port");
 need(compact(types.previous_columns).includes("Canonical(orbit196(t-1))eK")&&compact(types.previous_columns).includes("∀i,i<L→nextColumns(columnSumeK)Ki=columnSumdLi"),"previous_columns gives same actual row time and maps");
 need(compact(types.actual_nongrowing_four_relation).includes("K=L")&&compact(types.actual_nongrowing_four_relation).includes("DecimalDigits.carry(columnSumeK)K=0"),"nongrowing adapter retains exact width and zero high carry");
 const publicNames=["actual_six_eight_seven_fourth_le_seventeen","actual_six_eight_seven_eighteen_impossible","actual_twelve_sixteen_fifteen_seventeen_impossible"];
 const prefix="\n    (t n : Nat) (d : Nat → Nat)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) ";
 const expectedTypes=[prefix+"3=[6,8,7]) :\n    columnSum d n 3≤17",prefix+"4=[6,8,7,18]) : False",prefix+"4=[12,16,15,17]) : False"];
 const pubs=[...S.matchAll(/^theorem\s+([A-Za-z0-9_]+)([\s\S]*?):= by/gm)];
 const examples=[...A.matchAll(/^example([\s\S]*?):=\s*\n\s*([^\n]+)/gm)];
 need(same(pubs.map(x=>x[1]),publicNames)&&examples.length===3,"exact three public endpoints and complete examples");
 for(let i=0;i<3;i++){
  need(compact(pubs[i][2])===compact(expectedTypes[i]),"independent full source type "+publicNames[i]);
  need(compact(examples[i][1])===compact(expectedTypes[i]),"independent full audit type "+publicNames[i]);
  need(examples[i][2].trim()==="_root_."+space+"."+publicNames[i]+" t n d can head","audit exact qualified application "+publicNames[i]);
  need(P.target.theorem_endpoints[i].name===space+"."+publicNames[i]&&compact(P.target.theorem_endpoints[i].raw_type)===compact(expectedTypes[i]),"plan complete endpoint "+publicNames[i]);
 }
 const prints=s=>[...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1]);
 need(same(prints(S),publicNames.map(n=>space+"."+n))&&same(prints(A),prints(S))&&same(P.target.axiom_endpoints,prints(S)),"source/audit/plan exact three axiom endpoints");
 need(!/^(?:def|abbrev|structure)\s/m.test(strip(S))&&P.target.definition_signatures===0&&P.target.definition_body_assertions===0,"no new predicate body or hidden guard");
 need(imports(A).length===1&&imports(A)[0]===mod,"audit imports only target");
 need(!/\b(sorry|admit|native_decide|unsafe)\b|^\s*(axiom|opaque|run_cmd|#eval)\b/m.test(strip(S)),"no holes, custom axioms or executable oracle");
 for(const marker of ["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 1000000"])need(S.includes(marker)&&A.includes(marker),"literal option "+marker);
 need(S.includes("actual_room_five_of_three] t n 6 8 7")&&S.includes("actual_room_five_of_three] t n 12 16 15"),"both own-width derivations consume supplied canonical head");
 need(S.includes("change nextWidth q R=n at widthR")&&S.includes("have roomR : 4≤R := by omega"),"predecessor width-four availability from actual width map");
 need(S.includes("change carry q (R-3)=1 at far3")&&S.includes("change carry q 3=0 at low3"),"physical third-cut far/low carry facts");
 need(S.includes("ng_cell] q R 3 0 1 v")&&S.includes("ng_cell] q R 3 0 1 17"),"fourth scalar uses incoming low0 high1 for both proofs");
 need(S.includes("by_cases zero : carry q R=0")&&S.includes("DecimalDigits.carry_bounded q R ad.2.2.1 R"),"actual modes exhaustive by retained carry bit bound");
 need(S.includes("growing_source_balance 6 2 1 a z w")&&S.includes("growing_source_balance 2 5 z b w f")&&S.includes("growing_output_bounds 5 w v d f"),"growing proof exact two balances and output-bound application");
 need(S.includes("exact actual_six_eight_seven_eighteen_impossible (t-1) R r canR source"),"final contradiction consumes same actual predecessor r/R at t-1");
 const ng=(y,lo,hi)=>{const out=[];for(let x=0;x<=18;x++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)if(a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b)out.push({x,lo,hi,y,a,b});return out;};
 const cells=[{p:[6,0,0],x:3,a:0,b:0},{p:[8,0,0],x:4,a:0,b:0},{p:[7,0,0],x:3,a:0,b:1},{p:[12,0,0],x:6,a:0,b:0},{p:[16,0,0],x:8,a:0,b:0},{p:[15,0,0],x:7,a:0,b:1},{p:[17,0,1],x:18,a:1,b:1}];
 const scalar={inverse_cells:[],ng_fourth:[],growing:[]};
 for(const c of cells){const xs=ng(...c.p);scalar.inverse_cells.push({parameters:c.p,solutions:xs});need(xs.length===1&&xs[0].x===c.x&&xs[0].a===c.a&&xs[0].b===c.b,"independent exact physical scalar cell "+c.p.join("/"));}
 for(let y=0;y<=36;y++)scalar.ng_fourth.push(...ng(y,0,1));
 need(scalar.ng_fourth.length===19&&Math.max(...scalar.ng_fourth.map(r=>r.y))===17,"all 19 nongrowing fourth scalar possibilities bounded by 17");
 need(scalar.ng_fourth.filter(x=>x.y===9).length===2&&same(scalar.ng_fourth.filter(x=>x.y===9).map(x=>x.x).sort((a,b)=>a-b),[9,14]),"neutral output nine preserves source nine and fourteen");
 const carry=(x,b)=>Math.floor((x+b)/10),low=(x,b)=>(x+b)%10;
 for(let a=0;a<19;a++)for(let z=0;z<2;z++)for(let b=0;b<19;b++)for(let w=0;w<2;w++){
  if(carry(15,z)!==1||8!==low(a,1)+low(15,z)||carry(a,w)!==z||7!==low(b,carry(a,1))+low(a,w))continue;
  for(let d=0;d<19;d++)for(let f=0;f<2;f++){if(carry(b,f)!==w)continue;
   const v=low(d,carry(b,carry(a,1)))+low(b,f);scalar.growing.push({a,z,b,w,d,f,v});
  }
 }
 need(scalar.growing.length===152&&Math.max(...scalar.growing.map(x=>x.v))===15,"all 152 growing scalar tuples bounded by 15");
 need(scalar.growing.every(x=>x.a===2+9*x.z&&x.b===5+9*x.w&&carry(x.a,1)===x.z&&carry(x.b,carry(x.a,1))===x.w),"both source and nested incoming-carry balances in every growing tuple");
 need(M.native_actions===0&&P.native_actions===0&&P.accepted_provider_rebuilds===0&&P.accepted_provider_replays===0,"source-only and no accepted proof replay claims");
 return {schema:"p196.687.distinct-source-review-result.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_STATIC_CHECKS":"STATIC_FINDING",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,
  graph:{providers:124,nodes:125,project_edges:edges.length,all_imports:Object.values(bodies).reduce((v,b)=>v+imports(b).length,0),roots:[...roots].sort(),edges},
  scalar_cases:scalar,qualification:"Independent text/graph/API and finite integer checks; not a Lean compilation or proof acceptance.",native_actions:0};
}
