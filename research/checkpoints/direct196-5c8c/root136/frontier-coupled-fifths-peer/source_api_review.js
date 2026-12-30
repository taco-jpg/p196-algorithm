
function reviewCoupledFifth(B, manifest, H) {
  const checks=[], findings=[];
  const need=(id,condition,details=null)=>{const row={id,passed:!!condition};if(details!==null)row.details=details;checks.push(row);if(!condition)findings.push(row);};
  const stable=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(stable).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}";
  const same=(a,b)=>stable(a)===stable(b);
  const strip=s=>{let out="",i=0,depth=0;while(i<s.length){if(depth){if(s.slice(i,i+2)==="/-"){depth++;i+=2;}else if(s.slice(i,i+2)==="-/"){depth--;i+=2;}else{out+=s[i]==="\n"?"\n":" ";i++;}}else if(s.slice(i,i+2)==="/-"){depth=1;i+=2;out+="  ";}else if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n"){out+=" ";i++;}}else out+=s[i++];}if(depth)throw Error("unclosed comment");return out;};
  const compact=s=>strip(s).replace(/\s+/g,"");
  const imports=s=>[...strip(s).matchAll(/^import[ \t]+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  const between=(s,a,z)=>{const i=s.indexOf(a);if(i<0)throw Error("missing start "+a);const j=s.indexOf(z,i+a.length);if(j<0)throw Error("missing end "+z);return s.slice(i,j).trim();};
  const defBody=(s,n,next)=>{const d=between(s,"def "+n,next);return d.slice(d.indexOf(":=")+2).trim();};
  const header=(s,n)=>{const a=s.indexOf("theorem "+n),b=s.indexOf(":= by",a);if(a<0||b<0)throw Error("missing theorem "+n);return s.slice(a,b+5);};
  const publicNames=s=>[...strip(s).matchAll(/^(?:theorem|def)\s+([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
  const printNames=s=>[...strip(s).matchAll(/^#print axioms ([^\s]+)/gm)].map(x=>x[1]);
  const topSplit=(s,sep)=>{const out=[];let start=0,depth=0;for(let i=0;i<s.length;i++){if("([{⟨".includes(s[i]))depth++;else if(")]}⟩".includes(s[i]))depth--;else if(!depth&&s.slice(i,i+sep.length)===sep){out.push(s.slice(start,i).trim());start=i+sep.length;i+=sep.length-1;}}if(depth!==0)throw Error("unbalanced split");out.push(s.slice(start).trim());return out;};
  const pinEq=(body,p)=>{const actual=H.pin(body);return ["bytes","sha256","git_blob"].every(k=>p[k]===undefined||actual[k]===p[k]);};
  for(const f of manifest.paths)need("input.identity."+f.path,typeof B[f.path]==="string"&&pinEq(B[f.path],f));
  const core=B["candidate/core.lean"],thin=B["candidate/thin.lean"],coreAudit=B["candidate/core.audit.lean"],thinAudit=B["candidate/thin.audit.lean"];
  const P=JSON.parse(B["candidate/dependency_plan.json"]),O=JSON.parse(B["reference/origin_plan.json"]),S=JSON.parse(B["reference/accepted_source_snapshot.json"]);
  const A=JSON.parse(B["author/author_inputs.json"]),packet=JSON.parse(B["author/path_map.json"]);
  const p515=JSON.parse(B["parent51514/plan.json"]),p103=JSON.parse(B["parent103119/plan.json"]);
  const old515=B["parent51514/source.lean"],old103=B["parent103119/source.lean"];
  const coreModule="P196.Direct196Overflow.BFiveOneFifteenFourteenFifth",thinModule="P196.Direct196Overflow.BTenThreeElevenNineFifth";
  const parent515Module="P196.Direct196Overflow.BFiveOneFifteenFourteenReturn",parent103Module="P196.Direct196Overflow.BTenThreeElevenNineReturn";
  const pinPairs=[
    ["author/path_map.json","99c8dce08dc23fd0ca3b224b39080ba2b8a66615"],
    ["candidate/core.lean","17f49ab6e78d42efa6c149cbf9bdfce16b6f614e"],
    ["candidate/core.audit.lean","64690a5ef8ddad23cdcdd94967ca9d32fcd9987f"],
    ["candidate/thin.lean","d3db2eada63af6d9bbc83a5d01245a48036697e2"],
    ["candidate/thin.audit.lean","98d9cf971eb19e88e5afd86fe7c6da386bd7beb2"],
    ["candidate/dependency_plan.json","c9b882fb0640e045a12c9c00e26bd1f163fc2073"],
    ["parent51514/source.lean","79fb097583583c8e71c609b3b449381777c0ab67"],
    ["parent51514/audit.lean","8b99c2a6509ec5e90e345492c1be2435760c9395"],
    ["parent51514/plan.json","d55cb2712832e42401600679bab88b1a4e823ccb"],
    ["parent103119/source.lean","409e4bc4a2c2b8590ca1fa4335dcdbeeb5175a65"],
    ["parent103119/audit.lean","173e3399bb7b7111fea8956c331d8a0ad1872b87"],
    ["parent103119/plan.json","934d725f86af2a96095ffa8bbde5420a67c93d45"],
    ["reference/origin_plan.json","9406a895abdd9090533b7f0a1762953d5bccc084"],
    ["reference/accepted_source_snapshot.json","cf9dcdc70508e06ff7454e60155f51ee80f2f4ea"],
    ["peer51514/path_map.json","93382e9fe5840b4eb4559c9226d421d26f1ee547"],
    ["peer103119/path_map.json","efdcc6702ed425ecde6f6f62514f78febeaaa5fa"]
  ];
  for(const [path,git] of pinPairs)need("selected.pin."+path,H.pin(B[path]).git_blob===git);
  const accepted=Object.keys(P.providers),pending=Object.keys(P.pending_providers),targets=P.targets;
  need("scope.138_accepted",accepted.length===138&&P.accepted_provider_count===138);
  need("scope.two_pending",same(pending.sort(),[parent515Module,parent103Module].sort())&&P.pending_provider_count===2);
  need("scope.two_targets",same(targets.map(t=>t.module),[coreModule,thinModule])&&P.target_count===2);
  need("scope.no_fake_acceptance",targets.every(t=>t.status==="SOURCE_ONLY_UNCOMPILED"&&!t.object)&&pending.every(m=>P.pending_providers[m].status==="SOURCE_ONLY_UNCOMPILED"&&!P.pending_providers[m].object));
  for(const k of ["native_actions","checker_actions","accepted_provider_rebuilds","accepted_provider_replays","object_acquisitions","restoration_actions","original_transition_queries"])need("scope.zero."+k,P[k]===0);
  const allRows={...P.providers,...P.pending_providers,...Object.fromEntries(targets.map(t=>[t.module,t]))};
  const sourceBodies={...S.provider_sources,[parent515Module]:old515,[parent103Module]:old103,[coreModule]:core,[thinModule]:thin};
  for(const m of accepted) {
    const row=P.providers[m];
    need("provider.literal_row."+m,same(row,O.providers[m]));
    need("provider.source_identity."+m,typeof sourceBodies[m]==="string"&&pinEq(sourceBodies[m],row.source));
    need("provider.actual_imports."+m,same(imports(sourceBodies[m]),row.imports));
    need("provider.identity_retained."+m,same(row.object,O.providers[m].object)&&same(row.authority,O.providers[m].authority));
  }
  for(const m of [...pending,...targets.map(t=>t.module)]) {
    need("new_or_pending.source_identity."+m,pinEq(sourceBodies[m],allRows[m].source));
    need("new_or_pending.actual_imports."+m,same(imports(sourceBodies[m]),allRows[m].imports));
  }
  need("parent51514.current_pair",pinEq(old515,P.pending_providers[parent515Module].source)&&pinEq(B["parent51514/audit.lean"],P.pending_providers[parent515Module].audit));
  need("parent103119.current_pair",pinEq(old103,P.pending_providers[parent103Module].source)&&pinEq(B["parent103119/audit.lean"],P.pending_providers[parent103Module].audit));
  const own515=p515.targets.find(t=>t.module===parent515Module),own103=p103.targets.find(t=>t.module===parent103Module);
  need("parent51514.frozen_plan_binding",same(own515.source,P.pending_providers[parent515Module].source)||pinEq(old515,own515.source));
  need("parent103119.frozen_plan_binding",pinEq(old103,own103.source)&&pinEq(B["parent103119/audit.lean"],own103.audit));
  need("parent51514.124_literal_rows",Object.keys(p515.providers).length===124&&Object.entries(p515.providers).every(([m,r])=>same(r,P.providers[m])));
  need("parent103119.138_literal_rows",Object.keys(p103.providers).length===138&&Object.entries(p103.providers).every(([m,r])=>same(r,P.providers[m])));
  const graph=Object.fromEntries(Object.entries(allRows).map(([m,r])=>[m,imports(sourceBodies[m])]));
  need("graph.complete_actual_imports",same(graph,P.graph));
  need("graph.142_nodes",Object.keys(graph).length===142&&P.node_count===142);
  const edges=Object.values(graph).flat().filter(x=>x.startsWith("P196."));
  need("graph.214_project_edges",edges.length===214&&P.project_import_edges===214);
  need("graph.no_unresolved_project_import",edges.every(x=>graph[x]));
  const roots=[...new Set(Object.values(graph).flat().filter(x=>!x.startsWith("P196.")))].sort();
  need("graph.runtime_roots_Lean_Std",same(roots,["Lean","Std"])&&same(roots,P.standard_runtime_roots.slice().sort()));
  need("graph.topological_complete",P.topological_order.length===142&&new Set(P.topological_order).size===142&&Object.keys(graph).every(m=>P.topological_order.includes(m)));
  const order=Object.fromEntries(P.topological_order.map((m,i)=>[m,i]));
  for(const [m,imps] of Object.entries(graph))need("graph.dependency_first."+m,imps.filter(x=>x.startsWith("P196.")).every(x=>order[x]<order[m]));
  const reach=start=>{const set=new Set();const go=m=>{if(set.has(m))return;set.add(m);for(const d of graph[m]||[])if(d.startsWith("P196."))go(d);};go(start);return set;};
  const coreReach=reach(coreModule),thinReach=reach(thinModule);
  need("graph.core_minimal126",coreReach.size===126&&[...coreReach].filter(x=>P.providers[x]).length===124&&!coreReach.has(parent103Module)&&!coreReach.has(thinModule));
  need("graph.thin_minimal142",thinReach.size===142&&[...thinReach].filter(x=>P.providers[x]).length===138);
  need("graph.frozen_minimal_claims",same(P.minimal_targets,[{module:coreModule,project_nodes:126,accepted_providers:124},{module:thinModule,project_nodes:142,accepted_providers:138}]));

  const coreNS="Direct196Overflow.BFiveOneFifteenFourteenFifth",thinNS="Direct196Overflow.BTenThreeElevenNineFifth";
  const coreTheorem="previous_five_one_fifteen_fourteen_fifth",thinTheorem="previous_ten_three_eleven_nine_fifth",thinDef="TenThreeElevenNineFifthAt";
  const coreHeader="theorem previous_five_one_fifteen_fourteen_fifth\n    (t n : Nat) (d : Nat → Nat)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 4=[5,1,15,14]) :\n    _root_.Direct196Overflow.BFiveOneFifteenFourteenReturn.FiveOneFifteenFourteenEarlierAt t n d ∧\n    (columnSum d n 4=9 ∨ (14≤columnSum d n 4 ∧ columnSum d n 4≤17)) := by";
  const thinHeader="theorem previous_ten_three_eleven_nine_fifth\n    (t n : Nat) (d : Nat → Nat)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 4=[10,3,11,9]) :\n    TenThreeElevenNineFifthAt t n d := by";
  need("public.core_complete_type",header(core,coreTheorem)===coreHeader);
  need("public.thin_complete_type",header(thin,thinTheorem)===thinHeader);
  need("public.no_new_entry_guards",!/[nt]\s*(?:≥|>|≤|<)\s*[0-9]/.test(coreHeader.split(") :")[0])&&!/[nt]\s*(?:≥|>|≤|<)\s*[0-9]/.test(thinHeader.split(") :")[0]));
  need("public.core_inventory",same(publicNames(core),[coreTheorem]));
  need("public.thin_inventory",same(publicNames(thin),[thinDef,thinTheorem]));
  need("public.plan_counts",targets[0].full_theorem_count===1&&targets[0].definition_count===0&&targets[1].full_theorem_count===1&&targets[1].definition_count===1);
  const coreCheck="#check (_root_.Direct196Overflow.BFiveOneFifteenFourteenFifth.previous_five_one_fifteen_fourteen_fifth :\n  ∀ (t n : Nat) (d : Nat → Nat),\n    Canonical (orbit 196 t) d n →\n    wordPrefix (columnSum d n) 4=[5,1,15,14] →\n    (_root_.Direct196Overflow.BFiveOneFifteenFourteenReturn.FiveOneFifteenFourteenEarlierAt t n d ∧\n      (columnSum d n 4=9 ∨ (14≤columnSum d n 4 ∧ columnSum d n 4≤17))))";
  const thinCheck="#check (_root_.Direct196Overflow.BTenThreeElevenNineFifth.previous_ten_three_eleven_nine_fifth :\n  ∀ (t n : Nat) (d : Nat → Nat),\n    Canonical (orbit 196 t) d n →\n    wordPrefix (columnSum d n) 4=[10,3,11,9] →\n    _root_.Direct196Overflow.BTenThreeElevenNineFifth.TenThreeElevenNineFifthAt t n d)";
  need("audit.core_complete_type",coreAudit.includes(coreCheck));
  need("audit.thin_complete_type",thinAudit.includes(thinCheck));
  need("audit.predicate_complete_signature",thinAudit.includes("#check (_root_.Direct196Overflow.BTenThreeElevenNineFifth.TenThreeElevenNineFifthAt :\n  Nat → Nat → (Nat → Nat) → Prop)"));
  need("audit.no_abbreviated_extra_checks",(coreAudit.match(/^#check/gm)||[]).length===1&&(thinAudit.match(/^#check/gm)||[]).length===2);
  need("audit.imports",same(imports(coreAudit),[coreModule])&&same(imports(thinAudit),[thinModule]));
  need("audit.core_print",same(printNames(coreAudit),[coreNS+"."+coreTheorem])&&same(printNames(core),printNames(coreAudit)));
  need("audit.thin_prints",same(printNames(thinAudit),[thinNS+"."+thinTheorem,thinNS+"."+thinDef])&&same(printNames(thin),printNames(thinAudit)));
  const oldBody=defBody(old103,"TenThreeElevenNineEarlierAt","theorem previous_ten_three_eleven_nine");
  const newBody=defBody(thin,thinDef,"theorem previous_ten_three_eleven_nine_fifth");
  const stemEnd=oldBody.indexOf("∃ (r : Nat → Nat) (R : Nat),")+"∃ (r : Nat → Nat) (R : Nat),".length;
  const stem=oldBody.slice(0,stemEnd),inner=oldBody.slice(stemEnd).trim();
  const append="(carry (columnSum r R) R=0 →\n      _root_.Direct196Overflow.BFiveOneFifteenFourteenReturn.FiveOneFifteenFourteenEarlierAt (t-1) R r ∧\n      columnSum r R 4=9 ∧ columnSum d n 4=9 ∧\n      carry (columnSum r R) 5=1 ∧ carry (columnSum r R) (R-5)=0 ∧\n      actualState R (columnSum r R) 5=⟨0,1,0,-1,true⟩)";
  const rebuilt=stem+"\n    ("+inner+") ∧\n    "+append;
  need("predicate.literal_forward_from_actual_parent",newBody===rebuilt);
  const prefix=stem+"\n    (",suffix=") ∧\n    "+append;
  const recovered=stem+"\n    "+newBody.slice(prefix.length,-suffix.length);
  need("predicate.literal_inverse_entire_parent",newBody.startsWith(prefix)&&newBody.endsWith(suffix)&&recovered===oldBody);
  need("predicate.audit_entire_expanded_body",thinAudit.includes("  ("+newBody+") := rfl"));
  const declaredInverse=JSON.parse(B["author/predicate_inverse.json"]);
  need("predicate.author_inverse_matches_actual",declaredInverse.parent_body===oldBody&&declaredInverse.parent_stem===stem&&declaredInverse.parent_inner===inner&&declaredInverse.selected_body===newBody&&declaredInverse.appended===append);
  const oldGrowing=oldBody.slice(oldBody.indexOf("(R+1=n ∧"));
  need("predicate.entire_G_branch_literal",newBody.includes(oldGrowing));
  need("predicate.G_bits_all_retained",newBody.includes("∃ a b f : Nat,a<2 ∧ b<2 ∧ f<2")&&newBody.includes("(R=7 → b=0 ∧ f=a) ∧ (R=8 → f=b)"));
  need("predicate.exact_new_six_conjuncts",topSplit(append.slice(1,-1).split("→\n")[1],"∧").length===6);
  need("predicate.no_extra_existential",((newBody.match(/∃/g)||[]).length)===(oldBody.match(/∃/g)||[]).length);
  need("proof.thin_retains_original_same_witness",thin.includes("rcases history with ⟨_can,_head,room,clock,r,R,original⟩")&&thin.includes("refine ⟨can,head,room,clock,r,R,original,?_⟩"));
  need("proof.core_applied_to_same_r_R",thin.includes("previous_five_one_fifteen_fourteen_fifth\n        (t-1) R r canR source"));
  need("proof.thin_G_conditional_only",thin.includes("intro zero")&&thin.includes("· have one := growing.2.1\n    omega"));
  need("proof.core_retains_whole_original",core.includes("have retained := history")&&core.includes("exact ⟨retained,gap⟩"));
  const expectedFieldText=[
    "Canonical (orbit 196 (t-1)) u n","Admissible n (columnSum u n)","Canonical (orbit 196 (t-2)) v n","Admissible n (columnSum v n)","Canonical (orbit 196 (t-3)) w W","Admissible W (columnSum w W)","11≤W","3≤t-3","W+1=n","nextWidth (columnSum u n) n=n","(∀ i,i<n → nextColumns (columnSum u n) n i=columnSum d n i)","carry (columnSum u n) n=0","NoOverflow [5,1,15,14] (wordPrefix (columnSum u n) 4) 0 0","wordPrefix (columnSum u n) 4=[2,10,17,6]",
    "carry (columnSum u n) 1=0","carry (columnSum u n) (n-1)=1","carry (columnSum u n) 2=1","carry (columnSum u n) (n-2)=1","carry (columnSum u n) 3=1","carry (columnSum u n) (n-3)=0","carry (columnSum u n) 4=0","carry (columnSum u n) (n-4)=1",
    "actualState n (columnSum u n) 1=⟨0,0,1,-1,true⟩","actualState n (columnSum u n) 2=⟨0,1,1,-1,true⟩","actualState n (columnSum u n) 3=⟨0,1,0,-1,true⟩","actualState n (columnSum u n) 4=⟨0,0,1,-1,true⟩",
    "nextWidth (columnSum v n) n=n","(∀ i,i<n → nextColumns (columnSum v n) n i=columnSum u n i)","carry (columnSum v n) n=0","NoOverflow [2,10,17,6] (wordPrefix (columnSum v n) 4) 0 0","wordPrefix (columnSum v n) 4=[1,5,8,13]",
    "carry (columnSum v n) 1=0","carry (columnSum v n) (n-1)=0","carry (columnSum v n) 2=0","carry (columnSum v n) (n-2)=0","carry (columnSum v n) 3=0","carry (columnSum v n) (n-3)=1","carry (columnSum v n) 4=1","carry (columnSum v n) (n-4)=0",
    "actualState n (columnSum v n) 1=⟨0,0,0,-1,true⟩","actualState n (columnSum v n) 2=⟨0,0,0,-1,true⟩","actualState n (columnSum v n) 3=⟨0,0,1,-1,true⟩","actualState n (columnSum v n) 4=⟨0,1,0,-1,true⟩",
    "nextWidth (columnSum w W) W=n","(∀ i,i<n → nextColumns (columnSum w W) W i=columnSum v n i)","carry (columnSum w W) W=1","OverflowTail [5,8,13] (segment (columnSum w W) 1 3) 10 1 1","a<2","b<2","c<2","f<2","(c=0 → b=0 ∧ f=0)","wordPrefix (columnSum w W) 4=[10,4+9*a,4+9*b,9+9*c]",
    "carry (columnSum w W) 1=1","carry (columnSum w W) (W-1)=a","carry (columnSum w W) 2=a","carry (columnSum w W) (W-2)=b","carry (columnSum w W) 3=b","carry (columnSum w W) (W-3)=c","carry (columnSum w W) 4=c","carry (columnSum w W) (W-4)=f","SevenColumn.carry (9+9*c) f=c",
    "actualState W (columnSum w W) 1=⟨1,1,a,Int.ofNat a,true⟩","actualState W (columnSum w W) 2=⟨1,a,b,Int.ofNat ((4+9*a+b)%10),true⟩","actualState W (columnSum w W) 3=⟨1,b,c,Int.ofNat ((4+9*b+c)%10),true⟩","actualState W (columnSum w W) 4=⟨1,c,f,Int.ofNat ((9+9*c+f)%10),true⟩"
  ];
  const expectedBinders="_canU,adU,_canVFixed,adV,_canWFixed,adW,roomW11,_clockW,_widthW,_nextU,mapU,zeroU,_noU,_sourceU,_low1U,_far1U,_low2U,_far2U,_low3U,_far3U,low4U,far4U,_cut1U,_cut2U,_cut3U,_cut4U,_nextV,mapV,zeroV,_noV,_sourceV,_low1V,_far1V,_low2V,_far2V,_low3V,_far3V,low4V,far4V,_cut1V,_cut2V,_cut3V,_cut4V,_nextW,mapW,oneW,_tail,_abit,_bbit,cbit,fbit,coupled,sourceW,_low1W,_far1W,_low2W,_far2W,_low3W,_far3W,low4W,far4W,_backW,_cut1W,_cut2W,_cut3W,_cut4W".split(",");
  const parent515Body=defBody(old515,"FiveOneFifteenFourteenEarlierAt","theorem previous_five_one_fifteen_fourteen");
  const inner515=parent515Body.split("∃ (u v w : Nat → Nat) (W a b c f : Nat),")[1].trim();
  const actualFields=topSplit(inner515,"∧");
  const actualBinders=core.match(/rcases history with ⟨([\s\S]*?)⟩/)[1].replace(/\s/g,"").split(",");
  need("history66.complete_field_count",actualFields.length===66&&expectedFieldText.length===66&&expectedBinders.length===66);
  need("history66.outer_witness_order",same(actualBinders.slice(0,12),["_can","_head","room","_clock","u","v","w","W","a","b","c","f"]));
  for(let i=0;i<66;i++){
    need("history66.proposition."+String(i+1).padStart(2,"0"),compact(actualFields[i])===compact(expectedFieldText[i]),{binder:expectedBinders[i]});
    need("history66.binder."+String(i+1).padStart(2,"0"),actualBinders[i+12]===expectedBinders[i]);
  }

  const apiBindings=JSON.parse(B["author/accepted_api_bindings.json"]);
  need("api.exact_five_suppliers",same(apiBindings.map(x=>x.name),["growing_emission","nongrowing_next_cut","folded_carry_transition","carry_bounded","folded_emission_no_overflow"]));
  for(const api of apiBindings){
    const src=S.provider_sources[api.module];
    need("api.source_pin."+api.name,pinEq(src,api.source_pin));
    need("api.entire_declaration."+api.name,src.includes(api.declaration));
  }
  const tenSource=S.provider_sources["P196.Direct196Overflow.BTenEighteenZeroNineReturn"];
  need("api.Ten_exact_namespace",tenSource.includes("namespace Direct196Overflow.BTenEighteenZeroNineReturn")&&tenSource.includes("end Direct196Overflow.BTenEighteenZeroNineReturn"));
  for(const [label,src,macro,called] of [["core",core,"accepted51514FifthTen","growing_emission"],["thin",thin,"accepted103119FifthTen","nongrowing_next_cut"]]){
    need("macro."+label+".module",src.includes("let supplier := "+String.fromCharCode(96)+"P196.Direct196Overflow.BTenEighteenZeroNineReturn"));
    need("macro."+label+".namespace",src.includes("let space := "+String.fromCharCode(96)+"Direct196Overflow.BTenEighteenZeroNineReturn"));
    need("macro."+label+".official_constructor",src.includes("Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))"));
    need("macro."+label+".only_selected_call",same([...src.matchAll(new RegExp(macro+"\\[([A-Za-z0-9_]+)\\]","g"))].map(m=>m[1]),[called]));
  }
  const oldestHeader=header(core,"oldest_fifth_choices");
  const expectedOldest="theorem oldest_fifth_choices (E c f g V : Nat) (boundE : E≤18) (cbit : c<2) (fbit : f<2) (coupled : c=0 → f=0) (reverse : f=(E+g)/10) (emission : V=(E+c)%10+(9+9*c+f)%10) (boundV : V≤9) : (V=9 ∧ E=9*f) ∨ (c=1 ∧ f=0 ∧ E=9 ∧ g=0 ∧ V=8) := by";
  const expectedCoupled="theorem coupled_fifth_gap (E c f g V h U k X : Nat) (boundE : E≤18) (cbit : c<2) (fbit : f<2) (hbit : h<2) (kbit : k<2) (coupled : c=0 → f=0) (reverseW : f=(E+g)/10) (emissionW : V=(E+c)%10+(9+9*c+f)%10) (reverseV : 0=(V+h)/10) (emissionV : U=(V+1)%10+(V+h)%10) (reverseU : 1=(U+k)/10) (emissionU : X=U%10+(U+k)%10) : X=9 ∨ (14≤X ∧ X≤17) := by";
  need("scalar.oldest_complete_signature",compact(oldestHeader)===compact(expectedOldest));
  need("scalar.coupled_complete_signature",compact(header(core,"coupled_fifth_gap"))===compact(expectedCoupled));
  need("scalar.g_no_undeclared_bit_assumption",!/\bg\s*(?:<|≤)/.test(oldestHeader));
  need("scalar.cases_exhaustive",core.includes("show c=0 ∨ c=1 by omega")&&core.includes("show f=0 ∨ f=1 by omega")&&core.includes("show h=0 ∨ h=1 by omega")&&core.includes("show k=0 ∨ k=1 by omega"));
  need("scalar.neutral_branch_preserved",core.includes("have remainder : (E+1)%10=0 := by omega")&&core.includes("Nat.mod_add_div (E+1) 10")&&core.includes("have nine : E=9 := by omega"));
  need("scalar.exceptional_branch_not_removed",core.includes("exact Or.inr ⟨rfl,rfl,rfl,by omega,by simpa using emission⟩"));
  for(const v of [14,15,16,17])need("scalar.large_branch."+v,core.includes("have current : X="+v+" := by simpa only [sourceU] using emissionU"));
  need("proof.reverse_W",core.includes("(folded_carry_transition (columnSum w W) W 4\n    (by omega) adW.2.2.2.1).2")&&core.includes("rw [show W-1-4=W-5 by omega,far4W] at reverseW"));
  need("proof.reverse_V",core.includes("(folded_carry_transition (columnSum v n) n 4\n    (by omega) adV.2.2.2.1).2")&&core.includes("rw [show n-1-4=n-5 by omega,far4V] at reverseV"));
  need("proof.reverse_U",core.includes("(folded_carry_transition (columnSum u n) n 4\n    (by omega) adU.2.2.2.1).2")&&core.includes("rw [show n-1-4=n-5 by omega,far4U] at reverseU"));
  need("proof.growing_emission_folded_exactly",core.includes("change nextColumns (columnSum w W) W 4 =\n    (columnSum w W 4+carry (columnSum w W) 4)%10+\n    (columnSum w W 3+carry (columnSum w W) (W-4))%10 at emissionW"));
  need("proof.growing_map_and_ports",core.includes("rw [mapW 4 (by omega),low4W,far4W,source3W] at emissionW"));
  need("proof.nongrowing_V_map_and_ports",core.includes("[mapV 4 (by omega),low4V,show n-1-4=n-5 by omega]")&&core.includes("adV.2.2.2.1 zeroV"));
  need("proof.nongrowing_U_map_and_ports",core.includes("[mapU 4 (by omega),low4U,show n-1-4=n-5 by omega,Nat.add_zero]")&&core.includes("adU.2.2.2.1 zeroU"));
  need("proof.own_h_k_bounds",core.includes("carry_bounded (columnSum v n) n adV.2.2.1 (n-5)")&&core.includes("carry_bounded (columnSum u n) n adU.2.2.1 (n-5)"));
  need("proof.only_inherited_c0_implies_f0",core.includes("(fun zero => (coupled zero).2) reverseW emissionW reverseV emissionV reverseU emissionU"));
  need("proof.all_three_actual_maps_used",["mapW 4","mapV 4","mapU 4"].every(x=>core.includes(x)));
  need("proof.thin_fifth_reverse_uses_far4",thin.includes("rw [show R-1-4=R-5 by omega,far4] at reverse"));
  need("proof.thin_fifth_upper_from_own_reverse",thin.includes("have upper : columnSum r R 4≤9 := by omega"));
  need("proof.thin_forward_low4",thin.includes("have low5 : carry (columnSum r R) 5=1 := by\n      simpa only [fifthR,low4] using forward"));
  need("proof.thin_current_map_exact",thin.includes("[maps 4 (by omega),fifthR,low4,\n        show R-1-4=R-5 by omega,far5] using emission"));
  need("proof.thin_physical_cut5",thin.includes("accepted103119FifthTen[nongrowing_next_cut]\n      (columnSum r R) R 4 1 0 zero low5 far5"));
  need("proof.thin_all_six_new_fields",thin.includes("exact ⟨retained,fifthR,current,low5,far5,cut5⟩"));
  for(const [label,src] of [["core",core],["thin",thin],["coreAudit",coreAudit],["thinAudit",thinAudit]]) {
    const active=strip(src);
    need("readiness."+label+".no_proof_escape",!/\b(?:sorry|admit|sorryAx|native_decide|unsafe)\b|^(?:axiom|constant)\s/m.test(active));
    need("readiness."+label+".no_by_contra",!/\bby_contra\b/.test(active));
    need("readiness."+label+".no_selective_sibling_open",!/^open\s+B(?:Five|Ten)/m.test(active));
    need("readiness."+label+".autoImplicit_false",active.includes("set_option autoImplicit false"));
  }
  for(const src of [core,thin])need("readiness.source_options."+H.pin(src).git_blob,src.includes("set_option Elab.async false")&&src.includes("set_option maxHeartbeats 1500000"));
  const peer515=JSON.parse(B["peer51514/path_map.json"]),peer103=JSON.parse(B["peer103119/path_map.json"]),peer103Checks=JSON.parse(B["peer103119/PEER_CHECKS.json"]);
  need("peer51514.selected_complete_resolution",peer515.status==="PASS_SOURCE_ONLY_UNCOMPILED"&&peer515.counts.original_whole_passed===1484&&peer515.counts.original_whole_findings===1&&peer515.counts.selected_delta_passed===62&&peer515.counts.remaining_findings===0);
  need("peer103119.original_complete_status",peer103.status==="SOURCE_REVIEW_ONLY_NATIVE_PENDING"&&peer103Checks.passed===60&&peer103Checks.failed===0&&peer103.native_actions===0&&peer103.accepted_provider_replays===0);
  for(const f of peer103.files)need("peer103119.additive_whole_readback."+f.path,pinEq(B["peer103119/"+f.path],f)&&f.creation_acknowledged===true&&f.whole_readback_exact===false);
  const childMap=JSON.parse(B["scalar_child/path_map.json"]),childReport=JSON.parse(B["scalar_child/review.json"]);
  need("child_bounded.exact_subject",childMap.subject.core_source===H.pin(core).git_blob&&childMap.subject.thin_source===H.pin(thin).git_blob&&childMap.subject.packet===H.pin(B["author/path_map.json"]).git_blob);
  need("child_bounded.actual108_no_findings",childReport.actual_checks.passed===108&&childReport.actual_checks.failed===0&&childReport.findings.length===0&&childReport.whole_source_peer_claimed===false);
  for(const f of childMap.files)need("child_bounded.exact_payload."+f.relative_path,pinEq(B["scalar_child/"+f.relative_path],f));
  need("child_bounded.full_Nat_g_not_only_bits",same(childReport.actual_checks.profile_counts,{oldest_full_g_rows:31,oldest_physical_g_rows:6,coupled_full_g_rows:34,coupled_physical_g_rows:9,outputs:[9,14,15,16,17],physical_outputs:[9,14,15,16,17],thin_rows:1,counterexamples:0}));
  const next=q=>{let carry=0;const carries=[0],digits=[];for(const x of q){digits.push((x+carry)%10);carry=Math.floor((x+carry)/10);carries.push(carry);}if(carry)digits.push(carry);return {source:q,carries,overflow:carry,digits,next:digits.map((x,i)=>x+digits[digits.length-1-i])};};
  const localRows=[
    [10,4,4,9,0,6,0,9,4,4,10],
    [1,5,8,13,9,6,6,9,13,8,5,1],
    [2,10,17,6,9,13,13,9,6,17,10,2],
    [5,1,15,14,9,7,7,9,14,15,1,5],
    [10,3,11,9,9,15,15,9,9,11,3,10]
  ];
  const localTransitions=localRows.slice(0,-1).map(next);
  for(let i=0;i<localRows.length;i++){
    const q=localRows[i],L=q.length;
    need("local_example.admissible."+i,q.every(x=>Number.isInteger(x)&&x>=0&&x<=18)&&q[0]>0&&q.every((x,j)=>x===q[L-1-j])&&(L%2===0||q[(L-1)/2]%2===0));
    if(i<4)need("local_example.complete_map."+i,same(localTransitions[i].next,localRows[i+1]));
  }
  need("local_example.exact_G_NG_NG_NG",same(localTransitions.map(x=>x.overflow),[1,0,0,0]));
  const last=localTransitions[3],R=last.source.length;
  need("local_example.same_fifth_cut",last.source[4]===9&&last.next[4]===9&&last.carries[5]===1&&last.carries[R-5]===0&&last.overflow===0);
  const inverseEvidence={schema:"p196-coupled-fifth-independent-literal-parent-inverse-v1",actual_parent_source:H.pin(old103),selected_source:H.pin(thin),parent_body:oldBody,selected_body:newBody,reconstructed_parent:recovered,appended:append,literal_parent_recovered:recovered===oldBody,whole_G_branch_retained:newBody.includes(oldGrowing)};
  return {schema:"p196-coupled-fifth-distinct-whole-peer-executed-checks-v1",status:findings.length?"FINDINGS_PRESERVED_SOURCE_ONLY":"PASS_SOURCE_API_NATIVE_PENDING",passed:checks.filter(x=>x.passed).length,failed:findings.length,checks,findings,source_graph:{accepted:accepted.length,pending:pending.length,targets:targets.length,nodes:Object.keys(graph).length,project_edges:edges.length,core_nodes:coreReach.size,core_accepted:[...coreReach].filter(x=>P.providers[x]).length},public_scope:{theorem_assertions:2,predicate_definitions:1,axiom_endpoints:3},independent_local_example:{qualification:"Admissible finite local rows only; no actual orbit occurrence or exclusion claim.",rows:localRows,transitions:localTransitions},inverse_evidence:inverseEvidence,child_bounded_report:H.pin(B["scalar_child/review.json"]),native_actions:0,host_actions:0,object_reads:0,accepted_proof_replays:0,candidate_edits:0};
}
return {reviewCoupledFifth};
