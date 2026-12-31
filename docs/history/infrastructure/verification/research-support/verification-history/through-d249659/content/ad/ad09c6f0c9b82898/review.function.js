"use strict";
return function review135915(B) {
  const H = new Function(B.hash_helper)();
  const checks = [];
  function ck(id, pass, detail) {checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});}
  function stable(x) {
    if(Array.isArray(x))return x.map(stable);
    if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])]));
    return x;
  }
  const same=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
  const norm=s=>s.replace(/\s+/g," ").trim();
  function mask(s) {
    let out="",depth=0,line=false,string=false;
    for(let i=0;i<s.length;i++){
      const c=s[i],n=s[i+1];
      if(line){if(c==="\n"){line=false;out+=c;}else out+=" ";continue;}
      if(depth){
        if(c==="/"&&n==="-"){depth++;out+="  ";i++;}
        else if(c==="-"&&n==="/"){depth--;out+="  ";i++;}
        else out+=c==="\n"?c:" ";
        continue;
      }
      if(string){out+=c;if(c==="\\"){out+=s[++i]||"";}else if(c==='"')string=false;continue;}
      if(c==='"'){string=true;out+=c;continue;}
      if(c==="-"&&n==="-"){line=true;out+="  ";i++;continue;}
      if(c==="/"&&n==="-"){depth=1;out+="  ";i++;continue;}
      out+=c;
    }
    if(depth)throw new Error("Unclosed Lean block comment");
    return out;
  }
  const imports=s=>[...mask(s).matchAll(/^import\s+([^\n]+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));
  const map=JSON.parse(B.map_text),F=B.files;
  ck("packet.map_pin",same(H.pin(B.map_text),B.expected_map));
  ck("packet.complete18",map.files.length===18&&Object.keys(F).length===18);
  for(const r of map.files){
    const s=F[r.relative_path];
    ck("packet.body:"+r.relative_path,typeof s==="string"&&same(H.pin(s),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));
  }
  const source=F["BThirteenFiveNineFifteenReturn.lean"];
  const audit=F["BThirteenFiveNineFifteenReturn.full_audit.lean"];
  const plan=JSON.parse(F["dependency_plan.json"]);
  const parent=JSON.parse(F["reference/parent136_plan.json"]);
  const companion=JSON.parse(F["reference/existing_source_collection.json"]);
  const api=JSON.parse(F["api_catalogue.json"]).apis;
  const modelData=JSON.parse(F["local_diagnostic_actual.json"]);
  const target="P196.Direct196Overflow.BThirteenFiveNineFifteenReturn";
  const ns="Direct196Overflow.BThirteenFiveNineFifteenReturn";
  const ts=plan.targets[target];
  ck("selected.source_pin",H.pin(source).git_blob==="15a6b5f3070aede229ebbbd50b7614a87c550ce6"&&same(H.pin(source),ts.source));
  ck("selected.audit_pin",H.pin(audit).git_blob==="8fcc0e869ecb52582d4ea74e3ad65852adb55592"&&same(H.pin(audit),ts.audit));
  ck("selected.plan_pin",H.pin(F["dependency_plan.json"]).git_blob==="226ca66871cce2598a1b47e66dc0307d7bf1f08c");
  ck("selected.source_status",map.status==="SOURCE_ONLY_UNCOMPILED"&&plan.native_actions===0);
  ck("selected.only2_imports",same(imports(source),["Lean","P196.Direct196Overflow.BTenEighteenZeroNineReturn"])&&same(imports(source),ts.imports));
  ck("selected.audit_import",same(imports(audit),[target]));
  ck("selected.options",/set_option autoImplicit false/.test(source)&&/set_option Elab\.async false/.test(source)&&/set_option maxRecDepth 100000/.test(source)&&/set_option maxHeartbeats 2000000/.test(source));
  const clean=mask(source),cleanAudit=mask(audit);
  ck("selected.no_escapes",!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(clean)&&!/#(?:eval|reduce|check)\b/.test(clean)&&!/(?:linter\.\w+|warningAsError)\s+false/.test(clean));
  ck("selected.audit_no_escapes",!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(cleanAudit));
  ck("selected.public_scope",same([...clean.matchAll(/^(theorem|def)\s+([A-Za-z0-9_]+)/gm)].map(x=>[x[1],x[2]]),[["def","ThirteenFiveNineFifteenEarlierAt"],["theorem","previous_thirteen_five_nine_fifteen"]]));
  ck("selected.private11",same([...clean.matchAll(/^private theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]),["nongrowing_one_one_nine","growing_seven_after_eight","growing_six_twelve_fourteen_impossible","growing_three_after_four","growing_last_small","nongrowing_thirteen_five_ports","nongrowing_six_twelve_ports","nongrowing_three_six_seven_ports","growing_three_six_seven_ports","oldest_width_corners","coupled_width_ten_impossible"]));
  const aliases=[...new Set([...clean.matchAll(/reuse100NextTen\[([A-Za-z0-9_]+)\]/g)].map(x=>x[1]))];
  ck("selected.aliases6",same(aliases,["NgCell","ng_cell","ng_old_inverse","growing_emission","nongrowing_next_cut","growing_next_cut"]));
  ck("selected.official_alias",clean.includes("let supplier := "+String.fromCharCode(96)+"P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&clean.includes("let space := "+String.fromCharCode(96)+"Direct196Overflow.BTenEighteenZeroNineReturn")&&clean.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)")&&[...clean.matchAll(/^macro /gm)].length===1);


  ck("graph.counts124_125_193",Object.keys(plan.providers).length===124&&Object.keys(plan.pending_providers).length===0&&Object.keys(plan.targets).length===1&&Object.keys(plan.graph).length===125&&Object.values(plan.graph).reduce((s,a)=>s+a.filter(x=>x.startsWith("P196.")).length,0)===193&&plan.node_count===125&&plan.project_import_edges===193);
  ck("graph.parent136",Object.keys(parent.providers).length===136&&same(H.pin(F["reference/parent136_plan.json"]),plan.literal_parent_plan));
  ck("graph.standard_roots",same(plan.standard_roots,["Lean","Std"]));
  const pos=new Map(plan.topological_order.map((m,i)=>[m,i]));
  ck("graph.topology_permutation",pos.size===125&&same([...pos.keys()].sort(),Object.keys(plan.graph).sort())&&plan.topological_order.at(-1)===target);
  const ownSources={...companion.provider_sources,[target]:source};
  for(const [m,r]of Object.entries(plan.providers)){
    ck("provider.literal_whole:"+m,same(r,parent.providers[m]));
    const s=ownSources[m],p=typeof s==="string"?H.pin(s):null;
    ck("provider.source_identity:"+m,p&&p.bytes===r.source.bytes&&p.sha256===r.source.sha256&&(!r.source.git_blob||p.git_blob===r.source.git_blob));
    ck("provider.imports:"+m,typeof s==="string"&&same(imports(s),r.imports));
    ck("provider.object_metadata_only:"+m,!!r.object&&Number.isInteger(r.object.bytes)&&r.object.bytes>0&&/^[0-9a-f]{64}$/.test(r.object.sha256)&&/^[0-9a-f]{40}$/.test(r.object.git_blob));
    ck("provider.original_authority:"+m,!!r.authority&&same(r.authority,parent.providers[m].authority));
  }
  for(const [m,edges]of Object.entries(plan.graph)){
    const expected=imports(ownSources[m]);
    ck("graph.actual_imports:"+m,same(edges,expected));
    ck("graph.order:"+m,edges.every(x=>plan.standard_roots.includes(x)||(pos.has(x)&&pos.get(x)<pos.get(m))));
  }
  const reached=new Set();function visit(m){if(plan.standard_roots.includes(m)||reached.has(m))return;reached.add(m);for(const n of plan.graph[m])visit(n);}visit(target);
  ck("graph.minimal_exact",same([...reached].sort(),Object.keys(plan.graph).sort()));
  ck("graph.inherited_qualification",/historical three-stage/.test(plan.qualification)&&same(plan.inherited_parent_metadata,parent.parent_metadata_retained||parent.inherited_parent_metadata||parent.parent_metadata));
  const expectedNs={
    "P196.Direct196Overflow.BTenEighteenZeroNineReturn":"Direct196Overflow.BTenEighteenZeroNineReturn",
    "P196.Actual196FourteenSourceNineReturnSlice01":"Actual196FourteenSourceNineReturnSlice",
    "P196.Actual196FourteenSourceNineReturnSlice02":"Actual196FourteenSourceNineReturnSlice",
    "P196.Actual196FourteenSourceNineReturnSlice03":"Actual196FourteenSourceNineReturnSlice",
    "P196.Actual196FourteenSourceNineReturnSlice05":"Actual196FourteenSourceNineReturnSlice",
    "P196.Actual196BSecondNongrowingRootOneGrowingRestriction":"Actual196BSecondNongrowingRootOneGrowingRestriction",
    "P196.Direct196Overflow.ZeroGapASecondActual":"Direct196Overflow.ZeroGapASecondActual"};
  const foundationNs={canonical_admissible:"NormalizationBridge",carry_bounded:"DecimalDigits",folded_carry_transition:"FoldedDecimal",folded_emission_no_overflow:"FoldedDecimal",nextWidth:"FoldedDecimal",carry:"DecimalDigits"};
  function scopeAt(s,index){
    const stack=[];for(const m of mask(s.slice(0,index)).matchAll(/^(namespace|section|end)\b([^\n]*)$/gm)){
      const kind=m[1],name=m[2].trim();
      if(kind==="end")stack.pop();else stack.push({kind,name});
    }
    return stack.filter(x=>x.kind==="namespace").map(x=>x.name).join(".");
  }
  ck("api.exact23",api.length===23);
  for(const a of api){
    const s=ownSources[a.module],r=plan.providers[a.module],idx=s.indexOf(a.declaration);
    ck("api.whole_source:"+a.name,r&&same(H.pin(s),{bytes:a.source.bytes,sha256:a.source.sha256,git_blob:a.source.git_blob})&&r.source.sha256===a.source.sha256);
    ck("api.exact_declaration:"+a.name,idx>=0&&same(H.pin(a.declaration),a.declaration_pin)&&new RegExp("^(private )?(theorem|def|abbrev) "+a.name+"\\b").test(a.declaration));
    ck("api.actual_namespace:"+a.name,idx>=0&&scopeAt(s,idx)===(expectedNs[a.module]||foundationNs[a.name]));
    ck("api.privacy:"+a.name,/^private /.test(a.declaration)===aliases.includes(a.name));
  }


  const defStart=source.indexOf("def ThirteenFiveNineFifteenEarlierAt");
  const theoremStart=source.indexOf("theorem previous_thirteen_five_nine_fifteen");
  const defText=source.slice(defStart,theoremStart).trim();
  const body=defText.slice(defText.indexOf(":=")+2).trim();
  const theoremHeader=source.slice(theoremStart,source.indexOf(":= by",theoremStart)).trim();
  const expectedHeader="theorem previous_thirteen_five_nine_fifteen (t n u : Nat) (d : Nat → Nat) (room : 6≤n) (ubit : u<2) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 5=[13,5,9,15,5+9*u]) : ThirteenFiveNineFifteenEarlierAt t n u d";
  ck("contract.complete_public_header",norm(theoremHeader)===norm(expectedHeader));
  const exampleStarts=[...audit.matchAll(/^example\b/gm)].map(x=>x.index);
  ck("contract.audit_examples2",exampleStarts.length===2);
  const e1=audit.slice(exampleStarts[0],exampleStarts[1]).trim();
  const exHeader=e1.slice(0,e1.indexOf(":=")).replace(/^example/,"theorem previous_thirteen_five_nine_fifteen").replaceAll("_root_."+ns+".","");
  ck("contract.complete_audit_header",norm(exHeader)===norm(theoremHeader));
  ck("contract.audit_application",norm(e1.slice(e1.indexOf(":=")+2))===norm("_root_."+ns+".previous_thirteen_five_nine_fifteen t n u d room ubit can head"));
  const e2=audit.slice(exampleStarts[1],audit.indexOf("#print",exampleStarts[1]));
  const marker="\n  (\n",close="\n  ) := rfl";
  const audBody=e2.slice(e2.indexOf(marker)+marker.length,e2.lastIndexOf(close));
  ck("contract.literal_full_predicate",e2.includes(marker)&&e2.includes(close)&&norm(audBody)===norm(body));
  ck("contract.predicate_header",norm(defText.slice(0,defText.indexOf(":=")))==="def ThirteenFiveNineFifteenEarlierAt (t n u : Nat) (d : Nat → Nat) : Prop");
  ck("contract.predicate_audit_binders",norm(e2.slice(0,e2.indexOf(marker)))===norm("example (t n u : Nat) (d : Nat → Nat) : _root_."+ns+".ThirteenFiveNineFifteenEarlierAt t n u d ="));
  const endpoints=[ns+".previous_thirteen_five_nine_fifteen",ns+".ThirteenFiveNineFifteenEarlierAt"];
  ck("contract.prints_source_and_audit",same([...source.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),endpoints)&&same([...audit.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),endpoints));
  ck("contract.plan_endpoints",same(ts.theorem_endpoints,[endpoints[0]])&&same(ts.definition_endpoints,[endpoints[1]])&&ts.full_theorems===1&&ts.predicate_bodies===1);
  const q=(d,L)=>"columnSum "+d+" "+L;
  function historyFields(o){
    const qq=q(o.d,o.L),fields=[
      "Canonical (orbit 196 (t-"+o.time+")) "+o.d+" "+o.L,
      "Admissible "+o.L+" ("+qq+")",
      o.width,
      o.clock+"≤t-"+o.time,
      "nextWidth ("+qq+") "+o.L+"="+o.nextL,
      "(∀ i,i<"+o.nextL+" → nextColumns ("+qq+") "+o.L+" i="+q(o.nextD,o.nextL)+" i)",
      "carry ("+qq+") "+o.L+"="+o.mode,
      "wordPrefix ("+qq+") 5="+o.head,
      o.raw
    ];
    for(let i=0;i<5;i++){
      fields.push("carry ("+qq+") "+(i+1)+"="+o.low[i]);
      fields.push("carry ("+qq+") ("+o.L+"-"+(i+1)+")="+o.far[i]);
    }
    for(let i=0;i<5;i++)fields.push("actualState "+o.L+" ("+qq+") "+(i+1)+"=⟨"+o.mode+","+o.low[i]+","+o.far[i]+","+o.delays[i]+",true⟩");
    fields.push(o.terminal);return fields;
  }
  const yFields=historyFields({d:"y",L:"K",time:1,width:"K=n",clock:5,nextL:"n",nextD:"d",mode:0,head:"[6,12,14,7,2+5*u]",raw:"NoOverflow [13,5,9,15,5+9*u] (wordPrefix (columnSum y K) 5) 0 0",low:["0","1","1","0","0"],far:["1","1","0","0","1-u"],delays:["-1","-1","-1","-1","-1"],terminal:"SevenColumn.carry (2+5*u) (1-u)=0"});
  const zFields=historyFields({d:"z",L:"R",time:2,width:"R=K",clock:4,nextL:"K",nextD:"y",mode:0,head:"[3,6,7,3,11+2*u]",raw:"NoOverflow [6,12,14,7,2+5*u] (wordPrefix (columnSum z R) 5) 0 0",low:["0","0","0","0","1"],far:["0","0","0","1","u"],delays:["-1","-1","-1","-1","-1"],terminal:"SevenColumn.carry (11+2*u) u=1"});
  const wFields=historyFields({d:"w",L:"W",time:3,width:"W+1=R",clock:3,nextL:"R",nextD:"z",mode:1,head:"[12,3+9*a,13,9,1+2*u]",raw:"OverflowTail [6,7,3,11+2*u] (segment (columnSum w W) 1 4) 12 1 1",low:["1","a","1","1","0"],far:["a","1","0","0","k"],delays:["Int.ofNat (2+a)","Int.ofNat (4-a)","Int.ofNat (3)","Int.ofNat (9)","Int.ofNat (1+2*u+k)"],terminal:"SevenColumn.carry (1+2*u) k=0"});
  const sixth=[
    "columnSum z R 5=(columnSum w W 5)%10+(1+2*u+k)",
    "columnSum y K 5=(columnSum z R 5+1)%10+(columnSum z R 5+carry (columnSum z R) (R-6))%10",
    "columnSum d n 5=(columnSum y K 5)%10+(columnSum y K 5+carry (columnSum y K) (K-6))%10",
    "SevenColumn.carry (columnSum w W 5) (carry (columnSum w W) (W-6))=k",
    "SevenColumn.carry (columnSum z R 5) (carry (columnSum z R) (R-6))=u",
    "SevenColumn.carry (columnSum y K 5) (carry (columnSum y K) (K-6))=1-u"];
  const expectedInner=["a<2","k<2","11≤W","12≤K","12≤R",...yFields,...zFields,...wFields,...sixth];
  const binder="∃ (y : Nat → Nat) (K : Nat) (z : Nat → Nat) (R : Nat) (w : Nat → Nat) (W a k : Nat),";
  const outer="Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 5=[13,5,9,15,5+9*u] ∧ u<2 ∧ 12≤n ∧ 6≤t ∧ ";
  ck("contract.outer_and_one_existential",norm(body).startsWith(norm(outer+binder))&&[...body.matchAll(/∃/g)].length===1);
  const inner=norm(body).slice(norm(outer+binder).length).trim();
  const actualInner=inner.split(" ∧ ").map(norm);
  ck("contract.field_count86",expectedInner.length===86&&actualInner.length===86);
  for(let i=0;i<expectedInner.length;i++)ck("contract.field:"+String(i+1).padStart(2,"0"),norm(actualInner[i]||"")===norm(expectedInner[i]),{expected:expectedInner[i]});
  const expectedTuple=["can","head","ubit","by omega","by omega","y","K","z","R","w","W","a","k",
    "abit","kbit","widerW","by omega","by omega",
    "canY","adY","sameY","by omega","nextY","mapsY","zeroY","sourceY","rawY",
    "yl1","yf1","yl2","yf2","yl3","yf3","yl4","yf4","yl5","yf5",
    "ycut1","ycut2","ycut3","ycut4","ycut5","terminalY",
    "canZ","adZ","sameZ","by omega","nextZ","mapsZ","zeroZ","sourceZ","rawZ",
    "zl1","zf1","zl2","zf2","zl3","zf3","zl4","zf4","zl5","zf5",
    "zcut1","zcut2","zcut3","zcut4","zcut5","terminalZ",
    "canW","adW","sameW","clockW","nextW","mapsW","oneW","sourceW","rawW",
    "wl1","wf1","wl2","wf2","wl3","wf3","wl4","wf4","wl5","wf5",
    "wcut1","wcut2","wcut3","wcut4","wcut5","terminalW",
    "sixthW","sixthZ","sixthY","reverseW6","reverseZ6","reverseY6"];
  const tupleStart=source.lastIndexOf("exact ⟨can,head,ubit,");
  const tuple=source.slice(tupleStart+7,source.indexOf("⟩",tupleStart)).split(",").map(norm);
  ck("proof.constructor_all99",tuple.length===99&&same(tuple,expectedTuple));
  ck("proof.three_actual_choices",(source.match(/ZeroGapASecondActual\.previous_columns/g)||[]).length===3&&source.includes("previous_columns t n d positive can")&&source.includes("previous_columns (t-1) K y positiveY canY")&&source.includes("previous_columns (t-2) R z positiveZ canZ"));
  ck("proof.same_clock_normalization",source.includes("have timeZ : (t-1)-1=t-2 := by omega")&&source.includes("have timeW : (t-2)-1=t-3 := by omega")&&source.includes("actual_width_five_three (t-3) W w (by omega) canW"));
  ck("proof.physical_terminal_k",source.includes("let k := carry q (W-5)")&&source.includes("have reverse4 : SevenColumn.carry (q 4) k=0")&&source.includes("exact step.trans rZero"));
  ck("proof.width_ten_same_rows",source.includes("coupled_width_ten_impossible q p v u ubit adTen w4")&&source.includes("zl5 farP yl5 farQ mapP mapQ")&&source.includes("have kZero : k=0 := atTen ten"));
  ck("proof.actual_head_one_supplier",source.includes("actual_one_large_impossible (t-3) W w actualPositive")&&source.includes("canW first (by omega)"));
  ck("proof.no_late_or_occurrence_claim",!/\b(?:FwdW3|late_prefix_mem|native_decide)\b/.test(clean)&&!/\(ht\s*:/.test(theoremHeader)&&!/\bFalse\b/.test(theoremHeader));


  const carry=(x,b)=>Math.floor((x+b)/10),digit=(x,b)=>(x+b)%10;
  const scalarNG=[],scalarSeven=[],scalarThree=[],scalarLast=[];
  for(let x=0;x<=18;x++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)
    if(a===carry(x,1)&&1===carry(x,b)&&9+10*(a+1)===2*x+1+b)scalarNG.push([x,a,b]);
  ck("math.neutral_nine_11_exact",same(scalarNG,[[14,1,0]]));
  for(let C=0;C<19;C++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let r=0;r<2;r++){
    if(7===digit(C,b)+digit(8+9*b,c)&&carry(C,r)===c)scalarSeven.push([C,b,c,r]);
    if(3===digit(C,b)+digit(4+9*b,c)&&carry(C,r)===c)scalarThree.push([C,b,c,r]);
  }
  ck("math.new_seven_helper",scalarSeven.length>0&&scalarSeven.every(([C,b,c,r])=>C===9&&r===0));
  ck("math.new_three_helper",scalarThree.length>0&&scalarThree.every(([C,b,c,r])=>b===1&&c===0&&C===9&&r===0));
  for(let u=0;u<2;u++)for(let D=0;D<19;D++)for(let k=0;k<2;k++)
    if(carry(D,k)===0&&11+2*u===digit(D,1)+9)scalarLast.push([u,D,k]);
  ck("math.new_last_helper",scalarLast.length===4&&scalarLast.every(([u,D,k])=>D===1+2*u&&carry(D,1)===0));
  const ngCell=(x,lo,hi,y,a,b)=>x>=0&&x<=18&&a>=0&&a<=1&&b>=0&&b<=1&&a===carry(x,lo)&&hi===carry(x,b)&&y+10*(a+hi)===2*x+lo+b;
  for(let u=0;u<2;u++){
    const Y=[6,12,14,7,2+5*u],X=[13,5,9,15,5+9*u],yl=[0,1,1,0,0],yf=[1,1,0,0,1-u];
    const Z=[3,6,7,3,11+2*u],zl=[0,0,0,0,1],zf=[0,0,0,1,u];
    for(let i=0;i<5;i++){
      ck("math.NG_Y_cell:"+u+":"+i,ngCell(Y[i],i?yl[i-1]:0,i?yf[i-1]:0,X[i],yl[i],yf[i]));
      ck("math.NG_Z_cell:"+u+":"+i,ngCell(Z[i],i?zl[i-1]:0,i?zf[i-1]:0,Y[i],zl[i],zf[i]));
    }
    ck("math.terminals_Y_Z:"+u,carry(2+5*u,1-u)===0&&carry(11+2*u,u)===1);
    ck("math.second_G_mode_contradiction:"+u,2+5*u<9);
    ck("math.width5_conflict:"+u,12!==1+2*u);
    ck("math.width6_conflict:"+u,13!==9);
    ck("math.width7_conflict:"+u,13!==1+2*u);
    ck("math.width8_conflict:"+u,9!==1+2*u);
    ck("math.width9_center_odd:"+u,(1+2*u)%2===1);
    const v5=1+2*u,p5=v5%10+1+2*u,pcarry=carry(p5,1);
    ck("math.width10_pvalue:"+u,p5===2+4*u&&pcarry===0);
    ck("math.width10_contradiction:"+u,u!==pcarry||(carry(2*((p5+1)%10),0)!==1-u));
  }
  const rejectedNG=[1,13,3],ngOut=[3,6,7],ngLow=[0,1,0],ngFar=[1,0,0];
  for(let i=0;i<3;i++)ck("math.NG_actual_head_one:"+i,ngCell(rejectedNG[i],i?ngLow[i-1]:0,i?ngFar[i-1]:0,ngOut[i],ngLow[i],ngFar[i]));


  function rowCarries(q){const c=[0];for(const x of q)c.push(carry(x,c.at(-1)));return c;}
  function nextRow(q){
    const c=rowCarries(q),d=q.map((x,i)=>digit(x,c[i]));
    if(c.at(-1)===1)d.push(1);
    return d.map((x,i)=>x+d[d.length-1-i]);
  }
  function adm(q){return q.length>0&&q[0]>0&&q.every((x,i)=>Number.isInteger(x)&&0<=x&&x<=18&&x===q[q.length-1-i]&&(i!==q.length-1-i||x%2===0));}
  const models=modelData.width11_full_admissible_models;
  ck("models.original_stored16",models.length===16&&modelData.width10_profiles.length===0);
  ck("models.all8_bits",new Set(models.map(m=>[m.a,m.u,m.k].join(","))).size===8);
  for(let j=0;j<models.length;j++){
    const m=models[j],wc=rowCarries(m.w),zc=rowCarries(m.z),yc=rowCarries(m.y);
    ck("models.admissible:"+j,[m.w,m.z,m.y,m.current].every(adm)&&m.w.length===11&&m.z.length===12&&m.y.length===12&&m.current.length===12);
    ck("models.same_three_forward_maps:"+j,same(nextRow(m.w),m.z)&&same(nextRow(m.z),m.y)&&same(nextRow(m.y),m.current));
    ck("models.same_original_carries:"+j,same(wc,m.carryW)&&same(zc,m.carryZ)&&same(yc,m.carryY)&&wc.at(-1)===1&&zc.at(-1)===0&&yc.at(-1)===0);
    ck("models.full_heads:"+j,same(m.w.slice(0,5),[12,3+9*m.a,13,9,1+2*m.u])&&same(m.z.slice(0,5),[3,6,7,3,11+2*m.u])&&same(m.y.slice(0,5),[6,12,14,7,2+5*m.u])&&same(m.current.slice(0,5),[13,5,9,15,5+9*m.u]));
    const ports=c=>[c.slice(1,6),[1,2,3,4,5].map(i=>c[c.length-1-i])];
    ck("models.full30_ports:"+j,same(ports(wc),[[1,m.a,1,1,0],[m.a,1,0,0,m.k]])&&same(ports(zc),[[0,0,0,0,1],[0,0,0,1,m.u]])&&same(ports(yc),[[0,1,1,0,0],[1,1,0,0,1-m.u]]));
    const delays=m.w.slice(0,5).map((x,i)=>digit(x,wc[11-(i+1)]));
    ck("models.five_G_cut_delays:"+j,same(delays,[2+m.a,4-m.a,3,9,1+2*m.u+m.k]));
    ck("models.sixth_couplings:"+j,m.z[5]===m.w[5]%10+1+2*m.u+m.k&&m.y[5]===digit(m.z[5],1)+digit(m.z[5],zc[6])&&m.current[5]===digit(m.y[5],0)+digit(m.y[5],yc[6])&&carry(m.w[5],wc[5])===m.k&&carry(m.z[5],zc[6])===m.u&&carry(m.y[5],yc[6])===1-m.u);
  }
  const failed=checks.filter(x=>!x.pass);
  return {
    schema:"p196.independent135915.whole-source-api-review.v1",
    status:failed.length?"REVIEW_FINDING":"PASS_SOURCE_API_NATIVE_PENDING",
    selected_source:H.pin(source),selected_audit:H.pin(audit),selected_plan:H.pin(F["dependency_plan.json"]),
    passed:checks.length-failed.length,failed:failed.length,checks,findings:failed,
    counts:{whole_packet_payloads:18,accepted_providers:124,pending_suppliers:0,project_nodes:125,project_edges:193,complete_used_apis:23,full_theorems:1,predicate_bodies:1,predicate_inner_fields:86,constructor_components:99,same_predecessors:3,physical_carries:30,physical_cuts:15,coupled_sixth_relations:6,retained_consistency_models:16},
    new_scalar_cases:{neutral_nine_11:scalarNG,seven_after_eight:scalarSeven,three_after_four:scalarThree,last_small:scalarLast},
    qualification:"Independent whole-source/API and text-metadata review. The new target-specific scalar relations are checked directly; sixteen already supplied consistency models are validated without re-enumerating the model space. No actual orbit occurrence or Lean compilation is claimed. Accepted proofs and inherited three-stage qualifications are not replayed or promoted.",
    native_actions:0,accepted_proof_replays:0,accepted_object_reads:0,provider_restorations:0,orbit196_queries:0,global_graph_recomputations:0,ref_actions:0
  };
};
