"use strict";
function run(I,O,S,H) {
 const checks=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(label,ok,detail)=>{const r={label,ok:!!ok};if(detail!==undefined)r.detail=detail;checks.push(r);};
 const pin=(s,p)=>typeof s==="string"&&H.utf8(s).length===p.bytes&&H.sha256(s)===p.sha256;
 const imports=s=>[...s.matchAll(/^import\s+([^\n]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/));
 const P=JSON.parse(I.plan_text),A=JSON.parse(I.parent51514.plan_text),B=JSON.parse(I.parent103119.plan_text),srcs=S.provider_sources;
 check("source-only status",P.status==="SOURCE_ONLY_UNCOMPILED");
 for(let i=0;i<2;i++){
  const key=i?"thin":"core",s=I[key+"_source"],a=I[key+"_audit"],t=P.targets[i];
  check(key+" source bytes/hash",pin(s,t.source));check(key+" full audit bytes/hash",pin(a,t.audit));
  check(key+" exact imports",eq(imports(s),t.imports));
  check(key+" no admissions",!(/\b(sorry|admit)\b|^\s*axiom\s/m.test(s+a)));
  check(key+" no bare by_contra",!(/\bby_contra\b/.test(s)));
  check(key+" no reserved prefix binder",!(/(?:have|let)\s+prefix\s*[:=]|\(prefix\s*:/.test(s)));
  for(const n of [...t.theorem_endpoints,...t.definition_endpoints]){
   check(key+" source axioms print "+n,s.includes("#print axioms "+n));
   check(key+" audit axioms print "+n,a.includes("#print axioms "+n));
  }
 }
 const both=I.core_source+"\n"+I.thin_source;
 check("exact two public theorems",[...both.matchAll(/^theorem\s+/gm)].length===2);
 check("exact one new predicate",[...both.matchAll(/^def\s+/gm)].length===1);
 check("only two new private scalar lemmas",[...both.matchAll(/^private theorem\s+/gm)].length===2);
 for(const c of I.contracts){
  check("complete public header "+c.name,both.includes(c.header));
  check("full typed audit "+c.name,(I.core_audit+"\n"+I.thin_audit).includes(c.audit));
  check("canonical/head-only public hypotheses "+c.name,c.header.includes("(can : Canonical (orbit 196 t) d n)")&&c.header.includes("(head : wordPrefix (columnSum d n) 4=")&&!(/\((?:room|clock|age|wide)\s*:/.test(c.header)));
 }
 check("core full old predicate plus gap",I.contracts[0].header.includes("BFiveOneFifteenFourteenReturn.FiveOneFifteenFourteenEarlierAt t n d ∧\n    (columnSum d n 4=9 ∨ (14≤columnSum d n 4 ∧ columnSum d n 4≤17))"));
 check("selected51514 exact source",pin(I.parent51514.source,A.targets[0].source));
 check("selected51514 exact unchanged audit",pin(I.parent51514.audit,A.targets[0].audit));
 check("103119 exact source",pin(I.parent103119.source,B.targets[0].source));
 check("103119 exact audit",pin(I.parent103119.audit,B.targets[0].audit));
 for(const Q of [A,B]){
  const row=Q.targets[0],ret=P.pending_providers[row.module];
  check("pending parent actual row preserved "+row.module,Object.entries(row).every(([k,v])=>eq(ret[k],v)));
  check("pending parent not accepted "+row.module,row.status==="SOURCE_ONLY_UNCOMPILED"&&!ret.object);
 }
 const originalWrong="let space := \x60Actual196TwoFourteenOuterLastRows";
 const selectedRight="let space := \x60Actual196TwoFourteenOuterAncestry";
 check("parent namespace successor exact inverse",I.parent51514.source.replace(selectedRight,originalWrong)===I.parent51514.original_source);
 check("no copied parent proof",!I.core_source.includes("private theorem five_one_fifteen_fourteen_mode"));
 check("core parent selected once",(I.core_source.match(/BFiveOneFifteenFourteenReturn\.previous_five_one_fifteen_fourteen\s/g)||[]).length===1);
 check("thin103119 parent selected once",(I.thin_source.match(/BTenThreeElevenNineReturn\.previous_ten_three_eleven_nine\s/g)||[]).length===1);
 check("thin51514 applied once on supplied r",I.thin_source.includes("previous_five_one_fifteen_fourteen_fifth\n        (t-1) R r canR source"));
 check("no predecessor reselection",!(/previous_columns|actual_nongrowing_four_relation/.test(both)));
 check("whole parent103119 definition exists",I.parent103119.source.includes(I.inverse.parent_declaration));
 check("entire old inner body one conjunct",I.thin_source.includes("("+I.inverse.parent_inner+") ∧\n    "+I.inverse.appended));
 check("old predicate exact inverse",I.inverse.selected_body.replace("("+I.inverse.parent_inner+") ∧\n    "+I.inverse.appended,I.inverse.parent_inner)===I.inverse.parent_body);
 check("expanded predicate exact source",I.thin_source.includes(": Prop :=\n  "+I.inverse.selected_body));
 check("expanded predicate exact rfl audit",I.thin_audit.includes("  ("+I.inverse.selected_body+") := rfl"));
 check("same r/R original returned",I.thin_source.includes("refine ⟨can,head,room,clock,r,R,original,?_⟩"));
 check("new condition only nongrowing",I.inverse.appended.startsWith("(carry (columnSum r R) R=0 →"));
 check("legal G9 and all bits remain",I.inverse.parent_inner.includes("[9,13,7+9*a,2+9*b]")&&I.inverse.parent_inner.includes("∃ a b f : Nat,a<2 ∧ b<2 ∧ f<2"));
 check("both G width corners literal",I.inverse.parent_inner.includes("(R=7 → b=0 ∧ f=a) ∧ (R=8 → f=b)"));
 check("whole retained51514 attached on same r",I.inverse.appended.includes("FiveOneFifteenFourteenEarlierAt (t-1) R r"));
 check("both physical fifths literal",I.inverse.appended.includes("columnSum r R 4=9 ∧ columnSum d n 4=9"));
 check("physical next far bit and cut literal",I.inverse.appended.includes("carry (columnSum r R) 5=1 ∧ carry (columnSum r R) (R-5)=0 ∧\n      actualState R (columnSum r R) 5=⟨0,1,0,-1,true⟩"));
 const fields=I.parent51514.public_fields;
 check("all66 parent fields retained",fields.length===66);
 const raw=I.core_source.slice(I.core_source.indexOf("rcases history with ⟨")+22,I.core_source.indexOf("⟩\n  have source3W"));
 const extracted=raw.split(",").map(x=>x.trim().replace(/^_/,"")).slice(-66);
 check("66-field destructuring order exact",eq(extracted,fields.map(x=>x[1])),{actual:extracted.length});
 check("growing source third and low/far4 used",I.core_source.includes("rw [mapW 4 (by omega),low4W,far4W,source3W] at emissionW"));
 for(const r of ["W","V","U"])check("same row reverse transition "+r,I.core_source.includes("at reverse"+r));
 check("all three SAME fifth maps used",["mapW 4","mapV 4","mapU 4"].every(x=>I.core_source.includes(x)));
 check("distinct next far labels",I.core_source.includes("(carry (columnSum w W) (W-5))")&&I.core_source.includes("(carry (columnSum v n) (n-5))")&&I.core_source.includes("(carry (columnSum u n) (n-5))"));
 check("no new g bound",!I.core_source.includes("(gbit :"));
 check("no extra selected-bit pending dependency",!Object.keys(P.pending_providers).some(m=>m.includes("SelectedReturn")));
 check("literal138 accepted rows",Object.keys(P.providers).length===138);
 for(const [m,r]of Object.entries(P.providers)){
  check("literal original row "+m,eq(r,O.providers[m]));
  check("whole accepted source identity "+m,pin(srcs[m],r.source));
  check("actual accepted imports "+m,eq(imports(srcs[m]),r.imports));
  check("graph records exact imports "+m,eq(P.graph[m],r.imports));
 }
 const errors=[],active=new Set(),seen=new Set();
 function visit(m){if(!m.startsWith("P196."))return;if(active.has(m)){errors.push("cycle:"+m);return;}if(seen.has(m))return;if(!P.graph[m]){errors.push("missing:"+m);return;}active.add(m);seen.add(m);for(const x of P.graph[m])visit(x);active.delete(m);}
 P.targets.forEach(t=>visit(t.module));
 check("closed142-node graph",errors.length===0&&seen.size===142,errors);
 check("exact214 project edges",Object.values(P.graph).reduce((n,a)=>n+a.filter(m=>m.startsWith("P196.")).length,0)===214);
 check("topological order exact",Object.entries(P.graph).every(([m,a])=>a.filter(n=>n.startsWith("P196.")).every(n=>P.topological_order.indexOf(n)<P.topological_order.indexOf(m))));
 function reach(m){const v=new Set();function f(x){if(!x.startsWith("P196.")||v.has(x))return;v.add(x);for(const y of P.graph[x])f(y);}f(m);return v;}
 check("minimal core126/accepted124",reach(P.targets[0].module).size===126&&[...reach(P.targets[0].module)].filter(m=>P.providers[m]).length===124);
 check("minimal thin142/accepted138",reach(P.targets[1].module).size===142&&[...reach(P.targets[1].module)].filter(m=>P.providers[m]).length===138);
 for(const a of I.apis){
  check("API accepted source "+a.name,P.providers[a.module]?.source.git_blob===a.source_pin.git_blob);
  check("whole exact API body "+a.name,srcs[a.module]?.includes(a.declaration));
 }
 const ten=srcs["P196.Direct196Overflow.BTenEighteenZeroNineReturn"];
 check("exact private donor namespace",ten.includes("namespace Direct196Overflow.BTenEighteenZeroNineReturn"));
 check("growing emission direct private reference",I.core_source.includes("accepted51514FifthTen[growing_emission]"));
 check("cut direct private reference",I.thin_source.includes("accepted103119FifthTen[nongrowing_next_cut]"));
 check("no accepted helper proof copy",I.apis.every(a=>!both.includes(a.declaration)));
 const rows=[];
 for(let E=0;E<=18;E++)for(let c=0;c<2;c++)for(let f=0;f<2;f++)for(let g=0;g<2;g++)for(let h=0;h<2;h++)for(let k=0;k<2;k++){
  if(c===0&&f!==0||f!==Math.floor((E+g)/10))continue;
  const V=(E+c)%10+(9+9*c+f)%10;
  if(0!==Math.floor((V+h)/10))continue;
  const U=(V+1)%10+(V+h)%10;
  if(1!==Math.floor((U+k)/10))continue;
  const X=U%10+(U+k)%10;rows.push({E,c,f,g,h,k,V,U,X});
 }
 check("original-equation enumeration nine profiles",rows.length===9);
 check("exact saved scalar rows",eq(rows,I.scalar_results));
 check("fifth gap covers every profile",rows.every(r=>r.X===9||14<=r.X&&r.X<=17));
 check("all high14..17 survive",eq([...new Set(rows.map(r=>r.X))].sort((a,b)=>a-b),[9,14,15,16,17]));
 check("wrapped E9/c1/f1/g1 kept",rows.some(r=>r.E===9&&r.c===1&&r.f===1&&r.g===1&&r.X===9));
 check("both final f values survive",rows.some(r=>r.f===0)&&rows.some(r=>r.f===1));
 check("two exact V alternatives",rows.every(r=>(r.V===9&&r.E===9*r.f)||(r.c===1&&r.f===0&&r.E===9&&r.g===0&&r.V===8)));
 const selected=[];for(const r of rows)for(let j=0;j<2;j++){if(Math.floor((r.X+j)/10)!==0)continue;selected.push({...r,j,current:(r.X+1)%10+(r.X+j)%10,low5:Math.floor((r.X+1)/10)});}
 check("outer NG reverse selects both fifth9",selected.length===5&&selected.every(r=>r.X===9&&r.j===0&&r.current===9&&r.low5===1));
 function image(q){const carries=[0];for(const x of q)carries.push(Math.floor((x+carries[carries.length-1])/10));const ds=q.map((x,i)=>(x+carries[i])%10);if(carries[q.length])ds.push(carries[q.length]);return{carries,q:ds.map((x,i)=>x+ds[ds.length-1-i])};}
 function admissible(q){return q.length>0&&q[0]>0&&q.every((x,i)=>0<=x&&x<=18&&x===q[q.length-1-i]&&(i!==q.length-1-i||x%2===0));}
 let q=I.local_example.oldest,chain=[q],carries=[];for(let i=0;i<4;i++){const out=image(q);carries.push(out.carries);q=out.q;chain.push(q);}
 check("full local example all admissible",chain.every(admissible));
 check("local example exact heads",eq(chain.map(q=>q.slice(0,4)),[[10,4,4,9],[1,5,8,13],[2,10,17,6],[5,1,15,14],[10,3,11,9]]));
 check("local example widths11/12 survive",eq(chain.map(q=>q.length),[11,12,12,12,12]));
 check("local example retains selected fifth9",chain[3][4]===9&&chain[4][4]===9);
 check("local example source NG fifth ports",carries[3][5]===1&&carries[3][chain[3].length-5]===0);
 check("no actual occurrence claim",I.local_example.qualification.includes("no actual orbit-occurrence"));
 check("native and replay zero",I.native_actions===0&&I.accepted_proof_replays===0&&I.object_acquisitions===0);
 const failures=checks.filter(x=>!x.ok);
 return{schema:"p196-coupled-fifth-author-source-checks-v1",status:failures.length?"AUTHOR_STATIC_CHECK_FAILURE":"AUTHOR_STATIC_CHECKS_PASS_NATIVE_PENDING",counts:{checks:checks.length,passed:checks.length-failures.length,failed:failures.length},checks,failures,scalar_profiles:rows,selected_outer_profiles:selected,local_example:{chain,carries,qualification:I.local_example.qualification},limitations:["Author checks, not independent peer review.","No Lean elaboration, native checker, accepted-proof replay or object acquisition.","Complete source/API identity checks do not certify a pending Lean theorem."]};
}
