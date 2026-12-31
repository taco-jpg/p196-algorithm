function run(I,O,S,H,G) {
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(label,ok,detail)=>{const r={label,ok:!!ok};if(detail!==undefined)r.detail=detail;checks.push(r);};
 const pin=(s,p)=>typeof s==="string"&&H.utf8(s).length===p.bytes&&H.sha256(s)===p.sha256&&G(s)===p.git_blob;
 const imports=s=>[...s.matchAll(/^import\s+([^\n]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/));
 const P=JSON.parse(I.plan_text),srcs=S.provider_sources,both=I.core_source+"\n"+I.thin_source;
 check("source-only selection",P.status==="SOURCE_ONLY_UNCOMPILED");
 for(let i=0;i<2;i++){
  const k=i?"thin":"core",s=I[k+"_source"],a=I[k+"_audit"],t=P.targets[i];
  check(k+" exact source identity",pin(s,t.source));check(k+" exact full audit identity",pin(a,t.audit));
  check(k+" exact imports",eq(imports(s),t.imports));
  check(k+" no admissions or custom axioms",!(/\b(sorry|admit)\b|^\s*axiom\s/m.test(s+a)));
  check(k+" no unavailable by_contra",!(/\bby_contra\b/.test(s)));
  check(k+" no reserved prefix binder",!(/(?:have|let)\s+prefix\s*[:=]|\(prefix\s*:/.test(s)));
  check(k+" source-only comment",s.includes("SOURCE_ONLY_UNCOMPILED"));
  for(const n of [...t.theorem_endpoints,...t.definition_endpoints]){
   check(k+" actual source axiom print "+n,s.includes("#print axioms "+n));
   check(k+" actual audit axiom print "+n,a.includes("#print axioms "+n));
  }
 }
 check("full3 public theorems",[...both.matchAll(/^theorem\s+/gm)].length===3);
 check("one expanded predicate",[...both.matchAll(/^def\s+/gm)].length===1);
 check("exact three new private proof helpers",[...both.matchAll(/^private theorem\s+/gm)].length===3);
 const expected=[
 ["actual_five_six_twelve_four_zero_impossible","5=[5,6,12,4,0]","False"],
 ["actual_ten_thirteen_four_nine_zero_impossible","5=[10,13,4,9,0]","False"],
 ["previous_five_one_fifteen_fourteen_low_bit","4=[5,1,15,14]","FiveOneFifteenFourteenLowBitAt t n d"]
 ];
 check("three complete public contracts",I.contracts.length===3);
 for(let i=0;i<3;i++){
  const c=I.contracts[i],[n,head,result]=expected[i],s=I[c.target+"_source"],a=I[c.target+"_audit"];
  check("complete public header "+n,c.name===n&&s.includes(c.header+" := by"));
  check("complete typed audit "+n,typeof c.audit==="string"&&a.includes(c.audit));
  check("only can/head entrance "+n,c.header.includes("(t n : Nat) (d : Nat → Nat)")&&c.header.includes("(can : Canonical (orbit 196 t) d n)")&&c.header.includes("(head : wordPrefix (columnSum d n) "+head+")")&&!(/\((?:room|clock|age|wide|positive)\s*:/.test(c.header)));
  check("exact conclusion "+n,c.header.trim().replace(/\s+/g," ").endsWith(": "+result));
  check("audit same full head and conclusion "+n,c.audit?.includes("wordPrefix (columnSum d n) "+head+" →")&&c.audit?.includes(result==="False"?"→ False)":".FiveOneFifteenFourteenLowBitAt t n d)"));
 }
 const parentModule="P196.Direct196Overflow.BFiveOneFifteenFourteenSelectedReturn";
 const originalModule="P196.Direct196Overflow.BFiveOneFifteenFourteenReturn";
 for(const [m,b]of Object.entries(I.parent_bodies)){
  const r=P.pending_providers[m];check("pending parent source "+m,pin(b.source,r.source));
  check("pending parent full audit "+m,pin(b.audit,r.audit));check("pending parent imports "+m,eq(imports(b.source),r.imports));
  check("pending status no object "+m,r.status==="SOURCE_ONLY_UNCOMPILED"&&!r.object);
  check("pending graph exact "+m,eq(P.graph[m],r.imports));
 }
 const wrong="let space := \x60Actual196TwoFourteenOuterLastRows",right="let space := \x60Actual196TwoFourteenOuterAncestry";
 check("original51514 namespace delta exact inverse",I.parent_bodies[originalModule].source.replace(right,wrong)===I.original51514source);
 check("historical parent row preserved",pin(I.original51514source,P.historical_parent_compatibility.original_selected_bit_51514_row.source));
 check("selected parent row literal",eq(P.historical_parent_compatibility.selected_51514_row,P.pending_providers[originalModule]));
 check("namespace repair reference exact",P.historical_parent_compatibility.exact_namespace_only_repair.git_blob==="99cd90e126a9c62a29b1cf13032376cb043360e8");
 check("actual parent predicate declaration",I.parent_bodies[parentModule].source.includes(I.inverse.parent_declaration));
 check("parent whole body retained as one conjunct",I.inverse.selected_body.includes("("+I.inverse.parent_inner+") ∧ "+I.inverse.appended));
 check("exact parent-body inverse",I.inverse.selected_body.replace("("+I.inverse.parent_inner+") ∧ "+I.inverse.appended,I.inverse.parent_inner)===I.inverse.parent_body);
 check("source exact expanded predicate",I.thin_source.includes(": Prop :=\n  "+I.inverse.selected_body));
 check("rfl audit exact expanded predicate",I.thin_audit.includes("  ("+I.inverse.selected_body+") := rfl"));
 check("only new restriction a<=c",I.inverse.appended==="a≤c");
 check("prior a+b<=1 literal",I.inverse.parent_inner.endsWith("∧ a+b≤1"));
 check("same old existential stem",I.inverse.selected_body.includes("∃ (u v w : Nat → Nat) (W a b c f : Nat),"));
 check("parent selected once",(I.thin_source.match(/BFiveOneFifteenFourteenSelectedReturn\.previous_five_one_fifteen_fourteen_selected/g)||[]).length===1);
 check("same original body returned",I.thin_source.includes("refine ⟨can,head,room,clock,u,v,w,W,a,b,c,f,original,?_⟩"));
 check("thin no reselection",!(/previous_columns|actual_nongrowing_four_relation/.test(I.thin_source)));
 check("all66 original fields available",I.parent_fields.length===66);
 const tuple=I.thin_source.match(/rcases retained with ⟨([\s\S]*?)⟩/);
 const names=tuple?tuple[1].split(",").map(x=>x.trim().replace(/^_/,"")):[];
 check("literal66-field order",eq(names,I.parent_fields.map(x=>x[1])),{fields:names.length});
 check("distinct final f retained",I.inverse.selected_body.includes("f<2")&&I.inverse.selected_body.includes("carry (columnSum w W) (W-4)=f"));
 check("six c1 profiles not constrained further",I.inverse.appended==="a≤c"&&I.inverse.parent_inner.includes("a+b≤1"));
 check("all source physical cuts retained",[1,2,3,4].every(i=>I.inverse.parent_inner.includes("actualState W (columnSum w W) "+i+"=")));
 check("exact same-row contradiction",I.thin_source.includes("(t-3) W w canWFixed bad"));
 check("own room inherited",I.thin_source.includes("roomW11")&&I.inverse.parent_inner.includes("11≤W"));
 check("no imposed fifth premise",I.contracts.every(c=>!/\(.*columnSum.* 4\s*=\s*0/.test(c.header)));
 check("coupled zero bit used",I.thin_source.includes("obtain ⟨bzero,fzero⟩ := coupled czero"));
 check("actual fifth maps use same w/v",I.thin_source.includes("rw [mapW 4 (by omega),low4W,far4W,q3] at emissionW"));
 check("reverse source fifth uses actual far4",I.thin_source.includes("rw [show W-1-4=W-5 by omega,far4W] at reverseW"));
 check("boundV from actual next reverse",I.thin_source.includes("rw [show n-1-4=n-5 by omega,far4V] at reverseV"));
 check("pending fifth helper exact reuse",I.thin_source.includes("retained51514Fifth[oldest_fifth_choices]")&&!I.thin_source.includes(I.pending_api.declaration));
 check("pending fifth helper actual body",I.parent_bodies[I.pending_api.module].source.includes(I.pending_api.declaration));
 check("pending fifth source identity",pin(I.parent_bodies[I.pending_api.module].source,I.pending_api.source_pin));
 check("pending fifth actual namespace",I.parent_bodies[I.pending_api.module].source.includes("namespace Direct196Overflow.BFiveOneFifteenFourteenFifth"));
 check("pending lemma never promoted",I.pending_api.qualification.includes("pending")&&!P.providers[I.pending_api.module]);
 check("two actual predecessor calls only",(I.core_source.match(/^\s+actual_nongrowing_four_relation t n/gm)||[]).length===2);
 check("accepted modes directly used",I.core_source.includes("accepted1013490Band[five_six_high_forward_nongrowing] 12 4")&&I.core_source.includes("accepted1013490Band[ten_thirteen_forward_nongrowing] 4 9"));
 check("both exact width derivations",I.core_source.includes("t n 5 6 12 d can head3 (by decide) (by decide)")&&I.core_source.includes("t n 10 13 4 d can head3 (by decide) (by decide)"));
 check("neutral nine both alternatives",I.core_source.includes("((q 3=4 ∧ carry q 4=0) ∨ (q 3=9 ∧ carry q 4=1))"));
 check("neutral9 exact accepted inverse used",I.core_source.includes("accepted1013490Three[ng_one_zero_nine]"));
 check("zero9 arm retained until fifth",I.core_source.includes("rcases cases4 with ⟨four,low4⟩ | ⟨_nine,low4⟩"));
 check("accepted zero0 cell reused",I.core_source.includes("accepted1013490Ten[ng_zero_zero_zero]"));
 check("same predecessor561240 endpoint",I.core_source.includes("actual_five_six_twelve_four_zero_impossible (t-1) n r canR earlier"));
 check("physical zero uses accepted equations",["next_zero_no_overflow q R 4 zero emission","simultaneous_zero_carries q R 4 ad","back_column_equation q R 4 ad.2.2.2.1"].every(x=>I.core_source.includes(x)));
 check("opposite ports explicit",I.core_source.includes("(low4 : carry q 4=1)")&&I.core_source.includes("(far4 : carry q (R-4)=0)"));
 check("back next far1 not dropped",I.core_source.includes("have far5 : carry q (R-5)=1")&&I.core_source.includes("rw [backZero,far4,far5] at balance"));
 check("all138 exact accepted rows",Object.keys(P.providers).length===138);
 for(const [m,r]of Object.entries(P.providers)){
  check("literal original accepted row "+m,eq(r,O.providers[m]));
  check("whole accepted source identity "+m,pin(srcs[m],r.source));
  check("source imports exact "+m,eq(imports(srcs[m]),r.imports));
  check("graph import row exact "+m,eq(P.graph[m],r.imports));
 }
 for(const t of P.targets)check("target graph exact "+t.module,eq(P.graph[t.module],t.imports));
 const errors=[],seen=new Set(),active=new Set();
 function visit(m){if(!m.startsWith("P196."))return;if(active.has(m)){errors.push("cycle:"+m);return;}if(seen.has(m))return;if(!P.graph[m]){errors.push("missing:"+m);return;}seen.add(m);active.add(m);for(const x of P.graph[m])visit(x);active.delete(m);}
 P.targets.forEach(t=>visit(t.module));
 check("exact144 reachable acyclic project nodes",errors.length===0&&seen.size===144,errors);
 check("exact219 project edges",Object.values(P.graph).reduce((n,a)=>n+a.filter(x=>x.startsWith("P196.")).length,0)===219);
 check("four pending parents only",Object.keys(P.pending_providers).length===4);
 check("exact graph source set",Object.keys(P.graph).length===144);
 check("complete topological order",new Set(P.topological_order).size===144&&P.topological_order.length===144&&Object.entries(P.graph).every(([m,a])=>a.filter(x=>x.startsWith("P196.")).every(x=>P.topological_order.indexOf(x)<P.topological_order.indexOf(m))));
 function reachable(m){const v=new Set();function f(x){if(!x.startsWith("P196.")||v.has(x))return;v.add(x);for(const y of P.graph[x])f(y);}f(m);return v;}
 for(const [i,n]of [[0,139],[1,144]])check("minimal target graph "+i,reachable(P.targets[i].module).size===n&&[...reachable(P.targets[i].module)].filter(m=>P.providers[m]).length===138);
 check("only standard external roots",eq([...new Set(Object.values(P.graph).flat().filter(x=>!x.startsWith("P196.")))].sort(),["Lean","Std"]));
 check("exact22 accepted API bodies",I.apis.length===22);
 for(const a of I.apis){check("API accepted binding "+a.module+"."+a.name,P.providers[a.module]?.source.git_blob===a.source_pin.git_blob);check("API whole body "+a.module+"."+a.name,srcs[a.module]?.includes(a.declaration));}
 const aliases=[
 ["accepted1013490Ten","P196.Direct196Overflow.BTenEighteenZeroNineReturn","Direct196Overflow.BTenEighteenZeroNineReturn"],
 ["accepted1013490Three","P196.Direct196Overflow.BThreeFourNineReturn","Direct196Overflow.BThreeFourNineReturn"],
 ["accepted1013490Band","P196.Actual196BandP1EscapeRestriction","Actual196BandP1EscapeRestriction"],
 ["accepted1013490Low","P196.Actual196BSecondNongrowingRootOneLowFourStepMode","Actual196BSecondNongrowingRootOneLowFourStepMode"]];
 for(const [macro,module,space]of aliases){check("alias module and namespace "+macro,I.core_source.includes("let supplier := `"+module)&&I.core_source.includes("let space := `"+space)&&srcs[module].includes("namespace "+space));}
 check("public NG relation actual namespace",srcs["P196.Actual196FourteenSourceEighteenZeroReturnStructure"].includes("namespace Actual196FourteenSourceEighteenZeroReturn")&&I.core_source.includes("open _root_.Actual196FourteenSourceEighteenZeroReturn"));
 check("no copied accepted helper proof",I.apis.every(a=>!both.includes(a.declaration)));
 const F=new Function(I.scalar_program)(),heads=[[5,6,12,4],[5,6,12,4,0],[10,13,4,9],[10,13,4,9,0]];
 const scalar=heads.map(head=>({head,ng:F.ng(head),growing:F.growing(head)}));
 check("actual scalar saved results exact",eq(scalar,I.scalar_results));
 check("56124 unique physical source",eq(scalar[0].ng,[{source:[2,13,5,12],low:[0,1,0,1],far:[1,0,1,0]}]));
 check("561240 no local source both modes",scalar[1].ng.length===0&&scalar[1].growing.length===0);
 check("101349 retains two neutral alternatives",eq(scalar[2].ng,[{source:[5,6,12,4],low:[0,0,1,0],far:[0,1,0,0]},{source:[5,6,12,9],low:[0,0,1,1],far:[0,1,0,0]}]));
 check("1013490 exact same561240",eq(scalar[3].ng,[{source:[5,6,12,4,0],low:[0,0,1,0,0],far:[0,1,0,0,0]}]));
 check("no G mode for four/five profiles",scalar.every(r=>r.growing.length===0));
 const localZero=[];for(let x=0;x<=18;x++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)if(a===Math.floor((x+1)/10)&&0===Math.floor((x+b)/10)&&(x+1)%10+(x+b)%10===0)localZero.push({x,a,b});
 check("opposite ports fifth zero impossible",localZero.length===0);
 const profiles=[];for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let f=0;f<2;f++)if((c!==0||(b===0&&f===0))&&Math.floor((9+9*c+f)/10)===c)profiles.push({a,b,c,f});
 const selected=profiles.filter(r=>r.a+r.b<=1),low=selected.filter(r=>r.a<=r.c);
 check("ten original bit profiles",profiles.length===10);
 check("eight old selected profiles",selected.length===8);
 check("seven final profiles",low.length===7);
 check("only a1b0c0f0 deleted",eq(selected.filter(r=>r.a>r.c),[{a:1,b:0,c:0,f:0}]));
 check("all six c1 profiles retained",low.filter(r=>r.c===1).length===6);
 check("both final f bits retained",low.some(r=>r.f===0)&&low.some(r=>r.f===1));
 const c0=[];for(let E=0;E<=18;E++)for(let g=0;g<2;g++){const V=E%10+9;if(0===Math.floor((E+g)/10)&&V<=9)c0.push({E,g,V});}
 check("c0/f0 actual fifth forces source0",c0.length===2&&c0.every(r=>r.E===0&&r.V===9));
 function image(q){const carry=[0];for(const x of q)carry.push(Math.floor((x+carry[carry.length-1])/10));const digits=q.map((x,i)=>(x+carry[i])%10);if(carry[q.length])digits.push(carry[q.length]);return{carry,q:digits.map((x,i)=>x+digits[digits.length-1-i])};}
 function admissible(q){return q.length>0&&q[0]>0&&q.every((x,i)=>x>=0&&x<=18&&x===q[q.length-1-i]&&(i!==q.length-1-i||x%2===0));}
 let q=I.local_example.oldest;const chain=[q],carries=[];for(let i=0;i<4;i++){const r=image(q);carries.push(r.carry);q=r.q;chain.push(q);}
 check("complete surviving width12 local example",chain.every(admissible)&&eq(chain.map(q=>q.length),[11,12,12,12,12]));
 check("same example all five exact heads",eq(chain.map(q=>q.slice(0,4)),[[10,4,4,9],[1,5,8,13],[2,10,17,6],[5,1,15,14],[10,3,11,9]]));
 check("local low-bit a0/c0 holds",chain[0][1]===4&&chain[0][3]===9&&carries[0][4]===0);
 check("no local occurrence assertion",I.local_example.qualification.includes("no actual orbit-occurrence"));
 check("no whole51514 exclusion asserted",I.argument.includes("seven")&&I.argument.includes("No")&&I.argument.includes("SOURCE_ONLY_UNCOMPILED"));
 check("repository argument English",!(/[\u3400-\u9fff]/.test(I.argument)));
 check("zero native/object/replay",I.native_actions===0&&I.accepted_proof_replays===0&&I.object_acquisitions===0&&I.restoration_actions===0);
 const failures=checks.filter(x=>!x.ok);
 return {schema:"p196-51514-low-bit-author-checks-v1",status:failures.length?"AUTHOR_STATIC_CHECK_FAILURE":"AUTHOR_STATIC_CHECKS_PASS_NATIVE_PENDING",counts:{checks:checks.length,passed:checks.length-failures.length,failed:failures.length},checks,failures,scalar_profiles:scalar,bit_profiles:{original:profiles,selected,low},local_example:{chain,carries,qualification:I.local_example.qualification},limitations:["Author checks only; no independent review or Lean compilation.","No native, accepted proof replay, binary object acquisition or restoration.","Local equation consistency does not establish an actual orbit occurrence."]};
}
