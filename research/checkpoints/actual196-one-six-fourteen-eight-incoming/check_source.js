function checkNewCells(){
 const third=[],fourth=[],wrapFourth=[],defects=[];
 for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){
  if(b!==Math.floor((x+c)/10)||14!==(x+a)%10+(5+9*a+b)%10)continue;
  third.push({x,a,b,c});
  if(!((x===9&&a===0&&b===0&&c===0)||(x===18&&b===1)))defects.push({group:"third",x,a,b,c});
 }
 for(let x=0;x<=18;x++)for(let c=0;c<=1;c++)for(let t=0;t<=1;t++){
  if(c!==Math.floor((x+t)/10)||8!==(x+1)%10+(18+c)%10)continue;
  fourth.push({x,c,t});
  if(!(x===9&&c===0&&t===0))defects.push({group:"fourth",x,c,t});
 }
 for(let x=0;x<=18;x++)for(let t=0;t<=1;t++){
  if(Math.floor((x+t)/10)!==0||8!==(x+0)%10+(9+0)%10)continue;
  wrapFourth.push({x,t});defects.push({group:"wrapped-third-survives",x,t});
 }
 return {scope:"new bounded scalar implications only; no graph or actual-orbit execution",third,fourth,wrapFourth,defects,retained_second_bits:[0,1],lean_execution:false,native_acceptance:false};
}
function checkOneSixFourteenEight(I,H){
 const rows=[],add=(name,pass)=>rows.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),S=I.source,A=I.audit,P=JSON.parse(I.api_file);
 const ds=s=>{const ms=[...s.matchAll(/^(private )?(def|theorem) ([A-Za-z0-9_]+)/gm)];return ms.map((m,i)=>{const e=i+1<ms.length?ms[i+1].index:s.indexOf("\nend ",m.index);return{name:m[3],private:!!m[1],full:s.slice(m.index,e<0?s.length:e).replace(/\n\/--[\s\S]*?-\/\s*$/,"").trimEnd()+"\n"};});};
 const D=ds(S),pub=D.filter(x=>!x.private),fq=I.module+"."+I.name,r=pub[0].full.slice(("theorem "+I.name).length,pub[0].full.indexOf(":=")),b=pub[0].full.slice(pub[0].full.indexOf(":= by"));
 const find=n=>D.find(x=>x.name===n).full;
 add("one complete public endpoint",pub.length===1&&pub[0].name===I.name);
 add("standard full source API schema",P.schema==="p196-full-source-api-bindings-v1");
 add("fourteen complete declarations",D.length===14&&D.filter(x=>x.private).length===13);
 add("source complete byte/hash pin",eq(H(S),I.source_pin));
 add("audit complete byte/hash pin",eq(H(A),I.audit_pin));
 add("API source pin",P.source.bytes===H(S).bytes&&P.source.git_blob===H(S).git_blob&&P.source.sha256===H(S).sha256);
 add("API audit pin",P.audit.bytes===H(A).bytes&&P.audit.git_blob===H(A).git_blob&&P.audit.sha256===H(A).sha256);
 const am=[...A.matchAll(/example([\s\S]*?):= by/g)];
 add("complete source/imported type equality",am.length===1&&r===am[0][1]&&r===I.raw_type);
 for(const key of ["raw_public_types","raw_expanded_types"])add(key+" complete",Object.keys(P[key]).length===1&&P[key][fq]===r);
 for(const key of ["full_public_types","full_expanded_types"])add(key+" complete",Object.keys(P[key]).length===1&&P[key][fq]===r.trim());
 add("nine callers in exact order",eq(I.callers,["k","W","d","hcanon","hW","h0","h1","h2","h3"])&&eq(P.argument_order[fq],I.callers)&&P.explicit_argument_counts[fq]===9);
 add("full callable audit",A.includes("exact "+fq+"\n    "+I.callers.join(" ")));
 add("full endpoint inventories",P.full_type_count===1&&P.full_endpoint_count===1&&P.explicit_imported_types===1);
 add("exact two accepted imports",eq(S.split("\n").filter(x=>x.startsWith("import ")),I.dependencies.direct_imports.map(x=>"import "+x.module)));
 add("strict implicit setting",S.includes("set_option autoImplicit false")&&A.includes("set_option autoImplicit false"));
 add("no proof bypass",!(/\b(sorry|admit|axiom|native_decide|implemented_by|unsafe)\b/.test(S+"\n"+A)));
 add("full axiom requests",S.includes("#print axioms "+fq)&&A.includes("#print axioms "+fq));
 for(const [key,source] of [["literal_utility_donor",I.utility_source],["literal_scalar_donor",I.scalar_source]]){
  const donor=I.dependencies[key],DD=ds(source);
  add(key+" source pin",donor.git_blob===H(source).git_blob&&donor.sha256===H(source).sha256&&donor.bytes===H(source).bytes);
  for(const n of donor.names)add("literal donor "+n,find(n)===DD.find(x=>x.name===n).full);
 }
 add("ten copied declarations without new credit",I.dependencies.literal_utility_donor.count+I.dependencies.literal_scalar_donor.count===10&&!I.dependencies.literal_utility_donor.new_credit&&!I.dependencies.literal_scalar_donor.new_credit);
 for(const [label,txt,src] of [["utility",I.utility_genuine,I.utility_source],["scalar",I.scalar_genuine,I.scalar_source]]){
  const g=JSON.parse(txt);
  add(label+" genuine source binding",g.schema==="p196-independent-source-api-review-v1"&&g.status==="SOURCE_API_PASS_NATIVE_PENDING"&&g.source.git_blob===H(src).git_blob&&g.checks_failed===0);
  add(label+" native status stays pending",g.native_acceptance===false);
 }
 const w=find("one_six_fourteen_eight_width_six"),t=find("one_six_fourteen_third_cases"),f=find("one_six_fourteen_eight_fourth_scalar");
 add("width-five reflection uses SAME array",w.includes("ha.2.2.2.1 1")&&w.includes("W-1-1 = 3")&&w.includes("rw [hind,h1,h3] at hsym"));
 add("third-nine wrap is explicit",t.includes("(x = 9 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨")&&t.includes("(x = 18 ∧ b = 1)"));
 add("third scalar retains exact high quotient",t.includes("b = (x+c)/10")&&t.includes("14 = (x+a)%10+(5+9*a+b)%10"));
 add("third scalar explicitly splits both earlier carry bits",t.includes("rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl"));
 add("fourth scalar retains reflected next bit",f.includes("c = (x+t)/10")&&f.includes("8 = (x+1)%10+(18+c)%10"));
 add("fourth scalar returns all three forced values",f.includes("x = 9 ∧ c = 0 ∧ t = 0"));
 add("actual width boundary precedes predecessor",b.indexOf("have hW6")<b.indexOf("actual_predecessor k W d"));
 add("SAME canonical predecessor selected once",(b.match(/actual_predecessor k W d/g)||[]).length===1);
 add("four output joins use SAME predecessor",[0,1,2,3].every(i=>b.includes("(hjoin "+i+" (by omega)).trans h"+i)));
 add("nongrowing branch excluded by actual outer-one output",b.includes("DecimalPrefixObstruction.no_overflow_outer_ge_two")&&b.includes("have hg : carry (columnSum p L) L = 1"));
 add("exact growing width restored",b.includes("have hplus : L+1 = W")&&b.includes("have hLW : L = W-1")&&b.includes("subst L"));
 add("strict actual clock retained",r.includes("0 < k ∧ (k-1) < k")&&r.includes("Canonical (orbit 196 (k-1)) p (W-1)"));
 add("full output map and width retained",r.includes("nextWidth (columnSum p (W-1)) (W-1) = W")&&r.includes("(∀ i : Nat, i < W →")&&r.includes("nextColumns (columnSum p (W-1)) (W-1) i = columnSum d W i)"));
 add("third-nine rejection consumes SAME fourth-eight equation",b.includes("rcases hthird with ⟨hx9,ha0,hb0,hc0⟩ | hreg")&&b.includes("have hbad := he3")&&b.includes("rw [ho3,hx9,hl3zero,hc0] at hbad"));
 add("regular third result retains reflected b-one",b.includes("have hregular : q 2 = 18 ∧ b = 1")&&b.includes("obtain ⟨hp2,hb1⟩"));
 add("final fourth equation uses same actual carry c and t",b.includes("change c = (q 3+t)/10 at hback3")&&b.includes("(q 3) c t hx3 hcb htb hback3 he3"));
 add("both surviving second-carry choices remain",r.includes("∃ a : Nat,\n        a ≤ 1 ∧")&&!r.includes("a = 0")&&!r.includes("a = 1"));
 add("complete predecessor exterior retained",r.includes("[10,5+9*a,18,9]"));
 add("complete low carry vector retained",r.includes("[0,1,a,1,1]"));
 add("complete reflected carry vector retained",r.includes("[1,a,1,0,0]"));
 add("entire canonical tuple returned",b.includes("refine ⟨hW6,hk,by omega,p,a,hab,hcanP,ha,hg,hnext,hjoin,?_,?_,?_⟩"));
 const E=checkNewCells();
 add("all new bounded scalar evidence reproduced",eq(E,I.scalar_evidence));
 add("five third states retained before fourth restriction",E.third.length===5&&E.third.some(x=>x.x===9));
 add("unique fourth scalar with reflected zero-zero",eq(E.fourth,[{x:9,c:0,t:0}]));
 add("wrapped third has no fourth-eight continuation",E.wrapFourth.length===0&&E.defects.length===0);
 add("six complete ordinary dependency leaf bindings",I.dependency_bindings.length===6&&I.dependency_bindings.every(x=>x.entry.type==="blob"&&x.entry.sha&&x.route.length));
 add("no native or independent acceptance claim",!I.native_acceptance&&!I.lean_execution&&!I.independent_review&&!P.native_acceptance);
 add("no occurrence or global terminal claim",!I.uniform_exclusion&&!I.orbit_occurrence_claim&&!I.full_terminal_exclusion&&!I.actual_original_branch_attachment&&!I.new_graph_census);
 return {schema:"p196-author-source-checks-v1",checks_passed:rows.filter(x=>x.pass).length,checks_failed:rows.filter(x=>!x.pass).length,checks:rows,native_acceptance:false,lean_execution:false,independent_review:false,new_graph_census:false};
}
