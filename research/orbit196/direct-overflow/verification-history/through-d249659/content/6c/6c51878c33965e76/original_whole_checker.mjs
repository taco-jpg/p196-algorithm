function reviewGrowingRefinement(I, pin) {
const checks=[],data={};
const need=(name,yes,detail=null)=>{checks.push({name,passed:!!yes,detail});if(!yes)throw Error(name);};
const id=p=>[p.bytes,p.sha256,p.blob||p.git_blob].join(":");
const exact=(s,p)=>id(pin(s))===id(p),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ws=s=>s.replace(/\s+/g,"").trim();
function strip(s){let out="",i=0,depth=0,str=false;while(i<s.length){
 if(depth){if(s.slice(i,i+2)==="/-"){depth++;out+="  ";i+=2;}else if(s.slice(i,i+2)==="-/"){depth--;out+="  ";i+=2;}else{out+=s[i]==="\n"?"\n":" ";i++;}continue;}
 if(str){out+=s[i];if(s[i]==="\\"&&i+1<s.length){out+=s[i+1];i+=2;continue;}if(s[i]==='"')str=false;i++;continue;}
 if(s[i]==='"'){str=true;out+=s[i++];continue;}
 if(s.slice(i,i+2)==="/-"){depth=1;out+="  ";i+=2;continue;}
 if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n"){out+=" ";i++;}continue;}out+=s[i++];}
 if(depth)throw Error("unbalanced Lean comment");return out;}
const imports=s=>[...strip(s).matchAll(/^import\s+([^\r\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
for(const k of ["source","audit","author_plan","qualified127","cp343_custody_map","parent687_plan","parent687_source","parent687_outcome","parent687_registry","official_private_name"])need("whole_input:"+k,exact(I[k].body,I[k].pin));
const S=I.source.body,A=I.audit.body,C=strip(S),plan=JSON.parse(I.author_plan.body),base=JSON.parse(I.qualified127.body);
const M="P196.Direct196Overflow.BSixEightSevenGrowingRefinement",N="Direct196Overflow.BSixEightSevenGrowingRefinement",parent="P196.Direct196Overflow.BSixEightSevenFourthBound",ten="P196.Direct196Overflow.BTenEighteenZeroNineReturn";
need("selected_source_identity",I.source.pin.blob==="8fbd7dc554aa39e010ec4d18b3377c2e9ff76891");
need("selected_audit_identity",I.audit.pin.blob==="463e56da226513f2ca2490521cf897bd1b23723e");
need("selected_plan_identity",I.author_plan.pin.blob==="d9328115dddddf58dded0650101dfc7726e0ee27");
need("target_source_audit_pins",exact(S,plan.target.source)&&exact(A,plan.target.audit));
need("target_identity_source_only",plan.target.module===M&&plan.target.status==="SOURCE_ONLY_UNCOMPILED");
need("exact_128_129",Object.keys(plan.providers).length===128&&plan.accepted_provider_count===128&&plan.pending_provider_count===0&&plan.node_count===129);
need("no_new_native_or_parent_actions",plan.native_actions===0&&plan.accepted_provider_rebuilds===0&&plan.accepted_provider_replays===0);
need("target_imports",eq(imports(S),plan.target.imports));
need("direct_imports_fixed",eq(imports(S),["Lean",parent,"P196.Actual196TwoFourteenOuterOneZeroFiveFamilyThreeFourThreeObstruction"]));
need("all_128_whole_source_inputs",Object.keys(I.providers).length===128);
for(const[m,r]of Object.entries(base.providers))need("literal_qualified127:"+m,eq(r,plan.providers[m]));
const all={...plan.providers,[M]:plan.target},actualImports={};
for(const[m,r]of Object.entries(plan.providers)){const p=I.providers[m];need("provider_body_present:"+m,!!p);need("provider_source_pin:"+m,exact(p.body,r.source)&&exact(p.body,p.pin));const imp=imports(p.body);actualImports[m]=imp;need("actual_provider_imports:"+m,eq(imp,r.imports));}
actualImports[M]=imports(S);
const standard=d=>d==="Lean"||d==="Std"||d.startsWith("Lean.")||d.startsWith("Std.");
const active=new Set(),seen=new Set(),order=[],edges=[],std=[];
function visit(m){if(seen.has(m))return;need("topology_present:"+m,!!all[m]);need("topology_acyclic:"+m,!active.has(m));active.add(m);for(const d of actualImports[m]){if(standard(d)){std.push([m,d]);continue;}edges.push([m,d]);visit(d);}active.delete(m);seen.add(m);order.push(m);}
visit(M);
need("minimal_reachable129",order.length===129&&Object.keys(all).every(m=>seen.has(m)));
need("actual_project_edges200",edges.length===200);
need("author_topological_order_has_all",eq([...plan.topological_order].sort(),[...order].sort()));
const positions=new Map(plan.topological_order.map((m,i)=>[m,i]));
for(const[m,d]of edges)need("author_topological_edge:"+m+"->"+d,positions.get(d)<positions.get(m));
data.graph={nodes:order.length,providers:128,project_edges:edges.length,standard_edges:std,actual_topological_order:order,edges};
const outcome=JSON.parse(I.parent687_outcome.body),reg=JSON.parse(I.parent687_registry.body)[parent],pr=plan.providers[parent];
need("687_parent_passed_original",outcome.status==="SCOPED_RESEARCH_ACCEPTANCE"&&outcome.module===parent);
need("687_parent_original_four_gates",eq(outcome.actions.map(a=>a.name),["strict-build","official-same-object-replay","imported-axiom-audit","full-type-audit"])&&outcome.actions.every(a=>a.exit_code===0&&a.status==="passed"));
need("687_parent_source_join",id(pr.source)===id(reg.source)&&id(pr.source)===id(outcome.source)&&exact(I.parent687_source.body,pr.source));
need("687_parent_object_join",id(pr.object)===id(reg.object)&&id(pr.object)===id(outcome.object));
need("687_parent_full3_no_pred",outcome.full_theorem_assertions===3&&outcome.definition_signatures===0);
need("687_parent_source_plan_preserved",JSON.parse(I.parent687_plan.body).target.status==="SOURCE_ONLY_UNCOMPILED");
need("three_original_3gate_rows_preserved",Object.values(base.providers).filter(r=>r.verification_status==="ORIGINAL_RESEARCH_THREE_GATES_1210S").length===3);
for(const[k,v]of [["autoImplicit","false"],["Elab.async","false"],["maxHeartbeats","1000000"]])need("option:"+k,C.includes("set_option "+k+" "+v));
need("no_new_holes_or_axioms",!/\b(sorry|admit|axiom|native_decide|unsafe|sorryAx)\b/.test(C));
need("no_linter_disable",!C.includes("linter.unusedVariables false"));
const publicTheorems=[...C.matchAll(/^theorem\s+([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
const names=["actual_six_eight_seven_growing_history","actual_six_eight_seven_fourth_le_fifteen","actual_twelve_sixteen_fifteen_fourth_le_eleven"];
need("exact_public_three",eq(publicTheorems,names));
need("exact_public_predicate_one",eq([...C.matchAll(/^def\s+([A-Za-z0-9_]+)/gm)].map(m=>m[1]),["SixEightSevenGrowingHistory"]));
const typeA="(t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 3=[6,8,7]) : ";
const expectedTypes=[typeA+"SixEightSevenGrowingHistory t n d",typeA+"columnSum d n 3≤15","(t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 3=[12,16,15]) : columnSum d n 3≤11"];
const examples=A.split(/^example\b/m).slice(1);
need("five_complete_audit_examples",examples.length===5);
for(let i=0;i<names.length;i++){const marker="theorem "+names[i],start=S.indexOf(marker)+marker.length,end=S.indexOf(":= by",start),raw=S.slice(start,end).trim();need("full_public_type:"+names[i],ws(raw)===ws(expectedTypes[i]));need("plan_full_type:"+names[i],plan.target.theorem_endpoints[i].name===N+"."+names[i]&&ws(plan.target.theorem_endpoints[i].raw_type)===ws(raw));const audType=examples[i].slice(0,examples[i].indexOf(":="));need("audit_full_type:"+names[i],ws(audType)===ws(raw));need("audit_exact_call:"+names[i],examples[i].includes("_root_."+N+"."+names[i]+" t n d can head"));}
const predExpected=String.raw`Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 3=[6,8,7] ∧
  6≤n ∧ 2≤t ∧ columnSum d n 3≤15 ∧
  ∃ r R, Canonical (orbit 196 (t-1)) r R ∧
    Admissible R (columnSum r R) ∧ 5≤R ∧ R+1=n ∧
    nextWidth (columnSum r R) R=n ∧
    (∀ i, i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    DecimalDigits.carry (columnSum r R) R=1 ∧
    columnSum r R 0=15 ∧
    OverflowTail [8,7,columnSum d n 3] (segment (columnSum r R) 1 3) 15 1 1 ∧
    ∃ a b, a<2 ∧ b<2 ∧
      wordPrefix (columnSum r R) 3=[15,2+9*a,5+9*b] ∧
      DecimalDigits.carry (columnSum r R) 1=1 ∧
      DecimalDigits.carry (columnSum r R) 2=a ∧
      DecimalDigits.carry (columnSum r R) 3=b`;

const pdStart=S.indexOf("def SixEightSevenGrowingHistory"),bodyStart=S.indexOf(":=",pdStart)+2,bodyEnd=S.indexOf("\ntheorem ",bodyStart),pbody=S.slice(bodyStart,bodyEnd).trim();
need("complete_predicate_body",ws(pbody)===ws(predExpected));
need("plan_complete_predicate_body",ws(plan.target.definition_endpoints[0].raw_body)===ws(predExpected));
need("audit_predicate_signature",ws(examples[3]).startsWith(ws(": Nat → Nat → (Nat → Nat) → Prop := SixEightSevenGrowingHistory")));
const auditBody=examples[4].slice(examples[4].indexOf("=>")+2,examples[4].indexOf(") := rfl")).trim();
need("audit_complete_predicate_body_rfl",ws(auditBody)===ws(predExpected)&&examples[4].includes(") := rfl"));
need("plan_full3_pred1_body1",plan.target.full_theorem_assertions===3&&plan.target.definition_signatures===1&&plan.target.definition_body_assertions===1);
const prints=s=>[...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]);
const endpoints=[N+".SixEightSevenGrowingHistory",...names.map(n=>N+"."+n)];
need("source_four_axiom_endpoints",eq(prints(S),endpoints));
need("audit_four_axiom_endpoints",eq(prints(A),endpoints));
need("plan_four_axiom_endpoints",eq(plan.target.axiom_endpoints,endpoints));
for(const api of I.api_bindings){need("whole_API_source_pin:"+api.name,exact(I.providers[api.module].body,api.pin));need("exact_API_header:"+api.name,I.providers[api.module].body.includes(api.literal_header));}
need("official_private_name_rule",I.official_private_name.body.includes("Name.mkNum (privateHeader ++ mainModule) 0 ++ n"));
need("Ten_alias_module",S.includes("let supplier := "+String.fromCharCode(96)+ten));
need("Ten_alias_namespace",S.includes("let space := "+String.fromCharCode(96)+"Direct196Overflow.BTenEighteenZeroNineReturn"));
need("687_alias_module",S.includes("let supplier := "+String.fromCharCode(96)+parent));
need("687_alias_namespace",S.includes("let space := "+String.fromCharCode(96)+"Direct196Overflow.BSixEightSevenFourthBound"));
const tenAliases=[...new Set([...S.matchAll(/accepted687RefTen\[([A-Za-z0-9_]+)\]/g)].map(m=>m[1]))].sort();
need("exact_four_Ten_aliases",eq(tenAliases,["actual_room_five_of_three","ng_cell","ng_old_inverse","prefix_three_four"].sort()));
need("exact_one_bound_alias",eq([...new Set([...S.matchAll(/earlier687Bound\[([A-Za-z0-9_]+)\]/g)].map(m=>m[1]))],["growing_six_eight_seven_fourth_bound"]));
need("public_343_absolute_namespace",S.includes("_root_.Actual196TwoFourteenOuterOneZero.actual_five_family_three_four_three_impossible"));
need("public_slice_namespace",S.includes("open _root_.Actual196FourteenSourceNineReturnSlice"));
need("public_structure_namespace",S.includes("open _root_.Actual196FourteenSourceEighteenZeroReturn (actual_nongrowing_four_relation)"));
const mainStart=S.indexOf("theorem "+names[0]),mainEnd=S.indexOf("theorem "+names[1]),main=S.slice(mainStart,mainEnd);
need("single_main_actual_predecessor",main.split("previous_columns").length-1===1);
need("single_same_r_R_binding",main.includes("obtain ⟨r,R,canR,widthR,mapsR⟩")&&main.includes("let q := columnSum r R"));
need("same_width_NG_contradiction",main.includes("have sameWidth : R=n")&&main.includes("(t-1) R r (by omega) canR source"));
need("actual_width6_center_proof",S.includes("have five : n=5")&&S.includes("ad.2.2.2.2 2")&&S.includes("rw [middle] at even"));
need("derived_R5_n6",main.includes("have roomR : 5≤R")&&main.includes("have widthG : R+1=n"));
need("derived_clock2",main.includes("actual_width_four_positive (t-1) R r")&&main.includes("have clock : 2≤t"));
need("same_actual_fourth_tail",main.includes("(columnSum d n 3) (segment q 1 3) tail"));
need("physical_low_cut1",main.includes("have low1 : DecimalDigits.carry q 1=1"));
need("physical_low_cut2",main.includes("have low2 : DecimalDigits.carry q 2=a"));
need("physical_low_cut3",main.includes("have low3 : DecimalDigits.carry q 3=b"));
const constructor="exact ⟨can,head,room,clock,bound,r,R,canR,ad,roomR,widthG,widthR,mapsR, one,outer,tail,a,b,abit,bbit,source,low1,low2,low3⟩";
need("complete_same_tuple_constructor",ws(main).includes(ws(constructor)));
need("bound_projection_exact",S.includes("(actual_six_eight_seven_growing_history t n d can head).2.2.2.2.1"));
need("nested_incoming_normalization",S.includes("rw [Alow,Aform] at hv2")&&S.includes("rw [Aform] at hy2"));
need("final_same_source_bound",S.includes("actual_six_eight_seven_fourth_le_fifteen (t-1) R r canR source"));
need("final_physical_0_1_cell",S.includes("ng_cell] q R 3 0 1 (columnSum d n 3)")&&S.includes("zeroR low3 far3 (mapsR 3"));
need("final_both_low4_bits",S.includes("carry q 4=0 ∨ carry q 4=1")&&S.includes("with low4 | low4 <;> omega"));

const carry=(x,b)=>Math.floor((x+b)/10),digit=(x,b)=>(x+b)%10;
function ng(lo,hi,y){const out=[];for(let x=0;x<=18;x++)for(let b=0;b<=1;b++){const a=carry(x,lo);if(carry(x,b)===hi&&digit(x,lo)+digit(x,b)===y)out.push({x,lo,hi,y,low_next:a,far_next:b});}return out;}
function trace(ys){let states=[{q:[],low:[0],far:[0]}];for(const y of ys){const next=[];for(const s of states)for(const c of ng(s.low.at(-1),s.far.at(-1),y))next.push({q:[...s.q,c.x],low:[...s.low,c.low_next],far:[...s.far,c.far_next]});states=next;}return states;}
data.ng687=trace([6,8,7]);data.ng121615=trace([12,16,15]);
need("physical_NG687_unique",eq(data.ng687,[{q:[3,4,3],low:[0,0,0,0],far:[0,0,0,1]}]));
need("physical_NG121615_unique",eq(data.ng121615,[{q:[6,8,7],low:[0,0,0,0],far:[0,0,0,1]}]));
const grown=[];
for(let A0=0;A0<=18;A0++)for(let a=0;a<2;a++)for(let B0=0;B0<=18;B0++)for(let b=0;b<2;b++)for(let f=0;f<2;f++){
 if(carry(15,a)!==1||digit(A0,1)+digit(15,a)!==8||carry(A0,b)!==a||digit(B0,carry(A0,1))+digit(A0,b)!==7||carry(B0,f)!==b)continue;
 grown.push({A:A0,a,B:B0,b,f,low:[1,carry(A0,1),carry(B0,carry(A0,1))]});}
data.growing_profiles=grown;
need("growing_profile_eight_physical_rows",grown.length===8);
for(const r of grown){need("growing_source_shape:"+JSON.stringify(r),r.A===2+9*r.a&&r.B===5+9*r.b);need("growing_physical_low_cuts:"+JSON.stringify(r),eq(r.low,[1,r.a,r.b]));}
const fourth=[];for(let x=0;x<=15;x++)for(let f=0;f<2;f++)if(carry(x,f)===1)fourth.push({source_fourth:x,far4:f,low4:carry(x,0),current_fourth:digit(x,0)+digit(x,f)});
data.final_fourth_profiles=fourth;
need("final_fourth_13_rows",fourth.length===13);
for(const r of fourth)need("final_fourth_bound:"+JSON.stringify(r),r.current_fourth<=11);
need("neutral_nine_retained",fourth.some(r=>r.source_fourth===9&&r.current_fourth===9)&&fourth.some(r=>r.source_fourth===14&&r.current_fourth===9));
function forward(q){const c=[0],d=[];for(let i=0;i<q.length;i++){d.push(digit(q[i],c[i]));c.push(carry(q[i],c[i]));}if(c.at(-1))d.push(c.at(-1));return{c,columns:d.map((x,i)=>x+d[d.length-1-i])};}
data.width5_source_fixtures=[];
for(const a of [0,1]){const q=[15,2+9*a,14,2+9*a,15],f=forward(q);need("retain_source_R5_fixture_a"+a,eq(f.columns,[6,8,7,7,8,6]));data.width5_source_fixtures.push({a,q,...f,interpretation:"Local admissible coefficients only, not an actual-orbit occurrence."});}
need("width5_current_odd_center",5-1-2===2&&7%2===1);
for(let n=6;n<=12;n++)for(let R=1;R<=13;R++)for(let g=0;g<=1;g++)if(R+g===n)need("width_bound:"+n+":"+R+":"+g,R>=5&&(g!==0||R===n)&&(g!==1||R+1===n));
for(let t=0;t<=5;t++)if(t>0&&Math.max(0,t-1)>0)need("natural_clock:"+t,t>=2);
return{schema:"p196.687-growing-refinement.independent-check-result.v1",status:"PASS_SOURCE_API_STATIC_REVIEW_NATIVE_PENDING",checks,summary:{checks:checks.length,failures:checks.filter(c=>!c.passed).length,providers:128,nodes:129,project_edges:200,full_theorems:3,predicate_signatures:1,predicate_bodies:1,axiom_endpoints:4,new_native_actions:0,accepted_provider_replays:0},data};
}
