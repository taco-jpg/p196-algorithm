
"use strict";
const H=new Function(I.hash_helper)(),rows=[],check=(id,ok,detail)=>rows.push({id,status:ok?"PASS":"FAIL",...(detail===undefined?{}:{detail})});
const stable=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(stable).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}";
const eq=(a,b)=>stable(a)===stable(b),F=I.files,J=k=>JSON.parse(F[k].body);
for(const [k,v] of Object.entries(F))check("input."+k,eq(H.pin(v.body),v.pin));
for(const [k,v] of Object.entries(I.refs))check("reference."+k,eq(H.pin(v.body),v.pin));
const S=F.source.body,P=J("plan"),OP=J("old_parent_plan"),PP=J("parent_plan"),C=J("contracts");
const MOD="P196.Direct196Overflow.BFiveFourteenTenFiveFourSixth",DEP="P196.Direct196Overflow.BFiveNineTenFifteenFourSixth";
const names=["actual_two_seventeen_four_twelve_eleven_impossible","actual_five_fourteen_ten_five_four_sixth_le_ten"],NS=MOD.slice(5);
const headers=Array.from(S.matchAll(/^theorem (\w+)([\s\S]*?) := by/gm),m=>({name:m[1],type:m[2]}));
check("two_public_exact_names",eq(headers.map(x=>x.name),names));
check("whole_contract_headers",eq(C.headers.map(r=>r.name),names.map(n=>NS+"."+n))&&C.headers.every((r,i)=>r.header==="theorem "+headers[i].name+headers[i].type));
const examples=Array.from(F.full.body.matchAll(/^example([\s\S]*?) :=/gm),m=>m[1]);
const norm=s=>s.replace(/\s+/g,"");
check("full_two_literal_types",examples.length===2&&examples.every((s,i)=>norm(s)===norm(headers[i].type)));
check("full_exact_calls",names.every(n=>F.full.body.includes(NS+"."+n+"\n    t n d room can head")));
const prints=names.map(n=>"#print axioms "+NS+"."+n);
check("full_prints",eq(F.full.body.split("\n").filter(s=>s.startsWith("#")),prints));
check("imported_prints",eq(F.imported.body.split("\n").filter(s=>s.startsWith("#")),prints));
check("source_has_no_queries",!/^\s*#/m.test(S));
check("no_axiom_sorry_unsafe",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(S));
check("strict_source_options",S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false"));
check("only_two_original_premise_headers",headers.every(x=>x.type.includes("(room : 6≤n)")&&x.type.includes("(can : Canonical (orbit 196 t) d n)")&&x.type.includes("(head : wordPrefix (columnSum d n) 5=")&&!/\b(?:clock|late|one|zero|low|far)\s*:/.test(x.type)));
check("main_bound_not_false",headers[1].type.trim().endsWith("columnSum d n 5≤10"));
check("all124_literal_provider_rows",eq(P.providers,OP.providers)&&Object.keys(P.providers).length===124);
for(const [m,r] of Object.entries(P.providers))check("literal_provider."+m,eq(r,OP.providers[m]));
check("one_literal_pending_supplier",eq(Object.keys(P.pending_providers),[DEP])&&eq(P.pending_providers[DEP],PP.targets[0]));
check("minimal_counts",P.accepted_provider_count===124&&P.pending_provider_count===1&&P.target_count===1&&P.node_count===126&&P.project_import_edges===194);
const G={...PP.graph,[MOD]:[DEP]};check("minimal_graph",eq(P.graph,G)&&eq(P.topological_order,[...PP.topological_order,MOD])&&eq(P.standard_roots,PP.standard_roots));
check("project_edge_count",Object.values(G).reduce((n,ds)=>n+ds.filter(d=>Object.hasOwn(G,d)).length,0)===194);
const t=P.targets[0];
check("target_allpins",t.module===MOD&&eq(t.source,F.source.pin)&&eq(t.audit,F.full.pin)&&eq(t.imported_audit,F.imported.pin)&&t.object===null&&t.status==="SOURCE_ONLY_UNCOMPILED");
check("target_headers",eq(t.theorem_endpoints,names.map(n=>NS+"."+n))&&t.full_theorem_count===2&&t.predicate_bodies===0&&t.definition_endpoints.length===0);
check("target_imports",eq(S.match(/^import .+$/gm),["import Lean","import "+DEP])&&eq(t.imports,["Lean",DEP]));
const R=J("preentry_repair");
check("two_exact_normalizations",F.original_source.body.split(R.replacement.before).length-1===2&&F.original_source.body.split(R.replacement.before).join(R.replacement.after)===S);
check("normalization_inverse",S.split(R.replacement.after).join(R.replacement.before)===F.original_source.body);
check("all_public_headers_unchanged",eq(headers,Array.from(F.original_source.body.matchAll(/^theorem (\w+)([\s\S]*?) := by/gm),m=>({name:m[1],type:m[2]}))));
check("preentry_not_native_failure",R.status==="PREENTRY_SOURCE_NORMALIZATION_NO_NATIVE_FAILURE"&&P.pending_supplier_review.selected_successor_distinct_peer==="PENDING");
check("existing_supplier_calls",["previous_context","growing_first","following_upper","ng_step"].every(n=>F.parent_source.body.includes("private theorem "+n)&&S.includes("reuse514105["+n+"]")));
const tick=String.fromCharCode(96);
check("private_name_modules_exact",S.includes(tick+DEP)&&S.includes(tick+"Direct196Overflow.BFiveNineTenFifteenFourSixth")&&S.includes(tick+"P196.Direct196Overflow.BTenEighteenZeroNineReturn"));
check("interior_signature",I.refs.Slice03.body.includes("theorem growing_actual_interior_balance")&&I.refs.Slice03.body.includes("(hB : 1 ≤ B) (hB8 : B ≤ 8) (hp : p < 2)"));
check("equal_signature",I.refs.Slice05.body.includes("theorem growing_actual_equal_balance")&&I.refs.Slice05.body.includes("DecimalDigits.carry q (K-i) ≤ p"));
check("head_one_actual_signature",I.refs.HeadOne.body.includes("theorem actual_head_one_growing_predecessor")&&I.refs.HeadOne.body.includes("(ht : 0 < t) (hL : 2 ≤ L)"));
check("folded_transition_signature",I.refs.Foundation.body.includes("theorem folded_carry_transition")&&I.refs.Foundation.body.includes("carry q (L - i) = (q i + carry q (L - 1 - i)) / 10"));
check("current_width6_corner",S.includes("currentAd.2.2.2.1 1")&&S.includes("show n-1-1=4 by omega")&&S.includes("have room7 : 7≤n"));
check("same_actual_context",S.includes("reuse514105[previous_context] t n d")&&S.includes("(t-1) n e room canE source")&&S.includes("have out5 : nextColumns q K 5=columnSum d n 5 := maps 5"));
check("following_base0_twice",(S.match(/reuse514105\[following_upper\] q K [45] 0/g)||[]).length===2);
const fixed=[[0,0,0,2,1,0],[1,0,0,17,8,1],[2,0,1,4,12,0],[3,1,0,12,5,1],[4,0,1,11,15,1],[0,0,0,5,2,1],[1,0,1,14,17,0],[2,1,0,10,4,1],[3,0,1,5,12,1],[4,1,1,4,11,1]];
const applied=Array.from(S.matchAll(/reuse514105\[ng_step\] q n (\d+) (\d+) (\d+) (\d+) ad/g),m=>m.slice(1).map(Number));
check("ten_exact_ng_call_tuples",eq(applied,fixed.map(r=>r.slice(0,4))));
for(let i=0;i<fixed.length;i++){
 const [index,lo,hi,v,w,z]=fixed[i],admitted=[];
 for(let x=0;x<=18;x++)for(let f=0;f<2;f++){
  const next=Math.floor((x+lo)/10);
  if(hi===Math.floor((x+f)/10)&&v+10*(next+hi)===2*x+lo+f)admitted.push({x,next,f});
 }
 check("new_ng_tuple."+i,eq(admitted,[{x:w,next:hi,f:z}])&&v!==9,{index,lo,hi,v,admitted});
}
const scalarRows=[];let examined=0;
for(let x=0;x<=18;x++)for(let z=0;z<2;z++)for(let r=0;r<2;r++){
 examined++;
 if(z!==Math.floor((x+r)/10)||14!==(x+1)%10+(14+z)%10)continue;
 scalarRows.push({x,z,r,low2:Math.floor((x+1)/10)});
}
check("new_scalar_complete76",examined===76&&eq(scalarRows,[{x:18,z:1,r:0,low2:1},{x:18,z:1,r:1,low2:1}]));
check("actual_reverse_quotient_present",S.includes("(folded_carry_transition q K 1")&&S.includes("show K-1-1=K-2 by omega")&&S.includes("reverse emitted"));
check("old_diagnostics_are_only_data",!S.includes("grows(")&&!S.includes("flats(")&&!S.includes("a1_subprefix"));
return {schema:"p196.retained169.b514105.author-checks.v1",status:rows.every(r=>r.status==="PASS")?"PASS":"FAIL",passed:rows.filter(r=>r.status==="PASS").length,failed:rows.filter(r=>r.status==="FAIL").length,rows,new_scalar:{domain_candidates:examined,actual_admitted:scalarRows},qualification:"Actual V8 source/API/metadata and new tiny scalar checks. Previously saved fixed profile diagnostics were not reexecuted. No Lean/native execution, no independent peer or global exclusion claim."};
