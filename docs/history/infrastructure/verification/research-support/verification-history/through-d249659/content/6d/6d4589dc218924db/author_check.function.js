return function check(B){
"use strict";
function clean(s){let out="",i=0,depth=0,quoted=false;while(i<s.length){
 if(depth){if(s.slice(i,i+2)==="/-"){depth++;out+="  ";i+=2;}else if(s.slice(i,i+2)==="-/"){depth--;out+="  ";i+=2;}else{out+=s[i]==="\n"?"\n":" ";i++;}continue;}
 if(!quoted&&s.slice(i,i+2)==="/-"){depth=1;out+="  ";i+=2;continue;}
 if(!quoted&&s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n"){out+=" ";i++;}continue;}
 if(s[i]==='"'&&(i===0||s[i-1]!=="\\"))quoted=!quoted;out+=s[i++];}if(depth)throw Error("Unclosed comment");return out;}
const norm=s=>clean(s).replace(/\s+/g,"");
const imports=s=>[...clean(s).matchAll(/^import[ \t]+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
const prints=s=>[...clean(s).matchAll(/^#print axioms[ \t]+([A-Za-z0-9_.']+)/gm)].map(m=>m[1]);
function declarations(s){
 const c=clean(s), cmds=[...c.matchAll(/^(?:(private|protected)[ \t]+)?(theorem|lemma|def|abbrev|structure|inductive|class|instance|namespace|section|end|macro|syntax|open|attribute|set_option|import|#print)\b([^\n]*)/gm)], stack=[],rows=[];
 for(let j=0;j<cmds.length;j++){const x=cmds[j],k=x[2],tail=x[3].trim();
 if(k==="namespace"){stack.push({kind:k,name:tail.split(/\s+/)[0]});continue;}
 if(k==="section"){stack.push({kind:k,name:tail.split(/\s+/)[0]||""});continue;}
 if(k==="end"){stack.pop();continue;}
 if(!["theorem","lemma","def","abbrev","structure","inductive","class","instance"].includes(k))continue;
 const name=tail.split(/[\s(:]/)[0];if(!name)continue;let end=j+1<cmds.length?cmds[j+1].index:s.length;
 const sep=c.indexOf(":=",x.index),headerEnd=sep>=0&&sep<end?sep:end;
 rows.push({name,kind:k,private:x[1]==="private",namespace:stack.filter(z=>z.kind==="namespace").map(z=>z.name).join("."),start:x.index,end,text:s.slice(x.index,end),header:c.slice(x.index,headerEnd),bodyStart:headerEnd+2});
 }return rows;
}
const examples=s=>{const t=clean(s),starts=[...t.matchAll(/^example\b/gm)].map(m=>m.index);return starts.map((start,i)=>{let e=i+1<starts.length?starts[i+1]:t.length;const h=t.indexOf("\n#print",start);if(h>=0&&h<e)e=h;const v=t.slice(start,e),sep=v.indexOf(":=");if(sep<0)throw Error("Missing example body");return{header:v.slice(7,sep),body:v.slice(sep+2).trim(),whole:v};});};



const H=new Function(B.hash_helper)(),checks=[],details={};
const add=(id,pass,evidence)=>checks.push({id,pass:!!pass,...(evidence===undefined?{}:{evidence})});
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pinOK=(s,p)=>{const q=H.pin(s);return["bytes","sha256","git_blob"].every(k=>p[k]===q[k]);};
const P=JSON.parse(B.plan),PP=JSON.parse(B.parent_plan),D=JSON.parse(B.companion),A=JSON.parse(B.api_inventory),F=JSON.parse(B.fields);
const target=P.targets[0],pending=Object.values(P.pending_providers)[0],m=target.module,ns=m.slice(5);
const allSources={...D.provider_sources,[pending.module]:B.parent_source,[m]:B.source};
for(const [key,pin]of Object.entries({source:"332563611212074d5fdc9751ef9cbd7e7d663b70",audit:"b662b631a203c762b28b91bb2236f43fc79a30ef",plan:"0d6901716ea2687b48301fdf91f5580a605d6bf6",hash_helper:"7d7b238906d71611d127b26f82e32e94647fed9b",companion:"80effdab3f974b48a25b2ebcb4b73bf6922b77de",parent_source:"25dfc298d2739d177638908b9dcd599709498be4",parent_audit:"4bd729a00b44fd86291117e272700621dd031c4d",parent_plan:"78b4868b534d3e0d0e0102ee7abad2ffd2760507",original_profiles:"e689f5cf453629a5a4d11edcc6474bae0bd4eb3d"}))add("identity."+key,H.pin(B[key]).git_blob===pin,H.pin(B[key]));
add("scope.counts",P.accepted_provider_count===124&&P.pending_provider_count===1&&P.target_count===1&&P.node_count===126&&P.project_import_edges===195);
add("scope.uncompiled",P.status==="SOURCE_ONLY_UNCOMPILED"&&P.native_actions===0&&P.accepted_proof_replays===0&&P.object_reads===0&&P.host_actions===0&&P.ref_actions===0);
add("scope.exact_literal_parent",pinOK(B.parent_plan,P.literal_parent_plan));
const providers=Object.keys(P.providers);
add("providers.exact_124_set",same(providers.slice().sort(),Object.keys(PP.providers).sort()));
for(const mod of providers){const row=P.providers[mod],s=D.provider_sources[mod];
 add("provider.whole_row."+mod,same(row,PP.providers[mod]));
 add("provider.exact_source."+mod,pinOK(s,row.source));
 add("provider.actual_imports."+mod,same(imports(s),row.imports)&&same(imports(s),P.graph[mod]));
 add("provider.inherited_object_metadata."+mod,!!row.object&&same(row.object,PP.providers[mod].object));}
add("pending.selected_original_row",same(pending.original_row,PP.targets[0])&&Object.keys(PP.targets[0]).filter(k=>k!=="status").every(k=>same(pending[k],PP.targets[0][k])));
add("pending.exact_selected_bytes",pinOK(B.parent_source,pending.source)&&pinOK(B.parent_audit,pending.audit)&&pinOK(B.parent_plan,pending.source_plan));
add("pending.no_acceptance",pending.status==="SOURCE_ONLY_UNCOMPILED"&&!pending.object&&!pending.accepted);
const known=new Set(Object.keys(P.graph)),edges=[],standard=new Set();
for(const mod of known){add("graph.complete_body."+mod,typeof allSources[mod]==="string"&&same(imports(allSources[mod]),P.graph[mod]));
 for(const dep of P.graph[mod])if(dep.startsWith("P196.")){edges.push([mod,dep]);add("graph.closed."+mod+"->"+dep,known.has(dep));}else standard.add(dep);}
add("graph.total_scope",known.size===126&&edges.length===195&&same([...standard].sort(),["Lean","Std"])&&same(P.standard_roots.slice().sort(),["Lean","Std"]));
const pos=Object.fromEntries(P.topological_order.map((x,i)=>[x,i])),reached=new Set();
function walk(x){if(reached.has(x))return;reached.add(x);for(const d of P.graph[x])if(known.has(d))walk(d);}walk(m);
add("graph.topology",new Set(P.topological_order).size===126&&same(P.topological_order.slice().sort(),[...known].sort())&&edges.every(([x,d])=>pos[d]<pos[x]));
add("graph.minimal_reachability",same([...reached].sort(),[...known].sort()));
add("target.exact_bytes",pinOK(B.source,target.source)&&pinOK(B.audit,target.audit));
add("target.exact_imports",same(imports(B.source),target.imports)&&same(imports(B.audit),[m]));
const ds=declarations(B.source),pubs=ds.filter(x=>!x.private),ex=examples(B.audit),th=pubs.find(x=>x.kind==="theorem"),df=pubs.find(x=>x.kind==="def");
add("target.public_scope",pubs.length===2&&pubs[0].name==="FiveTwelveTenTwelveNineEarlierAt"&&pubs[1].name==="actual_five_twelve_ten_twelve_nine_growing_history"&&target.full_theorem_count===1&&target.definition_count===1);
add("target.exact_endpoints",same(target.theorem_endpoints,[ns+"."+th.name])&&same(target.definition_endpoints,[ns+"."+df.name]));
const header=th.header.replace(/^theorem\s+\w+/,""),auditHeader=ex[0].header.replace(new RegExp("_root_\\."+ns.replace(/\./g,"\\.")+"\\.","g"),"");
add("audit.full_public_type",norm(header)===norm(auditHeader),{source:header.trim(),audit:ex[0].header.trim()});
add("audit.exact_application",norm(ex[0].body)===norm("_root_."+target.theorem_endpoints[0]+" t L d room can head"));
const body=clean(B.source).slice(df.bodyStart,th.start).trim(),eq=ex[1].header.indexOf("="),auditBody=ex[1].header.slice(eq+1).trim();
add("audit.full_predicate_signature",norm(df.header.replace(/^def\s+\w+/,""))===norm("(t L : Nat) (d : Nat → Nat) : Prop"));
add("audit.exact_predicate_application",norm(ex[1].header.slice(0,eq))===norm("(t L : Nat) (d : Nat → Nat) : _root_."+target.definition_endpoints[0]+" t L d"));
add("audit.literal_whole_predicate",auditBody.startsWith("(")&&auditBody.endsWith(")")&&norm(body)===norm(auditBody.slice(1,-1))&&ex[1].body==="rfl");
for(const [label,s]of [["source",B.source],["audit",B.audit]]){
 add("audit.queries."+label,same(prints(s),[...target.theorem_endpoints,...target.definition_endpoints]));
 add("source.options."+label,s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"));
 add("source.checked_terms."+label,!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra|extern|implemented_by)\b/.test(clean(s).replace(/^#print axioms.*$/gm,"")));}
details.public={type:header.trim(),predicate_body:H.pin(body),full_theorems:1,predicate_bodies:1};


const macroStart=B.source.indexOf('macro "reuse512Ten["'),macroEnd=B.source.indexOf("\n\n",macroStart),macro=B.source.slice(macroStart,macroEnd);
add("macro.official_name",macro.includes("let supplier := "+String.fromCharCode(96)+"P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&macro.includes("let space := "+String.fromCharCode(96)+"Direct196Overflow.BTenEighteenZeroNineReturn")&&macro.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"));
const names=[...new Set([...clean(B.source).matchAll(/\breuse512Ten\[([A-Za-z0-9_]+)\]/g)].map(x=>x[1]))];
for(const name of names)add("macro.private."+name,A.declarations.some(r=>r.name===name&&r.private&&r.module==="P196.Direct196Overflow.BTenEighteenZeroNineReturn"&&r.namespace==="Direct196Overflow.BTenEighteenZeroNineReturn"));
for(const r of A.declarations){const s=allSources[r.module],found=declarations(s).find(x=>x.name===r.name&&x.namespace===r.namespace);
 add("api.complete_source."+r.module+"."+r.namespace+"."+r.name,pinOK(s,r.source));
 add("api.complete_slice."+r.module+"."+r.namespace+"."+r.name,s.slice(r.start,r.end)===r.text&&pinOK(r.text,r.declaration_pin));
 add("api.defining_scope."+r.module+"."+r.namespace+"."+r.name,!!found&&found.start===r.start&&found.end===r.end&&found.private===r.private);
 add("api.original_status."+r.module+"."+r.name,r.new_proof_credit===0&&r.supplier_status===(P.pending_providers[r.module]?"SOURCE_ONLY_UNCOMPILED_PENDING":"INHERITED_ACCEPTED_WITH_ORIGINAL_QUALIFICATIONS"));}
add("api.total",A.declarations.length===29);
const q=norm(body),src=norm(B.source);
add("history.same_current",q.startsWith(norm("Canonical (orbit 196 t) d L ∧ wordPrefix (columnSum d L) 5=[5,12,10,12,9] ∧ 10≤L ∧ 4≤t ∧")));
add("history.same_witness_and_bits",q.includes(norm("∃ (z : Nat → Nat) (R a b c r k : Nat),")));
add("history.complete_fields",F.length===37&&q.endsWith(norm(F.map(r=>r.term).join(" ∧ "))));
add("history.exact_constructor",B.source.includes("  exact ⟨can,head,by omega,by omega,z,R,a,b,c,r,k,\n    "+F.map(x=>x.proof).join(",")+"⟩"));
const scopeStrings=[
["canonical","Canonical (orbit 196 (t-1)) z R"],
["admissible","Admissible R (columnSum z R)"],
["width","9≤R ∧ R+1=L"],
["clock","3≤t-1"],
["next_width","nextWidth (columnSum z R) R=L"],
["map","(∀ i,i<L → nextColumns (columnSum z R) R i=columnSum d L i)"],
["mode","carry (columnSum z R) R=1"],
["head","wordPrefix (columnSum z R) 5=[14,7+9*a,3+9*b,9+9*c,9*r]"],
["raw","OverflowTail [12,10,12,9] (segment (columnSum z R) 1 4) 14 1 1"],
["actual_terminal","SevenColumn.carry (columnSum z R 4) (carry (columnSum z R) (R-5))=carry (columnSum z R) (R-4)"],
["scalar_terminal","SevenColumn.carry (9*r) k=r"],
["sixth","columnSum d L 5=(columnSum z R 5+r)%10+(9*r+k)%10"],
["corner","(R=9 → r=0 ∧ k=c)"]
];
for(const [id,s]of scopeStrings)add("history."+id,q.includes(norm(s)));
for(const b of ["a","b","c","r","k"])add("history.bit."+b,q.includes(b+"<2"));
for(const o of ["b≤c","r≤c","r≤k"])add("history.order."+o,q.includes(o));
const lo=["1","a","b","c","r"],hi=["a","b","c","r","k"],delay=["(14+a)%10","(7+9*a+b)%10","(3+9*b+c)%10","(9+9*c+r)%10","(9*r+k)%10"];
for(let i=0;i<5;i++){
 add("history.low."+i,q.includes(norm("carry (columnSum z R) "+(i+1)+"="+lo[i])));
 add("history.far."+i,q.includes(norm("carry (columnSum z R) (R-"+(i+1)+")="+hi[i])));
 add("history.cut."+i,q.includes(norm("actualState R (columnSum z R) "+(i+1)+"=⟨1,"+lo[i]+","+hi[i]+",Int.ofNat ("+delay[i]+"),true⟩")));
}
add("scope.no_false_or_late_filter",!/\bFalse\b/.test(header+body)&&!q.includes("b≤a")&&!src.includes("late_prefix_mem")&&!src.includes("lookupC"));
add("scope.only_width6_entrance",norm(header)===norm("(t L : Nat) (d : Nat → Nat) (room : 6≤L) (can : Canonical (orbit 196 t) d L) (head : wordPrefix (columnSum d L) 5=[5,12,10,12,9]) : FiveTwelveTenTwelveNineEarlierAt t L d"));
add("proof.actual_predecessor",src.includes(norm("ZeroGapASecondActual.previous_columns t L d positive can")));
add("proof.ng_exclusion_same_row",src.includes(norm("BTwoSixteenSmallThird.actual_two_sixteen_small_third_impossible (t-1) R 4 z (by omega) (by decide) (by decide) canZ source3")));
add("proof.correct_216_not_216_concatenation",src.includes(norm("wordPrefix q 3=[2,16,4]"))&&!src.includes(norm("[2,1,6]")));
add("proof.own_clock",src.includes(norm("actual_width_five_three (t-1) R z (by omega) canZ")));
add("proof.width_corner_cases",src.includes(norm("R=5 ∨ R=6 ∨ R=7 ∨ R=8"))&&src.includes(norm("have center := ad.2.2.2.2 4 (by omega) (by omega)")));
add("proof.actual_terminal_bit",src.includes(norm("let k := carry q (R-5)"))&&src.includes(norm("have rev4 : SevenColumn.carry (q 4) k=r := back 4 (by omega)")));
add("proof.sixth_actual_emission",src.includes(norm("reuse512Ten[growing_emission] q R 5 ad (by decide) (by omega) one"))&&src.includes(norm("rw [maps 5 (by omega),low5,far5,q4] at emit6")));


const original=JSON.parse(B.original_profiles),rows=original.residual_fifth9_local.complete_profiles,prefixRows=original.residual_fifth9_local.prefix_profiles;
add("profiles.original_identity",pinOK(B.original_profiles,P.original_profiles)&&P.original_profiles.json_pointer==="/residual_fifth9_local/complete_profiles");
add("profiles.complete_not_prefix_table",rows.length===16&&prefixRows.length===16&&rows.every(r=>Object.hasOwn(r,"terminal")));
const projections=[];
for(const [i,row]of rows.entries()){
 const [a,b,c,r]=row.far,k=row.terminal,source=[14,7+9*a,3+9*b,9+9*c,9*r];
 add("profiles.original_shape."+i,same(row.source,source));
 add("profiles.original_bits."+i,[a,b,c,r,k].every(x=>x===0||x===1));
 add("profiles.orders."+i,b<=c&&r<=c&&r<=k);
 add("profiles.physical_ports."+i,same(row.low,[1,a,b,c,r])&&row.lower===r&&row.upper===r);
 projections.push({original_row_index:i,a,b,c,r,k,source:row.source,low:row.low,far:[...row.far,k]});
}
add("profiles.no_fifth_ten_after_terminal",rows.every(r=>r.source[4]!==10)&&prefixRows.some(r=>r.source[4]===10));
add("profiles.all_sixteen_distinct_terminal_choices",new Set(projections.map(r=>[r.a,r.b,r.c,r.r,r.k].join(","))).size===16);
add("profiles.ten_distinct_source_prefixes",new Set(projections.map(r=>r.source.join(","))).size===10);
const cornerRows=projections.filter(r=>r.r===0&&r.k===r.c);
add("profiles.width9_guard_preserves_multiple_models",cornerRows.length===6);
details.original_profile_reuse={original:H.pin(B.original_profiles),json_pointer:"/residual_fifth9_local/complete_profiles",retained_records:projections,width9_guard_subselection:cornerRows.map(r=>r.original_row_index),qualification:"Existing recorded rows were read and matched to the new contract. No new finite-cell search, enumeration, table generation or actual occurrence test. Prefix-only rows were not substituted for complete terminal rows."};
details.counts={accepted_providers:124,pending_suppliers:1,targets:1,nodes:126,project_edges:195,full_theorems:1,predicate_bodies:1,predicate_fields:37,carry_equalities:10,physical_cuts:5,true_terminal_equations:1,scalar_terminal_equations:1,sixth_emission:1,used_api_declarations:29};
const failed=checks.filter(x=>!x.pass);
return{schema:"p196.s51210129.author_source_check.v1",status:failed.length?"AUTHOR_SOURCE_FINDINGS":"PASS_AUTHOR_SOURCE_CHECK_NATIVE_PENDING",author:"/root/lean_environment",checks:checks.length,passed:checks.length-failed.length,failed:failed.length,unresolved_findings:failed,results:checks,details,
qualification:"Actual JavaScript source/type/body/API/graph checks and reuse of the recorded sixteen terminal profiles. No Lean elaboration, native proof action, new enumeration, accepted proof replay, provider object read, host or ref action. Independent review remains separate.",
native_actions:0,accepted_proof_replays:0,new_profile_enumerations:0,object_reads:0,host_actions:0,ref_actions:0};

};
