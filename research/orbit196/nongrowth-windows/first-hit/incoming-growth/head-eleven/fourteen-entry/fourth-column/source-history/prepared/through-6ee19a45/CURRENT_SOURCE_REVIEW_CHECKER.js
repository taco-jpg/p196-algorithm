function independentFourteenScalarPeer(I){
const P=I.inputs,R=Function(P.reader.text+";return makeTypeReader();")();
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
function ck(id,pass){checks.push({id,pass:!!pass});}
const S=I.source,A=I.audit,E=JSON.parse(I.experiment),C=JSON.parse(I.author_carrier);
const sp=R.declaration(S,"fourteen_entry_fourth_column_scalar"),ap=R.declaration(A,"fourteen_entry_fourth_column_scalar_literal"),law=R.defFrom(S,"FourteenFourthLaw");
const ns="P196.Research.Actual196FourteenEntryFourthColumnScalar",ans=ns+"LiteralAudit";
for(const [k,pin] of [["source",P.current_source],["audit",P.current_audit],["experiment",P.experiment],["author_carrier",P.author_carrier],["foundation",P.foundation]])ck("whole_pin."+k,same(I.fingerprint(I[k]),pin));
ck("carrier_source_exact",C.files.some(f=>f.pin.git_blob_sha1===P.current_source.git_blob_sha1&&f.text===S));
ck("carrier_audit_exact",C.files.some(f=>f.pin.git_blob_sha1===P.current_audit.git_blob_sha1&&f.text===A));
ck("sole_Std_import",same(S.match(/^import .+$/gm),["import Std"]));
ck("full_import_exact_module",same(A.match(/^import .+$/gm),["import Actual196FourteenEntryFourthColumnScalarCore"]));
ck("source_and_audit_options",same(S.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false"])&&same(S.match(/^set_option .+$/gm),A.match(/^set_option .+$/gm)));
ck("no_proof_bypass_or_embedded_execution",!/\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by)\b|^#eval/m.test(R.strip(S)+"\n"+R.strip(A)));
ck("one_public_theorem",same((S.match(/^theorem \w+/gm)||[]),["theorem fourteen_entry_fourth_column_scalar"]));
ck("one_full_literal",same((A.match(/^theorem \w+/gm)||[]),["theorem fourteen_entry_fourth_column_scalar_literal"]));
ck("fifteen_complete_binders",sp.groups.length===15&&ap.groups.length===15);
for(let k=0;k<15;k++)ck("complete_literal_binder."+k,sp.groups[k].name===ap.groups[k].name&&same(sp.groups[k].ast,ap.groups[k].ast));
ck("eight_Nat_parameters",same(law.params,["x","y","z","a","b","c","d","e"])&&sp.groups.slice(0,8).every(g=>same(g.ast,R.parse("Nat"))));
ck("initial_correlation_not_cartesian",same(sp.groups[8].ast,R.parse("(x=8 ∧ y=18) ∨ (x=17 ∧ (y≤3 ∨ y=9))")));
ck("six_exact_bounds",same(sp.groups.slice(9).map(g=>g.ast),["z≤18","a≤1","b≤1","c≤1","d≤1","e≤1"].map(x=>R.parse(x))));
ck("source_predicate_has_exact_eight_arguments",same(sp.resultAst,R.parse("FourteenFourthLaw x y z a b c d e")));
ck("whole_literal_result_exact_unfold",same(law.ast,ap.resultAst));
ck("recorded_complete_types_exact",same(law.ast,P.complete_definition_ast)&&same(ap.resultAst,P.complete_literal_result_ast)&&same(sp.groups,P.complete_public_telescope));
const id=x=>["id",x],num=x=>["num",String(x)],op=(s,a,b)=>["op",s,a,b],add=(a,b)=>op("+",a,b),div=a=>op("/",a,num(10)),mod=a=>op("%",a,num(10));
const lets=[];let tail=law.ast;while(tail[0]==="let"){lets.push([tail[1],tail[2]]);tail=tail[3];}
ck("fifty_five_lets_unique",lets.length===55&&new Set(lets.map(x=>x[0])).size===55);
const bindings=new Map(lets),stages=[
{prefix:"i",row:[num(14),id("x"),id("y"),id("z")],inner:"a",growing:true,out:"p"},
{prefix:"p",row:[0,1,2,3].map(j=>id("p"+j)),inner:"b",growing:false,out:"r"},
{prefix:"r",row:[0,1,2,3].map(j=>id("r"+j)),inner:"c",growing:true,out:"s"},
{prefix:"s",row:[0,1,2,3].map(j=>id("s"+j)),inner:"d",growing:false,out:"v"},
{prefix:"v",row:[0,1,2,3].map(j=>id("v"+j)),inner:"e",growing:false,out:"q"}];
const expectedOrder=[];
for(const st of stages){
 const H=j=>j===4?id(st.inner):id(st.prefix+"H"+j),L=j=>j===0?num(0):id(st.prefix+"L"+j);
 const hs=[3,2,1,0].map(j=>[st.prefix+"H"+j,div(add(st.row[j],H(j+1)))]);
 const ls=[1,2,3].map(j=>[st.prefix+"L"+j,div(add(st.row[j-1],L(j-1)))]);
 const outs=[0,1,2,3].map(j=>[st.out+j,j===0&&st.growing?add(mod(st.row[0]),num(1)):add(mod(add(st.row[j],L(j))),mod(add(st.row[st.growing?j-1:j],H(st.growing?j:j+1))))]);
 // The head's input low carry is definitionally zero in the source.
 if(!st.growing)outs[0][1]=add(mod(st.row[0]),mod(add(st.row[0],H(1))));
 ck("physical_reflected_recursion."+st.prefix,hs.every(([n,a])=>same(bindings.get(n),a)));
 ck("physical_forward_recursion."+st.prefix,ls.every(([n,a])=>same(bindings.get(n),a)));
 ck("physical_emission_row."+st.prefix,outs.every(([n,a])=>same(bindings.get(n),a)));
 expectedOrder.push(...hs.map(x=>x[0]),...ls.map(x=>x[0]),...outs.map(x=>x[0]));
}
ck("ordered_physical_five_step_DAG",same(lets.map(x=>x[0]),expectedOrder));
const guards=[];while(tail[0]==="op"&&tail[1]==="→"){guards.push(tail[2]);tail=tail[3];}
const expectedGuards=["iH0=1","p0=5","pH0=0","r0=11","rH0=1","s0=2","sH0=0","v0=5","vH0=0","q0=11","r1=7","r2=2 ∨ r2=16","q1=9","q2=9"];
ck("fourteen_computed_guards",guards.length===14);
for(let k=0;k<14;k++)ck("computed_guard."+k,same(guards[k],R.parse(expectedGuards[k])));
ck("four_exact_result_fields",same(tail,R.parse("x=8 ∧ y=18 ∧ r2=16 ∧ q3≤9")));
const cases=[[8,18,"eight_eighteen"],[17,0,"seventeen_zero"],[17,1,"seventeen_one"],[17,2,"seventeen_two"],[17,3,"seventeen_three"],[17,9,"seventeen_nine"]];
ck("six_and_only_six_closed_certificates",same((S.match(/^private theorem closed_\w+/gm)||[]),cases.map(x=>"private theorem closed_"+x[2])));
for(const [x,y,n] of cases){
 const block="private theorem closed_"+n+" :\n    ∀ (z : Fin 19) (a b c d e : Fin 2),\n      FourteenFourthLaw "+x+" "+y+" z.val a.val b.val c.val d.val e.val := by\n  unfold FourteenFourthLaw\n  decide";
 ck("complete_closed_certificate."+n,S.split(block).length===2);
 ck("public_exact_certificate_application."+n,sp.body.includes("exact closed_"+n+" fz fa fb fc fd fe"));
}
ck("closed_domain_size_608",19*(2**5)===608&&cases.length*608===3648);
for(const [f,x,size,bound] of [["fz","z",19,"zBound"],["fa","a",2,"aBound"],["fb","b",2,"bBound"],["fc","c",2,"cBound"],["fd","d",2,"dBound"],["fe","e",2,"eBound"]]){
 ck("finite_transport."+f,sp.body.includes("let "+f+" : Fin "+size+" := ⟨"+x+", Nat.lt_succ_of_le "+bound+"⟩"));
}
ck("initial_two_correlated_arms",sp.body.includes("rcases initial with ⟨rfl, rfl⟩ | ⟨rfl, ySupport⟩"));
ck("all_five_seventeen_thirds_split",sp.body.includes("have yCases : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 9 := by\n      omega")&&sp.body.includes("rcases yCases with rfl | rfl | rfl | rfl | rfl"));
ck("only_support_omega",sp.body.match(/\bomega\b/g)?.length===1&&!/\bdecide\b/.test(sp.body));
ck("full_literal_exact_application",ap.body==="by\n  exact "+ns+".fourteen_entry_fourth_column_scalar\n    x y z a b c d e initial zBound aBound bBound cBound dBound eBound");
ck("source_two_ordered_queries",same(S.match(/^#.*$/gm),["#check "+ns+".fourteen_entry_fourth_column_scalar","#print axioms "+ns+".fourteen_entry_fourth_column_scalar"]));
ck("full_two_ordered_queries",same(A.match(/^#.*$/gm),["#check "+ans+".fourteen_entry_fourth_column_scalar_literal","#print axioms "+ans+".fourteen_entry_fourth_column_scalar_literal"]));
for(const api of P.original_physical_headers){const raw=R.strip(I.foundation),m=new RegExp("^theorem\\s+"+api.name+"\\b","m").exec(raw);ck("original_API."+api.name,!!m&&raw.slice(m.index,raw.indexOf(":=",m.index))===api.header);}
const code=E.experiment_code;
ck("inert_experiment_initial_support",code.includes("initials=[[8,18],...[0,1,2,3,9].map(y=>[17,y])]"));
ck("inert_experiment_same_schedule",code.includes("heads=[14,5,11,2,5,11],growth=[1,0,1,0,0]"));
ck("inert_experiment_same_reflected_recursion",code.includes("hi[j]=Math.floor((q[j]+hi[j+1])/10)"));
ck("inert_experiment_same_low_recursion",code.includes("const low=[0];for(let j=0;j<4;j++)low.push(Math.floor((q[j]+low[j])/10))"));
ck("inert_experiment_same_head_emission",code.includes("out[0]=g?((q[0]%10)+1):(q[0]%10+(q[0]+hi[1])%10)"));
ck("inert_experiment_same_inner_emission",code.includes("out[j]=(q[j]+low[j])%10+(g?(q[j-1]+hi[j])%10:(q[j]+hi[j+1])%10)"));
ck("inert_experiment_all_computed_filters",code.includes("if(hi[0]!==g)return null")&&code.includes("v.q[0]!==heads[j+1]")&&code.includes("rows[2][1]!==7||![2,16].includes(rows[2][2])||q[1]!==9||q[2]!==9"));
ck("retained_observation_inventory_only",E.experiment.cells===3648&&E.experiment.compatible===112&&E.experiment.all_rows.length===112&&E.experiment.selected_rows.length===20);
ck("saved_survivors_agree_without_recomputation",E.experiment.all_rows.every(r=>r.initial[0]===8&&r.initial[1]===18&&r.rows[2][2]===16&&r.rows[5][3]<=9));
ck("saved_projection_not_actual_history_claim",E.experiment.qualification.includes("No local survivor is assumed to be realized"));
return {schema:"p196-independent-fourteen-scalar-current-comparisons-v1",reviewer:"/root/audit_existing",candidate_author:"/root/cap_continuation",total:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),checks,author_suite_executions:0,experiment_executions:0,new_enumeration_cells:0,native_executions:0,provider_actions:0};
}
