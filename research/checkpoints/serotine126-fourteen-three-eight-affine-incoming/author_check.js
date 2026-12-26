return function checkG14(I,H){
 const checks=[],C=(id,ok,evidence)=>checks.push({id,status:ok?"PASS":"FAIL",evidence}),s=I.source,a=I.audit;
 C("source_import_foundation_only",[...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]).join()==="P196.Foundations.LychrelDigitSums",true);
 C("audit_import_current",[...a.matchAll(/^import (.+)$/gm)].map(x=>x[1]).join()===I.module,true);
 C("source_namespace",s.includes("namespace "+I.module)&&s.endsWith("end "+I.module+"\n"),true);
 C("public_order",[...s.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(x=>I.module+"."+x[1]).join("\n")===I.endpoints.join("\n"),I.endpoints);
 C("exact_eight_private_declarations",[...s.matchAll(/^private (?:theorem|def) /gm)].length===8,8);
 C("no_unproved_or_unsafe",!/\b(?:sorry|admit|native_decide|sorryAx|unsafe)\b|^\s*axiom\b/m.test(s+a),true);
 for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])C("source_option_"+opt,s.includes("set_option "+opt),true);
 for(const d of I.donors){C("accepted_donor_"+d.name,s.includes(d.source)&&I.acceptedDonor.includes(d.source),H.pin(d.source));}
 C("bound_helper_exact",s.includes(I.boundHelper)&&I.boundDonor.includes(I.boundHelper),H.pin(I.boundHelper));
 C("bound_explicit_carry_identity",I.boundHelper.includes("have ht : carry p 1 = p 0 / 10 := by")&&I.boundHelper.includes("simp only [carry, Nat.add_zero]"),true);
 const auditExamples=[...a.matchAll(/^example\b/gm)];
 for(let i=0;i<2;i++){const f=I.endpoints[i],n=f.split(".").pop(),start=s.indexOf("theorem "+n)+("theorem "+n).length,end=s.indexOf(":=",start),raw=s.slice(start,end),as=auditExamples[i].index+7,ae=a.indexOf(":=",as),ar=a.slice(as,ae);
 C("source_full_type_"+n,raw.trim()===I.types[f],H.pin(raw.trim()));C("audit_full_type_"+n,ar.trim()===I.types[f],H.pin(ar.trim()));C("literal_type_match_"+n,raw.trim()===ar.trim(),true);
 C("exact_caller_application_"+n,a.includes("exact "+f+" "+I.args[i].join(" ")),I.args[i]);
 C("source_axiom_in_namespace_"+n,s.indexOf("#print axioms "+f)>s.indexOf("namespace "+I.module)&&s.indexOf("#print axioms "+f)<s.indexOf("end "+I.module),true);
 C("audit_axiom_"+n,a.includes("#print axioms "+f),true);
 }
 C("local_L3_explicit",I.types[I.endpoints[0]].includes("(hL : 3 ≤ L)"),true);
 C("actual_W4_explicit",I.types[I.endpoints[1]].includes("(hW : 4 ≤ W)"),true);
 C("actual_time_positive",I.types[I.endpoints[1]].includes("(hk : 0 < k)"),true);
 C("actual_original_time_retained",I.types[I.endpoints[1]].includes("Canonical (orbit 196 (k-1)) a L"),true);
 C("full_column_join",I.types[I.endpoints[1]].includes("(∀ i : Nat, i < W →"),true);
 C("nongrowing_exact_width",I.types[I.endpoints[1]].includes("carry (columnSum a L) L = 0 ∧ L = W"),true);
 C("W4_reflection_in_proof",s.includes("have hi : W-1-1 = 2")&&s.includes("rw [hi,h1,h2] at hs"),true);
 C("same_predecessor_calls",s.includes("actual_predecessor k W d hk hcanon hW5")&&s.includes("(columnSum a L) L z t ha (by omega) hz ht"),true);
 C("all_same_current_column_suppliers",[0,1,2].every(i=>s.includes("((hcols "+i+" (by omega)).trans h"+i+")")),true);
 const cells=[];
 for(const z of [0,1])for(const t of [0,1]){const p=[7,1+5*z,4+10*(1-z)+4*t],low=[0,0,0,1-z],high=[0,0,1-z,t],y=[14,3+9*z,8+9*t];for(let i=0;i<3;i++){const x=p[i],lo=low[i],hi=high[i],aa=low[i+1],bb=high[i+1],yy=y[i];const ok=x<=18&&aa<=1&&bb<=1&&aa===Math.floor((x+lo)/10)&&hi===Math.floor((x+bb)/10)&&yy+10*(aa+hi)===2*x+lo+bb;const cell={z,t,i,x,lo,hi,y:yy,a:aa,b:bb};cells.push(cell);C("displayed_cell_"+z+"_"+t+"_"+i,ok,cell);}}
 return{schema:"p196-r126-fourteen-three-eight-author-checks-v1",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,checks,displayed_cells:cells,displayed_cell_count:12,necessity_census:false,native_acceptance:false,original_endpoint_requests:0};
};
