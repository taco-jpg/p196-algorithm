function verify236(files,H) {
 const observations=[];
 const add=(id,pass,detail)=>observations.push({id,pass:!!pass,detail});
 const U=(0,eval)(files["tools/TYPE_UTILITIES.js"]+"\n({decls,telescope,leanTypeAST,canonicalTypeAST,eraseScopedLiteralLets,balanced,compact})");
 const definitions=U.decls(files["LITERAL_DEFINITIONS.lean.txt"]).filter(d=>d.kind==="def");
 const S=(0,eval)(files["tools/STRICT_TYPE_UTILITIES.js"]+"\nmakeStrictReview")(U,definitions);
 const R=(0,eval)(files["tools/RENDER_LITERAL.js"]+"\nrenderStrictType");
 const source=files["draft/OneEightLow111ThirteenSevenContraction.lean"];
 const audit=files["draft/OneEightLow111ThirteenSevenContractionAudit.lean"];
 const pub=U.decls(source).filter(d=>d.kind==="theorem"&&!d.private);
 const literal=U.decls(audit).filter(d=>d.kind==="theorem"&&!d.private);
 const parent=U.decls(files["reference/SmallSurvivorSource.lean"]).find(d=>d.name==="same_small_low110_surviving_next_support");
 const expectedNames=["same_matched_five_seven_high_r_one_contraction","same_small_low110_thirteen_seven_contraction"];
 add("source.pin",H.fingerprint(source).git_blob_sha1==="5de48c588e2330f21917ca02627d35c732dcf390",H.fingerprint(source));
 add("audit.pin",H.fingerprint(audit).git_blob_sha1==="813c6a50a9159fb84e5631ce18433019fdfb3aa6",H.fingerprint(audit));
 add("source.sole_import",H.canon(source.match(/^import .+$/gm))===H.canon(["import OneEightLow111SmallSurvivorSuccessor"]));
 add("audit.sole_import",H.canon(audit.match(/^import .+$/gm))===H.canon(["import OneEightLow111ThirteenSevenContraction"]));
 add("source.balanced",U.balanced(source));
 add("audit.balanced",U.balanced(audit));
 add("source.public_count",pub.length===2);
 add("audit.literal_count",literal.length===2);
 add("source.public_names",H.canon(pub.map(d=>d.name))===H.canon(expectedNames));
 add("source.no_unproved_escape",!/(^|\s)(sorry|admit|native_decide|axiom|unsafe)\b/m.test(source));
 add("audit.no_unproved_escape",!/(^|\s)(sorry|admit|native_decide|axiom|unsafe)\b/m.test(audit));
 add("source.namespace",source.includes("namespace P196.Research.OneEightLow111ThirteenSevenContraction\n")&&source.endsWith("end P196.Research.OneEightLow111ThirteenSevenContraction\n"));
 add("audit.namespace",audit.includes("namespace P196.Research.OneEightLow111ThirteenSevenContractionAudit\n")&&audit.endsWith("end P196.Research.OneEightLow111ThirteenSevenContractionAudit\n"));
 const expectedQueries=expectedNames.flatMap(n=>["#check "+n,"#print axioms "+n]);
 add("source.query_order",H.canon(source.match(/^#(?:check|print axioms) .+$/gm))===H.canon(expectedQueries));
 add("audit.query_order",H.canon(audit.match(/^#(?:check|print axioms) .+$/gm))===H.canon(expectedQueries.map(s=>s.replace(/(#check |#print axioms )/,"$1literal_"))));
 const reused=["row_bit","row_high","row_low","row_ng","current_small_low110_scalar","room_after_nonhead"];
 const currentDecls=U.decls(source),priorDecls=U.decls(files["reference/SmallSevenLowerFour.lean"]);
 for(const n of reused)add("reuse."+n,currentDecls.find(d=>d.name===n)?.block===priorDecls.find(d=>d.name===n)?.block,{credit:"zero new mathematical credit"});
 const comparisons=[];
 for(let i=0;i<pub.length;i++){
   const p=S.binders(pub[i].header),q=S.binders(literal[i].header);
   add("contract."+i+".arity17",p.args.length===17&&q.args.length===17);
   add("contract."+i+".binder_names",H.canon(p.args)===H.canon(q.args));
   add("contract."+i+".literal_name",literal[i].name==="literal_"+pub[i].name);
   const groups=p.groups.map((g,j)=>{
     const c=S.compare(g.type,q.groups[j].type);
     add("contract."+i+".binder."+j,c.pass,{names:g.names});
     return {names:g.names,comparison:c};
   });
   const result=S.compare(p.result,q.result);
   add("contract."+i+".full_result",result.pass);
   add("contract."+i+".literal_application",literal[i].body.trim()==="by\n  exact "+pub[i].name+" "+p.args.join(" "));
   add("contract."+i+".public_no_omega",!(/\bomega\b/.test(pub[i].body)));
   comparisons.push({source:pub[i].name,literal:literal[i].name,arguments:p.args,groups,result});
 }
 const parentH=S.binders(parent.header),attachedH=S.binders(pub[1].header);
 for(let i=0;i<parentH.groups.length;i++)add("original17.binder."+i,H.canon(parentH.groups[i])===H.canon(attachedH.groups[i]));
 add("original17.parent_result_retained",H.canon(S.expanded(attachedH.result).ast.left)===H.canon(S.expanded(parentH.result).ast));
 add("original17.only_conclusion_guards",S.compare(attachedH.result,parentH.result+" ∧ (nextColumns (nextColumns (nextColumns U L) L) L i=13 → U (i+1)=7 → FiveSevenContractionSupport P U W L (i+1))").pass);
 add("original17.same_parent_application",pub[1].body.includes("same_small_low110_surviving_next_support\n    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state"));
 add("original17.exact_same_witness_sum",pub[1].body.includes("have summed : (2:Nat)+5=2+nextBase := seven.symm.trans sumValue")&&pub[1].body.includes("have nextFive : nextBase=5 := (Nat.add_left_cancel summed).symm"));
 add("original17.high_r_derived",pub[1].body.includes("thirteen_original_reflected_r_one a b c aBit bBit cBit selectedBalance"));
 add("generic.room_derived",pub[0].body.includes("room_after_nonhead P W i hP inside hP0 notHead"));
 add("generic.same_phase",pub[0].body.includes("same_matched_ancestor_phase_step P U W i 5"));
 add("generic.actual_reflected_ports",["let a := carry U (L-j)","let b := carry T (L-j)","let c := carry R (L-j)","let d := carry U (L-(j+1))","let e := carry T (L-(j+1))","let f := carry R (L-(j+1))"].every(t=>pub[0].body.includes(t)));
 add("generic.current_and_next_rows",pub[0].body.includes("have currentRows : SmallLow011SelectedRows U L i")&&pub[0].body.includes("have nextRows : SmallLow011SelectedRows U L j"));
 add("generic.three_phases_preserved",["⟨nextBase,bound,nextMatched,emission⟩","⟨lower,emission⟩","⟨upper,emission⟩"].every(t=>pub[0].body.includes(t)));
 add("all_row_ng_T_uses_T",!source.includes("row_ng T L i hR")&&!source.includes("row_ng T L j hR"));
 for(const n of ["Matched","LowerMismatch","UpperMismatch","SmallLow110Survivor","SmallLow110SurvivingAt","SmallLow110SurvivingEntry","SmallMatchedNextRange","SmallLow011SelectedRows","SmallLow110NextSupport","FiveSevenMatchedNextCase","FiveSevenHighR1Entry","FiveSevenNextPhase","FiveSevenContractionSupport"]){
   add("definitions.present."+n,definitions.some(d=>d.name===n));
   add("audit.expanded."+n,!(new RegExp("\\b"+n+"\\b").test(audit)));
 }
 const regenerated=(0,eval)(files["tools/GENERATE_AUDIT.js"]+"\ngenerate236Audit")(source,U,S,R);
 add("audit.exact_regeneration",regenerated===audit);
 const rows=[];
 for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){
   const t=7%10+(7+a)%10,r=(t+1)%10+(t+b)%10,q=(r+1)%10+(r+c)%10;
   const applicable=Math.floor((r+c)/10)===1;
   const conclusion=t===14+a&&r===9+2*a+b&&q+1===4*a+2*b+c&&Math.floor((7+a)/10)===0&&Math.floor((t+b)/10)===1&&Math.floor((t+1)/10)===1&&Math.floor((r+1)/10)===1;
   const row={kind:"current",a,b,c,t,r,q,applicable,conclusion};
   rows.push(row);add("new_scalar.current."+a+b+c,!applicable||conclusion,row);
 }
 for(let u=4;u<=15;u++)for(let d=0;d<=1;d++)for(let e=0;e<=1;e++)for(let f=0;f<=1;f++){
   const t=u%10+(u+d)%10,r=(t+1)%10+(t+e)%10,a=Math.floor((u+d)/10),b=Math.floor((t+e)/10),c=Math.floor((r+f)/10),weight=4*a+2*b+c,q=weight-1,applicable=weight>=1;
   const allowed=q===0?u===4:q===1?4<=u&&u<=7:q===2?7<=u&&u<=9:q===3?[9,10,11,12,14].includes(u):q===4?[9,12,13,14].includes(u):q===5?[9,14,15].includes(u):false;
   const row={kind:"next",u,d,e,f,t,r,a,b,c,q,applicable,allowed};
   rows.push(row);add("new_scalar.next."+u+"."+d+e+f,!applicable||(q<=5&&allowed),row);
 }
 return {schema:"p196-source236-author-data-v1",status:observations.every(r=>r.pass)?"PASS_SOURCE_DATA_ONLY":"FAIL_SOURCE_DATA_ONLY",observations,counts:{total:observations.length,passed:observations.filter(r=>r.pass).length,failed:observations.filter(r=>!r.pass).length},contracts:comparisons,new_scalar_rows:rows,qualifications:{native_executions:0,old_suites_repeated:0,lean_compilation:"UNRUN",independent_review:"PENDING",new_finite_arithmetic:"DATA consistency only; not Lean checking or a proof of the global conjecture"}};
}
