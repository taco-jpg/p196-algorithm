function inspectG9SevenTwelve(D,U,H){
 const C=[],S=D.sources,P=D.suppliers;const ck=(name,pass,evidence)=>C.push({name,pass:!!pass,...(evidence?{evidence}:{})});
 function count(h){let n=0,i=0;while(i<h.length){if(h[i]!=="("){i++;continue;}let d=1,j=i+1;for(;j<h.length&&d;j++){if(h[j]==="(")d++;if(h[j]===")")d--;}const b=h.slice(i+1,j-1);n+=b.slice(0,U.firstAt(b,":")).trim().split(/\s+/).length;i=j;}return n;}
 function expand(t){for(const[n,d]of Object.entries(D.definitions))t=t.replace(new RegExp("\\b"+n+"\\b","g"),"(fun "+d.binders+" =>\n"+d.body+")");return t;}
 ck("thirteen whole-file identities",Object.entries({...S,...P}).every(([k,v])=>JSON.stringify(H.identity(v))===JSON.stringify(D.bindings[k])));
 ck("six selected author bindings",Object.entries(S).every(([k,v])=>{const h=H.identity(v),r=D.selected[k];return h.computed_git_blob===r.git_blob&&h.bytes===r.bytes&&h.sha256===r.sha256;}));
 const sa=U.examples(S.ScalarAudit),pa=U.examples(S.PhysicalAudit),aa=U.examples(S.ActualAudit);
 ck("eight complete imported examples",sa.length===4&&pa.length===2&&aa.length===2);
 for(const[i,n]of D.roster[0].endpoints.entries()){const d=U.decl(S.Scalar,n);ck("full scalar "+n,U.norm(d.type)===U.norm(sa[i].type)&&count(d.header)===D.roster[0].inputs[i]);}
 ck("full expanded two-arm scalar",U.norm(expand(U.decl(S.Scalar,D.roster[0].endpoints[2]).type))===U.norm(sa[3].type));
 const pd=U.decl(S.Physical,D.roster[1].endpoints[0]);
 ck("full named physical32",U.norm(pd.type)===U.norm(pa[0].type)&&count(pd.header)===32);
 ck("full expanded physical32 with exact incoming binders",U.norm(expand(pd.type))===U.norm(pa[1].type));
 const d=U.decl(S.Actual,D.roster[2].endpoints[0]),old=U.decl(P.parent,"actual196000_terminal100_nine_seven_three_excluded"),oldAudit=U.examples(P.parentAudit)[1];
 ck("original21 header literal",d.header===old.header&&count(d.header)===21&&U.norm(aa[1].header)===U.norm(d.header));
 ck("complete named actual example",U.norm(d.type)===U.norm(aa[0].type));
 ck("whole source parent literal",U.strip(U.proj(d.result,[1]))===U.strip(old.result),{characters:U.strip(old.result).length});
 ck("whole expanded parent literal",U.strip(U.proj(aa[1].result,[1]))===U.strip(oldAudit.result),{characters:U.strip(oldAudit.result).length});
 const ow=U.witness(U.proj(old.result,[2])),nw=U.witness(U.proj(d.result,[2]));
 const oew=U.witness(U.proj(oldAudit.result,[2])),neww=U.witness(U.proj(aa[1].result,[2]));
 ck("SAME six witness binders",ow.binders===nw.binders&&ow.binders===oew.binders&&ow.binders===neww.binders);
 ck("whole named witness body retained",U.strip(U.proj(nw.body,[1]))===U.strip(ow.body),{characters:U.strip(ow.body).length});
 ck("whole expanded witness body retained",U.strip(U.proj(neww.body,[1]))===U.strip(oew.body),{characters:U.strip(oew.body).length});
 const more=U.proj(nw.body,[2]),emore=U.proj(neww.body,[2]);
 ck("same four original guards and Q12/S15",U.norm(U.proj(more,[1]))===U.norm("columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 → columnSum p L 6 = 7 → columnSum a K 6 = 12")&&U.norm(U.proj(more,[2,1]))==="columnSum e J 6 = 15");
 ck("complete expanded new payload",U.norm(U.proj(more,[1]))===U.norm(U.proj(emore,[1]))&&U.norm(U.proj(more,[2,1]))===U.norm(U.proj(emore,[2,1]))&&U.norm(U.strip(expand(U.proj(more,[2,2]))))===U.norm(U.strip(U.proj(emore,[2,2]))));
 ck("full original next-column rows in new payload",U.proj(more,[2,2]).includes("(columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K L"));
 ck("all five witness projections exact",Object.entries(D.paths).every(([k,p])=>U.proj(ow.body,p)===D.projections[k]));
 ck("same original U/V/R/G sixth profile projection",U.proj(old.result,[1,1,1,2])===D.profile_projection&&D.profile_projection.includes("NineThirteenSeventhCases (columnSum p L 6)"));
 ck("existing private seven selector exact name",S.Actual.includes("Lean.mkPrivateNameCore")&&S.Actual.includes("Earlier000Terminal100NineSevenThreeExcluded.seven_reverse_row")&&U.decl(P.parent,"seven_reverse_row").result==="v = 14 ∧ x = 0 ∧ y = 0 ∧ z = 0");
 ck("existing lower-three result used, no redefinition",S.Scalar.includes("Or.inr (zero_reverse_lower_three a b c x y z")&&!S.Scalar.includes("theorem zero_reverse_lower_three"));
 ck("both exact lower-two arms kept",U.decl(S.Scalar,"zero_reverse_lower_two").result.includes("a = 2 ∧ b = 4 ∧ c = 9 ∧ x = 0 ∧ y = 0 ∧ z = 0")&&U.decl(S.Scalar,"zero_reverse_lower_two").result.includes("a = 4 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 0"));
 ck("GeneralNine public type matches accepted selected source",U.decl(P.GeneralNine,"growing_nine_tail_from_index").type===U.decl(P.originalGeneralNine,"growing_nine_tail_from_index").type&&count(U.decl(P.GeneralNine,"growing_nine_tail_from_index").header)===16);
 ck("GeneralNine applied once on SAME Q/U start7",S.Physical.includes("growing_nine_tail_from_index q u K L 7 hq hu hLK h7K\n        hcQ hQU hQHead hQ9 hQL8 hQB8Zero hUB8Zero")&&!S.Physical.includes("theorem growing_nine_tail_from_index"));
 ck("both exact interior balance calls and full17 API",count(U.decl(P.interior,"growing_actual_interior_balance").header)===17&&S.Physical.includes("growing_actual_interior_balance q K 7 3 1 1")&&S.Physical.includes("growing_actual_interior_balance b H 7 6 (s 7 - 6)"));
 ck("SAME active index7 and reverse8 guards",S.Physical.includes("have h7H : 7 < H")&&S.Physical.includes("have h7K : 7 < K")&&S.Physical.includes("have h7L : 7 < L")&&S.Physical.includes("carry s (J - 8)")&&S.Physical.includes("carry q (K - 8)"));
 ck("H8 reflected boundary before any later index8 use",S.Physical.includes("have hHne8 : H ≠ 8")&&S.Physical.includes("using hb.2.2.2.1 7 h7H")&&S.Physical.includes("have hH9 : 9 ≤ H")&&!S.Physical.includes("hb.2.2.1 8"));
 ck("both exact Q7/S7 branches remain",D.definitions.SevenTwelveSuccessorRows.body==="(q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨\n  (q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1)");
 ck("all inherited opens retained",([...P.parentAudit.matchAll(/^open .+$/gm)].map(x=>x[0])).every(x=>S.ActualAudit.includes(x)));
 ck("five public endpoints and axiom commands",D.roster.every((r,i)=>JSON.stringify([...S[["Scalar","Physical","Actual"][i]].matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]))===JSON.stringify(r.endpoints)&&r.endpoints.every(n=>S[["Scalar","Physical","Actual"][i]].includes("#print axioms "+n)&&S[["ScalarAudit","PhysicalAudit","ActualAudit"][i]].includes("#print axioms "+r.module+"."+n))));
 ck("no added hpal or D3/D4 premise",!d.header.includes("hpal")&&!d.header.includes("hD3")&&!d.header.includes("hD4")&&d.header===old.header);
 ck("no admissions native evaluators or new axioms",Object.values(S).every(s=>!/(^|\s)(sorry|admit|axiom|native_decide|unsafe|implemented_by)(\s|$)/m.test(s)));
 ck("reviewer native parser enumeration refs zero",D.native===0&&D.parser===0&&D.enumeration===0&&D.ref_mutation===0);
 return {schema:"p196-g9-seven-twelve-independent-first-v1",checks:C,passed:C.filter(x=>x.pass).length,total:C.length,status:C.every(x=>x.pass)?"PASS_SOURCE_API_ONLY":"REVIEW_COMPARISON_FAILED",native:0,parser:0,enumeration:0};
}
