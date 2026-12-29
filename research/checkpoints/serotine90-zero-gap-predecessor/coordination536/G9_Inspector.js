function inspect(I,H) {
 const out=[];const ck=(name,pass,detail)=>out.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const norm=s=>s.replace(/\s+/g," ").trim();
 function head(src,name){const a=src.indexOf("theorem "+name+"\n");const b=src.indexOf(" := by",a);if(a<0||b<a)throw Error(name);return src.slice(a+("theorem "+name).length,b);}
 function examples(s){const r=[];let m;const re=/(?:^|\n)example\n/g;while((m=re.exec(s))){const st=m.index+(s[m.index]==="\n"?1:0)+7,en=s.indexOf(" := by",st);r.push(s.slice(st,en));}return r;}
 function split(t){let p=0;for(let k=0;k<t.length;k++){if(t[k]==="("||t[k]==="{")p++;else if(t[k]===")"||t[k]==="}")p--;else if(t[k]===":"&&!p)return {binders:t.slice(0,k+1),result:t.slice(k+1)};}throw Error("type");}
 function count(t){t=split(t).binders;let p=0,a=0,n=0;for(let k=0;k<t.length;k++){if(t[k]==="("){if(!p)a=k;p++;}else if(t[k]===")"){p--;if(!p)n+=t.slice(a+1,k).split(":")[0].trim().split(/\s+/).length;}}return n;}
 function unparen(t){t=t.trim();while(t.startsWith("(")){let d=0,last=-1;for(let k=0;k<t.length;k++){if(t[k]==="(")d++;else if(t[k]===")"){d--;if(!d){last=k;break;}}}if(last!==t.length-1)break;t=t.slice(1,-1).trim();}return t;}
 function top(t){t=unparen(t);let p=0;for(let k=0;k<t.length;k++){if(t[k]==="("||t[k]==="{")p++;else if(t[k]===")"||t[k]==="}")p--;else if(t[k]==="∧"&&!p)return[t.slice(0,k).trim(),t.slice(k+1).trim()];}throw Error("conjunction");}
 function project(t,path){for(const i of path)t=top(t)[i-1];return unparen(t);}
 function exbody(t){t=unparen(t);if(!t.startsWith("∃ a K e J b H,"))throw Error("same tuple");return t.slice(t.indexOf(",")+1).trim();}
 function def(src,name){const a=src.indexOf("def "+name);const b=src.indexOf(":=\n",a);const r=src.slice(b+3),m=/\n\n(?:def |theorem |private theorem |\/--)/.exec(r);if(a<0||!m)throw Error(name);return r.slice(0,m.index).trim();}
 const B=I.bodies;
 for(const[k,v]of Object.entries(B)){const a=H.identity(v),p=I.pins[k];ck("immutable identity:"+k,a.computed_git_blob===(typeof p==="string"?p:p.git_blob));}
 const rn=["seventh_ancestor_rows","physical_nine_thirteen_four_seventh_ancestors"],an="actual196000_terminal100_nine_thirteen_four_seventh_ancestors",pn="actual196000_terminal100_nine_thirteen_four_seventh_profiles";
 const rh=rn.map(n=>head(B.raw,n)),ah=head(B.actual,an),ra=examples(B.rawAudit),aa=examples(B.actualAudit),pa=examples(B.parentAudit);
 ck("three endpoints/six examples",ra.length===4&&aa.length===2&&pa.length===2);
 ck("full12 scalar",count(rh[0])===12&&norm(rh[0])===norm(ra[0]));
 ck("full17 physical",count(rh[1])===17&&norm(rh[1])===norm(ra[1]));
 ck("full21 actual",count(ah)===21&&norm(ah)===norm(aa[0]));
 const rows=def(B.raw,"NineThirteenFourSeventhAncestorRows"),res=def(B.raw,"NineThirteenFourSeventhAncestorResult");
 const rowCall=/NineThirteenFourSeventhAncestorRows\s+\(u 6\)\s+\(q 6\)\s+\(s 6\)\s+\(carry q \(K - 6\)\)\s+\(carry s \(J - 7\)\)/;
 const lambda="((fun (u q s z e : Nat) =>\n"+rows+") (u 6) (q 6) (s 6) (carry q (K - 6)) (carry s (J - 7)))";
 const expandedRes=res.replace(rowCall,lambda);
 ck("full scalar expanded result",norm(rh[0].replace("NineThirteenFourSeventhAncestorRows u q s z e","("+rows+")"))===norm(ra[2]));
 ck("full physical expanded result",norm(rh[1].replace("NineThirteenFourSeventhAncestorResult s q u J K","("+expandedRes+")"))===norm(ra[3]));
 const old=split(head(B.parent,pn)),oldA=split(pa[1]),now=split(ah),nowA=split(aa[1]),nr=top(now.result),nar=top(nowA.result);
 ck("original21 complete header unchanged",norm(now.binders)===norm(old.binders)&&norm(nowA.binders)===norm(oldA.binders)&&norm(now.binders)===norm(nowA.binders));
 ck("entire old source conclusion literal",unparen(nr[0])===unparen(old.result));
 ck("entire old expanded conclusion literal",unparen(nar[0])===unparen(oldA.result));
 const ow=exbody(project(old.result,[1,1,2])),oaw=exbody(project(oldA.result,[1,1,2]));
 const newW=top(exbody(nr[1])),newAW=top(exbody(nar[1]));
 ck("entire SAME old source witness literal",unparen(newW[0])===unparen(ow));
 ck("entire SAME old expanded witness literal",unparen(newAW[0])===unparen(oaw));
 const sourceConditional=unparen(newW[1]);
 const resultCall=/NineThirteenFourSeventhAncestorResult\s+\(columnSum e J\)\s+\(columnSum a K\)\s+\(columnSum p L\)\s+J K/;
 const resultLambda="((fun (s q u : Nat → Nat) (J K : Nat) =>\n"+expandedRes+") (columnSum e J) (columnSum a K) (columnSum p L) J K)";
 ck("entire new expanded SAME-witness conditional",norm(sourceConditional.replace(resultCall,resultLambda))===norm(unparen(newAW[1])));
 const selected=project(ow,[2]),matched=project(ow,[1,1,1,1,2]),base=project(ow,[1,1,1,1,1,1]),choices=project(old.result,[1,2]);
 ck("selected SAME Q5/S5/backS6",selected.includes("columnSum a K 5 = 4")&&selected.includes("columnSum e J 5 = 11")&&selected.includes("carry (columnSum e J) (J - 6) = 1"));
 ck("original matched widths",matched.includes("8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L"));
 ck("original canonical tuple/history scope",base.startsWith("Canonical (orbit 196 (T - 7)) a K")&&base.includes("Canonical (orbit 196 (T - 8)) e J")&&base.includes("AncestorHistory (columnSum e J) (columnSum a K) (columnSum p L) J K L"));
 ck("original U6 choice projection",choices.includes("columnSum p L 6 = 5 ∨ columnSum p L 6 = 6 ∨ columnSum p L 6 = 7"));
 ck("new result uses same original carries",res.includes("carry q 7 = carry q (K - 6)")&&res.includes("carry s 7 = 1")&&res.includes("(carry s (J - 7))"));
 ck("single SAME witness choice",B.actual.includes("⟨a, K, e, J, b, H, hWitness⟩ := hOld.1.1.2")&&B.actual.includes("refine ⟨a, K, e, J, b, H, hWitness, ?_⟩"));
 ck("correct active map domains",B.actual.includes("hMapS 6 h6K")&&B.actual.includes("hMapQ 6 h6L")&&B.actual.includes("hJ7 hK7 hFlat hGrow hMapS6 hMapQ6"));
 ck("original21 has no global/extra low premise",!now.binders.includes("hpal")&&!now.binders.includes("hD3")&&!now.binders.includes("hD6")&&now.binders.includes("hD2"));
 ck("full accepted balance hypotheses read",B.generic.includes("(hB : 1 ≤ B) (hB8 : B ≤ 8)")&&B.generic.includes("(hp : p < 2) (ha : a < 19) (hz : z < 2) (hr : r < 2)")&&B.generic.includes("a = B+9*z ∧ carry a p = z"));
 ck("exact balance A4/Bdifference application",B.raw.includes("4 (u 6 - 4) 0 (q 6) (carry q (K - 6)) (carry q (K - 7))")&&B.raw.includes("hDifference.1 hDifference.2.1 (by decide)"));
 ck("explicit strict coefficient/bit casts",B.raw.includes("Nat.lt_succ_of_le (hq.2.2.1 6 h6K)")&&B.raw.includes("Nat.lt_succ_of_le hQBit6")&&B.raw.includes("Nat.lt_succ_of_le hQBit7"));
 ck("correct reverse orientation",B.raw.includes("carry q (K - 6) := hQBack6.symm")&&B.raw.includes("hPrevious hEmitBalance hReverse"));
 ck("S/Q carry7 equations original",B.raw.includes("change (q 6 + carry q 6) / 10 = carry q (K - 6)")&&B.raw.includes("exact hBalanced.2")&&B.raw.includes("change (s 6 + carry s 6) / 10 = 1"));
 ck("original delays and flat mode",B.raw.includes("folded_delay_update q K 5 h5K")&&B.raw.includes("folded_emission_overflow q K 6 h6K hGrow")&&B.raw.includes("folded_emission_no_overflow s J 6 h6J hs.2.2.2.1 hFlat"));
 ck("six matched rows exact",rows.includes("u = 5 ∧ q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0")&&rows.includes("u = 5 ∧ q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1")&&rows.includes("u = 6 ∧ q = 2 ∧ s = 10 ∧ z = 0 ∧ e = 1")&&rows.includes("u = 6 ∧ q = 11 ∧ s = 15 ∧ z = 1 ∧ e = 0")&&rows.includes("u = 7 ∧ q = 3 ∧ s = 11 ∧ z = 0 ∧ e = 0")&&rows.includes("u = 7 ∧ q = 12 ∧ s = 15 ∧ z = 1 ∧ e = 1"));
 ck("full axiom requests",rn.every(n=>B.raw.includes("#print axioms "+n)&&B.rawAudit.includes("#print axioms "+n))&&B.actual.includes("#print axioms "+an)&&B.actualAudit.includes("#print axioms "+an));
 ck("audit scopes include new raw declarations",B.rawAudit.includes("open P196.Direct196Nongrowth.Earlier000NineThirteenFourSeventhAncestors")&&B.actualAudit.includes("open P196.Direct196Nongrowth.Earlier000NineThirteenFourSeventhAncestors")&&B.actualAudit.includes("open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization"));
 ck("no unproved/native/unsafe shortcuts",["raw","rawAudit","actual","actualAudit"].every(k=>!/(^|\s)(sorry|admit|axiom|native_decide|by_contra)(\s|$)/m.test(B[k])));
 return {status:out.every(x=>x.pass)?"PASS_SOURCE_API_ONLY":"REVIEW_OBSERVATION_FAILURE_PRESERVED",checks:out,counts:{passed:out.filter(x=>x.pass).length,total:out.length,endpoints:3,examples:6},retained_lengths:{parent_source:unparen(old.result).length,parent_expanded:unparen(oldA.result).length,same_witness:unparen(ow).length,same_witness_expanded:unparen(oaw).length},complete_types:{raw:rh,actual:ah},derived_projections:{selected,matched,base,choices},verification:{native:0,parser:0,accepted_provider_replay:0,finite_enumeration:0}};
}
