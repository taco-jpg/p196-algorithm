function reviewActualBridge(i){
 const{H,U,T}=new Function(i.engine+i.parser+"return {H,U,T};")(),checks=[];
 function ck(id,p){checks.push({id,pass:!!p});if(!p)throw Error(id);}
 for(const[k,v]of Object.entries(i.bodies))ck("exact "+k,H.textPin(v).git_blob===i.pins[k].git_blob);
 const s=i.bodies.source,a=i.bodies.audit,g=i.bodies.generic,f=i.bodies.foundation;
 ck("sole supplier",s.match(/^import .+$/gm).join("\n")==="import P196.Direct196Nongrowth.GroupThreeXWholeWordPredecessorObstruction");
 ck("no proof escape",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(T.strip(s+"\n"+a)));
 const h=U.signature(s,"actual196_nine_prefix_excluded");
 ck("complete domain",h.names.join(",")==="t,d,L,hc,hL");
 ck("actual196 canonical and width9",h.binderText.includes("(orbit 196 t)")&&h.binderText.includes("9 ≤ L"));
 ck("exact negative nine-prefix",T.compact(h.returnType).endsWith(T.compact("≠ [10,5,12,11,4,9,13,5,0]")));
 const ar=a.slice(a.indexOf("\nexample")+1,a.indexOf("\n#print axioms")).replace("example","theorem audit").replace(" :="," := by exact"),ah=U.signature(ar,"audit");
 ck("whole audit domain",T.compact(h.binderText)===T.compact(ah.binderText));
 ck("whole audit return",T.compact(h.returnType)===T.compact(ah.returnType));
 ck("full explicit application",ar.includes(".actual196_nine_prefix_excluded t d L hc hL"));
 const gh=U.signature(g,"nine_column_prefix_impossible");
 ck("generic complete domain",gh.names.join(",")==="q,L,ha,hL,hp");
 ck("generic contradiction",T.compact(gh.returnType)==="False");
 ck("generic exact target",T.compact(gh.binderText).includes("[10,5,12,11,4,9,13,5,0]"));
 const apis={};for(const n of["numeric196_width_bounds","canonical_admissible","representation_next","decimalLength_of_canonical","same_width_step_eq_iff_pair_sums","columnSum_symmetric"]){const x=U.signature(f,n);ck("public API "+n,x.names.length>0);apis[n]=x.source_type;}
 const markers=["by_cases hNine : L = 9","columnSum d 9 0 = 10","columnSum d 9 8 = 0","columnSum d 9 0 = columnSum d 9 8","have hTen : 10 ≤ L","cases t with","decimalLength 196 = 3 := by decide","DecimalWidthGrowth.numeric196_width_bounds t","let q := columnSum e W","representation_next (orbit 196 t) e q W he (fun _ _ => rfl)","Canonical (step (orbit 196 t)) d L","have hWidth : nextWidth q W = L","have hWidthBound : nextWidth q W ≤ W + 1","have hOldWidth : 9 ≤ W","rw [hWidth] at ha hrep","(step (orbit 196 t)) (step (orbit 196 t)) a d L ha hc).mp rfl","(hrep i hi).symm.trans (hColumns i hi)","nine_column_prefix_impossible q W hq hOldWidth","_ = [10,5,12,11,4,9,13,5,0] := hp"];
 for(const m of markers)ck("transport guard "+m,s.includes(m));for(let n=0;n<9;n++)ck("transport index "+n,s.includes("hJoin "+n+" (by omega)"));
 const findings=["Every actual time is retained; caller supplies only Canonical and nine visible columns.","Width9 fails by symmetry; larger output width forces predecessor width at least9.","The same actual predecessor/successor digits are joined with existing Foundation APIs; no reachability assumption is added.","Source/API inspection is not Lean compilation, replay, or axiom acceptance."];
 return{schema:"p196-actual196-nine-column-author-review-v1",status:"PASS_SOURCE_API_ONLY_UNCOMPILED",pins:i.pins,endpoint:h.source_type,generic:gh.source_type,apis,checks,passed:checks.length,failed:0,findings,findings_count:findings.length,native:0,old_census:0};
}