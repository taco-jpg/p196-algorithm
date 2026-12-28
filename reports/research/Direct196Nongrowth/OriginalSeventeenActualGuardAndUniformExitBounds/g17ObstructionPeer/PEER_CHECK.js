return function check(input){
 const{H,U}=new Function(input.utilities+"return{H,U};")(),checks=[];
 const eq=(name,a,b)=>{const pass=JSON.stringify(a)===JSON.stringify(b);checks.push({name,pass});if(!pass)throw Error(name);},norm=s=>s.replace(/\s+/g," ").trim();
 for(const k of ["source","audit","foundation","double","prefix"]){const p=H.textPin(input[k]),q=input.expected[k];eq(k+" exact body",[p.bytes,p.sha256,p.git_blob],[q.bytes,q.sha256,q.git_blob]);}
 const sig=U.signature(input.source,"growing_seventeen_nine_future_guard_impossible");
 eq("full9",sig.names,input.names);
 const au=U.signature(input.audit.replace("example","theorem peer_audit"),"peer_audit");
 eq("entire imported type",norm(sig.source_type),norm(au.source_type));
 eq("audit nine applied arguments",norm(input.audit).includes("g W hg hRoom hGrow hPrefix hSeventeen hNine hGuard"),true);
 eq("exact three imports",input.source.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums","import P196.Direct196Nongrowth.Double","import P196.Direct196Nongrowth.GrowingElevenTwoSevenHighPrefix"]);
 eq("no holes/custom axioms",/\b(?:sorry|admit|axiom|unsafe)\b/.test(input.source+"\n"+input.audit),false);
 eq("one public theorem",input.source.match(/^theorem /gm)?.length,1);
 eq("one private lemma",input.source.match(/^private theorem /gm)?.length,1);
 eq("guard helper full5",U.signature(input.source,"lower_one_guard_excludes_seven_eight").names.length,5);
 eq("reused prefix full7",U.signature(input.prefix,"growing_eleven_two_seven_high_prefix").names.length,7);
 eq("reused residue exclusion full4",U.signature(input.double,"double_guard_excludes_three").names.length,4);
 for(const[n,a]of [["carry_bounded",3],["folded_carry_transition",5],["next_column_overflow_interior",7]])eq(n+" explicit header binder count",U.signature(input.foundation,n).names.length,a);
 eq("carry bound dependent index and proof",norm(U.signature(input.foundation,"carry_bounded").returnType).startsWith("∀ i, i ≤ L →"),true);
 eq("strict room derived inside proof",input.source.includes("have hRoom4 : 4 < W := by omega"),true);
 eq("current reflected bit not selected",input.source.includes("have hInner := carry_bounded g W hg.2.2.1 (W - 4)"),true);
 eq("future guard literal width",sig.binderText.includes("((W + 1) - 5)"),true);
 return{schema:"root370-g17nine-selected-peer-report-v1",status:"SOURCE_REVIEW_PASS_UNCOMPILED",checks,findings:input.findings,source:input.expected.source,audit:input.expected.audit,authorComplete:input.authorComplete,comparisons:1,failedComparisons:0,sourceEdits:0,native:0};
};