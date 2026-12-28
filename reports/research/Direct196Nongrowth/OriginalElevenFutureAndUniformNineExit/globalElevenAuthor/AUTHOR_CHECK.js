return function check(input){
 const{H,U}=new Function(input.utilities+"return{H,U};")(),b=input.bodies,checks=[];
 const eq=(label,a,c)=>{const pass=JSON.stringify(a)===JSON.stringify(c);checks.push({label,pass});if(!pass)throw Error(label);};
 const norm=s=>s.replace(/\s+/g," ").trim(), sigs={};
 for(const[k,raw]of Object.entries(b)){const p=H.textPin(raw),q=input.pins[k];eq(k+" exact whole source",[p.bytes,p.sha256,p.git_blob],[q.bytes,q.sha256,q.git_blob]);}
 for(const[k,name]of Object.entries(input.expected.apiNames)){sigs[k]=U.signature(b[k],name);eq(k+" full arity",sigs[k].names.length,input.expected.apiArities[k]);}
 for(const k of ["future","fourth"]){
  eq(k+" exact original8 inputs",sigs[k].names,input.expected.originalNames);
  const au=U.signature(b[k+"Audit"].replace("example","theorem imported_audit"),"imported_audit");
  eq(k+" entire imported audit type",norm(au.source_type),norm(sigs[k].source_type));
  eq(k+" complete audit application",b[k+"Audit"].includes("t ell W d e g hCommon hK3"),true);
  eq(k+" one public theorem",b[k].match(/^theorem /gm)?.length,1);
  eq(k+" no hole or added axiom",/\b(?:sorry|admit|axiom|unsafe)\b/.test(b[k]+"\n"+b[k+"Audit"]),false);
  eq(k+" exact continuation projection",b[k].includes("hOld.1.1.1.1.1.1.1"),true);
 }
 eq("uniform parent retained literally",b.future.includes(input.expected.uniformBranch),true);
 eq("whole first endpoint retained in second",norm(sigs.fourth.returnType).startsWith(norm(sigs.future.returnType)),true);
 eq("one SAME history parent call",b.future.includes("global_not_nine_fifteen_nine_uniform_exit t ell W d e g hCommon hK3"),true);
 eq("second SAME history parent call",b.fourth.includes("global_not_nine_fifteen_eleven_future t ell W d e g hCommon hK3"),true);
 eq("seven prefix arguments",norm(b.future).includes("(columnSum g W) W hAdmG (by omega) hgrow ⟨hEleven, hTwo, hG2⟩ hGHigh"),true);
 eq("seven future-port arguments",norm(b.future).includes("(columnSum e ell) ell hAdmE (by omega) hCE ⟨hE0, hE1, hE2⟩ hGuard"),true);
 eq("fifteen reflected-bound arguments",norm(b.fourth).includes("u (T u L) (R u L) L 4 hu hT hR (by omega) hcU hcT rfl rfl hLow hReflected"),true);
 eq("whole specialized reflected result",sigs.reflectedBounds.returnType.replace(/\bv\b/g,"(T u L)").replace(/\br\b/g,"(R u L)").replace(/\bi\b/g,"4"),input.expected.fourthResult);
 eq("specialized definition literal",b.fourth.includes(input.expected.fourthResult),true);
 eq("actual k3 guard supply",b.future.includes("hProfiled.three (by rfl) 2 (by omega)"),true);
 eq("actual k3 zero supply",b.future.includes("hRun.literal_carries t ell 3 d e"),true);
 eq("correct E3 plus two balance",b.future.includes("columnSum e ell 3 + 2 = Q u L 3"),true);
 return{schema:"root370-original-eleven-combined-author-report-v1",status:"SOURCE_REVIEW_PASS_UNCOMPILED",checks,findings:input.findings,selected:{future:input.pins.future,futureAudit:input.pins.futureAudit,fourth:input.pins.fourth,fourthAudit:input.pins.fourthAudit},constructionHistory:input.history,comparisons:1,failedComparisons:0,sourceEditsAfterFreeze:0,native:0};
};