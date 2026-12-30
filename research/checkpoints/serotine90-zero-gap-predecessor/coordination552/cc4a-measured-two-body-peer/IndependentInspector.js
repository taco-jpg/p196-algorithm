function inspectCC4ARepair(inputs,E,B,D){
 const checks=[];const check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail?{detail}:{})});
 const o=inputs.original,s=inputs.selected,a=inputs.audit,d=inputs.delta,fail=inputs.failure,log=inputs.log;
 let f=o;for(const p of d.patches){check("unique original patch "+p.declaration,f.split(p.before).length===2);f=f.replace(p.before,p.after);}check("whole two-body forward identity",f===s);
 let inv=s;for(const p of [...d.patches].reverse())inv=inv.replace(p.after,p.before);check("whole two-body inverse identity",inv===o);
 check("both private names/order retained",Array.from(o.matchAll(/^private theorem (\w+)/gm),m=>m[1]).join("|")===Array.from(s.matchAll(/^private theorem (\w+)/gm),m=>m[1]).join("|"));
 const declarations=[];for(const p of d.patches){const x=E(o,"private theorem "+p.declaration),y=E(s,"private theorem "+p.declaration);check(p.declaration+" whole private header/result",x.header===y.header&&x.result===y.result);declarations.push({name:p.declaration,visibility:"private",header:y.header,result:y.result});}
 const names=["flat_one_ten_ancestor_sources","flat_one_then_growing_one_lower_two"],counts=[14,11];
 const canon=x=>x.replace(/\s+/g," ").trim();
 for(let i=0;i<names.length;i++){const x=E(o,"theorem "+names[i]),y=E(s,"theorem "+names[i]);check(names[i]+" complete header/result retained",x.header===y.header&&x.result===y.result);check(names[i]+" input count",B(y.header).length===counts[i],String(B(y.header).length));declarations.push({name:names[i],visibility:"public",header:y.header,result:y.result,input_names:B(y.header)});}
 check("entire original public and remaining private suffix literal",o.slice(o.indexOf("\ntheorem flat_one_ten_ancestor_sources"))===s.slice(s.indexOf("\ntheorem flat_one_ten_ancestor_sources")));
 check("imports options definition and first private declaration prefix literal",o.slice(0,o.indexOf(":= by",o.indexOf("private theorem zero_back_one_ten_source"))+5)===s.slice(0,s.indexOf(":= by",s.indexOf("private theorem zero_back_one_ten_source"))+5));
 const def=D(s,"TenEightEightAncestorFifthCases");check("definition unchanged",def===D(o,"TenEightEightAncestorFifthCases"));
 let n=0;const examples=a.replace(/^example\b/gm,()=>`theorem audit${n++}`);check("three full audit examples",n===3);
 const x=E(s,"theorem "+names[0]),y=E(s,"theorem "+names[1]),ex=[0,1,2].map(i=>E(examples,"theorem audit"+i));
 check("first complete named audit",canon(x.header)===canon(ex[0].header)&&canon(x.result)===canon(ex[0].result));
 check("first complete expanded audit",canon(x.header)===canon(ex[1].header)&&canon(def)===canon(ex[1].result));
 check("second complete audit",canon(y.header)===canon(ex[2].header)&&canon(y.result)===canon(ex[2].result));
 check("full audit identity retained",inputs.identities.audit.git_blob===d.unchanged_full_audit.git_blob&&inputs.identities.audit.bytes===1677);
 check("original receipt source identity",fail.source.identity.git_blob===inputs.identities.original.git_blob);
 check("original only failed strict compile",fail.stages.length===1&&fail.stages[0].stage==="compile"&&fail.stages[0].returncode===1);
 check("original exact log identity",fail.stages[0].log.identity.git_blob===inputs.identities.log.git_blob);
 check("both measured omega failures retained",log.includes(".lean:25:2: error: omega")&&log.includes(".lean:34:2: error: omega"));
 check("error-recovery sorryAx rejected",log.includes("sorryAx")&&fail.status==="FAILED_OR_INTERRUPTED");
 check("no new unchecked escape",!/\b(sorry|admit|axiom|native_decide)\b/.test(s.replace(/^#print axioms.*$/gm,"")));
 check("unchanged heartbeat and async constraints",s.includes("set_option maxHeartbeats 400000")&&s.includes("set_option Elab.async false")&&s.includes("set_option autoImplicit false"));
 return {schema:"p196.independent-cc4a-two-body-review.v1",status:checks.every(c=>c.pass)?"PASS_SOURCE_API_ONLY":"SOURCE_REVIEW_OBSTRUCTION",passed:checks.filter(c=>c.pass).length,total:checks.length,native_calls:0,parser_calls:0,checks,declarations,audit_examples:ex.map(z=>({header:z.header,result:z.result})),expanded_definition:def};
}
