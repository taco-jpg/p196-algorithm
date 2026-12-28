function reviewHeadR3(I,H,U){
 const observations=[];function ok(name,value,evidence){observations.push({name,status:value?"PASS":"FAIL",evidence});if(!value)throw Object.assign(Error(name),{observations});}
 for(const key of ["source","audit","parent","foundation"]){const p=H.textPin(I[key]),expected=I[key+"Pin"];ok("exact_"+key,JSON.stringify(p)===JSON.stringify(expected),p);}
 const a=U.signature(I.parent,I.publicName),b=U.signature(I.source,I.publicName);
 ok("public_full17_literal",a.header===b.header&&b.names.length===17,b.names);
 const marker="private theorem last_carry",oldPrefix=I.parent.slice(0,I.parent.indexOf(marker));
 ok("old_scalar_region_literal",I.source.slice(0,I.source.indexOf(I.privateHelpers))===oldPrefix,"HeadCases and all8 scalar helpers/scalar_head_cases/imports/options unchanged.");
 ok("old_physical_helpers_literal",I.parent.slice(I.parent.indexOf(marker),a.start)===I.source.slice(I.source.indexOf(marker),b.start),"last_carry/penultimate_carry and original public doc unchanged.");
 ok("audit_unchanged",I.auditPin.git_blob==="9d445dde79b127b3912a4301acd3f7513e909ee2","Exact prior full-type audit retained.");
 const qa=I.parent.match(/^#(?:check|print).*$/gm),qb=I.source.match(/^#(?:check|print).*$/gm);
 ok("queries_unchanged",JSON.stringify(qa)===JSON.stringify(qb),qa);
 for(const c of I.newClaims){const s=U.signature(I.source,c.name);ok(c.name+"_arity",s.names.length===c.fullArity,{type:s.source_type,argument:c.argument});}
 for(const[label,text]of I.criticalBindings)ok("binding_"+label,I.source.includes(text),text);
 for(const[f,n]of [["G",1],["E",1],["Q",1],["G",2],["E",2],["Q",2]]){const width=f==="G"?"W":"L";ok("bound_"+f+n,I.source.includes("h"+f+"bound ("+width+" - "+n+") (Nat.sub_le "+width+" "+n+")"),"Exact Nat.sub_le index");}
 const oldBody=I.parent.slice(a.end),newBody=I.source.slice(b.end);
 ok("physical_arithmetic_calls", (oldBody.match(/by omega/g)||[]).length===40&&(newBody.match(/by omega/g)||[]).length===4,"Only early W,L and incoming_columns0/1 goals retain omega.");
 ok("full_caller_names",JSON.stringify(b.names)===JSON.stringify(["t","L","W","d","e","g","ht","hcan","hfirst","hpal","hfinal","hlow","hg","hgrow","hlater","hfull","hnine"]),b.names);
 ok("no_unjustified_axioms",!/\b(sorry|admit|axiom|native_decide)\b/.test(I.source),"No proof placeholders or new axioms.");
 return{schema:"root370-head-r3-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:observations.length,findings:8,observations,comparisons:1,source_edits:0,audit_edits:0,native:0,old_scalar_replay:0,performance_measurement:false,hotspot_identified:false,scope:"Exact same full17 and audit; three new narrow natural-number lemmas plus physical proof rewrites. All old scalar code remains literal."};
}