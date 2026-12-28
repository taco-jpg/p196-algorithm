function checkSixEightSharpCompact(input){
 const {H,U,T}=new Function(input.engine+input.parser+"return{H,U,T};")(),checks=[];
 function ck(id,b){if(!b)throw Error(id);checks.push({id,status:"PASS"});}
 const s=input.source,p=input.parent,a=input.audit,pa=input.parentAudit,d=input.delta;
 ck("source_pin",H.textPin(s).git_blob===input.sourcePin.git_blob);
 ck("audit_pin",H.textPin(a).git_blob===input.auditPin.git_blob);
 ck("parent_pin",H.textPin(p).git_blob===d.predecessor.git_blob);
 let inverse=s;
 for(const c of [...d.changes].reverse()){const marker=c.new||c.anchor;ck("inverse_unique."+c.label,inverse.split(marker).length===2);inverse=c.new?inverse.replace(c.new,c.old):inverse.replace(c.anchor,c.old+c.anchor);}
 ck("whole_inverse",inverse===p);
 ck("five_changes",d.changes.length===5);
 for(const [name,n]of[["six_seven_eight_profiles",24],["six_seven_eight_older_profiles",32]]){
 const ns=U.signature(s,name),ps=U.signature(p,name);
 ck(name+".arity",ns.names.length===n);ck(name+".literal_domain",ns.binderText===ps.binderText);
 }
 const name="six_seven_eight_profiles",nd=U.decl(s,name),pd=U.decl(p,name);
 ck("full24_literal_proof",nd.slice(nd.indexOf(":="))===pd.slice(pd.indexOf(":=")));
 ck("full32_literal_type",U.signature(s,"six_seven_eight_older_profiles").header===U.signature(p,"six_seven_eight_older_profiles").header);
 ck("audit_exact_removal",pa.split(d.audit_removed_row).length===2&&pa.replace(d.audit_removed_row,"")===a);
 const ns=U.signature(s,"narrow_six_seven_eight_profiles"),ps=U.signature(p,"narrow_six_seven_eight_profiles");
 ck("scalar_domain_literal",ns.binderText===ps.binderText);
 function rows(t){const fields=T.split(T.strip(t),"∧");if(fields.length!==5)throw Error("scalar fields");return T.split(T.strip(fields[4]),"∨").map(x=>T.strip(x));}
 const nr=rows(ns.returnType),pr=rows(ps.returnType);
 ck("three_rows",nr.length===3&&pr.length===4);for(const [i,j]of[[0,0],[1,1],[2,3]])ck("retained_row."+i,nr[i]===pr[j]);
 const helper=U.signature(s,"narrow_high_small_last_carry");
 ck("helper_full10",helper.names.length===10);
 ck("helper_result",T.strip(helper.returnType)==="bn=1");
 const scalar=U.decl(s,"narrow_six_seven_eight_profiles");
 ck("helper_exact_application",scalar.includes("_hB.1 _hB.2.1 _hB.2.2.1 _hB.2.2.2.2.1 hFBound _hBMap"));
 ck("helper_exact_proof",U.decl(s,"narrow_high_small_last_carry").endsWith("by\n  omega\n")||U.decl(s,"narrow_high_small_last_carry").endsWith("by\n  omega"));
 const mn=U.decl(s,"six_seven_eight_older_profiles"),mp=U.decl(p,"six_seven_eight_older_profiles");
 ck("full32_rows_projection",mn.includes("have hRows := hBase.2.2.2.2"));
 ck("full32_literal_tail",mn.slice(mn.indexOf("  have hKBack :"))===mp.slice(mp.indexOf("  have hKBack :")));
 for(const n of d.other_private_declarations_literal)ck("private_literal."+n,U.decl(s,n)===U.decl(p,n));
 ck("imports_literal",JSON.stringify(s.match(/^import .+$/gm))===JSON.stringify(p.match(/^import .+$/gm)));
 ck("options_literal",JSON.stringify(s.match(/^set_option .+$/gm))===JSON.stringify(p.match(/^set_option .+$/gm)));
 const clean=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("no_holes_or_unjustified_axioms",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(clean));
 ck("linear_delta_status",input.linearReport.status==="PASS_EXACT_INTEGER_IMPLICATION_CHECKS_NOT_NATIVE");
 ck("linear_delta_count",input.linearReport.implications===3&&input.linearReport.counterexample_clauses===7);
 ck("linear_delta_all_pass",input.linearReport.checks.length===7&&input.linearReport.checks.every(x=>x.pass===true));
 return{schema:"p196-six-eight-sharp-compact-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",check_count:checks.length,checks,source:input.sourcePin,audit:input.auditPin,reused_old_independent:[754,18],new_linear_implications:3,new_linear_checks:7,old_suite_executions:0,native_executions:0};
}