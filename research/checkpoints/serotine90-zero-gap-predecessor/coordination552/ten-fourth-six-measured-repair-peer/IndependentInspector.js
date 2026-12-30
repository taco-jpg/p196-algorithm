function inspectTenFourthSix(inputs,E,B){
 const checks=[];const check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail?{detail}:{})});
 const o=inputs.original,s=inputs.selected,a=inputs.audit,d=inputs.delta,fail=inputs.failure,log=inputs.log;
 let f=o;for(const e of d.edits){check("unique original edit "+checks.length,f.split(e.old).length===2);f=f.replace(e.old,e.new);}check("whole four-edit forward identity",f===s);
 let inv=s;for(const e of [...d.edits].reverse())inv=inv.replace(e.new,e.old);check("whole inverse identity",inv===o);
 const names=["ten_six_fifth_ports","two_reverse_zero_sixth_high","physical_ten_six_fifth_ports","physical_ten_six_sixth_high"];
 const counts=[13,14,6,9];const canon=x=>x.replace(/\s+/g," ").trim();
 const def=inputs.fifthDefinition.replace(/\bg3\b/g,"10").replace(/\bg4\b/g,"6");
 const expand=x=>x.replaceAll("TenElevenFifthResult u L 10 6","("+def+")");
 let an=0;const audits=a.replace(/^example\b/gm,()=>`theorem audit${an++}`);
 check("four complete audit examples",an===4);
 const declarations=[];
 names.forEach((n,i)=>{
  const p=E(o,"theorem "+n),q=E(s,"theorem "+n),ae=E(audits,"theorem audit"+i);
  check(n+" complete original header/result retained",p.header===q.header&&p.result===q.result);
  check(n+" original input count",B(q.header).length===counts[i],String(B(q.header).length));
  check(n+" independent complete audit expansion",canon(expand(q.header))===canon(ae.header)&&canon(expand(q.result))===canon(ae.result));
  declarations.push({name:n,input_names:B(q.header),original_header:p.header,selected_header:q.header,result:q.result,expanded_header:expand(q.header),expanded_result:expand(q.result),audit_header:ae.header,audit_result:ae.result});
 });
 check("exact import/options/preamble",o.slice(0,o.indexOf("private theorem"))===s.slice(0,s.indexOf("private theorem")));
 check("exact axiom command suffix",o.slice(o.indexOf("#print axioms"))===s.slice(s.indexOf("#print axioms")));
 check("no new unchecked proof escape",!/\b(sorry|admit|axiom|native_decide)\b/.test(s.replace(/^#print axioms.*$/gm,"")));
 check("unchanged full audit identity",inputs.identities.audit.git_blob===d.full_audit.git_blob&&inputs.identities.audit.bytes===5297);
 check("original failed source selected in receipt",fail.source.identity.git_blob===inputs.identities.original.git_blob);
 check("original sole failed compile retained",fail.stages.length===1&&fail.stages[0].stage==="compile"&&fail.stages[0].returncode===1);
 check("original exact log identity",fail.stages[0].log.identity.git_blob===inputs.identities.log.git_blob);
 check("all four original diagnostics retained",[(112),(153),(159),(165)].every(l=>log.includes(".lean:"+l+":4: error:")));
 check("recovery sorryAx remains rejected history",log.includes("sorryAx")&&fail.status==="FAILED_OR_INTERRUPTED");
 check("four local typed replacement blocks only",d.edits.length===4&&d.edits.every(e=>e.new.includes("have h")&&e.new.includes("Named")));
 return {schema:"p196.independent-measured-four-alias-source-review.v1",status:checks.every(c=>c.pass)?"PASS_SOURCE_API_ONLY":"SOURCE_REVIEW_OBSTRUCTION",passed:checks.filter(c=>c.pass).length,total:checks.length,native_calls:0,parser_calls:0,provider_replays:0,checks,declarations};
}
