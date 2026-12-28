function checkK3FourteenAuditLayout433(I,U){
 const checks=[],req=(id,pass)=>checks.push({id,pass:!!pass}),raw=s=>U.rawIdentity(U.utf8Encode(s,33554432)),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const key of ["source","audit","first_checker","corrected_checker","first_result"])req("whole-identity:"+key,same(raw(I[key].body),I[key].record));
 const old=JSON.parse(I.first_result.body);req("single-original-failure",old.check_count===239&&old.failed.length===1&&old.failed[0].id==="full-eight-audit");
 const z=I.span,before=I.first_checker.body,after=I.corrected_checker.body;
 req("forward-exact-span",before.slice(z.position,z.position+z.remove.length)===z.remove&&before.slice(0,z.position)+z.insert+before.slice(z.position+z.remove.length)===after);
 req("reverse-exact-span",after.slice(z.position,z.position+z.insert.length)===z.insert&&after.slice(0,z.position)+z.remove+after.slice(z.position+z.insert.length)===before);
 const ep="global_not_nine_three_nongrowing_without_fourteen",s=I.source.body,a=I.audit.body,start=s.indexOf("theorem "+ep),end=s.indexOf(" := by",start),header=s.slice(start,end),expected="example "+header.slice(header.indexOf("(t ell W : Nat)"))+" :=\n  "+ep+"\n    t ell W d e g hCommon hK3";
 req("full-eight-audit",a.includes(expected));
 const failed=checks.filter(x=>!x.pass);
 return{schema:"p196-root179-k3-fourteen-focused-audit-layout-checks-v1",status:failed.length?"FAIL_FOCUSED":"PASS_FOCUSED_ONLY",checks,failed,closed_original_predicates:["full-eight-audit"],source_changed:false,audit_changed:false,corrected_main_invocations:0,check_count:checks.length};
}
