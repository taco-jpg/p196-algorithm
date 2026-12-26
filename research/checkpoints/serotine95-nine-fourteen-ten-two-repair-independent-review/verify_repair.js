function reviewNineFourteenRepair(input,U,G) {
 const checks=[],ck=(id,pass)=>checks.push({id,pass:pass===true});
 const pin=s=>{const b=U.utf8encode(s);return{bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const decl=s=>[...s.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z0-9_]+)/mg)].map((m,i,all)=>{const body=s.slice(m.index,all[i+1]?.index??s.length);return{name:m[1],body,header:body.slice(0,body.indexOf(":="))};});
 const old=decl(input.before),now=decl(input.after),name="growing_five_after_affine_six";
 ck("27 declaration order",eq(old.map(x=>x.name),now.map(x=>x.name))&&old.length===27);
 for(let i=0;i<old.length;i++){ck("same signature "+old[i].name,old[i].header===now[i].header);if(old[i].name!==name)ck("whole unchanged declaration "+old[i].name,old[i].body===now[i].body);}
 const a=old.find(x=>x.name===name),b=now.find(x=>x.name===name);
 ck("sole complete body substitution",input.before.replace(a.body,b.body)===input.after);
 ck("whole inverse",input.after.replace(b.body,a.body)===input.before);
 ck("616 added bytes",pin(input.after).bytes-pin(input.before).bytes===616);
 ck("unchanged source prefix",input.before.slice(0,input.before.indexOf(a.body))===input.after.slice(0,input.after.indexOf(b.body)));
 ck("audit byte exact",input.oldAudit===input.audit);
 ck("old source origin",eq(pin(input.before),input.oldSourcePin));
 ck("new actual source origin",eq(pin(input.after),input.sourcePin));
 ck("actual unchanged audit",eq(pin(input.audit),input.auditPin));
 ck("observed original failure",input.diagnostic.includes("NineFourteenTenTwoIncomingProfile.lean:240:43: error: omega")&&input.diagnostic.includes("No usable constraints")&&input.diagnostic.includes("sorryAx"));
 ck("saved original not accepted",input.original.status==="TRANSCRIPT_VALID_NO_ACCEPTED_MODULE"&&input.original.accepted_module_count===0&&input.original.checks_failed===0);
 ck("one explicit survivor",b.body.includes("have hxNine : x = 9 := by")&&b.body.includes("exact ⟨rfl, hxNine, rfl, rfl⟩"));
 ck("same three binary splits",["c","e","f"].every(x=>b.body.includes("have h"+x+"Cases : "+x+" = 0 ∨ "+x+" = 1 := by omega")));
 ck("simplification confined to hypotheses",!b.body.includes("⊢")&&b.body.includes("at _hback _hout"));
 ck("no untrusted new form",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(input.after+"\n"+input.audit));
 ck("one public theorem",(input.after.match(/^theorem /mg)||[]).length===1);
 ck("one full imported audit",(input.audit.match(/^example\b/mg)||[]).length===1);
 const endpoint=input.prior.endpoints[0],type=input.prior.full_public_types[endpoint];
 ck("literal original full type retained",input.after.includes(type)&&input.audit.includes(input.prior.full_expanded_types[endpoint]));
 ck("unchanged full ten caller",input.prior.explicit_argument_counts[endpoint]===10);
 ck("prior genuine source review",input.prior.status==="SOURCE_API_PASS_NATIVE_PENDING"&&input.prior.independent_of_source_author===true&&input.prior.checks_failed===0);
 const failed=checks.filter(x=>!x.pass);
 return{status:failed.length?"BLOCKED":"SOURCE_API_PASS_NATIVE_PENDING",checks,checks_passed:checks.length-failed.length,checks_failed:failed.length,blockers:failed.map(x=>x.id),delta:{declaration:name,before:a.body,after:b.body,full_inverse:true},operations:{native_executions:0,scalar_census_reruns:0,original_endpoint_requests:0,source_or_audit_edits:0},original196_status:"UNDECIDED"};
}