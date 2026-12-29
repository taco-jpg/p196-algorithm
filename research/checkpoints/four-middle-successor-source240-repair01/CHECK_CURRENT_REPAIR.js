function check240Repair01(input,U,H){
 const checks=[],cases=[];
 const check=(id,ok,detail)=>checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const old=U.decls(input.original),cur=U.decls(input.current),audit=U.decls(input.audit);
 const target="same_four_middle_low011_support";
 const extra=cur.filter(d=>!old.some(o=>o.name===d.name));
 const helpers=["four_middle_entry_arithmetic","four_middle_balance_arithmetic","four_middle_phase_bounds","four_middle_current_q_arithmetic","four_middle_terminal_cut","four_middle_matched_selection","four_middle_lower_selection","four_middle_upper_selection","four_middle_bit_choices","four_middle_fifteen_quotients"];
 check("original_pin",H.fingerprint(input.original).git_blob_sha1==="8bc1ea9df234dd34f460f7bfb9fd663ff0742e15");
 check("current_pin",H.fingerprint(input.current).git_blob_sha1==="cf4a3a98d520cb357f31ffef2784287d8bb98839");
 check("unchanged_complete_audit_pin",H.fingerprint(input.audit).git_blob_sha1==="fc750bfe4e75a970124aa9688e42231a51908825");
 check("old19",old.length===19);check("current29",cur.length===29);
 check("new_ten_names",eq(extra.map(d=>d.name),helpers));
 check("old_declaration_order",eq(cur.filter(d=>old.some(o=>o.name===d.name)).map(d=>d.name),old.map(d=>d.name)));
 for(const d of old){const n=cur.find(x=>x.name===d.name);check("header:"+d.name,n?.header===d.header);if(d.name!==target)check("body:"+d.name,n?.body===d.body);}
 const oldT=old.find(d=>d.name===target),newT=cur.find(d=>d.name===target);
 check("only_target_body_changed",oldT.body!==newT.body);
 check("old_target_omega_count",(oldT.body.match(/\bomega\b/g)||[]).length===35);
 check("current_target_no_omega",!/\bomega\b/.test(newT.body));
 for(const d of extra){
  check("private:"+d.name,d.private===true&&d.kind==="theorem");
  check("nat_only:"+d.name,/\bNat\b/.test(d.header)&&!/\b(Admissible|Matched|carry|nextColumns|P|U|W|L|i)\b/.test(d.header.replace(/\(W L j : Nat\)/,"(widthN lengthN indexN : Nat)").replace(/\bW\b/g,"widthN").replace(/\bL\b/g,"lengthN")));
  check("called_by_measured_body:"+d.name,new RegExp("\\b"+d.name+"\\b").test(newT.body));
 }
 let f=input.original;
 check("twenty_delta_groups",input.operations.length===20);
 for(const op of input.operations){
  check("forward_preimage:"+op.label,f.slice(op.offset_before,op.offset_before+op.before.length)===op.before);
  f=f.slice(0,op.offset_before)+op.after+f.slice(op.offset_before+op.before.length);
 }
 check("whole_forward",f===input.current);
 let r=input.current;
 for(const op of [...input.operations].reverse()){
  check("inverse_image:"+op.label,r.slice(op.offset_before,op.offset_before+op.after.length)===op.after);
  r=r.slice(0,op.offset_before)+op.before+r.slice(op.offset_before+op.after.length);
 }
 check("whole_inverse",r===input.original);
 const lines=(s,re)=>s.split("\n").filter(l=>re.test(l));
 check("imports_exact",eq(lines(input.current,/^import /),lines(input.original,/^import /)));
 check("options_exact",eq(lines(input.current,/^set_option /),lines(input.original,/^set_option /)));
 check("source_queries_exact",eq(lines(input.current,/^#(?:check|print axioms) /),lines(input.original,/^#(?:check|print axioms) /)));
 check("source_four_queries",lines(input.current,/^#(?:check|print axioms) /).length===4);
 check("audit_four_queries",lines(input.audit,/^#(?:check|print axioms) /).length===4);
 check("no_new_project_import",eq(lines(input.current,/^import /),["import OneEightLow111SmallSurvivorSuccessor"]));
 check("no_admission_shortcut",!/^\s*(?:axiom|unsafe theorem|opaque)\b/m.test(input.current)&&!/\b(?:sorry|admit)\b/.test(input.current));
 const pub=cur.filter(d=>!d.private&&d.kind==="theorem"),lit=audit.filter(d=>!d.private&&d.kind==="theorem");
 check("public18_17",eq(pub.map(d=>U.telescope(d.header).args.length),[18,17]));
 check("literal18_17",eq(lit.map(d=>U.telescope(d.header).args.length),[18,17]));
 check("wrapper_whole_body_exact",cur.find(d=>d.name==="same_small_low110_four_middle_reduction").block===old.find(d=>d.name==="same_small_low110_four_middle_reduction").block);
 check("old_wrapper_scalar_whole_exact",cur.find(d=>d.name==="four_middle_wrapper_selection").block===old.find(d=>d.name==="four_middle_wrapper_selection").block);
 const ms=input.markers.trimEnd().split("\n").map(s=>JSON.parse(s));
 const prefix=[{sequence:0,phase:"AFTER_IMPORTS",declaration:"OneEightLow111SmallSurvivorSuccessor"}];
 for(let k=0;k<old.length;k++){prefix.push({sequence:2*k+1,phase:"BEFORE_DECLARATION",declaration:old[k].name});if(old[k].name===target)break;prefix.push({sequence:2*k+2,phase:"AFTER_DECLARATION",declaration:old[k].name});}
 check("actual_marker_whole_pin",H.fingerprint(input.markers).git_blob_sha1==="0e4f44c88457ab75c41489b1092b73b7369a8294");
 check("actual_marker34_complete_records",ms.length===34&&ms.every((m,i)=>m.sequence===i));
 check("marker_exact_original_declaration_prefix",eq(ms,prefix));
 check("marker_last_before_target",ms.at(-1).sequence===33&&ms.at(-1).phase==="BEFORE_DECLARATION"&&ms.at(-1).declaration===target);
 const addCase=(kind,values,ok)=>{cases.push({kind,...values,pass:!!ok});check("scalar:"+kind+":"+cases.length,ok);};
 for(const base of [4,5])for(const d of [0,1]){const u=base+1,p=base+9*d;addCase("entry",{base,u,p,d},(u===5||u===6)&&base<=9&&p!==10);}
 for(const base of [4,5])for(const a of [0,1])for(const b of [0,1])for(const c of [0,1]){
  const u=base+1,q=8*u+4*a+2*b+c-37;
  addCase("balance",{base,u,q,a,b,c},q>=0&&q+29===8*base+4*a+2*b+c);
  if(!(a===1&&b===1&&c===1)){
   const ok=(base!==4||(q>=3&&q<=9))&&(base!==5||(q>=11&&q<=17))&&(q+29!==8*base||(a===0&&b===0&&c===0))&&(q+23!==8*base||(a===1&&b===1&&c===0));
   addCase("current_q",{base,q,a,b,c},ok);
  }
 }
 for(const base of [4,5]){
  for(let nextBase=0;nextBase<=9;nextBase++){const u=base+nextBase;addCase("phase_matched",{base,nextBase,u},3<=u&&u<=15);addCase("matched_selection",{base,nextBase,u},(u!==4||(base===4&&nextBase===0))&&(u!==9||base+nextBase===9)&&(u!==14||(base===5&&nextBase===9))&&u!==15);}
  const lowerU=base-1,upperU=base+10;
  addCase("phase_lower",{base,u:lowerU},3<=lowerU&&lowerU<=15);
  addCase("phase_upper",{base,u:upperU},3<=upperU&&upperU<=15);
  addCase("lower_selection",{base,u:lowerU},(lowerU!==4||base===5)&&!(lowerU===9||lowerU===14)&&lowerU!==15);
  addCase("upper_selection",{base,u:upperU},upperU!==4&&(!(upperU===9||upperU===14)||(base===4&&upperU===14))&&(upperU!==15||base===5));
 }
 for(const bit of [0,1])addCase("bit_choices",{bit},bit===0||bit===1);
 for(const a of [0,1])for(const b of [0,1]){const t=10+a,r=1+2*a+b;addCase("fifteen_quotients",{t,r,a,b},Math.floor((t+1)/10)===1&&Math.floor(r/10)===0);}
 const failed=checks.filter(c=>!c.pass);
 return{schema:"p196-source240repair01-focused-author-data-v1",status:failed.length?"FAIL":"PASS_AUTHOR_DATA_SOURCE_ONLY",comparisons:checks.length,passed:checks.length-failed.length,failed:failed.length,checks,scalar_cases:cases,qualifications:["Only the current repair's source identities, reversible delta, unchanged interfaces and new scalar call domains were checked.","The finite DATA cases are not a Lean proof or compilation and do not replace independent source review.","No prior complete literal expansion, row-enumeration suite, provider, controller or native execution was repeated.","The measured marker prefix does not prove prior declaration acceptance or identify an internal tactic cause."]};
}
