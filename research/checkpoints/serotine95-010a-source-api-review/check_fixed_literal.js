function check010aFixedLiteral(source,audit){
 const fail=(ok,msg)=>{if(!ok)throw Error(msg);};
 const list=name=>{const m=source.match(new RegExp("private def "+name+" : List Nat := \\[([^\\]]*)\\]"));fail(!!m,"Missing "+name);return m[1].split(",").map(x=>BigInt(x.trim()));};
 const values=list("values"),widths=list("widths"),clocks=list("clocks"),outer=list("outerHeads"),second=list("secondHeads");
 const rows={};for(const m of source.matchAll(/^  \| (\d+) => \[([^\]]*)\]/gm))rows[Number(m[1])]=m[2].split(",").map(x=>Number(x.trim()));
 fail(values.length===11&&widths.length===11&&clocks.length===10&&outer.length===7&&second.length===7&&Object.keys(rows).length===11,"Fixed table cardinalities");
 const reverse=n=>BigInt(n.toString().split("").reverse().join(""));
 const report=[];
 for(let t=0;t<11;t++){
  const n=values[t],d=rows[t],digits=n.toString().split("").reverse().map(Number),L=d.length;
  fail(JSON.stringify(d)===JSON.stringify(digits),"Literal decimal row "+t);
  fail(L>0&&L<=13&&BigInt(L)===widths[t]&&d[L-1]>0&&d.every(v=>v>=0&&v<=9),"Canonical digit bounds "+t);
  let value=0n,power=1n;for(const v of d){value+=BigInt(v)*power;power*=10n;}fail(value===n,"Decimal value "+t);
  const q=d.map((v,i)=>v+d[L-1-i]);let carry=0;const carries=[0];for(const v of q){carry=Math.floor((v+carry)/10);carries.push(carry);}
  const rev=reverse(n),pal=rev===n;
  if(t<10){fail(n+rev===values[t+1],"Reverse-add successor "+t);fail(BigInt(carry)===clocks[t]&&values[t+1].toString().length===L+carry,"Actual carry/width transition "+t);fail(!pal,"Earlier palindrome "+t);}
  else fail(pal,"Final palindrome10");
  fail(n%11n===0n&&n%3n!==0n,"Original finite modular conditions "+t);
  if(t<7)fail(L>=2&&BigInt(q[0])===outer[t]&&BigInt(q[1])===second[t],"Actual first-seven heads "+t);
  if(t===3)fail(q[0]===11&&q[1]===7&&q[2]===8,"Head117 third column");
  if(t===6)fail(q[0]===11&&q[1]===9&&q[2]===0,"Head119 third column");
  report.push({t,n:n.toString(),reverse:rev.toString(),digits_lsd_first:d,width:L,first_three_pair_columns:q.slice(0,3),carry_bits:carries,outgoing_carry:carry,palindrome:pal,divisible_by11:true,residue3:Number(n%3n),residue9:Number(n%9n),residue99:Number(n%99n)});
 }
 fail(values[0]===7429840000n&&values[0]>0n&&values[0]!==196n,"Literal positive distinct seed");
 let anchor=196n;const anchorRows=[anchor.toString()];for(let i=0;i<6;i++){anchor+=reverse(anchor);anchorRows.push(anchor.toString());}
 fail(anchor===94039n&&anchor%11n===0n&&values[0]%99n===anchor%99n&&anchor%99n===88n,"Literal six-step congruence anchor");
 const control=source.match(/theorem prior010a_then100_control\s*:\s*([\s\S]*?)\s*:= by/)[1];
 const controlAudit=audit.match(/example\s*:\s*([\s\S]*?)\s*:=\s*prior010a_then100_control/)[1];
 const shadow=source.match(/theorem prior010a_all_time_mod99_shadow \(t : Nat\)\s*:\s*([\s\S]*?)\s*:= by/)[1];
 const shadowAudit=audit.match(/example\s*:\s*∀ t : Nat,\s*([\s\S]*?)\s*:=\s*prior010a_all_time_mod99_shadow/)[1];
 const normalized=x=>x.replace(/\s+/g,"");
 fail(normalized(control)===normalized(controlAudit),"Full control audit type differs");
 fail(normalized(shadow)===normalized(shadowAudit),"Full all-time audit type differs");
 const exported=[...source.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]);
 fail(JSON.stringify(exported)===JSON.stringify(["prior010a_then100_control","prior010a_all_time_mod99_shadow"]),"Exported endpoint inventory");
 fail((audit.match(/^example\b/gm)||[]).length===2&&(audit.match(/^#print axioms /gm)||[]).length===2,"Explicit audit inventory");
 return {status:"FIXED_LITERAL_AND_EXACT_EXPORTED_TYPE_CHECK_PASS_NATIVE_UNEXECUTED",seed:"7429840000",candidate_seeds_examined:1,provided_rows_checked:11,additional_search:false,width_rescan:false,first_palindrome:10,clock:clocks.map(String).join(""),rows:report,original196_anchor_rows:anchorRows,shadow:{shift:6,anchor:"94039",seed_residue99:88,anchor_residue99:88,all_time_justification:"Existing accepted orbit_mod99_pow_of_dvd11 plus exact orbit_add; not extrapolated from finite rows."},types:{control:control,control_audit:controlAudit,shadow:"∀ t : Nat, "+shadow,shadow_audit:"∀ t : Nat, "+shadowAudit,control_matches:true,shadow_matches:true},exported_endpoints:exported,native_commands:0,Lean_acceptance_claimed:false};
}
