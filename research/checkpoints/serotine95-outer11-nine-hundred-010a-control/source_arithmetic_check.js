function check010aSource(source,audit,result,expectedType,module){
 const checks=[];const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);const norm=s=>s.replace(/\s+/g," ").trim();function check(name,p,detail){checks.push({name,passed:!!p,...(detail===undefined?{}:{detail})});}
 function list(name){const m=source.match(new RegExp("private def "+name+" : List Nat := \\[([^\\]]*)\\]"));if(!m)throw Error("missing "+name);return m[1].split(",").map(x=>x.trim());}
 const w=result.witnesses[0];check("one new010a witness only",result.witnesses.length===1&&w.branch==="010a"&&w.seed==="7429840000");
 check("no duplicated prior width search",result.options.minWidth===10&&result.tests.length===1&&result.tests[0].width===10&&result.tests[0].profiles===906);
 const names=[...source.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]);check("exact two public endpoints",eq(names,["prior010a_then100_control","prior010a_all_time_mod99_shadow"]));
 check("only accepted Prefix and Temporal imports",eq([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Agent119EightFamilies.TemporalResidues"]));
 check("separate exact namespace",source.includes("namespace "+module+"\n")&&source.endsWith("end "+module+"\n"));
 check("no proof escape tokens",!/\b(sorry|admit|axiom|sorryAx|native_decide|unsafe)\b/.test(source+"\n"+audit));
 check("finite nonzero heartbeat limit",source.includes("set_option maxHeartbeats 4000000")&&!/set_option maxHeartbeats 0\b/.test(source));
 const control=source.match(/theorem prior010a_then100_control :([\s\S]*?) := by/)[1];const auditType=audit.match(/example :([\s\S]*?) :=\s*\n  prior010a_then100_control/)[1];
 check("full explicit control source and audit types match",norm(control)===norm(expectedType)&&norm(auditType)===norm(expectedType));
 check("audit has exactly two complete examples",(audit.match(/^example\b/gm)||[]).length===2&&audit.includes("example : ∀ t : Nat,\n    orbit 7429840000 t % 99 = orbit 196 (t + 6) % 99 :=\n  prior010a_all_time_mod99_shadow"));
 for(const [label,s]of [["source",source],["audit",audit]])check(label+" exact two axiom queries",eq([...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),names));
 check("explicit seed rewrite avoids literal-unification timeout",source.includes("have hs : seed = 7429840000 := rfl\n  rw [hs] at h"));
 const values=list("values"),widths=list("widths").map(Number),clocks=list("clocks").map(Number),head0=list("outerHeads").map(Number),head1=list("secondHeads").map(Number);
 const block=source.slice(source.indexOf("private def row"),source.indexOf("private def digits"));
 const rows=[...block.matchAll(/^\s*\| (\d+) => \[([^\]]*)\]/gm)].map(m=>({t:Number(m[1]),d:m[2].split(",").map(x=>Number(x.trim()))}));
 check("eleven source rows and literals",values.length===11&&widths.length===11&&rows.length===11&&rows.every((r,i)=>r.t===i));
 check("source values equal original arithmetic witness",eq(values,w.rows.map(r=>r.n)));
 check("fixed source clock and all seven heads",eq(clocks,[0,1,0,1,0,0,1,0,0,0])&&eq(head0,[7,14,5,11,2,5,11])&&eq(head1,[4,8,13,7,9,9,9]));
 let n=7429840000n;
 for(let t=0;t<11;t++){
  const row=rows[t],v=BigInt(values[t]),s=v.toString(),d=row.d,L=d.length;
  check("ordinary integer orbit literal "+t,v===n);
  check("canonical digit reconstruction "+t,d.join("")===s.split("").reverse().join("")&&L===widths[t]&&L===s.length&&L>0&&d[L-1]>0&&d.every(x=>Number.isInteger(x)&&0<=x&&x<=9));
  check("Fin13 digit-width bound "+t,L<=13);
  check("original row/data binding "+t,eq(d,w.rows[t].digits_little_endian)&&w.rows[t].n===values[t]&&w.rows[t].width===L);
  const q=d.map((x,i)=>x+d[L-1-i]);check("physical folded coefficients "+t,eq(q,w.rows[t].pairs));
  check("divisible11 and nonzero3 "+t,v%11n===0n&&v%3n!==0n);
  const pal=s===s.split("").reverse().join("");check("first palindrome exactly10 row "+t,pal===(t===10)&&w.rows[t].palindrome===pal);
  if(t<7)check("same-row first two coefficients "+t,L>=2&&q[0]===head0[t]&&q[1]===head1[t]);
  if(t===3||t===6)check("target third coefficient "+t,L>2&&q[2]===(t===3?8:0));
  if(t<10){
   let c=0;const carries=[0],out=[];for(let i=0;i<L;i++){const total=d[i]+d[L-1-i]+c;out.push(total%10);c=Math.floor(total/10);carries.push(c);}if(c)out.push(c);
   check("actual recursive carry clock "+t,c===clocks[t]&&eq(carries,w.carry_rows[t])&&carries.every(b=>b===0||b===1));
   check("physical emitted digits equal next canonical row "+t,eq(out,rows[t+1].d));
   n=v+BigInt(s.split("").reverse().join(""));
  }
 }
 check("explicit same-row third coefficients in full public contract",control.includes("columnSum (d 3) (W 3) 2 = 8 ∧")&&control.includes("columnSum (d 6) (W 6) 2 = 0 ∧"));
 check("closed third-column kernel certificate present",source.includes("private theorem actual_third_columns :\n    columnSum (digits 3) (width 3) 2 = 8 ∧\n    columnSum (digits 6) (width 6) 2 = 0 := by\n  decide +kernel"));
 check("positive distinct ordinary seed",7429840000n>0n&&7429840000n!==196n);
 let a=196n;for(let i=0;i<6;i++)a+=BigInt(a.toString().split("").reverse().join(""));
 check("exact original196 anchor6",a===94039n&&source.includes("have hbase : orbit 196 6 = 94039 := by decide +kernel"));
 check("anchor and seed exact modulo99 hypotheses",a%11n===0n&&7429840000n%11n===0n&&a%99n===88n&&7429840000n%99n===88n);
 check("accepted all-time formula reused twice",source.split("Agent423.TemporalResidues.orbit_mod99_pow_of_dvd11").length-1===2&&source.includes("LychrelCertificates.orbit_add"));
 return{schema:"p196-r126-010a-source-arithmetic-v1",status:checks.every(c=>c.passed)?"ALL_SOURCE_ARITHMETIC_CHECKS_PASS_LEAN_UNEXECUTED":"FAILED",check_count:checks.length,checks,failures:checks.filter(c=>!c.passed),native_commands:0,lean_compilation:"not executed",actual_axioms:"not observed",ordinary196_integer_membership_claimed:false,original_control4_modified:false};
}
