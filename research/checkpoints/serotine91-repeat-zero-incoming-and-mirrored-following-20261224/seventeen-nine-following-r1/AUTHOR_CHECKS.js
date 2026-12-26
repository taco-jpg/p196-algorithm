function buildSeventeenNineFollowing(input) {
  const bytes=s=>unescape(encodeURIComponent(s)).length;
  const checks=[];
  const check=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);};
  const module="P196.Direct196Nongrowth.ElevenFiveFourSeventeenNineFollowing";
  const names=["actual_low_one_zero_one_back_one_following","physical_one_eleven_following","physical_six_sixteen_following"];
  const header="import P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n";
  const source=header+"namespace "+module+"\n\n"+input.copied.back_equation+"\n"+input.copied.growth_identity+"\n"+input.helpers+"\n"+input.declarations.map((d,i)=>d+input.proofs[i]+"\n").join("\n")+"\nend "+module+"\n";
  const publicArgs=[
    "u L k hu hkL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hUpper",
    "a e u A E L m ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hRoom hEPrevious hEPreviousBack hELow hAPrevious hAPreviousBack hALow hUL hUB hTL hTB hRL hRB",
    "a e u A E L m ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hRoom hEPrevious hEPreviousBack hELow hAPrevious hAPreviousBack hALow hUL hUB hTL hTB hRL hRB"
  ];
  const examples=input.declarations.map((d,i)=>d.replace("theorem "+names[i],"example").trimEnd()+" := by\n  exact "+module+"."+names[i]+" "+publicArgs[i]+"\n");
  const auditHeader=header.replace("import P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming","import "+module);
  const audit=auditHeader+names.map(n=>"#print axioms "+module+"."+n+"\n").join("")+"\n"+examples.join("\n");
  check("sole accepted Incoming source import",source.split("\n").filter(l=>l.startsWith("import ")).join("\n")==="import P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming");
  check("three public endpoints",Array.from(source.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)).map(m=>m[1]).join("|")===names.join("|"));
  check("six private helpers",Array.from(source.matchAll(/^private theorem /gm)).length===6);
  check("no proof holes or custom axioms",!/(^|[^A-Za-z0-9_])(sorry|admit|axiom|native_decide)([^A-Za-z0-9_]|$)/m.test(source));
  check("three literal type examples",examples.length===3 && (audit.match(/^example/gm)||[]).length===3);
  check("three complete axiom queries",(audit.match(/^#print axioms /gm)||[]).length===3);
  for(let i=0;i<3;i++){
    check("exact public declaration "+i,source.includes(input.declarations[i]+input.proofs[i]));
    check("literal unweakened example "+i,examples[i].split(" := by")[0]===input.declarations[i].replace("theorem "+names[i],"example").trimEnd());
    check("exact public application "+i,examples[i].includes(module+"."+names[i]+" "+publicArgs[i]));
  }
  for(const n of ["back_equation","growth_identity"]){
    check("unchanged accepted helper "+n,input.acceptedCore.includes(input.copied[n]));
    check("copied helper once "+n,source.split(input.copied[n]).length===2);
  }
  const rows=[];
  for(let x=0;x<=16;x++)for(let eta=0;eta<=1;eta++)for(let theta=0;theta<=1;theta++)for(let phi=0;phi<=1;phi++){
    if(Math.floor((x+eta)/10)!==1)continue;
    const t=(x+1)%10+(x+eta)%10;
    if(Math.floor((t+theta)/10)!==1)continue;
    const r=t%10+(t+theta)%10;
    if(Math.floor((r+phi)/10)!==1)continue;
    const q=(r+1)%10+(r+phi)%10;
    rows.push([x,t,r,q,eta,theta,phi]);
  }
  check("independent finite scalar equation check",JSON.stringify(rows)===JSON.stringify([[14,9,9,0,0,1,1],[16,14,9,0,1,1,1]]));
  let balanceCases=0;
  for(let a=0;a<=18;a++)for(let delta=0;delta<=1;delta++){
    const back=Math.floor((a+delta)/10),low=Math.floor((a+1)/10),c=a+back-10*low;
    if(c<0)continue;
    check("balanced input "+a+"/"+delta,a===c+9*back && low===back);balanceCases++;
  }
  const one=[];
  for(let e=0;e<=11;e++)for(let delta=0;delta<=1;delta++){
    const back=Math.floor((e+delta)/10);if(9===e%10+1+back)one.push([e,delta,back]);
  }
  check("one eleven exact scalar values",JSON.stringify(one)===JSON.stringify([[8,0,0],[8,1,0]]));
  const six=[];
  for(let e=6;e<=16;e++)for(let delta=0;delta<=1;delta++){
    const back=Math.floor((e+delta)/10),u=e%10+6+back,low=Math.floor(e/10);
    if([14,16].includes(u))six.push([u,e,delta,back,low]);
  }
  check("six sixteen exact scalar values",JSON.stringify(six)===JSON.stringify([[14,8,0,0,0],[14,8,1,0,0],[16,9,1,1,0]]));
  const endpoints={module,endpoints:names.map(n=>module+"."+n),declarations:input.declarations,public_arguments:publicArgs,type_examples:examples,audit_layout:"batched",audit_header:auditHeader};
  const derivation={status:"COMPLETE_UNCOMPILED_LEAN_SOURCE",prior_frames:[{E:1,A:11,low:[0,0,1],back:[1,1,1]},{E:6,A:16,low:[1,0,1],back:[1,1,1]}],new_scalar_rows:rows,one_eleven_e_cases:one,six_sixteen_e_cases:six,balanced_input_checks:balanceCases,dependencies:"Accepted Incoming and RepeatZero supply low001/back111 rows and the narrow U<=10 case; no old module is modified or reproved.",scope:"Conditional actual-column descendants. No original196 entry, selected-history existence, or global recurrence is asserted."};
  return {module,names,source,audit,endpoints,derivation,checks_passed:checks.length,checks,source_bytes:bytes(source),audit_bytes:bytes(audit)};
}
