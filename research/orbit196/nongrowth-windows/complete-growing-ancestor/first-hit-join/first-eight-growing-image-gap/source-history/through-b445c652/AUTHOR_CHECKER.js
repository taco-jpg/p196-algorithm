function checkFirst8(d,H){
 const checks=[]; const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 const x=d.candidate,src=d.source,aud=d.audit,old=d.donor;
 const digits=n=>n.split("").reverse().map(Number),fold=a=>a.map((v,i)=>v+a[a.length-1-i]);
 const carry=a=>{const c=[0];for(const v of a)c.push(Math.floor((v+c[c.length-1])/10));return c;};
 const step=a=>{const c=carry(a),b=a.map((v,i)=>(v+c[i])%10);if(c[a.length])b.push(c[a.length]);return fold(b);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const rev=n=>BigInt(n.toString().split("").reverse().join(""));
 ck("exact_source_no_forbidden_shortcuts",!/\b(sorry|admit|native_decide|axiom)\b/.test(src));
 ck("full_literal_no_forbidden_shortcuts",!/\b(sorry|admit|native_decide|axiom)\b/.test(aud));
 ck("four_public_eight_source_commands",(src.match(/^theorem /gm)||[]).length===4&&(src.match(/^#/gm)||[]).length===8);
 ck("four_literals_eight_full_commands",(aud.match(/^theorem /gm)||[]).length===4&&(aud.match(/^#/gm)||[]).length===8);
 const defs=t=>t.slice(t.indexOf("def Original31Data"),t.indexOf("def WitnessA"));
 ck("original31_and_realization_definitions_exact",defs(src)===defs(old));
 const helpers=t=>t.slice(t.indexOf("private theorem admissible_of_fin"),t.indexOf("private def WitnessRows"));
 ck("three_reused_transport_helpers_exact_zero_new_credit",helpers(src)===helpers(old));
 ck("original_import_only",/^import HeadTenTransientReflectedCarries\n/.test(src)&&(src.match(/^import /gm)||[]).length===1);
 ck("predecessor_digits_exact",eq(digits(x.predecessor),x.predecessor_digits));
 ck("image_digits_exact",eq(digits(x.image),x.image_digits));
 ck("growing_predecessor_step",BigInt(x.predecessor)+rev(BigInt(x.predecessor))===BigInt(x.image));
 ck("predecessor_folded_row",eq(fold(x.predecessor_digits),x.A));
 ck("image_folded_row",eq(fold(x.image_digits),x.P));
 const names=["A","P","U","T","R","Q","B","C","D"],widths=[20,21,22,22,22,22,23,23,23];
 for(let i=0;i<names.length;i++){const a=x[names[i]];ck(names[i]+"_width",a.length===widths[i]);ck(names[i]+"_admissible",a[0]>0&&a.every((v,k)=>v<=18&&v===a[a.length-1-k]&&(k!==a.length-1-k||v%2===0)));if(i<8)ck(names[i]+"_to_"+names[i+1]+"_full_transition",eq(step(a),x[names[i+1]]));}
 ck("exact_growth_pattern",eq(names.slice(0,8).map(n=>carry(x[n]).at(-1)),[1,1,0,0,0,1,0,0]));
 let n=BigInt(x.image);const orb=[];for(let k=0;k<=8;k++){orb.push(n.toString());ck("palindrome_at_"+k,(n===rev(n))===(k===8));if(k<8)n+=rev(n);}
 ck("recorded_orbit_exact",eq(orb,x.orbit));
 ck("palindrome_value",orb[8]==="59565550429092405556595");
 ck("selected_matched_ancestor",x.A[15]===9+9*carry(x.A)[5]&&carry(x.A)[16]===carry(x.A)[5]);
 ck("selected_nine_boundary",16<21&&[1,10,8,17].includes(x.P[15])&&carry(x.P)[16]===Math.floor(x.P[15]/10)&&carry(x.P)[6]===Math.floor(x.P[15]/10)&&carry(x.U)[16]===0&&carry(x.T)[16]===1&&carry(x.R)[16]===1&&carry(x.U)[6]===1&&carry(x.T)[6]===0&&carry(x.R)[6]===0);
 ck("selected_future_boundary",x.Q[15]===9&&carry(x.Q)[15]===1&&carry(x.B)[16]===0&&carry(x.C)[16]===0);
 ck("same_B_first_high_10",x.B[10]===12&&x.B.slice(0,10).every(v=>v<=9));
 ck("same_C_first_high_1",x.C[1]===14&&x.C[0]<=9);
 ck("whole_D_small",x.D.every(v=>v<=9));
 ck("bound_uses_original_time_constant_11",src.includes("have bounded : t+11≤84")&&src.includes("have timeSmall : t+8≤100"));
 ck("earlier_publication_is_first6_new_is_first8",old.includes("k<6")&&src.includes("k<8")&&!src.includes("k<6"));
 ck("full_literal_has_no_project_Prop_alias",!/\b(Admissible|Canonical|Matched|AncestorPhase|NineBoundary|FutureBoundary|Original31Data|RealizedOriginal31|Palindrome)\b/.test(aud.replace(/\/-[\s\S]*?-\//g,"")));
 return {status:"PASS_CURRENT_SOURCE_DATA_AND_LITERAL_AUTHOR_CHECKS_NATIVE_REQUIRED",checks,source:H.fingerprint(src),full_literal:H.fingerprint(aud),finite_data:H.fingerprint(JSON.stringify(x,null,2)+"\n"),native_compile:false};
}