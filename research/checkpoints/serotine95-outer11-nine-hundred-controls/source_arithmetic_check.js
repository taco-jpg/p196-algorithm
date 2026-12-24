/* Read-only parser and arithmetic checks; this is not Lean compilation. */
function check119100Source(source,audit,dependencies,hashUTF8) {
 const tests=[];const check=(name,ok)=>tests.push({name,passed:!!ok});
 const parseTable=name=>{
   const m=source.match(new RegExp("private def "+name+" : Nat → List Nat\\n([\\s\\S]*?)\\n  \\| _ => \\[\\]"));
   if(!m)throw Error("table missing "+name);
   return [...m[1].matchAll(/^\s*\|\s*(\d+)\s*=>\s*(\[[\d, ]*\])/gm)].map(x=>({w:Number(x[1]),data:JSON.parse(x[2])}));
 };
 const values=parseTable("values"),widths=parseTable("widths"),clocks=parseTable("clocks"),h0=parseTable("outerHeads"),h1=parseTable("secondHeads");
 const rowMatch=source.match(/private def row : Nat → Nat → List Nat\n([\s\S]*?)\n  \| _, _ => \[\]/);if(!rowMatch)throw Error("rows missing");
 const rows=[...rowMatch[1].matchAll(/^\s*\|\s*(\d+),\s*(\d+)\s*=>\s*(\[[\d, ]*\])/gm)].map(x=>({w:Number(x[1]),t:Number(x[2]),d:JSON.parse(x[3])}));
 const reverse=n=>BigInt(n.toString().split("").reverse().join(""));
 check("exactly two selected eleven-row literals",values.length===2&&values.every(v=>v.data.length===11)&&rows.length===22);
 const direct=[];
 for(let w=0;w<2;w++){
   const vals=values[w].data.map(BigInt),rec=[];
   check("positive literal distinct from196: "+w,vals[0]>0n&&vals[0]!==196n);
   for(let t=0;t<=10;t++){
     const d=rows.find(x=>x.w===w&&x.t===t)?.d;if(!d)throw Error("missing row");
     const n=d.reduceRight((a,x)=>a*10n+BigInt(x),0n),pal=reverse(vals[t])===vals[t];
     check("canonical decimal row "+w+":"+t,d.length>0&&d.length<=11&&d.at(-1)>0&&d.every(x=>Number.isInteger(x)&&x>=0&&x<=9)&&n===vals[t]&&d.length===widths[w].data[t]);
     check("literal div11/nonzero3 row "+w+":"+t,vals[t]%11n===0n&&vals[t]%3n!==0n);
     check("first-hit boundary "+w+":"+t,pal===(t===10));
     if(t<7)check("two physical heads "+w+":"+t,d.length>=2&&d[0]+d.at(-1)===h0[w].data[t]&&d[1]+d.at(-2)===h1[w].data[t]);
     if(t<10){
       check("ordinary integer successor "+w+":"+t,vals[t]+reverse(vals[t])===vals[t+1]);
       let c=0;const carries=[0],out=[];
       for(let i=0;i<d.length;i++){const a=d[i]+d[d.length-1-i]+c;out.push(a%10);c=Math.floor(a/10);carries.push(c);}
       if(c)out.push(c);
       const next=rows.find(x=>x.w===w&&x.t===t+1).d;
       check("recursive physical carries/output "+w+":"+t,c===clocks[w].data[t]&&JSON.stringify(out)===JSON.stringify(next));
       rec.push({t,terminal:c,carries});
     }
   }
   check("required117 and119 on same rows "+w,h0[w].data[3]===11&&h1[w].data[3]===7&&h0[w].data[6]===11&&h1[w].data[6]===9);
   check("exact residual100 and final1000 clock "+w,clocks[w].data.slice(3).join("")==="1001000");
   direct.push({seed:vals[0].toString(),clock:clocks[w].data.join(""),first_palindrome:vals[10].toString(),widths:widths[w].data,heads0:h0[w].data,heads1:h1[w].data,carries:rec});
 }
 const names=["prior010_then100_control","prior000_then100_control","prior010_all_time_mod99_shadow","prior000_all_time_mod99_shadow"];
 const publicNames=[...source.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]);
 check("exact four public endpoints",JSON.stringify(publicNames)===JSON.stringify(names));
 check("source four matching axiom queries",JSON.stringify([...source.matchAll(/^#print axioms (\w+)/gm)].map(m=>m[1]))===JSON.stringify(names));
 check("audit four matching axiom queries",JSON.stringify([...audit.matchAll(/^#print axioms (\w+)/gm)].map(m=>m[1]))===JSON.stringify(names));
 check("audit four expanded examples",(audit.match(/^example\s*:/gm)||[]).length===4);
 const strip=x=>x.replace(/\s+/g," ").trim();
 for(let i=0;i<2;i++){
   const pub=source.match(new RegExp("theorem "+names[i]+" :\\n([\\s\\S]*?) := by"))[1];
   const example=audit.match(new RegExp("example :\\n([\\s\\S]*?) :=\\n  "+names[i]))[1].split("example :\n").at(-1);
   check("literal full imported control type exact "+i,strip(pub)===strip(example));
   check("every original eleven-row value appears in literal public type "+i,values[i].data.every(n=>pub.includes(String(n))));
   check("same d/W bind canonical heads and actual carries "+i,pub.includes("Canonical (orbit "+values[i].data[0]+" t) (d t) (W t)")&&pub.includes("carry (columnSum (d t.val) (W t.val)) (W t.val)")&&pub.includes("columnSum (d t.val) (W t.val) 0")&&pub.includes("columnSum (d t.val) (W t.val) 1"));
   check("all earlier times including zero retained "+i,pub.includes("∀ t : Nat, t < 10 → ¬ Palindrome"));
 }
 let n=196n;const anchors=[];for(let t=0;t<=8;t++){anchors.push(n);n+=reverse(n);}
 check("original196 anchors exact",anchors[7]===187088n&&anchors[8]===1067869n);
 check("mod99 base match and divisibility for010",values[0].data[0]===7895800&&BigInt(values[0].data[0])%99n===anchors[8]%99n&&anchors[8]%11n===0n);
 check("mod99 base match and divisibility for000",values[1].data[0]===189860000&&BigInt(values[1].data[0])%99n===anchors[7]%99n&&anchors[7]%11n===0n);
 check("accepted Temporal formula used directly",source.includes("Agent423.TemporalResidues.orbit_mod99_pow_of_dvd11 n t hn")&&source.includes("Agent423.TemporalResidues.orbit_mod99_pow_of_dvd11 m t hm"));
 check("existing orbit_add used for same196 shift",source.includes("LychrelCertificates.orbit_add"));
 check("literal shifted complete audit types",audit.includes("orbit 7895800 t % 99 = orbit 196 (t + 8) % 99")&&audit.includes("orbit 189860000 t % 99 = orbit 196 (t + 7) % 99"));
 check("bounded options and ordinary safe proof language",!/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|run_cmd|run_elab|run_meta|addDecl)\b/.test(source)&&!/^set_option (?:debug\.|maxHeartbeats 0|maxRecDepth 0)/m.test(source));
 check("only accepted direct imports",JSON.stringify(source.split(/\n/).filter(l=>/^import /.test(l)))===JSON.stringify(["import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","import P196.Agent119EightFamilies.TemporalResidues"]));
 const expectedDeps={Foundation:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",Prefix:"16c980f7c35972080a9e03e614b763f89082cf1f0da95492be0f5573ef62b1da",Temporal:"10c4b96151c23d9366d692dc1a135cd362b5485c550e20f1af1d19681d06457a"};
 for(const [name,expected] of Object.entries(expectedDeps))check("accepted dependency source exact "+name,hashUTF8(dependencies[name])===expected);
 return {status:tests.every(x=>x.passed)?"SOURCE_ARITHMETIC_PASS_NATIVE_UNCOMPILED":"SOURCE_CHECK_FAILED",checks:tests,check_count:tests.length,failures:tests.filter(x=>!x.passed),direct_controls:direct,shadow_anchors:[{seed:"7895800",shift:8,original196_anchor:"1067869",residue99:55},{seed:"189860000",shift:7,original196_anchor:"187088",residue99:77}],native_runs:0,acceptance_claimed:false};
}
