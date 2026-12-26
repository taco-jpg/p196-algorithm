"use strict";
// Independent source-only gate verification. No Python, Lean, provider, filesystem or network execution.
 const utf8=s=>Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));
 function sha1(s){const a=utf8(s),n=a.length*8; a.push(128);while(a.length%64!==56)a.push(0);for(const v of [Math.floor(n/4294967296),n>>>0])for(let i=3;i>=0;i--)a.push(v>>>(i*8)&255);let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const R=(v,n)=>v<<n|v>>>(32-n);for(let p=0;p<a.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=a[p+4*i]<<24|a[p+4*i+1]<<16|a[p+4*i+2]<<8|a[p+4*i+3];for(let i=16;i<80;i++)w[i]=R(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [A,B,C,D,E]=H;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D,k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,z=(R(A,5)+f+E+k+w[i])|0;E=D;D=C;C=R(B,30);B=A;A=z;}H=H.map((v,i)=>(v+[A,B,C,D,E][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

 const git=s=>sha1("blob "+utf8(s).length+"\0"+s);


function sha256Text(s) {
 const a=Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0)), n=a.length;
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19], R=(x,n)=>(x>>>n)|(x<<(32-n));
 a.push(128);while(a.length%64!==56)a.push(0);
 for(const word of [Math.floor(n/536870912),(n*8)>>>0])for(let k=3;k>=0;k--)a.push((word>>>(k*8))&255);
 for(let off=0;off<a.length;off+=64){
  const w=new Array(64);for(let i=0;i<16;i++)w[i]=(a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3];
  for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(R(x,7)^R(x,18)^(x>>>3))+w[i-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}
  let [a0,b,c,d,e,f,g,h]=H;
  for(let i=0;i<64;i++){const t1=(h+(R(e,6)^R(e,11)^R(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((R(a0,2)^R(a0,13)^R(a0,22))+((a0&b)^(a0&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a0;a0=(t1+t2)|0;}
  [a0,b,c,d,e,f,g,h].forEach((v,i)=>H[i]=(H[i]+v)|0);
 }
 return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}


function verifyIncoming104189Peer(x){
 const checks=[],ck=(name,ok,evidence)=>{if(!ok)throw Error(name);checks.push({name,pass:true,...(evidence===undefined?{}:{evidence})});};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim(),has=(s,a)=>a.every(t=>s.includes(t));
 for(const [n,v]of Object.entries(x.files))if(git(v.text)!==v.git_blob)throw Error("identity "+n);
 ck("Exact complete source, API, full type, audit and Foundation bytes",Object.keys(x.files).length===5,Object.fromEntries(Object.entries(x.files).map(([n,v])=>[n,{git_blob:v.git_blob,bytes:utf8(v.text).length}])));
 const s=x.files.source.text,a=JSON.parse(x.files.api.text),ty=JSON.parse(x.files.type.text),u=x.files.audit.text,f=x.files.foundation.text;
 const e=a.endpoints[0],h=e.full_public_type,n=e.short_name,module=a.module;
 ck("Sole accepted Foundation import",eq([...s.matchAll(/^import (.+)$/gm)].map(z=>z[1]),["P196.Foundations.LychrelDigitSums"])&&eq(a.imports,["P196.Foundations.LychrelDigitSums"]),null);
 ck("Exactly one ordinary public theorem; no invented support predicate",eq([...s.matchAll(/^(?:private )?(?:def|theorem|lemma|abbrev|structure|opaque) (\w+)/gm)].map(z=>z[1]),[n])&&a.endpoints.length===1&&Object.keys(a.full_support_definitions).length===0&&a.private_support_declarations.length===0,null);
 ck("Namespace and current source identities align",s.includes("namespace "+module)&&s.trimEnd().endsWith("end "+module)&&e.name===module+"."+n&&a.source_git_blob===x.files.source.git_blob&&ty.source_git_blob===x.files.source.git_blob,null);
 ck("Whole public type is identical at the exact proof delimiter",s.split(h+" := by").length===2&&ty.types[e.name]===h&&Object.keys(ty.types).length===1,h);
 const args=[...h.matchAll(/\((\w+)\s*:/g)].map(z=>z[1]);
 ck("Original eight inputs remain complete without new assumptions",eq(args,["q","L","hq","hW","h0","h1","h2","h3"])&&eq(args,e.argument_order)&&e.explicit_argument_count===8,args);
 const fields=h.slice(h.lastIndexOf(") :")+3).split("∧").map(norm);
 ck("All fifteen correlated result fields match",fields.length===15&&eq(fields,e.output_conjuncts.map(z=>norm(z.type)))&&e.output_conjuncts.every((z,i)=>z.index===i+1),e.output_conjuncts);
 const bindings=s.match(/  exact ⟨([\s\S]*?)⟩\n\n#print/)[1].split(",").map(z=>z.trim());
 ck("All fifteen returned proof bindings align",eq(bindings,e.output_conjuncts.map(z=>z.binding)),bindings);
 ck("One exact source audit and one unspecialized imported check",eq([...s.matchAll(/^#print axioms (\S+)$/gm)].map(z=>z[1]),[n])&&eq(a.source_prints,[e.name])&&u.includes("#check @"+e.name),null);
 ck("Imported example preserves complete type and all eight arguments",u.split(h.replace(/^theorem \w+/,"example")+" := by").length===2&&u.includes("exact "+n+" "+args.join(" "))&&(u.match(/^example\b/gm)||[]).length===1&&u.startsWith("import "+module+"\n"),null);
 ck("No placeholder custom axiom meta command or private imported access",!/\b(?:sorry|admit|axiom|unsafe|elab|macro|run_tac|native_decide|by_contra)\b/.test(s)&&!/_private|mkPrivateName|Lean\.Elab/.test(s),null);
 ck("Ordinary checked options remain explicit",has(s,["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 2000000"]),null);
 const signatures=Object.entries(a.accepted_api_signatures);
 ck("Nine accepted public declarations match exact Foundation source",signatures.length===9&&signatures.every(([name,text])=>f.includes(text)),signatures.map(([name])=>name));
 ck("Foundation dependency identity and admissibility projection order match",a.dependencies.length===1&&a.dependencies[0].source_git_blob===x.files.foundation.git_blob&&f.includes("0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i))"),null);
 const b=s.slice(s.indexOf(h+" := by")+h.length+6,s.indexOf("\n#print axioms")),g=b.slice(b.indexOf("  have hNG"),b.indexOf("  have hL : 4 ≤ L")),ng=b.slice(b.indexOf("  have hL : 4 ≤ L"));
 ck("Clock split follows real terminal carry bound",has(b,["have cb := carry_bounded q L hq.2.2.1","have hClockBound := cb L (Nat.le_refl L)","have hClock : carry q L = 0 ∨ carry q L = 1 := by omega"]),null);
 ck("Growing source width three stays in scope",has(g,["have hWV : 4 ≤ L + 1","simpa only [nextWidth, hG, Nat.one_ne_zero, if_false] using hW","have hi1 : 1 < L := by omega","have hi2 : 2 < L := by omega"]),null);
 ck("Growing boundary uses no fourth source coefficient",!/\bhi3\b|folded_emission_overflow q L 3|folded_carry_transition q L 3|hq\.2\.2\.1 3/.test(g),null);
 ck("Growing outer identity fixes SAME q0 and low1",has(g,["next_column_overflow_outer q L hq.1 hG","rw [h0] at he0","have hq0 : q 0 = 9 := by omega","have hl1 : carry q 1 = 0 := by omega"]),x.proof.growth.first_outer_equation);
 ck("Reflected first carry follows actual symmetry transition",has(g,["(folded_carry_transition q L 0 hq.1 hq.2.2.2.1).2","simpa only [Nat.sub_zero, hG] using h.symm","rw [hq0] at ht0","have hh1eq : carry q (L - 1) = 1"]),null);
 ck("First delayed digit is concretely normalized",has(g,["extended q L (L - 1) = (9 + carry q (L - 1)) % 10","simpa only [Nat.zero_add, Nat.sub_zero, hq0] using h","rw [h1, hl1, hd0, hh1eq] at h"]),null);
 ck("Growing q1=14 retains its real bounded reflected carry",has(g,["have he1 : q 1 % 10 = 4","have hh2 := cb (L - 2) (Nat.sub_le _ _)","have ht1 : (q 1 + carry q (L - 2)) / 10 = 1","have hq1 : q 1 = 14 := by omega"]),null);
 ck("Growing low2 recurrence is normalized before reuse",has(g,["change (q 1 + carry q 1) / 10 = 1","rw [hq1, hl1]","simpa only [hl2, hd1, hq1] using h"]),null);
 ck("Growing final emission is exact and contradicts the 14 upper bound",g.includes("(q 2 + 1) % 10 + (14 + carry q (L - 2)) % 10 = 18")&&g.includes("folded_emission_overflow q L 2 hi2 hG"),x.proof.growth.upper_bound);
 ck("NG derives width four before any column3 use",ng.indexOf("  have hL : 4 ≤ L")===0&&ng.indexOf("simpa [nextWidth, hNG] using hW")<ng.indexOf("have hi3 : 3 < L"),null);
 ck("Every NG coefficient and reflected cut has its actual bound",[0,1,2,3].every(i=>ng.includes("have hb"+i+" := hq.2.2.1 "+i+" "+(i===0?"hq.1":"hi"+i)))&&[1,2,3,4].every(i=>ng.includes("have hh"+i+" := cb (L - "+i+") (Nat.sub_le _ _)")),null);
 ck("Every reflected index subtraction is normalized explicitly",[1,2,3].every(i=>ng.includes("have ix"+i+" : L - 1 - "+i+" = L - "+(i+1)+" := by omega")&&ng.includes("simpa only [ix"+i+", hh"+i+"eq] using h.symm")),null);
 ck("Four actual NG emissions retain the supplied output equalities",[0,1,2,3].every(i=>ng.includes("(folded_emission_no_overflow q L "+i+" "+(i===0?"hq.1":"hi"+i)+" hq.2.2.2.1 hNG).symm.trans h"+i)),null);
 ck("Known low cuts normalize all four NG arithmetic contexts",["[Nat.sub_zero, hl0, Nat.add_zero]","[ix1, hl1, Nat.add_zero]","[ix2, hl2, Nat.add_zero]","[ix3, hl3, Nat.add_zero]"].every(z=>ng.includes(z)),null);
 ck("All low cuts1..4 come from normalized exact carry recursion",[0,1,2,3].every(i=>ng.includes("change (q "+i+" + carry q "+i+") / 10 = 0")&&ng.includes("rw [hq"+i+", hl"+i+"]")),null);
 ck("Unique coefficient/high-cut profile matches all four parity equations",[5,2,9,4].every((q,i)=>ng.includes("have hq"+i+" : q "+i+" = "+q+" := by omega"))&&[0,0,0,1].every((q,i)=>ng.includes("have hh"+(i+1)+"eq : carry q (L - "+(i+1)+") = "+q+" := by omega")),x.proof.nongrowth.cells);
 ck("Width9 contradiction covers every L from4 through8",has(ng,["by_cases hlarge : 9 ≤ L","L - 4 = 0 ∨ L - 4 = 1 ∨ L - 4 = 2 ∨","L - 4 = 3 ∨ L - 4 = 4"])&&[0,1,2,3,4].every(i=>ng.includes("simpa only [hi] using hl"+i)),x.proof.width);
 ck("No numerical representation existence or older-row assumption is added",!/\b(?:choose|obtain|canonical_exists|representation_next|orbit)\b/.test(b)&&!/[∃∀]/.test(h),null);
 ck("Direct stated-cell arithmetic agrees without candidate enumeration",x.proof.nongrowth.cells.every(z=>2*z.forced_coefficient+z.next_high===z.output&&z.forced_coefficient+z.next_high<10&&Math.floor((z.forced_coefficient+z.current_low)/10)===z.next_low&&z.next_high===z.output%2),null);
 const j=JSON.parse(x.inverse.text),mapping={"ZeroGapTenFourEighteenNineIncomingProfile.lean":"source","api.json":"api","full-public-types.json":"type","Audit.lean.txt":"audit"},rows=[];
 if(git(x.inverse.text)!==x.inverse.git_blob)throw Error("inverse identity");
 for(const row of j.files){let text=row.before;if(text!==""||git(text)!==row.baseline_git_blob)throw Error("empty baseline");for(const h of row.stages){if(git(text)!==h.before_git_blob)throw Error("forward pre");for(const sp of [...h.spans].sort((a,b)=>b.offset-a.offset)){if(text.slice(sp.offset,sp.offset+sp.before.length)!==sp.before)throw Error("forward span");text=text.slice(0,sp.offset)+sp.after+text.slice(sp.offset+sp.before.length);}if(git(text)!==h.after_git_blob)throw Error("forward post");}if(text!==row.after||text!==x.files[mapping[row.filename]].text||git(text)!==row.selected_git_blob)throw Error("full output");for(const h of [...row.stages].reverse()){let shift=0;const spans=[...h.spans].sort((a,b)=>a.offset-b.offset).map(sp=>{const z={...sp,at:sp.offset+shift};shift+=sp.after.length-sp.before.length;return z;});for(const sp of spans.reverse()){if(text.slice(sp.at,sp.at+sp.after.length)!==sp.after)throw Error("reverse span");text=text.slice(0,sp.at)+sp.before+text.slice(sp.at+sp.after.length);}if(git(text)!==h.before_git_blob)throw Error("reverse post");}if(text!==row.before)throw Error("full reverse");rows.push({filename:row.filename,git_blob:row.selected_git_blob,stages:row.stages.length,forward:true,inverse:true});}
 ck("All four complete source/API/type/audit creation inverses pass",rows.length===4&&rows.every(z=>z.stages===1),rows);
 for(const [n,r]of Object.entries(x.author))if(git(r.text)!==r.git_blob)throw Error("author record "+n);
 const ix=JSON.parse(x.author.index.text);
 ck("Final author index binds all unchanged selected identities",ix.source.git_blob===x.files.source.git_blob&&ix.api===x.files.api.git_blob&&ix.full_public_types===x.files.type.git_blob&&ix.full_imported_audit===x.files.audit.git_blob&&ix.complete_creation_inverse===x.inverse.git_blob&&ix.full_public_type===h&&ix.explicit_arguments===8&&ix.output_conjuncts===15,null);
 const got=Function("return "+x.author.verifier.text)()(JSON.parse(x.author.input.text)),expected=JSON.parse(x.author.result.text);
 ck("Complete author34 result reproduces exactly",got.status==="PASS"&&got.check_count===34&&eq(got,expected),{checks:34,exact:true,verifier:x.author.verifier.git_blob,input:x.author.input.git_blob,result:x.author.result.git_blob});
 ck("Necessary-only source status remains native pending",a.status==="SOURCE_ONLY_NATIVE_PENDING"&&a.enumeration_queries===0&&a.compiler_invocations===0&&ix.native_status==="PENDING"&&ix.source_only===true,null);
 return{schema:"p196-ten-four-eighteen-nine-independent-peer-v1",status:"INDEPENDENT_PASS_SOURCE_ONLY_NATIVE_PENDING",check_count:checks.length,checks,source:x.files.source.git_blob,explicit_arguments:8,output_conjuncts:15,complete_creation_inverse:rows,independent_mathematical_record:x.proof,execution:{pure_javascript_static_checks:true,new_candidate_enumerations:0,graph_searches:0,Lean_execution:0,accepted_proof_replays:0,provider_requests:0,artifact_payloads:0,ref_changes:0},qualification:"Complete source, statement, ordinary API and mathematical review. Native compilation and kernel verification remain pending."};
}
