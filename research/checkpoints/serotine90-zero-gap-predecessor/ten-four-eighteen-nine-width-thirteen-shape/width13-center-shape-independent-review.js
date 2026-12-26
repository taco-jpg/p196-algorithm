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

function literalAssignment(source,name){
 const re=new RegExp("^"+name+"\\s*=\\s*","m");const m=re.exec(source);if(!m)throw Error("Missing assignment "+name);
 let i=m.index+m[0].length;
 if(source.startsWith("json.loads(r'''",i)){const start=i+"json.loads(r'''".length,end=source.indexOf("''')",start);if(end<0)throw Error("Unclosed JSON");return JSON.parse(source.slice(start,end));}
 const skip=()=>{while(i<source.length){if(/\s/.test(source[i])){i++;continue;}if(source[i]==="#"){while(i<source.length&&source[i]!=="\n")i++;continue;}break;}};
 const parse=()=>{skip();const ch=source[i];
  if(ch==='"'||ch==="'"){const q=ch;let result="";i++;while(i<source.length){const c=source[i++];if(c===q)return result;if(c!=="\\"){result+=c;continue;}const e=source[i++];if(e==="n")result+="\n";else if(e==="r")result+="\r";else if(e==="t")result+="\t";else if(e==="b")result+="\b";else if(e==="f")result+="\f";else if(e==="u"||e==="x"){const n=e==="u"?4:2;const hex=source.slice(i,i+n);if(!/^[0-9a-fA-F]+$/.test(hex)||hex.length!==n)throw Error("Bad escape");result+=String.fromCharCode(parseInt(hex,16));i+=n;}else if(e==="\n"){}else if(e==="\\"||e===q||e==='"'||e==="'")result+=e;else throw Error("Unknown escape "+e);}throw Error("Unclosed string");}
  if(ch==="["||ch==="("){i++;const out=[],close=ch==="["?"]":")";skip();if(source[i]===close){i++;return out;}while(true){out.push(parse());skip();if(source[i]===close){i++;return out;}if(source[i++]!==",")throw Error("Missing comma "+name+" "+i);skip();if(source[i]===close){i++;return out;}}}
  if(ch==="{"){i++;const out={};skip();if(source[i]==="}"){i++;return out;}while(true){const key=parse();if(typeof key!=="string")throw Error("Nonstring dict key");skip();if(source[i++]!==":")throw Error("Missing colon");out[key]=parse();skip();if(source[i]==="}"){i++;return out;}if(source[i++]!==",")throw Error("Missing dict comma "+name+" "+i);skip();if(source[i]==="}"){i++;return out;}}}
  for(const [word,value]of [["None",null],["True",true],["False",false],["null",null],["true",true],["false",false]])if(source.startsWith(word,i)&&!/[a-zA-Z_0-9]/.test(source[i+word.length]||"")){i+=word.length;return value;}
  const n=/^-?\d+/.exec(source.slice(i));if(n){i+=n[0].length;const value=Number(n[0]);if(!Number.isSafeInteger(value))throw Error("Unsafe integer literal "+name);return value;}
  throw Error("Nonliteral assignment "+name+" at "+i+": "+source.slice(i,i+80));
 };return parse();
}



function flat(s){return s.replace(/\s+/g," ").trim();}
function theoremHeader(source,name){const start=source.indexOf("theorem "+name+"\n");if(start<0)throw Error("Missing theorem "+name);const end=source.indexOf(" := by",start);if(end<0)throw Error("Missing proof "+name);return source.slice(start,end);}
function parenthesisBinders(header){const start=header.indexOf("\n"),out=[];let i=start;while(i<header.length){while(i<header.length&&/\s/.test(header[i]))i++;if(header[i]===":")break;if(header[i]!=="(")throw Error("Unexpected binder at "+i);let depth=0,j=i;for(;j<header.length;j++){if(header[j]==="(")depth++;if(header[j]===")"&&--depth===0)break;}if(j===header.length)throw Error("Unclosed binder");const body=header.slice(i+1,j),colon=body.indexOf(":");if(colon<0)throw Error("Untyped binder");for(const n of body.slice(0,colon).trim().split(/\s+/))out.push({name:n,type:flat(body.slice(colon+1))});i=j+1;}return {binders:out,result:header.slice(i+1).trim()};}
function declBlock(source,start){const i=source.indexOf(start);if(i<0)throw Error("Missing "+start);const tail=source.slice(i+start.length),m=/\n(?:\/--|\/-!|private theorem|theorem|def|#print|end )/.exec(tail);return source.slice(i,m?i+start.length+m.index:source.length).trim();}
function equal(a,b){return JSON.stringify(a)===JSON.stringify(b);}


function reviewWidthThirteenShape(input){
 const f=input.files,s=f.source.text,p=f.sixth.text,a=JSON.parse(f.api.text),ty=JSON.parse(f.types.text),audit=f.audit.text,iv=JSON.parse(f.inverse.text),checks=[],details={};
 const ok=(name,test,extra={})=>{if(!test)throw Error(name);checks.push({name,status:"PASS",...extra});};
 const has=(text,...parts)=>parts.every(x=>text.includes(x));
 ok("Every immutable input Git identity matches",Object.values(f).every(x=>git(x.text)===x.pin));
 const e=a.endpoints[0],header=theoremHeader(s,e.short_name),parentName="four_incoming_ten_four_eighteen_nine_sixth_column_return",parentHeader=theoremHeader(p,parentName),h=parenthesisBinders(header),ph=parenthesisBinders(parentHeader);
 ok("One public theorem has exact full24 header",a.endpoints.length===1&&e.explicit_argument_count===24&&header===e.full_public_type&&h.binders.length===24&&equal(h.binders.map(x=>x.name),e.argument_order));
 ok("All original23 caller arguments remain exact",equal(h.binders.slice(0,23),ph.binders)&&equal(h.binders.at(-1),{name:"hV",type:"V = 13"})&&a.full_parent_public_type===parentHeader);
 ok("Entire parent result is the first unchanged conjunct",a.retained_parent_result===ph.result&&flat(h.result)===flat("("+ph.result+") ∧ C = 14 ∧ B = 14 ∧ A = 14 ∧ WidthThirteenCenterShape v"));
 ok("Full types preserve exact endpoint and support definition",ty.source_git_blob===f.source.pin&&equal(ty.endpoints,a.endpoints)&&equal(ty.full_support_definitions,a.full_support_definitions)&&ty.retained_parent_result===a.retained_parent_result);
 const definition=declBlock(s,"def WidthThirteenCenterShape");
 ok("Actual four-clause support definition matches metadata",definition===a.full_support_definitions.WidthThirteenCenterShape&&has(definition,"v 0 = 10","(v 1 = 4 ∨ v 1 = 13)","(v 2 = 5 ∨ v 2 = 14)","(v 3 = 5 ∨ v 3 = 14)","v 6 = 2 * (v 6 / 2)"));
 const ah=audit.slice(audit.indexOf("example"),audit.indexOf(" := by"));
 ok("Imported example retains complete24 telescope and result",ah===header.replace("theorem "+e.short_name,"example")&&audit.includes("exact "+e.name+" "+e.argument_order.join(" "))&&audit.includes("#check @"+e.name));
 ok("Exactly requested public axiom audit is emitted",equal([...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[e.short_name]));
 const imports=[...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
 ok("Direct imports use Foundation and same rawSixth only",equal(imports,a.imports)&&a.dependencies[0].source_git_blob===f.foundation.pin&&a.dependencies[1].source_git_blob===f.sixth.pin&&a.dependencies[1].status==="SOURCE_REVIEWED_NATIVE_PENDING");
 ok("All options match reviewed parent",equal([...s.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]),[...p.matchAll(/^set_option (.+)$/gm)].map(x=>x[1])));
 ok("No forbidden meta unsafe proof shortcut or extra caller appears",!/\b(?:sorry|admit|native_decide|by_contra|elab|run_tac|unsafe|axiom)\b/.test(s.replace(/\/\*[\s\S]*?\*\//g,"").replace(/\/\-[\s\S]*?\-\//g,"").replace(/--[^\n]*/g,""))&&!s.includes("_private")&&!header.includes("Canonical")&&!header.includes("Palindrome"));
 const proof=s.slice(s.indexOf(header)+header.length,s.indexOf("#print axioms"));
 ok("Parent called once on all original same rows widths and joins",proof.split("have hAll := "+parentName).length===2&&has(proof,"v c b a V C B A hv hc hb ha hVC hCB hBA hvc hcb hba hW h0 h1 h2 h3","have hRetained := hAll","exact ⟨hRetained, hC14, hB14, hA14, hShape⟩"));
 ok("Three derived14 widths come only from existing width equations",has(f.raw.text,"B = A ∧ C = B ∧ TwoElevenIncomingClockProfile v c V C")&&has(f.clock.text,"4 ≤ V ∧ 5 ≤ Q ∧ V+1 = Q")&&has(proof,"have hC14 : C = 14 := by omega","have hB14 : B = 14 := by omega","have hA14 : A = 14 := by omega"));
 ok("Clock and nongrowing profile projections use exact public definitions",has(f.raw.text,"def SecondProfile","9 ≤ B ∧ carry b B = 0")&&has(proof,"have h := hbProfile.2.1","simpa only [hB14] using h")&&has(f.clock.text,"carry v V = 1 ∧ carry q Q = 0"));
 ok("Odd-centre evenness is derived from the same admissibility",has(f.foundation.text,"(∀ i, i < L → i = L - 1 - i → q i % 2 = 0)")&&has(proof,"hv13.2.2.2.2 6 (by decide) (by decide)","have hTwice : v 6 = 2 * (v 6 / 2) := by omega","have hv6Bound : v 6 ≤ 18 := hv13.2.2.1 6 (by decide)")&&13-1-6===6);
 const middle=declBlock(s,"private theorem fourteen_middle_window"),growing=declBlock(s,"private theorem thirteen_middle_emission");
 ok("All three width14 symmetry cuts are literal7-to6",["c","b","a"].every(r=>middle.includes("change "+r+" 7 = "+r+" 6 at h"+r+"Sym"))&&14-1-7===6);
 ok("All actual middle low and high recurrences are normalized",["c","b","a"].every(r=>has(middle,"carry "+r+" 7 = ("+r+" 6 + carry "+r+" 6) / 10","carry "+r+" 8 = ("+r+" 7 + carry "+r+" 7) / 10"))&&has(middle,"rw [hcl6] at hc7eq","rw [hbl6, Nat.add_zero] at hb7eq","rw [hal6, Nat.add_zero] at ha7eq"));
 ok("All three unknown middle carry bits have Foundation bounds",["c","b","a"].every(r=>middle.includes("carry_bounded "+r+" 14 h"+r+".2.2.1 7 (by decide)")));
 ok("High8 equations use actual mirrored coefficients and supplied cuts",has(middle,"rw [hcSym, hch8] at hc8eq","rw [hbSym, hbh8] at hb8eq","rw [haSym, hah8] at ha8eq"));
 ok("The nongrowing cell identity uses low7 high8 and reflected7",has(f.foundation.text,"nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) =","2 * q i + carry q i + carry q (L - 1 - i)")&&14-6===8&&14-1-6===7&&has(middle,"nextColumns c 14 6 + 10 * (carry c 7 + carry c 8)","nextColumns b 14 6 + 10 * (carry b 7 + carry b 8)"));
 ok("Both middle emission equations substitute same physical joins",has(middle,"rw [hcb6, hc7, hch8, hcl6] at hec","rw [hba6, hb7, hbh8, hbl6] at heb")&&has(proof,"simpa only [hC14] using hcb 6 (by omega)","simpa only [hB14] using hba 6 (by omega)"));
 const lowerC=Math.ceil((10+17)/4);
 ok("Coupled centre algebra leaves exactly7 or8",lowerC===7&&4*7-17===11&&4*8-17===15&&has(middle,"have hc6Upper : c 6 ≤ 8 := by omega","have ha6Lower : 10 ≤ a 6 := by omega","c 6 = 7 ∨ c 6 = 8"));
 ok("Growing13 centre uses previous coefficient5 and actual carry7",has(growing,"folded_delay_update v 13 5","change extended v 13 7 = (v 5 + carry v 7) % 10 at hd","folded_emission_overflow v 13 6","change nextColumns v 13 6 = (v 6 + carry v 6) % 10 + extended v 13 7 at he")&&13-(5+1)===7&&13-1-5===7&&13-6===7);
 ok("The actual growing centre emission is transported through SAME v-to-c join",has(proof,"simpa only [hV] using hvc 6 (by omega)","have he6 := thirteen_middle_emission v hv13 hvG13","rw [hvc6] at he6"));


 ok("The c5=8 arm uses exact low6=1 high7=0 before quotient inference",has(proof,"simpa only [hV, Nat.reduceSub] using hvh6","rw [hv7, hvl6] at hv7eq","have hz4 : v 6 / 2 ≤ 4 := by omega","exact Or.inl ⟨hv4, hv5, hz4⟩")&&has(p,"c 5 = 8 ∧ v 4 = 18 ∧ v 5 = 9 ∧ carry v 6 = 1","carry v (V-6) = 0")&&Math.floor(8/2)===4);
 ok("The c5=9 arm transports all three high6 cuts to actual8",["C","B","A"].every(W=>proof.includes("simpa only [h"+W+"14, Nat.reduceSub] using h"+(W==="C"?"c":W==="B"?"b":"a")+"h6"))&&14-6===8);
 ok("Zero fifth coefficient normalizes its actual low6 recurrence and quotient",has(proof,"rw [hvl6, Nat.add_zero] at hv7eq","rw [hv5, hvl6, hv7eq] at he6","simp only [Nat.add_zero, Nat.zero_add] at he6","have hQuotientBound : v 6 / 10 < 10 := by omega","rw [Nat.mod_eq_of_lt hQuotientBound] at he6"));
 ok("Zero-fifth parity alternatives are exact8 or16",8%10+Math.floor(8/10)===8&&16%10+Math.floor(16/10)===7&&Math.floor(8/2)===4&&Math.floor(16/2)===8&&7%2===1&&17%2===1&&has(proof,"have hz : v 6 / 2 = 4 ∨ v 6 / 2 = 8 := by"));
 ok("Both fifth-profile correlated clauses are retained distinctly",has(f.fifth.text,"v 3 = 5 ∧ carry v 4 = 0 ∧ v 4 = 9","(v 4 = 18 ∧ carry v 5 = 1")&&has(proof,"Or.inr (Or.inl ⟨hv4, hv3, hv5, hz⟩)","Or.inr (Or.inr (Or.inl ⟨hv4, hv5, hz⟩))"));
 ok("Nine-fifth arm identifies actual7 and normalizes the ground remainder",has(proof,"change c 6 = (v 6 + 1) % 10 at he6","rw [hv5, hvl6, hv7] at he6","have hz8 : v 6 / 2 = 8 := by","Or.inr (Or.inr (Or.inr ⟨hv4, hv5, hz8⟩))")&&(9+1)%10===0&&Math.floor((16+1)/10)===1&&(16+1)%10===7&&Math.floor(16/2)===8);
 ok("Every index used is within the derived actual row width",6<13&&5<13&&7<14&&8<=14&&6<14&&proof.includes("fourteen_middle_window c b a hc14 hb14 ha14 hcNG14 hbNG14"));
 const data=JSON.parse(f.finiteData.text),groups=[0,0,0,0],mismatch=[];
 for(const r of data.rows){const [v1,v2,v3,v4,v5,z]=r.parameters,arms=[v4===18&&v5===9&&z<=4,v4===9&&v3===5&&v5===0&&(z===4||z===8),v4===18&&v5===0&&(z===4||z===8),v4===18&&v5===9&&z===8];if(arms.filter(Boolean).length>1||arms.some(Boolean)!==r.selected)mismatch.push(r.parameters);if(r.selected)arms.forEach((yes,i)=>{if(yes)groups[i]++;});}
 ok("All existing320 records agree with exactly the stated shape predicate",data.rows.length===320&&mismatch.length===0,{existing_rows_read:320,new_candidates:0,new_reverse_add_steps:0});
 ok("The existing72 survivors partition40/8/16/8 without overlap",data.surviving_cases===72&&equal(groups,[40,8,16,8]),{groups});


 const stageResults=[];
 function verifyStage(q){ok("Stage byte identities: "+q.label,git(q.full_before)===q.before_git_blob&&git(q.full_after)===q.after_git_blob&&utf8(q.full_before).length===q.before_utf8_bytes&&utf8(q.full_after).length===q.after_utf8_bytes);let x=q.full_before;const rr=[...q.replacements].sort((u,v)=>u.start_utf16-v.start_utf16);for(let i=rr.length-1;i>=0;i--){const r=rr[i];if(x.slice(r.start_utf16,r.start_utf16+r.before.length)!==r.before)throw Error("Forward slice");x=x.slice(0,r.start_utf16)+r.after+x.slice(r.start_utf16+r.before.length);}if(x!==q.full_after)throw Error("Forward image");let y=x,shift=0;const shifts=rr.map(r=>{const p=r.start_utf16+shift;shift+=r.after.length-r.before.length;return p;});for(let i=rr.length-1;i>=0;i--){const r=rr[i],at=shifts[i];if(y.slice(at,at+r.after.length)!==r.after)throw Error("Inverse slice");y=y.slice(0,at)+r.before+y.slice(at+r.after.length);}if(y!==q.full_before)throw Error("Inverse image");stageResults.push({label:q.label,before:q.before_git_blob,after:q.after_git_blob,positions:rr.length,forward_exact:true,inverse_exact:true});}
 for(const row of iv.files){ok("Creation matches complete selected "+row.role,row.stages.length===1&&row.original_git_blob===git("")&&row.selected_git_blob===f[row.role].pin&&row.stages[0].full_before===""&&row.stages[0].full_after===f[row.role].text);verifyStage(row.stages[0]);}
 const hc=iv.public_header_correspondence;ok("Three header stages bind exact parent and selected complete types",hc.parent_full_header===parentHeader&&hc.selected_full_header===header&&hc.stages.length===3&&hc.preserved_first_explicit_arguments===23&&equal(hc.sole_new_argument,{name:"hV",type:"V = 13"}));
 for(let i=0;i<hc.stages.length;i++){if(i&&hc.stages[i].full_before!==hc.stages[i-1].full_after)throw Error("Header continuity");verifyStage(hc.stages[i]);}
 details.stage_results=stageResults;details.argument_order=e.argument_order;details.existing_data_partition=groups;details.same_edges=["v,V -> c,C","c,C -> b,B","b,B -> a,A","a,A -> target prefix10/4/18/9"];details.centre_equations={middle:"b6=2*c6+1; a6=2*b6-19=4*c6-17; 10<=a6 and c6<=8 imply c6=7 or8",oldest:"c6=(v6+low6)%10+(v5+carry v7)%10",zero_fifth:"c6=v6%10+v6/10; v6 even and <=18 yield v6=8 or16",nine_fifth:"carry v7=1 and low6=1 give c6=(v6+1)%10; evenness yields v6=16"};
 return {schema:"p196-width13-center-shape-independent-checks-v1",status:"PASS_SOURCE_ONLY",checks:checks.length,results:checks,details,actions:{lean:0,native:0,provider:0,refs:0,new_census:0,new_orbit_steps:0},limitations:["Source/API/arithmetic-interface review only; Lean elaboration remains native pending.","Only previously saved320 records were read; their generator was not executed.","No modular theorem, canonical transport, actual196 occurrence or global exclusion is reviewed or claimed."]};
}
