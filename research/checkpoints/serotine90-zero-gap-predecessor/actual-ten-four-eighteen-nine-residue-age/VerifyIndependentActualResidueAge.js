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
function theoremHeader(source,name){const start=source.indexOf("theorem "+name);if(start<0)throw Error("Missing theorem "+name);const end=source.indexOf(" := by",start);if(end<0)throw Error("Missing proof "+name);return source.slice(start,end);}
function parenthesisBinders(header){const start=header.indexOf("\n"),out=[];let i=start;while(i<header.length){while(i<header.length&&/\s/.test(header[i]))i++;if(header[i]===":")break;if(header[i]!=="(")throw Error("Unexpected binder at "+i);let depth=0,j=i;for(;j<header.length;j++){if(header[j]==="(")depth++;if(header[j]===")"&&--depth===0)break;}if(j===header.length)throw Error("Unclosed binder");const body=header.slice(i+1,j),colon=body.indexOf(":");if(colon<0)throw Error("Untyped binder");for(const n of body.slice(0,colon).trim().split(/\s+/))out.push({name:n,type:flat(body.slice(colon+1))});i=j+1;}return {binders:out,result:header.slice(i+1).trim()};}
function declBlock(source,start){const i=source.indexOf(start);if(i<0)throw Error("Missing "+start);const tail=source.slice(i+start.length),m=/\n(?:\/--|\/-!|private theorem|theorem|def|#print|end )/.exec(tail);return source.slice(i,m?i+start.length+m.index:source.length).trim();}
function equal(a,b){return JSON.stringify(a)===JSON.stringify(b);}


function reviewActualWidthFifteen(input){
 const f=input.files,s=f.source.text,parent=f.age.text,a=JSON.parse(f.api.text),ty=JSON.parse(f.types.text),audit=f.audit.text,iv=JSON.parse(f.inverse.text),checks=[],details={};
 const ok=(name,test,extra={})=>{if(!test)throw Error(name);checks.push({name,status:"PASS",...extra});},has=(q,...v)=>v.every(x=>q.includes(x));
 ok("All selected immutable source identities are exact",Object.values(f).every(q=>git(q.text)===q.pin)&&input.closure.every(q=>git(q.text)===q.source_git_blob&&utf8(q.text).length===q.utf8_bytes));
 const ep=a.endpoints[0],header=theoremHeader(s,ep.short_name),ph=theoremHeader(parent,"actual196_ten_four_eighteen_nine_sharp_age"),hs=parenthesisBinders(header),ps=parenthesisBinders(ph);
 ok("Complete public9 caller remains unchanged",hs.binders.length===9&&equal(hs.binders,ps.binders)&&equal(hs.binders.map(x=>x.name),ep.argument_order)&&ep.explicit_argument_count===9&&header===ep.full_public_type);
 ok("Only returned age and width bounds strengthen",hs.result===ps.result.replace("24 ≤ k ∧ 14 ≤ L","26 ≤ k ∧ 15 ≤ L"));
 ok("Full type metadata is exact",ty.source_git_blob===f.source.pin&&equal(ty.endpoints,a.endpoints)&&a.source_utf8_bytes===utf8(s).length);
 const ah=audit.slice(audit.indexOf("example"),audit.indexOf(" := by"));
 ok("Imported audit retains the unspecialized full9 type and call",ah===header.replace("theorem "+ep.short_name,"example")&&audit.includes("exact "+ep.name+" "+ep.argument_order.join(" "))&&audit.includes("#check @"+ep.name));
 ok("Exactly the public endpoint is printed for axiom audit",equal([...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[ep.short_name]));
 ok("Options remain the same as sharpAge",equal([...s.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]),[...parent.matchAll(/^set_option (.+)$/gm)].map(x=>x[1])));
 ok("The exact four public suppliers are imported",equal([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),a.imports)&&equal(a.dependencies.map(x=>x.source_git_blob),[f.age.pin,f.shape.pin,f.arithmetic.pin,f.mod3.pin]));
 const supplierChecks={sharp_age:[f.age.text,"actual196_ten_four_eighteen_nine_sharp_age"],width13_shape:[f.shape.text,"four_incoming_ten_four_eighteen_nine_width_thirteen_center_shape"],canonical_residue:[f.arithmetic.text,"canonical_thirteen_profile_mod_eleven_forces_mod_three"],existing_mod3:[f.mod3.text,"orbit196_mod3_ne_zero"]};
 ok("Every exact public supplier header matches its source",Object.entries(supplierChecks).every(([k,[text,name]])=>a.exact_public_supplier_headers[k]===theoremHeader(text,name)));
 ok("Every public Foundation supplier header is exact",Object.entries(a.exact_public_supplier_headers.foundation).every(([name,text])=>text===theoremHeader(f.foundation.text,name)));
 const canonical=declBlock(f.canonicalSixth.text,"def CanonicalFourIncomingSixth");
 ok("Complete canonical history definition is retained",canonical===a.retained_complete_canonical_definition&&has(canonical,"Canonical (orbit n 3) a A","Canonical (orbit n 2) b B","Canonical (orbit n 1) c C","Canonical n v V"));
 const proof=s.slice(s.indexOf(header)+header.length,s.indexOf("#print axioms"));
 ok("SharpAge supplies the same caller and untouched history",has(proof,"obtain ⟨hOld, hk24, hL14⟩ := actual196_ten_four_eighteen_nine_sharp_age\n    k d L hd hL h0 h1 h2 h3","have hRetained := hOld","exact ⟨hRetained, hk26, hL15⟩"));
 ok("Eight original witnesses and17 original facts are preserved",equal(a.proof_binding.retained_witnesses,["a","A","b","B","c","C","v","V"])&&equal(a.proof_binding.retained_facts,["ha","hb","hc","hv","haAdm","hbAdm","hcAdm","hvAdm","hAL","hda","hBA","hba","hCB","hcb","hVC","hvc","hSixth"])&&has(proof,iv.unchanged_parent_proof_fragments[0].content));
 ok("Nongrowth width transport uses the actual a clock",has(proof,"have haNG : carry (columnSum a A) A = 0 := haProfile.2.2.1","simpa only [nextWidth, haNG, if_true] using hAL","have hCeq : C = L := by omega","have hVplus : V + 1 = C := hClock.2.2.1")&&has(f.raw.text,"4 ≤ A ∧ 9 ≤ A ∧ carry a A = 0","B = A ∧ C = B")&&has(f.clock.text,"4 ≤ V ∧ 5 ≤ Q ∧ V+1 = Q"));
 ok("Only the remaining oldest width13 boundary is assumed internally",has(proof,"have hVnot13 : V ≠ 13 := by","intro hV13")&&!header.includes("V = 13")&&!header.includes("hk"));
 ok("Shape theorem uses the same paired rows and complete three joins",has(proof,"(columnSum v V) (columnSum c C) (columnSum b B) (columnSum a A)\n      V C B A hvAdm hcAdm hbAdm haAdm hVC hCB hBA hvc hcb hba")&&[0,1,2,3].every(i=>proof.includes("((hda "+i+" (by omega)).symm.trans h"+i+")"))&&has(proof,"(by rw [hAL]; exact hL)"));
 ok("The oldest canonical number remains exactly orbit196(k-4)",has(proof,"have hv13 : Canonical (orbit 196 (k - 4)) v 13 := by","simpa only [hV13] using hv","have hShape13 : WidthThirteenCenterShape (columnSum v 13) := by","simpa only [hV13] using hShape"));


 ok("Odd centre uses the original canonical digit at index6",has(proof,"have hCentrePair : columnSum v 13 6 = 2 * v 6 := by","change v 6 + v 6 = 2 * v 6","have hCentreHalf : columnSum v 13 6 / 2 = v 6 := by","rw [hCentrePair]")&&13-1-6===6);
 const wd=declBlock(f.shape.text,"def WidthThirteenCenterShape"),rd=declBlock(f.arithmetic.text,"def CentreShape");
 let cases=wd.slice(wd.indexOf("((v 4"));cases=cases.slice(1,-1).replace(/v 6 \/ 2/g,"centreDigit").replace(/v 4/g,"fourth").replace(/v 5/g,"fifth").replace(/v 3/g,"third");
 const residueCases=rd.slice(rd.indexOf(": Prop :=")+9).trim();
 ok("All four centre cases match by definitional substitution",flat(cases)===flat(residueCases)&&has(proof,"change CentreShape (columnSum v 13 3) (columnSum v 13 4)\n      (columnSum v 13 5) (columnSum v 13 6 / 2) at hCases","simpa only [hCentreHalf] using hCases"));
 ok("Mod11 applies to the exact oldest time using the inherited age",has(proof,"have h11 : orbit 196 (k - 4) % 11 = 0 :=","AstraModular.orbit_mod11_eq_zero_of_six_le\n        196 (k - 4) (by decide) (by omega)")&&24-4>=6&&196>0);
 ok("Canonical residue supplier receives the same n and original digits",has(proof,"canonical_thirteen_profile_mod_eleven_forces_mod_three\n        (orbit 196 (k - 4)) v hv13 hv0 hv1 hv2 hv3 hDigitShape h11"));
 ok("Existing mod3 invariant is called once without reproof",proof.split("Agent315.TemporalColumn99.orbit196_mod3_ne_zero").length===2&&has(proof,"exact Agent315.TemporalColumn99.orbit196_mod3_ne_zero (k - 4) h3zero")&&!/\binduction\b/.test(proof));
 const dep=a.dependencies.find(x=>x.source_git_blob===f.mod3.pin);
 ok("Existing mod3 source interface is separated from unresolved object custody",dep.original_object_authority===null&&dep.original_trace_authority===null&&dep.accepted_module_key===null&&a.mod3_selection.object_trace_authority_asserted===false&&a.closure.original_object_authority_asserted===false&&equal(a.closure.unresolved_existing_object_modules,[dep.module]));
 ok("Width14 boundary exclusion yields15 with the original9 premises",has(proof,"have hL15 : 15 ≤ L := by omega","have hC15 : 15 ≤ C := by omega")&&14-1===13&&hs.binders.length===9);
 ok("The canonical c row is identified at exact actual time k-3",has(proof,"have hIndex : k - 4 + 1 = k - 3 := by omega","have hTime : orbit (orbit 196 (k - 4)) 1 = orbit 196 (k - 3) := by","(LychrelCertificates.orbit_add 196 (k - 4) 1).symm","have hcActual : Canonical (orbit 196 (k - 3)) c C := by","rw [← hTime]\n    exact hc"));
 ok("The numeric width supplier transports widths without replacing c",has(proof,"DecimalWidthGrowth.numeric196_width_bounds (k - 3)","(orbit 196 (k - 3)) e W he).symm.trans","(orbit 196 (k - 3)) c C hcActual)","have hWC : W = C :=","have hCUpper : 2 * C ≤ (k - 3) + 7 := by","simpa only [hWC] using hUpper"));
 ok("The SAME-c inequality proves26 at the correct offset",has(proof,"have hCUpperActual : 2 * C ≤ k + 4 := by omega","have hk26 : 26 ≤ k := by omega","exact ⟨hRetained, hk26, hL15⟩")&&2*15-4===26);
 for(const [i,r]of iv.unchanged_parent_proof_fragments.entries())ok("Exact unchanged parent proof span "+(i+1),git(r.content)===r.git_blob&&parent.slice(r.parent_start_utf16,r.parent_start_utf16+r.content.length)===r.content&&s.slice(r.selected_start_utf16,r.selected_start_utf16+r.content.length)===r.content);
 const clean=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ok("No proof shortcut, imported private resolver, choice or replacement witness",!/\b(sorry|admit|axiom|unsafe|elab|run_tac|native_decide|Classical\.choose)\b/.test(clean)&&!/^def\s/m.test(clean)&&!/_private|mkPrivateName/.test(clean));
 ok("Every recursive source import matches its literal module header",input.closure.length===19&&input.closure.every(n=>equal([...n.text.matchAll(/^import (P196\..+)$/gm)].map(x=>x[1]),n.direct_p196_imports))&&equal(input.closure.map(({text,...r})=>r),a.closure.nodes));
 const byModule=new Map(input.closure.map(n=>[n.module,n])),seen=new Set(),active=new Set();
 function visit(m){if(active.has(m))throw Error("Import cycle "+m);if(seen.has(m))return;const n=byModule.get(m);if(!n)throw Error("Missing import "+m);active.add(m);for(const im of n.direct_p196_imports)visit(im);active.delete(m);seen.add(m);}
 visit(a.module);
 ok("The complete selected source closure is exactly19",seen.size===19&&byModule.size===19&&[...byModule.keys()].every(k=>seen.has(k)));
 details.closure=input.closure.map(({text,...r})=>r);
 let stageCount=0,positionCount=0;
 function verifyStage(st){
  if(git(st.full_before)!==st.before_git_blob||git(st.full_after)!==st.after_git_blob||utf8(st.full_before).length!==st.before_utf8_bytes||utf8(st.full_after).length!==st.after_utf8_bytes)throw Error("Stage identity "+st.label);
  const rs=st.replacements.slice().sort((a,b)=>a.start_utf16-b.start_utf16);let end=-1,shift=0;
  const inverse=[];
  for(const r of rs){if(r.start_utf16<end||st.full_before.slice(r.start_utf16,r.start_utf16+r.before.length)!==r.before)throw Error("Forward position "+st.label);end=r.start_utf16+r.before.length;inverse.push({...r,start_utf16:r.start_utf16+shift});shift+=r.after.length-r.before.length;}
  let t=st.full_before;
  for(const r of [...rs].reverse())t=t.slice(0,r.start_utf16)+r.after+t.slice(r.start_utf16+r.before.length);
  if(t!==st.full_after)throw Error("Whole forward "+st.label);
  for(const r of [...inverse].reverse()){if(t.slice(r.start_utf16,r.start_utf16+r.after.length)!==r.after)throw Error("Inverse position "+st.label);t=t.slice(0,r.start_utf16)+r.before+t.slice(r.start_utf16+r.after.length);}
  if(t!==st.full_before)throw Error("Whole inverse "+st.label);
  stageCount++;positionCount+=rs.length;
 }
 ok("The exact four complete creation records are selected",iv.files.length===4&&equal(iv.files.map(x=>x.role),["source","api","types","audit"])&&iv.files.every(x=>x.original_git_blob===git("")&&x.selected_git_blob===f[x.role].pin&&x.stages.length===1&&x.stages[0].full_before===""&&x.stages[0].full_after===f[x.role].text));
 for(const file of iv.files){for(const st of file.stages)verifyStage(st);ok("Whole forward/inverse: "+file.role,true,{stages:file.stages.length});}
 const hc=iv.public_header_correspondence;
 ok("Only the name and two result bounds change in the full public header",hc.full_parent_header===ph&&hc.full_selected_header===header&&hc.stages.length===2&&hc.stages[0].full_before===ph&&hc.stages[0].full_after===hc.stages[1].full_before&&hc.stages[1].full_after===header&&hc.new_caller_premises===0);
 for(const st of hc.stages)verifyStage(st);
 ok("Every whole-source and public-header inverse closes",stageCount===6&&positionCount===6);
 ok("No runtime, dataset, orbit calculation, invariant proof or source mutation",input.native_invocations===0&&input.provider_acquisitions===0&&input.ref_mutations===0&&input.new_censuses===0&&input.existing_invariant_reproofs===0&&input.source_mutations===0);
 return {schema:"p196-independent-actual-width15-age26-source-peer-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",source_git_blob:f.source.pin,check_count:checks.length,checks,explicit_public_arguments:9,endpoints:1,retained_canonical_witnesses:8,retained_canonical_facts:17,source_closure:seen.size,source_closure_utf8_bytes:input.closure.reduce((n,r)=>n+r.utf8_bytes,0),full_creation_stages:4,full_header_stages:2,stage_count:stageCount,position_count:positionCount,original_mod3_object_authority:"UNRESOLVED",original_mod3_trace_authority:"UNRESOLVED",accepted_mod3_key:null,new_caller_premises:0,new_censuses:0,existing_invariant_reproofs:0,native_invocations:0,provider_acquisitions:0,ref_mutations:0,source_mutations:0,details};
}
