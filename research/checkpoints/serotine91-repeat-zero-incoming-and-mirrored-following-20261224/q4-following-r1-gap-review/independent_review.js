
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const n=a.length,z=new Uint8Array(Math.ceil((n+9)/64)*64);z.set(a);z[n]=128;const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=0;i<4;i++){z[z.length-8+i]=(h>>>((3-i)*8))&255;z[z.length-4+i]=(l>>>((3-i)*8))&255;}return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return sha1(b);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}

function reviewQ4FollowingGap(input) {
 const checks=[],findings=[],P=s=>{const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)}};
 function ck(name,ok,evidence){checks.push({name,passed:!!ok,...(evidence===undefined?{}:{evidence})});if(!ok)throw Error(name);}
 function eq(n,a,b){ck(n,a===b);}
 function pins(n,a,b){for(const k of["bytes","sha256","git_blob"])if(b[k]!==undefined)eq(n+" "+k,a[k],b[k]);}
 function read(raw,p,n){pins(n,P(raw),p);return JSON.parse(raw);}
 function files(p,n){const F={};for(const[k,v]of Object.entries(p.files)){const s=typeof v==="string"?v:v.content;ck(n+" raw "+k,typeof s==="string");if(typeof v!=="string")pins(n+" "+k,P(s),v);F[k]=s;}return F;}
 const target=read(input.target_raw,input.target_pin,"R1 packet"),F=files(target,"R1");
 const old=read(input.v0_raw,input.v0_pin,"V0 packet"),V=files(old,"V0");
 const q2=read(input.q2_raw,input.q2_pin,"Q2 packet"),Q2=files(q2,"Q2");
 const pr=read(input.parent_review_raw,input.parent_review_pin,"Prior parent review");
 const map=read(input.map_raw,input.map_pin,"Current supplier map");
 for(const k of["swapped","uniform","foundation"])pins(k+" context",P(input[k+"_raw"]),input[k+"_pin"]);
 const module="P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFollowing",name="same_rows_five_following_four_or_nine";
 const S=F["ElevenSixFourteenSwappedRFiveFourFollowing.lean.txt"],O=V["ElevenSixFourteenSwappedRFiveFourFollowing.lean.txt"];
 const E=JSON.parse(F["ENDPOINTS.json"]),OE=JSON.parse(V["ENDPOINTS.json"]),repair=JSON.parse(F["REPAIR.json"]);
 const parent=V["context/FiveNineReturn.lean.txt"],PE=JSON.parse(V["context/FiveNineReturn.ENDPOINTS.json"]),four=V["context/FourTailStep.accepted.lean.txt"],ordinary=Q2["context/OrdinaryNinePrefix.accepted.lean.txt"],two=Q2["Q1127161716OrdinaryTwoExitExclusion.lean.txt"];
 function declarations(s){return[...s.matchAll(/^(?:(private) )?(theorem|def) ([A-Za-z0-9_]+)/gm)].map(m=>({at:m.index,private:!!m[1],kind:m[2],name:m[3]}));}
 function decl(s,n){const all=declarations(s),i=all.findIndex(x=>x.name===n);if(i<0)throw Error("No declaration "+n);let end=all[i+1]?.at??s.length;for(const marker of["\n#print axioms","\nend "]){const p=s.indexOf(marker,all[i].at);if(p>=0&&p<end)end=p;}return s.slice(all[i].at,end).trimEnd();}
 function header(s,n){const d=decl(s,n),i=d.indexOf(" := by");if(i<0)throw Error("No proof boundary "+n);return d.slice(0,i);}
 function defBody(s,n){const d=decl(s,n),i=d.indexOf(": Prop :=");if(i<0)throw Error("No definition "+n);return d.slice(i+": Prop :=".length).replace(/^\n/,"");}
 function norm(s){return s.replace(/;/g,"").replace(/\s+/g," ").trim();}
 function splitHead(h){const i=h.indexOf(" :\n");if(i<0)throw Error("No result colon");return[h.slice(0,i),h.slice(i+3)];}
 const HD=header(S,name),[params,result]=splitHead(HD),[pparams,presult]=splitHead(header(parent,"same_rows_five_nine_returns_original_state"));
 const D=declarations(S),pub=D.filter(x=>x.kind==="theorem"&&!x.private);
 eq("Exact module",target.module,module);eq("Metadata module",E.module,module);eq("One full endpoint",target.full_endpoint_count,1);eq("One public theorem",pub.length,1);eq("Public theorem name",pub[0].name,name);
 eq("Three definitions",D.filter(x=>x.kind==="def").length,3);eq("Nine private helpers",D.filter(x=>x.private).length,9);
 eq("Endpoint list",JSON.stringify(E.endpoints),JSON.stringify([module+"."+name]));
 pins("Current source",P(S),E.source);pins("Current audit",P(F["ImportedAudit.lean.txt"]),E.audit);
 eq("Original source history",F["history/PRE_REVISION_SOURCE.lean.txt"],O);eq("Original metadata history",F["history/PRE_REVISION_ENDPOINTS.json"],V["ENDPOINTS.json"]);
 eq("One original binder",O.split("(hxLower : 4≤x)").length-1,1);eq("One repaired binder",S.split("(_hxLower : 4≤x)").length-1,1);
 eq("Exact sole insertion",O.replace("(hxLower : 4≤x)","(_hxLower : 4≤x)"),S);
 eq("Exact inverse",S.replace("(_hxLower : 4≤x)","(hxLower : 4≤x)"),O);eq("One ASCII byte",P(S).bytes-P(O).bytes,1);
 pins("Repair old pin",P(O),repair.old_source);pins("Repair new pin",P(S),repair.new_source);
 eq("Unchanged full audit",F["ImportedAudit.lean.txt"],V["ImportedAudit.lean.txt"]);
 const noSource=x=>{const z=JSON.parse(JSON.stringify(x));delete z.source;return z;};
 eq("Only metadata source pin changes",JSON.stringify(noSource(E)),JSON.stringify(noSource(OE)));
 for(const d of D)eq("Declaration retained "+d.name,decl(S,d.name).replace("(_hxLower : 4≤x)","(hxLower : 4≤x)"),decl(O,d.name));
 eq("Whole parent parameters",params.replace(name,"same_rows_five_nine_returns_original_state"),pparams);
 ck("Entire parent first",norm(result).startsWith("("+norm(presult)+") ∧"));
 pins("Parent source independent binding",P(parent),pr.source);pins("Parent metadata binding",P(parent),PE.source);
 ck("Parent independent PASS",pr.status.startsWith("PASS"));eq("Prior334 checks",pr.static_check_count,334);eq("Prior32 findings",pr.symbolic_finding_count,32);
 eq("No recovered historical report claim",input.gap.prior_raw_recovered,false);
 const row=map.report.source_rows.find(x=>x.module===module);
 ck("Single map gap exact module",map.report.unbound_current_source_reviews.length===1&&map.report.unbound_current_source_reviews[0].module===module);
 pins("Map current source",P(S),row.source);pins("Map current audit",P(F["ImportedAudit.lean.txt"]),row.audit);eq("Map packet",row.packet,input.target_pin.git_blob);
 eq("Literal imports",JSON.stringify([...S.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1])),JSON.stringify(E.imports));
 eq("Expected three imports",JSON.stringify(E.imports),JSON.stringify(["P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveNineReturn","P196.Direct196Nongrowth.Q1127161716FourTailStep","P196.Direct196Nongrowth.Q1127161716OrdinaryTwoExitExclusion"]));
 const code=S.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("No placeholders or axiom declarations",!/\b(sorry|admit|sorryAx)\b|^axiom\s/m.test(code));
 ck("No native/custom evaluator",!/\b(native_decide|unsafe|elab|elab_rules|run_cmd|macro_rules)\b|#eval|#reduce/.test(code));
 eq("Exact options",JSON.stringify([...S.matchAll(/^set_option .+$/gm)].map(m=>m[0])),JSON.stringify(["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]));
 eq("One printed endpoint",JSON.stringify([...S.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1])),JSON.stringify([module+"."+name]));
 for(const n of["back_equation","growth_identity"])eq("Copied parent helper "+n,decl(S,n),decl(parent,n));
 eq("Copied ordinary Q2 helper",decl(S,"ordinary_exit_profile"),decl(two,"ordinary_exit_profile"));
 eq("Copied center ordinary helper",decl(S,"ordinary_exit_profile"),decl(V["context/OrdinaryNineExitCenter.accepted.lean.txt"],"ordinary_exit_profile"));
 const fourResult=splitHead(header(four,"growth_two_nongrowths_four_tail_step"))[1].trim();
 eq("Complete FourTailPoint API",defBody(S,"FourTailPoint").trim(),fourResult);

 const defs={
 FiveFollowingProfile:{body:defBody(input.swapped_raw,"FiveFollowingProfile"),args:["a","e","u","A","E","L","i"]},
 FiveNineReturnProfile:{body:defBody(parent,"FiveNineReturnProfile"),args:["a","e","u","A","E","L","i"]},
 NineRunState:{body:defBody(input.uniform_raw,"NineRunState"),args:["a","e","u","A","E","L","i","k"]},
 OrdinaryNinePorts:{body:defBody(ordinary,"OrdinaryNinePorts"),args:["q","L","i"]},
 OrdinaryNineStepProfile:{body:defBody(ordinary,"OrdinaryNineStepProfile"),args:["q","L","i"]},
 FourTailPoint:{body:defBody(S,"FourTailPoint"),args:["q","L","i"]},
 FiveFourOutputProfile:{body:defBody(S,"FiveFourOutputProfile"),args:["u","L","m"]},
 FiveFourNextProfile:{body:defBody(S,"FiveFourNextProfile"),args:["a","e","u","A","E","L","i"]}};
 function bind(body,args,values){return "(\n"+args.map((a,i)=>"let "+a+" := "+values[i]+";").join("\n")+"\n"+body+"\n)";}
 function expand(s){for(let round=0;round<12;round++){let changed=false;for(const[n,d]of Object.entries(defs)){const re=new RegExp("\\b"+n+"((?:\\s+(?:[A-Za-z_][A-Za-z0-9_]*|[0-9]+)){"+d.args.length+"})(?![A-Za-z0-9_])","g");s=s.replace(re,(_,a)=>{changed=true;return bind(d.body,d.args,a.trim().split(/\s+/));});}if(!changed)return s;}throw Error("Expansion recursion");}
 const expectedType=expand(HD.replace("theorem "+name,"example")),ex=E.type_examples[0],proofAt=ex.indexOf(" := by");
 eq("One type example",E.type_examples.length,1);eq("Full source type expands to audit",norm(expectedType),norm(ex.slice(0,proofAt)));
 for(const n of Object.keys(defs))ck("Expanded predicate "+n,!new RegExp("\\b"+n+"\\b").test(ex.slice(0,proofAt)));
 const parentEx=PE.type_examples[0],oldHead=parentEx.slice(0,parentEx.indexOf(" := by")),pi=oldHead.indexOf("(hProfile :");
 let depth=0,pend=-1;for(let i=pi;i<oldHead.length;i++){if(oldHead[i]==="(")depth++;if(oldHead[i]===")"&&--depth===0){pend=i+1;break;}}
 ck("Balanced full parent hProfile",pi>=0&&pend>pi);
 const oldParams=oldHead.slice(0,pend),oldResult=oldHead.slice(pend).trim().replace(/^:\s*/,"");
 const expandedNext=defs.FiveFourNextProfile.body.replace("FourTailPoint Q L m",bind(fourResult,["q","L","i"],["Q","L","m"])).replace("FiveFourOutputProfile u L m",bind(defs.FiveFourOutputProfile.body,["u","L","m"],["u","L","m"]));
 const callArgs="a e u A E L i ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hQg hS0 hZ0 hSmall hBefore hProfile";
 const rebuilt=oldParams+" :\n    ("+oldResult+") ∧\n    (let Q := nextColumns (nextColumns (nextColumns u L) L) L\n     let j := (i+1)+1\n     (Q j=4 ∨ Q j=9) ∧ (Q j=4 → "+bind(expandedNext,defs.FiveFourNextProfile.args,["a","e","u","A","E","L","i"])+")) := by\n  exact "+module+"."+name+" "+callArgs+"\n";
 eq("Byte-exact full example reconstruction",rebuilt,ex);
 const query="#print axioms "+module+"."+name+"\n",audit=E.audit_header+rebuilt+"\n"+query;
 eq("Canonical full audit renderer",audit,F["ImportedAudit.lean.txt"]);
 eq("Portable full audit renderer",E.audit_header+rebuilt.trimEnd()+"\n\n"+query,F["ImportedAudit.lean.txt"]);
 eq("Batched example-query layout",E.audit_layout,"batched");
 eq("Exact example application",ex.slice(proofAt)," := by\n  exact "+module+"."+name+" "+callArgs+"\n");
 const api={parent:header(parent,"same_rows_five_nine_returns_original_state"),q2:header(two,"ordinary_two_exit_impossible"),q4:header(four,"growth_two_nongrowths_four_tail_step")};
 ck("Q2 endpoint exact next room",api.q2.includes("(hnext : j+1<L)")&&api.q2.includes("(htwo : q j=2) : False"));
 ck("Q2 SAME rows and ports call",S.includes("Q L j hQAdm hj0 hmL hQg hS0 hZ0 hNextSmall hPorts hPoint hTwo"));
 ck("Whole parent exact call",S.includes("have hParent := same_rows_five_nine_returns_original_state a e u A E L i\n    ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hQg hS0 hZ0 hSmall hBefore hProfile"));
 ck("Parent retained directly",S.includes("refine ⟨hParent,hFourOrNine,?_⟩"));
 ck("Room derived before Q2 exclusion",S.indexOf("have hmA : j+1<A := next_room A i hBefore")<S.indexOf("have hNotTwo"));
 eq("Room helper full statement",header(S,"next_room"),"private theorem next_room (A i : Nat) (h : i+1<A/2) :\n    ((i+1)+1)+1<A");
 ck("FourTail SAME previous/current cut call",S.includes("q L (j+1) hq (by omega) hnext hg hs0 hz0 hPrevious hQLNext hPreviousBack\n    hSLNext hNextBacks.1 hZLNext hNextBacks.2 hsmall"));
 ck("Q4 Z-low derived",S.includes("rw [hfour,hNextBacks.1] at hZLFormula"));
 ck("Q4 actual reflected state",S.includes("have hTheta : carry T (L-(j+1))=1 := by omega")&&S.includes("exact ⟨hEta,hTheta,hPhi⟩"));
 for(const s of["change carry T L=0 at hT0","change carry R L=0 at hR0","change carry Q L=1 at hQg","change carry (nextColumns Q L) (L+1)=0 at hS0","change carry (nextColumns (nextColumns Q L) (L+1)) (L+1)=0 at hZ0"])ck("Normalized clock "+s,S.includes(s));
 for(const s of["hU0","hT0","hR0"])ck("Actual width "+s,S.includes("simp [nextWidth,"+s+"]"));
 ck("Scalar physical argument order",S.includes("hLower hEta hTheta hPhi hUBack hTBack hRBack hUOut hTOut hROut hCover"));
 ck("Carry bounds at actual indices",S.includes("carry_bounded u L hu.2.2.1 (L-(m+1))")&&S.includes("carry_bounded T L hT.2.2.1 (L-(m+1))")&&S.includes("carry_bounded R L hR.2.2.1 (L-(m+1))"));
 ck("Delayed actual growth balances",S.includes("rw [hIndex,hae (j+1) hmE,hA14,hAB] at hAGrow")&&S.includes("rw [hIndex,heu (j+1) hmL,hE4,hEB] at hEGrow"));
 ck("Actual incoming quotient order",S.includes("hABack hEBack hAEq hEUq hUCover"));
 ck("Full final19 tuple",S.includes("exact ⟨hmA,hmL,hQFour,hUL,hBacks.1,hTL,hBacks.2.1,hRL,hBacks.2.2,\n    hFour,hNext,hEValue,hELNext,hEBOne,hELNextNext,hALNext,hAValue,hALNextNext,hABound⟩"));
 const rows=[[5,11,2,5,0,0,1],[5,11,3,6,0,1,0],[5,11,3,7,0,1,1],[5,12,4,9,1,0,1],[6,13,7,14,0,1,0],[6,13,7,15,0,1,1],[6,14,8,16,1,0,0]],labels=["u m","T m","R m","Q m","eta","theta","phi"],rowChecks=[];
 for(const row of rows){const[x,t,r,q,eta,theta,phi]=row;ck("Literal row "+row.join(","),defs.FiveFourOutputProfile.body.includes(labels.map((v,i)=>v+"="+row[i]).join(" ∧ ")));
 const tests={"U reflected":Math.floor((x+eta)/10)===0,"T reflected":Math.floor((t+theta)/10)===1,"R reflected":Math.floor((r+phi)/10)===0,"T emission":t===(x+1)%10+(x+eta)%10,"R emission":r===t%10+(t+theta)%10,"Q emission":q===r%10+(r+phi)%10,"next lows":Math.floor((x+1)/10)===0&&Math.floor(t/10)===1&&Math.floor(r/10)===0,"bits":[eta,theta,phi].every(v=>v===0||v===1),"cover":[5,6,7,9,14,15,16].includes(q)};
 for(const[n,v]of Object.entries(tests))ck("Supplied "+row.join(",")+" "+n,v);rowChecks.push({row,tests});}
 const families=[[5,10,5,0],[5,10,14,1],[6,11,6,0],[6,11,15,1]];
 for(const[u,e,a,ab]of families){ck("Incoming family "+[u,e,a,ab].join(","),e===u+5&&a===u+9*ab&&e===(a+1)%10+4+ab&&u===e%10+5&&Math.floor((a+1)/10)===ab&&Math.floor(e/10)===1);ck("Actual inner bits retain "+[u,e,a,ab].join(","),Math.floor(a/10)===ab&&Math.floor((a+1)/10)===ab&&Math.floor(e/10)===1&&Math.floor((e+1)/10)===1);}
 const foundationHeaders={};for(const n of["column_equation","folded_carry_transition","folded_emission_no_overflow","folded_emission_overflow","next_column_overflow_interior","carry_bounded","admissible_next"]){foundationHeaders[n]=header(input.foundation_raw,n);ck("Foundation API "+n,foundationHeaders[n].length>0);}
 ck("Actual carry recurrence",input.foundation_raw.includes("| i + 1 => (q i + carry q i) / 10"));
 ck("Admissible coefficient bound",input.foundation_raw.includes("(∀ i, i < L → q i ≤ 18)"));
 ck("Admissible actual symmetry",input.foundation_raw.includes("(∀ i, i < L → q i = q (L - 1 - i))"));
 ck("Growth identity orientation",foundationHeaders.column_equation.includes("output q i + 10 * carry q (i + 1) = q i + carry q i")&&foundationHeaders.next_column_overflow_interior.includes("q i + q (i - 1) + carry q i + carry q (L - i)"));

 function finding(name,statement){findings.push({name,statement});}
 finding("Review gap","Historical Verifier307+24 is session-reported, but raw report/program bytes are not recovered. This is a new independent review of exact current R1, with no reconstruction or relabeling of the historical verdict.");
 finding("Native history","Root historically reported local compile/SAME-object replay/full1 audit PASS in session84525. No stages are repeated, and no canonical acceptance or reusable object is bound here.");
 finding("Interface","All original a/e/u, A/E/L/i, admissibility, actual growth agreements, clocks, W bound, strict-half condition and FiveFollowingProfile arguments are byte-identical to the parent.");
 finding("Whole parent","The complete original conjunction, including Q_j9 conditional return to phase4, remains the first conjunct. No replacement rows, indices or witnesses are selected.");
 finding("Room","With j=i+2,m=i+3, i+1<floor(A/2) implies A>=2*i+4, hence A-m>=i+1>=1. Therefore m<A<E<L internally, including i=0.");
 finding("Q2","The public ordinary_two_exit_impossible uses SAME Q,j, derived j+1<L, retained ports/profile and W-small at j+1. No new scalar proof or free carry premise is substituted.");
 finding("Q4 cuts","Q_j4=2+2*T-back(m) forces T-back(m)1, with U-back(m)0,R-back(m)0 and low cuts(1,0,0). The retained Q9 alternative cannot satisfy this conditional branch.");
 finding("Ordinary transition","Q4 gives S-back(m)1,Z-back(m)0. The copied exact helper gives Q-low(m)0,S-low(m)1,Z-low(m)=(8+1+1)/10=1, supplying every FourTailStep hypothesis.");
 finding("Full imported point","FourTailPoint is the entire literal FourTailStep conclusion, retaining every S/Z/W/carry implication and Q9 branch, not only its Q cover.");
 finding("Actual transport","Admissible T/R derive through unchanged nongrowth widths. Every eta/theta/phi is the actual carry at L-(m+1); actual reflected transitions and low recurrences supply all scalar premises.");
 finding("Upper interval","U-back0 gives x<=9; R-back0 gives r<=9 and q=2*r+phi. x9 forces eta0,t9,theta1,r9,phi0,q18, violating the supplied cover. Thus x<=8.");
 finding("Middle interval","Then t=2*x+1+eta. T-back1 gives t>=9; t9 again forces q18. Hence10<=t<=18, r+20=2*t+theta. Exact Q cover then forces x5/6.");
 finding("Seven branches","x5/eta0 gives t11,r2/3,Q5/6/7; x5/eta1 gives t12,theta0,r4,phi1,Q9. x6/eta0 gives t13,theta1,r7,Q14/15; x6/eta1 gives t14,theta0,r8,phi0,Q16. All seven exact correlated disjuncts survive.");
 finding("Successor low cuts","U5/6 yields next low0; T11..14 yields next low1; R2..8 yields next low0. Actual reflected bit bounds remain in the output profile.");
 finding("Incoming balance","SAME A growth uses old A_j14/back1 to yield E_m=(A_m+1)%10+4+A-back(m). SAME E growth uses old E_j4/back0 to yield U_m=E_m%10+4+E-back(m).");
 finding("E boundary","E_m>=4. E-back0 gives E<=9 then U=E+4>=8, impossible for U5/6. E-back1 gives E>=9; E9 gives U14, so E>=10 and E=U+5=10/11.");
 finding("A boundary","A-back0 gives A<=9, but A9 gives E4; hence A<=8 and A=U. A-back1 gives A>=9, but A9 gives E5; hence A>=10 and A=U+9. Both actual aliases are retained.");
 finding("Incoming low carries","Previous A-low(m)1 and E-low(m)0 imply next A-low=A-back and next E-low1 in all four A/E families; E-back(m)1 is derived, not assumed.");
 finding("Nat indices","N-1-i=N-(i+1) holds over Nat; N-i+1=N-(i-1) uses the actual positive-interior bounds. (j+1)-1=j is exact. No natural subtraction is replaced by an unguarded integer equation.");
 finding("R1 delta","The sole source edit adds an ASCII underscore to an unused private binder. Its lower-bound premise remains, and every proof body, public header, profile definition and full audit is byte-identical to v0.");
 finding("Full audit","Exact source definitions expand all eight predicates. The complete imported type and original argument list reconstruct the unchanged8508-byte audit with both independent renderers.");
 finding("Scope","This source/API/symbolic PASS does not assert global orbit realization, source performance, native acceptance or ref authority. Only supplied literal rows are substituted; no assignment/orbit search occurs.");
 return {
 schema:"p196-independent-q4-following-r1-review-gap-repair-v1",
 status:"PASS_FRESH_INDEPENDENT_SOURCE_API_FULL1_REVIEW_GAP_REPAIR_NATIVE_PENDING",
 reviewer:"/root/support_witness_lean",source_author:"/root/direct196_frontier",module,endpoints:E.endpoints,
 packet:input.target_pin,source:P(S),audit:P(audit),historical_review_gap:input.gap,
 prior_parent_review:{pin:input.parent_review_pin,status:pr.status,checks:334,findings:32,reused_without_reproof:true},
 current_supplier_map:input.map_pin,source_correction_requested:false,
 public_header:HD,full_expanded_example:rebuilt,audit_header:E.audit_header,full_audit:audit,
 contexts:{v0:input.v0_pin,q2:input.q2_pin,swapped:input.swapped_pin,uniform:input.uniform_pin,foundation:input.foundation_pin,parent:P(parent),four_tail:P(four),ordinary:P(ordinary)},
 public_dependency_apis:api,foundation_api_headers:foundationHeaders,exact_profile_definitions:defs,
 supplied_rows:rowChecks,supplied_incoming_families:families,check_count:checks.length,checks,
 mathematical_finding_count:findings.length,findings,all_checks_pass:checks.every(x=>x.passed),
 execution:{mode:"INDEPENDENT_PURE_JAVASCRIPT_BYTE_API_AND_SUPPLIED_ROW_CHECKS",author_programs_executed:0,lean:0,checker:0,host_commands:0,old_native:0,new_native:0,provider_original_acquisitions:0,ref_mutations:0,assignment_searches:0,inverse_orbit_queries:0,canonical_acceptance_claim:false}};
}
