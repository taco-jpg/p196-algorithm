
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const z=a.slice(),n=z.length;z.push(128);while(z.length%64!==56)z.push(0);const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=3;i>=0;i--)z.push((h>>>(i*8))&255);for(let i=3;i>=0;i--)z.push((l>>>(i*8))&255);return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){return sha1([...utf8("blob "+a.length+"\0"),...a]);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}


function reviewIncomingFollowing(input){
 const P=s=>{const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};},id=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}),same=(a,b)=>canon(a)===canon(b),checks=[],ck=(name,ok,evidence)=>{if(!ok)throw Error(name);checks.push({name,status:"PASS",...(evidence===undefined?{}:{evidence})});};
 const p=JSON.parse(input),f=p.files,B=n=>f[n].content,par=JSON.parse(B("context/CenterParentPacket.json")),inc=JSON.parse(B("context/IncomingPacket.json")),I=JSON.parse(B("AUTHOR_INPUTS.json")),meta=JSON.parse(B("ENDPOINTS.json"));
 const moduleName="P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing",endpoint=moduleName+".same_rows_five_four_five_repeat_zero_following",src=B("ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing.lean.txt"),audit=B("ImportedAudit.lean.txt"),parent=par.files["ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap.lean.txt"].content,physical=inc.files["ElevenFiveFourFiveRepeatZeroIncoming.lean.txt"].content;
 ck("exact immutable complete packet",same(P(input),{bytes:856860,sha256:"ef849554a264c11117b0966a609fa9173e5ed07391c330390db6df5323d2051c",git_blob:"69efff79428e14706ae6234f895e109c7b09eda5"}));
 for(const[path,item]of Object.entries(f))ck("exact packet member "+path,same(P(item.content),id(item)));
 ck("whole frozen source/audit pins",P(src).bytes===7944&&P(src).sha256==="1a86a2530484667ef528949f2635839d8deac6165571613343770708886a63b7"&&P(audit).bytes===14351&&P(audit).sha256==="513c439747f6e7cb108820ffd8f5e3ddaeedb92bd5d7a339342ccc9bb37fffda");
 ck("both exact parent packets",P(B("context/CenterParentPacket.json")).git_blob==="0d3121b9cf9bf97b139da452285824a89cdd1709"&&P(B("context/IncomingPacket.json")).git_blob==="a3d785682db57fa2aa6fd33311d7f2e4b5e90de2");
 ck("prior independent review references",I.parent_review==="73bfdbe4478a96c94e149700c267ac9bd6bbc206"&&I.physical_review==="845dd9e8616efeecf3ba0b68aec35cc82e45fa26");
 ck("author inputs exact parent source/audit",I.parent_source===parent&&I.parent_audit===par.files["ImportedAudit.lean.txt"].content&&I.parent_example===par.type_examples[0]);
 ck("author inputs exact physical source/audit",I.physical_source===physical&&I.physical_audit===inc.files["ImportedAudit.lean.txt"].content&&I.physical_example===inc.type_examples[1]);
 function split(text,marker){const start=text.indexOf(marker);if(start<0)throw Error("missing declaration");let depth=0,colon=-1;const begin=start+marker.length;for(let i=begin;i<text.length;i++){const c=text[i];if("([{".includes(c))depth++;if(")]}".includes(c))depth--;if(depth<0)throw Error("unbalanced signature");if(depth===0&&c===":"&&text[i+1]!=="="&&colon<0)colon=i;if(depth===0&&colon>=0&&text.startsWith(":= by",i))return{binders:text.slice(begin,colon),result:text.slice(colon+1,i).trim(),proofAt:i+5};}throw Error("no outer proof");}
 const s=split(src,"theorem same_rows_five_four_five_repeat_zero_following"),a=split(meta.type_examples[0],"example"),ps=split(parent,"theorem same_rows_five_four_five_repeat_zero_center_gap"),pa=split(par.type_examples[0],"example"),g=split(physical,"theorem physical_eight_incoming_following"),ga=split(inc.type_examples[1],"example");
 ck("entire original public parameter block",s.binders===ps.binders);
 ck("entire original expanded parameter block",a.binders===pa.binders);
 const added=B("ADDED_RESULT.lean.txt").trimEnd(),addedFull=B("ADDED_FULL_RESULT.lean.txt").trimEnd();
 ck("entire prior source conclusion is first conjunct",s.result==="(\n"+ps.result+"\n    ) ∧\n    (\n"+added+"\n    )");
 ck("entire prior expanded conclusion is first conjunct",a.result==="(\n"+pa.result+"\n    ) ∧\n    (\n"+addedFull+"\n    )");
 const condition="    let Q := nextColumns (nextColumns (nextColumns u L) L) L\n    let j := (i+1)+1\n    let m := j+1\n    let k := m+1\n    Q j=4 → Q m=5 → Q k=5 →\n    let p := k+1\n",shift=t=>t.replace(/\b(?:m|k)\b/g,v=>v==="m"?"p":"r");
 ck("new consequence exact same physical result with capture-free index shift",added===condition+shift(g.result).replace(/\bFollowingRows\b/g,"ElevenFiveFourFiveRepeatZeroIncoming.FollowingRows"));
 ck("new full consequence exact reviewed physical expansion",addedFull===condition+shift(ga.result));
 ck("correct module/endpoints",p.module===moduleName&&meta.module===moduleName&&same(meta.endpoints,[endpoint])&&same(p.endpoints,[endpoint]));
 ck("one literal public theorem",same([...src.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),["same_rows_five_four_five_repeat_zero_following"]));
 ck("only exact two inherited imports",same([...src.matchAll(/^import ([^\n]+)/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap","P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming"]));
 ck("no new public room/clock/carry/age assumption",!/\bhRoom\b|\bhULowR\b|\bhUBackR\b|\bhAge\b/.test(s.binders)&&s.binders===ps.binders);
 const proof=B("PROOF.lean.txt"),declEnd=src.indexOf("\nend "+moduleName,s.proofAt);
 ck("whole proof file matches source",src.slice(s.proofAt,declEnd).trim()===proof.trim());
 ck("parent call unchanged arguments",proof.includes("a e u A E L i ha he hu hAE hEL hag heg hae heu\n      hU0 hT0 hR0 hQg hS0 hZ0 hSmall hBefore hProfile"));
 ck("same entire parent retained directly",proof.includes("refine ⟨hParent,?_⟩"));
 ck("selection stays consequence-side",proof.includes("change Q j=4 → Q m=5 → Q k=5 → _\n  intro hQFour hQFive hQRepeat"));
 ck("same center projection and derived room",proof.includes("have hCenter := hParent.2 hQFour hQFive hQRepeat\n  change p<A/2 at hCenter\n  have hRoom : p+1<A := by omega"));
 ck("same repeated row exact projection",proof.includes("have hRepeated := hParent.1.1.2 hQFour hQFive hQRepeat"));


 function unwrap(t){t=t.trim();while(t.startsWith("(")){let d=0,j=0;for(;j<t.length;j++){if(t[j]==="(")d++;else if(t[j]===")")d--;if(d===0)break;}if(j!==t.length-1)break;t=t.slice(1,-1).trim();}return t;}
 function andParts(t){t=unwrap(t);let d=0;for(let j=0;j<t.length;j++){if("([{".includes(t[j]))d++;else if(")]}".includes(t[j]))d--;else if(!d&&t[j]==="∧")return[t.slice(0,j).trim(),t.slice(j+1).trim()];}throw Error("missing top conjunction");}
 let projected=ps.result;for(const at of [1,1,2])projected=andParts(projected)[at-1];
 const compact=t=>t.replace(/\s+/g," ").trim(),change=proof.slice(proof.indexOf("  change u p=9")+9,proof.indexOf(" at hRepeated\n")).trim();
 const selected=unwrap(projected),consequence=selected.slice(selected.indexOf("    u p=9")).trim();
 ck("projection 1.1.2 contains exact 20-field repeated profile",compact(consequence)===compact(change));
 ck("projection2 is same selected strict half-bound",compact(unwrap(andParts(ps.result)[1]))===compact(condition+"k+1<A/2").replace("let p := k+1 ",""));
 const repeatBegin=parent.indexOf("  change u p=9"),repeatEnd=parent.indexOf(" at hRepeated\n",repeatBegin)+" at hRepeated\n".length;
 ck("entire twenty-field alias normalization copied literally",proof.includes(parent.slice(repeatBegin,repeatEnd)));
 const tuple=proof.match(/obtain ⟨([\s\S]*?)⟩ := hRepeated/)[1].split(",").map(x=>x.trim()),expectedTuple=["_hUP","_hTP","_hRP","_hQP","hUBackR","hTBackR","hRBackR","hULowR","hTLowR","hRLowR","hEP","_hELowP","hEBackP","hELowR","hAP","hALowR","_hABit","_hALowP","_hAK","_hAKBit"];
 ck("all twenty fields destructured in exact order",same(tuple,expectedTuple));
 ck("physical endpoint called once on same a/e/u at p",(proof.match(/\.physical_eight_incoming_following\b/g)||[]).length===1&&proof.includes("a e u A E L p ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0"));
 ck("five inherited E/A requirements exact",proof.includes("hRoom hEP hEBackP hELowR hAP hALowR"));
 ck("six actual successor cuts exact ordered mapping",proof.includes("hULowR hUBackR hTLowR hTBackR hRLowR hRBackR"));
 ck("no changed row or selected witness",!/\bchoose\b|Classical\.choose|Nat\.find|∃/.test(proof));
 ck("only one arithmetic tactic for internal room",(proof.match(/\bomega\b/g)||[]).length===1);
 ck("exact current full1 metadata",same(meta.endpoints,[endpoint])&&same(meta.type_examples,p.type_examples)&&meta.type_examples.length===1&&meta.audit_layout==="batched");
 ck("both expanded audit renderers",audit===meta.audit_header+meta.type_examples.join("\n")+"\n"+meta.endpoints.map(x=>"#print axioms "+x+"\n").join("")&&audit===meta.audit_header+meta.type_examples.map(x=>x.trimEnd()).join("\n\n")+"\n\n"+meta.endpoints.map(x=>"#print axioms "+x+"\n").join(""));
 ck("one full example and one axiom print",(audit.match(/^example\b/gm)||[]).length===1&&(audit.match(/^#print axioms /gm)||[]).length===1&&audit.endsWith("#print axioms "+endpoint+"\n"));
 ck("expanded audit has no named predicates",!/\b(FollowingRows|FiveFollowingProfile|FiveNineReturnProfile|FiveFourNextProfile|NineRows|NineRunState|OrdinaryNinePorts|OrdinaryNineStepProfile)\b/.test(audit));
 ck("all five correlated outgoing alternatives retained",(addedFull.match(/\(\(u r\)=/g)||[]).length===5&&(addedFull.match(/\(\(u r\)=17/g)||[]).length===2);
 for(const token of ["2≤e r","e r≤13","carry a (r+1)=carry a (A-r)","u r=9 ∧ e r=10","u r=14 ∧ e r=6","u r=17 ∧ e r=9","u r=18 ∧ e r=9","carry e (E-(r+1))=0","carry e (E-(r+1))=1"])ck("actual incoming correlation "+token,added.includes(token));
 for(const [label,text]of [["source",src],["audit",audit]]){
  const stripped=text.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  ck("guarded "+label,!/\b(sorry|admit|axiom|unsafe|implemented_by|native_decide|run_tac|elab_rules)\b|#eval|\bset_option\s+(?:maxHeartbeats|maxRecDepth)\s+0\b/.test(stripped));
  ck("unchanged proof policy "+label,text.includes("set_option autoImplicit false")&&text.includes("set_option Elab.async false")&&text.includes("set_option maxRecDepth 100000")&&text.includes("set_option maxHeartbeats 4000000"));
  for(const [left,right]of [["(",")"],["[","]"],["⟨","⟩"]]){let d=0,valid=true;for(const c of text){if(c===left)d++;if(c===right)d--;if(d<0)valid=false;}ck("balanced "+label+" "+left+right,valid&&d===0);}
  ck("terminal LF "+label,text.endsWith("\n"));
 }
 const reproduce=new Function(B("AUTHOR.js")+";return buildRepeatZeroFollowing;")()(I);
 ck("pure author source reproduction exact",reproduce.source.content===src);
 ck("pure author audit reproduction exact",reproduce.audit.content===audit&&same(reproduce.endpoint_data,meta));
 ck("pure author proof and result reproduction exact",reproduce.proof===proof&&reproduce.added_result===B("ADDED_RESULT.lean.txt")&&reproduce.added_full_result===B("ADDED_FULL_RESULT.lean.txt"));
 ck("retained author report exact",same(reproduce.author_report,JSON.parse(B("AUTHOR_CHECKS.json")))&&reproduce.author_report.check_count===43);
 const findings=[
 {topic:"Complete parent",result:"The old parameter block, unexpanded conclusion and expanded imported conclusion are retained literally as the first conjunct, including all old branches and all eighteen S/Z/W fields."},
 {topic:"Selection",result:"The existing Q_j=4, Q_m=5, Q_k=5 assumptions remain conclusion-side. The original a/e/u, A/E/L and i are unchanged; no replacement rows, histories or selected index are introduced."},
 {topic:"Indices",result:"The existing j=i+2, m=j+1, k=m+1 and p=k+1 continue to the unique r=p+1. Capture-free renaming of the physical theorem's previous m and next k gives p and r."},
 {topic:"Projection",result:"Independent conjunction parsing confirms hParent.1.1.2 is exactly the repeated-zero twenty-field profile, while hParent.2 is the conditional p<A/2 bound."},
 {topic:"Internal room",result:"For natural numbers, p<A/2 implies p+1<=A/2, hence 2*(p+1)<=A and p+1<A. Thus the physical room premise is derived internally without age or positivity assumptions."},
 {topic:"Actual incoming state",result:"The repeated row supplies E_p=8, E-back_p=0, E-low_r=0, A_p=3+9*A-back_p and A-low_r=A-back_p exactly."},
 {topic:"Actual outgoing state",result:"The six transferred successor cuts are U/T/R low=(0,0,1) and back=(1,1,1), all at the same r and actual reflected indices."},
 {topic:"Physical call",result:"The reviewed physical_eight_incoming_following theorem is invoked once with the same rows and original width/growth/clock agreements; all argument orientations and order match its full signature."},
 {topic:"Output profile",result:"All five outgoing parametric alternatives remain, including both U=17 arms and the U=18 inner-bit correlations. All four U/E/A incoming families and E=9 reflected-bit variants remain."},
 {topic:"Aliases",result:"The twenty-field change block is copied literally from the reviewed parent; its local T/R/Q aliases are definitionally the same nested nextColumns rows."},
 {topic:"Expanded audit",result:"The full1 audit preserves the complete expanded parent and appends the exact renamed physical expansion. Named carry profiles are fully expanded and both audit renderers are byte-identical."},
 {topic:"Proof scope",result:"The only new arithmetic step is the room inequality. No new scalar enumeration, recurrence, global realization or original196-entry claim is introduced."},
 {topic:"Provenance",result:"Both complete parent packets and exact original RepeatZero custody record are preserved. Earlier reviews are reused as source-review authority, not relabeled as new native acceptance."},
 {topic:"Verification limit",result:"Independent byte/API/type/projection review and pure JavaScript reconstruction passed. This source and its pending dependencies were not compiled or replayed by this reviewer."}
 ];
 return {schema:"p196-support-independent-source-review-v1",status:"PASS_SOURCE_API_WHOLE_PARENT_NATIVE_PENDING",module:moduleName,endpoints:[endpoint],source:P(src),audit:P(audit),packet:P(input),parent_packet:P(B("context/CenterParentPacket.json")),physical_packet:P(B("context/IncomingPacket.json")),prior_reviews:{parent:I.parent_review,physical:I.physical_review},check_count:checks.length,finding_count:findings.length,checks,findings,author_reproduction_checks:43,corrections_requested:[],native_executions:0,old_native_executions:0,provider_requests:0,assignment_searches:0,ref_mutations:0,acceptance_credit:0};
}
return reviewIncomingFollowing(input);
