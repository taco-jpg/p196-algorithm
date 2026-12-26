// Independent static review. Invoke reviewCenterR2(packetRaw, priorReviewRaw, q4Raw).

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

function reviewCenterR2(packetRaw,priorReviewRaw,q4Raw){
 const checks=[]; const findings=[];
 const pin=t=>{const b=utf8(t);return {bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};};
 const check=(id,ok,detail)=>{checks.push({id,pass:!!ok,detail});if(!ok)throw Error(id);};
 const p=JSON.parse(packetRaw), prior=JSON.parse(priorReviewRaw);
 const sourceName="ElevenSixFourteenSwappedRFiveFourCenterGap.lean.txt";
 const s=p.files[sourceName], audit=p.files["ImportedAudit.lean.txt"];
 const packetPin=pin(packetRaw), sourcePin=pin(s), auditPin=pin(audit), priorPin=pin(priorReviewRaw);
 check("packet_exact",packetPin.bytes===24022&&packetPin.sha256==="a52f9581054548c2eb990fd9b754af82a0ff572328c07cc43885cd8b4a6ad972"&&packetPin.git_blob==="97a82f885e9696b9766944c09ccb5a0010801b46",packetPin);
 check("source_exact",sourcePin.bytes===13718&&sourcePin.sha256==="c64a5f12de8856e100cea80ef08bc2f0c7568de527a96669527f523a2db6e0e9",sourcePin);
 check("audit_exact",auditPin.bytes===8554&&auditPin.sha256==="54a19767c0dcc86390dba3d3e46f50d35ee3c968f584f4f3ec47581016fcd365",auditPin);
 check("prior_review_exact",priorPin.bytes===13921&&priorPin.sha256==="32c26baf9afa2670190fc507610f6bfe692a667437045ed5ee9f4af0c0bf4ac5"&&priorPin.git_blob==="55723859d5bec13aead7b37dcb3b9134b3afae74",priorPin);
 check("packet_two_raw_files",Object.keys(p.files).length===2&&Object.values(p.files).every(x=>typeof x==="string"),Object.keys(p.files));
 check("uncompiled_status",p.status==="SOURCE_ONLY_UNCOMPILED_REVIEW_PENDING"&&p.current.native==="NOT_STARTED",p.status);
 check("prior_r1_unrun",p.prior_r1.native==="NOT_STARTED",p.prior_r1);
 const oldBlock=p.change.old,newBlock=p.change.new;
 const added="      all_goals change Q m = _ at hQAt\n      all_goals change carry T (L-(m+1)) = _ at hThetaAt\n      all_goals change carry R (L-(m+1)) = _ at hPhiAt\n";
 check("exact_three_line_delta",newBlock===oldBlock.replace("      all_goals omega",added+"      all_goals omega"),{added:pin(added)});
 check("single_new_block",s.split(newBlock).length===2,newBlock);
 const r1=s.replace(newBlock,oldBlock); const r1Pin=pin(r1);
 check("reconstruct_exact_r1",r1Pin.bytes===13567&&r1Pin.sha256==="3f158105954d20de1fecadd145d463d64f192d5c2fc18b6efc8d5a23f94405fc",r1Pin);
 check("forward_inverse_exact",r1.replace(oldBlock,newBlock)===s&&r1.split(oldBlock).length===2,"One forward replacement and one inverse replacement.");
 check("151_byte_addition",sourcePin.bytes-r1Pin.bytes===151&&pin(added).bytes===151,151);


 const declarations=t=>{const starts=[...t.matchAll(/^(?:private )?theorem (\w+)/gm)];return starts.map((m,i)=>{let end=i+1<starts.length?starts[i+1].index:t.indexOf("\n#print axioms",m.index);if(end<0)end=t.length;const raw=t.slice(m.index,end);const ix=raw.indexOf(":= by");return {name:m[1],header:raw.slice(0,ix),body:raw.slice(ix),raw};});};
 const d1=declarations(r1),d2=declarations(s);
 check("four_declarations",d2.length===4&&d1.length===4,d2.map(x=>x.name));
 const names=["even_six_boundary_impossible","odd_five_boundary_impossible","five_four_next_center_gap","same_rows_five_following_strict_next_center_gap"];
 check("names_unchanged",JSON.stringify(d2.map(x=>x.name))===JSON.stringify(names)&&JSON.stringify(d1.map(x=>x.name))===JSON.stringify(names),names);
 for(let i=0;i<4;i++)check("header_"+names[i],d1[i].header===d2[i].header,pin(d2[i].header));
 for(const i of [0,1,3])check("body_unchanged_"+names[i],d1[i].raw===d2[i].raw,pin(d2[i].raw));
 check("one_private_body_repair",d1[2].body.replace(oldBlock,newBlock)===d2[2].body,"Only the even-row subproof in five_four_next_center_gap changes.");
 const publicSuffix=s.slice(s.indexOf("theorem "+names[3]));const publicPin=pin(publicSuffix);
 check("complete_public_suffix",publicPin.bytes===1928&&publicPin.sha256==="08d712931991c00073d6331631631715ca6dd49093a1b592ad63bb9d7cf986d8"&&publicSuffix===r1.slice(r1.indexOf("theorem "+names[3])),publicPin);
 const prelude=s.slice(0,s.indexOf("private theorem "));
 check("prelude_options_imports_unchanged",prelude===r1.slice(0,r1.indexOf("private theorem ")),pin(prelude));
 check("sole_existing_import",[...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]).join("|")==="P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFollowing","No dependency changes.");
 check("axiom_print_unchanged",s.slice(s.indexOf("#print axioms"))===r1.slice(r1.indexOf("#print axioms")),"Same public endpoint audit print.");
 for(const word of ["sorry","admit","native_decide"])check("guard_"+word,!new RegExp("\\b"+word+"\\b").test(s),"No forbidden proof placeholder or native decision.");
 check("no_custom_elaboration",!/^\s*(axiom|unsafe|elab|macro|run_cmd)\b/m.test(s),"No new declarations of custom elaboration or axioms.");
 check("same_audit_as_r1",auditPin.bytes===prior.audit.bytes&&auditPin.sha256===prior.audit.sha256&&auditPin.git_blob===prior.audit.git_blob,prior.audit);
 check("prior_full_delta_review_pass",prior.check_count===67&&prior.finding_count===8&&prior.checks.every(x=>x.pass),"Prior R1 PASS67 +8 retained.");
 check("v0_failure_custody_unchanged",prior.original_diagnostic_log.sha256==="4e3c35dd7545139fbcfda94e862fbcabb30336943e43d8bb495f783b28771a7e"&&prior.original_diagnostic_log.bytes===8705,prior.original_diagnostic_log);


 const qpin=pin(q4Raw); check("q4_source_exact",qpin.bytes===23527&&qpin.sha256==="31d8ea7c860e2261379e278481f045069f03a056ccc0aaa65d7a9784b8ac99db",qpin);
 const profile=q4Raw.slice(q4Raw.indexOf("def FiveFourOutputProfile"),q4Raw.indexOf("def FiveFourNextProfile"));
 check("profile_exact_aliases",profile.includes("let T := nextColumns u L\n  let R := nextColumns T L\n  let Q := nextColumns R L"),"T/U, R/T, Q/R are the same actual successors.");
 check("profile_exact_reflected_indices",["let eta := carry u (L-(m+1))","let theta := carry T (L-(m+1))","let phi := carry R (L-(m+1))"].every(x=>profile.includes(x)),"Every reflected index remains L-(m+1).");
 const body=d2[2].body;
 for(const item of ["let T := nextColumns u L","let R := nextColumns T L","let Q := nextColumns R L","let j := (i+1)+1","let m := j+1","let k := m+1"])check("local_"+item,body.includes(item),item);
 check("same_profile_unfolding",body.includes("change FiveFourOutputProfile u L m at hOut"),"hOut is exactly the imported seven-row profile.");
 check("parity_retained",body.includes("have hCenter : m=E-1-m := by omega")&&body.includes("have heEven := he.2.2.2.2 m (by omega) hCenter")&&body.includes("have huFive : u m=5 := by omega"),"Actual E-center parity is applied before row selection.");
 check("same_E_U_balance",body.includes("change e m=u m+5 at heAt"),"The actual incoming equation remains.");
 check("actual_next_low_cuts_retained",["change carry u (m+1)=0 at huNext","change carry T (m+1)=1 at hTNext","change carry R (m+1)=0 at hRNext"].every(x=>body.includes(x)),"Low cuts 0/1/0 use the original profile.");
 check("actual_reflection_retained",body.includes("have hIndex : L-(m+1)=m+1 := by omega")&&body.includes("using hTNext")&&body.includes("using hRNext"),"Even-width reflection identifies actual low and back cuts.");


 const rows=[[5,11,2,5,0,0,1],[5,11,3,6,0,1,0],[5,11,3,7,0,1,1],[5,12,4,9,1,0,1],[6,13,7,14,0,1,0],[6,13,7,15,0,1,1],[6,14,8,16,1,0,0]];
 rows.forEach((v,i)=>{const line="u m="+v[0]+" ∧ T m="+v[1]+" ∧ R m="+v[2]+" ∧ Q m="+v[3]+" ∧ eta="+v[4]+" ∧ theta="+v[5]+" ∧ phi="+v[6];check("supplied_row_"+(i+1),profile.includes(line),v);});
 const cutsOnly=rows.flatMap((v,i)=>v[4]===0&&v[5]===1&&v[6]===0?[i+1]:[]);
 check("cuts_alone_retain_rows_2_and_5",JSON.stringify(cutsOnly)==="[2,5]",cutsOnly);
 const selected=rows.flatMap((v,i)=>v[0]===5&&v[4]===0&&v[5]===1&&v[6]===0?[i+1]:[]);
 check("parity_and_actual_cuts_select_row2",JSON.stringify(selected)==="[2]"&&rows[1][3]===6,selected);
 check("even_E_parity_uses_U5",((5+5)%2===0)&&((6+5)%2===1),"Only two stated U alternatives are substituted; no assignment search.");
 check("same_even_contradiction_call",body.includes("exact even_six_boundary_impossible Q L m k hQAdm hkm hLWidth\n      hQg hS0 hZ0 hQm hQLm hSL hZL (hSmall k (by omega))"),"The prior contradiction and its actual arguments are unchanged.");
 findings.push(
 {id:"delta",finding:"R2 adds exactly three all_goals change lines (151 bytes) inside the existing even seven-row selection. Removing them reconstructs the exact independently reviewed R1 source."},
 {id:"Q_alias",finding:"Q is definitionally nextColumns R L, R is nextColumns T L, and T is nextColumns u L. hQAt is the same actual Q_m equality in every original row; its right side is preserved by the inferred placeholder."},
 {id:"back_aliases",finding:"The two carry changes retain the exact natural-number index L-(m+1). They normalize only the already imported local T/R aliases in hThetaAt and hPhiAt, without rewriting width, selecting new bits or adding hypotheses."},
 {id:"rows",finding:"The unchanged even proof first uses E=2*m+1, actual admissibility center parity and E_m=U_m+5 to infer U_m=5. Back cuts 0/1/0 alone retain rows2 and5; combined with this parity conclusion they retain only row2, Q_m=6."},
 {id:"private_preservation",finding:"Both center contradiction helper bodies and all four private/public theorem headers are byte-identical. The sole changed private body still calls the same even_six_boundary_impossible endpoint."},
 {id:"public_preservation",finding:"The entire 1928-byte public theorem/proof/axiom-print suffix is byte-identical to R1. All original parameters, full parent conclusion, SAME rows and strict next-center conclusion are preserved."},
 {id:"audit_guard",finding:"The full 8554-byte imported audit is identical to the prior independently checked full1 audit. The unchanged prelude preserves imports/options; no sorry, admit, native_decide, custom elaboration or new axioms are present."},
 {id:"history",finding:"The actual v0 log remains the observed diagnostic basis. R1 was not run and R2 remains uncompiled; this report makes no R1 failure, Lean execution, object, replay, runtime or canonical acceptance claim."},
 {id:"method",finding:"This is a fresh in-memory independent byte/API/delta review using exact cloud-held source, prior review and Q4 profile bytes. Only the seven supplied profile rows and two stated parity alternatives are substituted. No host probe, assignment search, native work or source mutation occurred."}
 );
 return {schema:"serotine91-five-four-center-r2-independent-delta-review-v1",status:"PASS_STATIC_DELTA_API_NATIVE_PENDING",reviewer:"support_witness_lean",source_author:"root",packet:packetPin,source:sourcePin,reconstructed_prior_r1:r1Pin,audit:auditPin,prior_r1_review:{...priorPin,check_count:67,finding_count:8},public_suffix:publicPin,profile_source:qpin,delta:{old:oldBlock,new:newBlock,inserted:added,bytes:151},original_v0_diagnostic:prior.original_diagnostic_log,prior_r1_native:"NOT_STARTED",current_r2_native:"NOT_STARTED",checks,check_count:checks.length,findings,finding_count:findings.length,executions:{static_js:true,host_probes:0,source_edits:0,assignment_search:0,lean:0,checker:0,old_native:0,new_native:0,ref_mutations:0},canonical_acceptance_claimed:false};
}

