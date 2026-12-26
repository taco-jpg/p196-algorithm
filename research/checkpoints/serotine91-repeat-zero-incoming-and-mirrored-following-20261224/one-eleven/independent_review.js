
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


function reviewOneEleven(packetRaw,H){
 const tests=[],P=s=>{const b=H.utf8(s);return{bytes:b.length,sha256:H.sha256(b),git_blob:H.gitBlob(b)};};
 const ck=(n,v,e)=>{tests.push({name:n,pass:!!v,...(e===undefined?{}:{evidence:e})});if(!v)throw Error(n);};
 const pe=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),count=(s,t)=>s.split(t).length-1,norm=s=>s.replace(/\s+/g,"");
 const expected={packet:{bytes:72715,sha256:"52141e3bb2df2e5b71a39702300842781cca9245fdbe78957828db0e4abeac5d",git_blob:"253f5396e900ee918f062c5238f98c18b0eb325c"},source:{bytes:6969,sha256:"6455bdb9d75519f7317d0c8496040bb4308306994d630b33d02392885293f591",git_blob:"77e9fc58dd7a94cfc7d5b1b62924e9c25b511007"},audit:{bytes:1972,sha256:"2c80331bc722467121c2f077cdac618c9c3abfeab28c2a07e8d8f766b2df0e14",git_blob:"5ea25564689b865edae90d9662f3967c72f5f7fa"},accepted_context:{bytes:17633,sha256:"7751909effb0e632aae6c2f8204810f3d49f91eb7c77e8bf6c2e0aa946e52889",git_blob:"1594aff08d7fbc74d94a872158bfecc8def2572e"},supplier_context:{bytes:8861,sha256:"4ef81c75d26a2e8b31dc2387660dbb22f9f7280b398ba5006042e01e0e6ac614",git_blob:"fef41f62922c68ed036fb0c0283112c7a27aa85d"}};
 ck("complete packet pin",pe(P(packetRaw),expected.packet));
 const K=JSON.parse(packetRaw),F=K.files,I=JSON.parse(F["BUILD_INPUTS.json"].content),D=JSON.parse(F["DELTA.json"].content),V=JSON.parse(F["PROVENANCE.json"].content),source=F["ElevenFiveFourMirroredOneElevenFollowing.lean.txt"].content,audit=F["ImportedAudit.lean.txt"].content,accepted=F["context/ACCEPTED_ONE_ELEVEN_FOLLOWING.lean.txt"].content,supplier=F["context/EXISTING_ONE_TEN_SUPPLIER.lean.txt"].content;
 const pins={};ck("exact thirteen-file envelope",Object.keys(F).length===13);for(const[n,f]of Object.entries(F)){pins[n]=P(f.content);ck("file pin: "+n,pe(pins[n],f));}
 ck("current source and audit pins",pe(P(source),expected.source)&&pe(P(audit),expected.audit)&&pe(K.source,expected.source)&&pe(K.audit,expected.audit));
 ck("accepted unchanged context source pin",pe(P(accepted),expected.accepted_context));
 ck("existing mirrored supplier context pin",pe(P(supplier),expected.supplier_context));
 ck("provenance binds accepted source and existing pending supplier",V.accepted_private_origin.source_blob===expected.accepted_context.git_blob&&V.accepted_private_origin.source_bytes===expected.accepted_context.bytes&&V.accepted_private_origin.source_sha256===expected.accepted_context.sha256&&pe(V.point_supplier.source,expected.supplier_context)&&V.point_supplier.status==="SOURCE_REVIEWED_NATIVE_PENDING");
 ck("genuine accepted-origin custody identifiers preserved",V.accepted_private_origin.acceptance==="03b3cfbcac3d9c4809a475b0195cf8f882ece29d"&&V.accepted_private_origin.custody==="81b85846138668efacb0ff24eab918913b8ba334"&&V.accepted_private_origin.candidate==="1d3180ddb219baecf198a217701f0efdeb2b6d40");
 function atTop(s,token){let depth=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))depth++;else if(")]}".includes(s[i]))depth--;if(depth===0&&s.startsWith(token,i))return i;}return-1;}
 function binders(s){const out=[];let i=0;while(i<s.length){if(s[i]!=="("&&s[i]!=="{"){i++;continue;}const st=i,open=s[i],close=open==="("?")":"}";let d=1;i++;for(;i<s.length&&d;i++){if(s[i]===open)d++;else if(s[i]===close)d--;}const g=s.slice(st+1,i-1),c=atTop(g,":");if(c<0)throw Error("Bad binder");for(const name of g.slice(0,c).trim().split(/\s+/))out.push({name,type:g.slice(c+1).trim()});}return out;}
 const args=binders(I.args),names=args.map(x=>x.name),expectedNames=["a","e","u","A","E","L","m","ha","he","hu","hAE","hEL","hag","heg","hae","heu","hU0","hT0","hR0","hRoom","hEPrevious","hEPreviousBack","hELow","hAPrevious","hAPreviousBack","hALow","hUL","hUB","hTL","hTB","hRL","hRB"];
 ck("all thirty-two caller arguments exactly retained",same(names,expectedNames));
 const changes=[
 ["(hTL : carry (nextColumns u L) (m+1)=0)","(hTL : carry (nextColumns u L) (m+1)=1)"],
 ["(hTB : carry (nextColumns u L) (L-(m+1))=1)","(hTB : carry (nextColumns u L) (L-(m+1))=0)"],
 ["(hRL : carry (nextColumns (nextColumns u L) L) (m+1)=1)","(hRL : carry (nextColumns (nextColumns u L) L) (m+1)=0)"]];
 let derivedArgs=D.old_args;for(const[a,b]of changes){ck("unique actual input change "+a,count(derivedArgs,a)===1);derivedArgs=derivedArgs.replace(a,b);}
 ck("only three physical input ports changed",derivedArgs===I.args);
 let restoredArgs=I.args;for(const[a,b]of changes)restoredArgs=restoredArgs.replace(b,a);ck("exact input inverse",restoredArgs===D.old_args);
 const changesOut=[["Q k=0","Q k=9"],["carry T (L-(k+1))=1","carry T (L-(k+1))=0"],["carry T (k+1)=0","carry T (k+1)=1"],["carry R (k+1)=1","carry R (k+1)=0"]];
 let goal=D.old_goal;for(const[a,b]of changesOut){ck("unique actual outgoing change "+a,count(goal,a)===1);goal=goal.replace(a,b);}ck("only four outgoing point fields changed",goal===I.goal);
 let restoredGoal=I.goal;for(const[a,b]of changesOut)restoredGoal=restoredGoal.replace(b,a);ck("exact outgoing inverse",restoredGoal===D.old_goal);
 const oldDecl="theorem physical_one_eleven_following\n"+D.old_args+" :\n"+D.old_goal+" := by\n"+D.old_proof;
 ck("original full declaration really occurs in accepted context",count(accepted,oldDecl)===1);
 ck("old point block unique in original proof",count(D.old_proof,D.removed_point_block)===1);
 ck("exact single point-block forward proof change",D.old_proof.replace(D.removed_point_block,D.replacement_point_block)===I.proof);
 ck("exact single point-block inverse proof change",I.proof.replace(D.replacement_point_block,D.removed_point_block)===D.old_proof);
 const copied={};const copyNames=["back_equation","growth_identity","low_one_balanced_input","one_eleven_e_value"];
 ck("four exact helper names",same(Object.keys(I.copies),copyNames)&&same(D.copied_private_helpers,copyNames));
 for(const name of copyNames){const copy=I.copies[name];ck("literal accepted helper "+name,accepted.includes(copy)&&source.includes(copy));copied[name]=P(copy);}
 const statement="theorem "+I.endpoint+"\n"+I.args+" :\n"+I.goal;
 ck("full public statement sidecar exact",F["public/"+I.endpoint+".lean.txt"].content===statement+"\n");
 ck("full public proof sidecar exact",F["proofs/"+I.endpoint+".lean.txt"].content===I.proof);
 const built="import "+I.supplier+"\n\n/-! Actual mirrored E1/A11 successor, reusing the accepted A/E scalar proofs. No original196 entry or recurrence is asserted. -/\nnamespace "+I.module+"\n"+I.settings+copyNames.map(n=>I.copies[n]).join("")+statement+" := by\n"+I.proof+"\nend "+I.module+"\n\n#print axioms "+I.module+"."+I.endpoint+"\n";
 ck("complete independent source reconstruction",built===source);
 const auditBuilt="import "+I.module+"\n\n"+I.settings+"example\n"+I.args+" :\n"+I.goal+" := by\n  exact "+I.module+"."+I.endpoint+" "+names.join(" ")+"\n\n#print axioms "+I.module+"."+I.endpoint+"\n";
 ck("complete independent expanded full1 audit",auditBuilt===audit);
 ck("exact one public theorem and one imported example",(source.match(/^theorem /gm)||[]).length===1&&(audit.match(/^example$/gm)||[]).length===1);
 ck("only current named supplier imported",same(source.match(/^import .+$/gm),["import "+I.supplier]));
 ck("source options fixed without local overrides",same(source.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]));
 const lex=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("no proof bypass, custom elaborator, axiom or unsupported tactic",!/\b(sorry|admit|axiom|unsafe|native_decide|elab|run_tac|run_cmd|implemented_by|by_contra)\b|#eval/.test(lex));
 const start=supplier.indexOf("theorem physical_one_ten_incoming_nine\n"),end=supplier.indexOf(" := by\n",start),head=supplier.slice(start,end);
 ck("supplier is a public theorem in the imported namespace",start>=0&&!supplier.slice(Math.max(0,start-8),start).includes("private")&&supplier.includes("namespace "+I.supplier+"\n"));
 const hc=atTop(head,":"),supplierArgs=binders(head.slice(head.indexOf("\n")+1,hc)),supplierNames=supplierArgs.map(x=>x.name);
 const expectedSupplier=["e","u","E","L","i","he","hu","hLE","heg","heu","hi0","hiE","hEPrevious","hELow","hU0","hT0","hR0","hULow","hUBack","hTLow","hTBack","hRLow","hRBack"];
 ck("complete twenty-three supplier binders",same(supplierNames,expectedSupplier));
 const call="ElevenFiveFourMirroredFourNineInlet.physical_one_ten_incoming_nine\n      e u E L k he hu hEL heg heu hk0 hkE hEPreviousAt hELowEq\n      hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB";
 ck("exact twenty-three argument call once",count(I.proof,call)===1);
 const callNames=["e","u","E","L","k","he","hu","hEL","heg","heu","hk0","hkE","hEPreviousAt","hELowEq","hU0","hT0","hR0","hUL","hUB","hTL","hTB","hRL","hRB"];
 const binding=supplierNames.map((n,i)=>({formal:n,actual:callNames[i],type:supplierArgs[i].type}));
 ck("supplier actual port types agree with all six new inputs",["carry u i=0","carry u (L-i)=1","carry (nextColumns u L) i=1","carry (nextColumns u L) (L-i)=0","carry (nextColumns (nextColumns u L) L) i=0","carry (nextColumns (nextColumns u L) L) (L-i)=1"].every((x,i)=>norm(supplierArgs[17+i].type)===norm(x)));
 function splitTopAnd(t){const out=[];let s=t.trim();while(true){const k=atTop(s,"∧");if(k<0){out.push(s.trim());return out;}out.push(s.slice(0,k).trim());s=s.slice(k+1);}}
 function dropLets(t){let s=t.trim();while(s.startsWith("let ")){s=s.slice(s.indexOf("\n")+1).trim();}return s;}
 const supplierResult=head.slice(hc+1).trim();let pd=0,pointEnd=-1;for(let j=0;j<supplierResult.length;j++){if(supplierResult[j]==="(")pd++;if(supplierResult[j]===")"&&--pd===0){pointEnd=j;break;}}
 const supplierPointFields=splitTopAnd(dropLets(supplierResult.slice(1,pointEnd))),resultFields=splitTopAnd(dropLets(I.goal));
 ck("complete actual point field correspondence",supplierPointFields.length===10&&resultFields.length===16&&same(supplierPointFields.map(s=>norm(s.replace(/\bi\b/g,"k"))),resultFields.slice(0,10).map(norm)),resultFields.slice(0,10));
 ck("same positive physical index and unchanged room",I.proof.includes("have hk0 : 0<k := Nat.zero_lt_succ m")&&I.proof.includes("have hkA : k<A := hRoom")&&I.args.includes("(hRoom : m+1<A)"));
 ck("previous index is an exact Nat subtraction identity",I.proof.includes("have hPrevious : k-1=m := Nat.add_sub_cancel m 1"));
 ck("supplier predecessor identity derived from actual E1/back0",D.replacement_point_block.includes("have hEPreviousAt : e (k-1)=1+9*carry e (E-(k-1)) := by\n    rw [hPrevious,hEPrevious,hEPreviousBack]"));
 ck("supplier low identity derived from actual zero cuts",D.replacement_point_block.includes("have hELowEq : carry e k=carry e (E-(k-1)) := by\n    rw [hPrevious,hELowAt,hEPreviousBack]"));
 ck("no new U9 or Q9 input hypothesis",!/\(\w+\s*:\s*(?:u|Q)\s+(?:k|m|\(m\+1\))\s*=9\)/.test(I.args));
 ck("all9 point comes from the unchanged complete supplier first conjunct",I.proof.includes("obtain ⟨hX,hT,hR,hQ,hUInner,hTInner,hRInner,hUNext,hTNext,hRNext⟩ := hMirrored.1")&&I.proof.includes("have hUNine : u k=9 := hX"));
 ck("both actual growth histories are preserved",I.proof.includes("growth_identity a A k ha hag hk0 hkA")&&I.proof.includes("growth_identity e E k he heg hk0 hkE"));
 ck("E upper bound and exact physical identity preserved",I.proof.includes("have hEUpper : e k≤11 := by omega")&&I.proof.includes("have hUIdentity : 9=e k%10+1+carry e (E-k)"));
 ck("actual E reflected and next-low cuts are derived",I.proof.includes("back_equation e E k he hkE")&&I.proof.includes("change (e k+carry e k)/10=0")&&I.proof.includes("rw [hEValue,hELowAt]"));
 ck("actual A balance and carry recurrences preserved",I.proof.includes("a k+carry a (A-k)=6+10*carry a (k+1)")&&I.proof.includes("back_equation a A k ha hkA")&&I.proof.includes("carry a (k+1)=(a k+1)/10"));
 ck("coefficient and carry bounds are actual admissibility projections",I.proof.includes("(ha.2.2.1 k hkA) hAInner hABack hALowNext hABalance")&&I.proof.includes("carry_bounded a A ha.2.2.1 (A-k) (Nat.sub_le A k)"));
 ck("all sixteen result fields retained in constructor",I.proof.includes("exact ⟨hX,hT,hR,hQ,hUInner,hTInner,hRInner,hUNext,hTNext,hRNext,\n    hEValue,hEBackZero,hENext,hAValue,hANext,hABounded⟩"));
 const findings=[
 "The complete public physical API has the original thirty-two arguments. Only T-low, T-back and R-low change to the mirrored 010/101 inlet; all histories, actual admissibility, clocks and m+1<A room stay fixed.",
 "The existing public one-ten supplier receives all twenty-three actual arguments. Its previous-E identity and low/back equality follow from the supplied E_m1, E-back0 and E-low0 by the exact k-1=m identity.",
 "The supplier yields the complete all9 point, including Q9 and all six following actual cuts. No current U9 or Q selector is added as a premise.",
 "The ten outgoing point fields match that supplier exactly. Relative to the accepted nonmirrored proof, only Q, T-inner, T-next-low and R-next-low change.",
 "All four accepted private helper declarations are copied literally from the bound accepted Following source; their proofs are not reconstructed or executed.",
 "The accepted public A/E proof is preserved byte-for-byte outside the single replaced point-supplier block. The recorded forward and inverse replacements recover both exact proofs.",
 "The same A-growth history bounds E_k by11. E-growth with U_k9 gives 9=E_k%10+1+E-back_k; the unchanged scalar excludes the E9 and E10/11 alternatives and yields E_k8/back0.",
 "Actual E-low_k0 then gives E-low_(k+1)0. These are actual carries of the same supplied E row.",
 "The A growth and column balances give A_k+A-back_k=6+10*A-low_(k+1). The unchanged accepted scalar gives A_k=6+9*A-back_k and equal next-low/back carries.",
 "The actual reflected carry bound preserves both A6 and A15 alternatives. No boundary alias or extra A-inner assumption is discarded.",
 "The complete imported full1 type is independently reconstructed with every caller argument, all16 conclusion fields and the exact axiom query.",
 "All private helpers and source options are unchanged, and the new module imports the actual public supplier without inventing a private alias or using an unsupported by_contra tactic.",
 "The source is mathematically/API consistent under its stated physical premises. It establishes neither an original196 occurrence nor a global recurrence.",
 "The imported mirrored one-ten supplier is still native-pending in this lane. This source-only review claims no new Lean elaboration, checker replay, resource result or canonical acceptance."
 ];
 return{schema:"p196-support-mirrored-one-eleven-independent-source-review-v1",status:"PASS_INDEPENDENT_FULL1_SOURCE_API_REVIEW_NATIVE_PENDING",reviewer:"/root/support_witness_lean",source_author:"/root",module:I.module,endpoints:[I.module+"."+I.endpoint],packet:expected.packet,source:expected.source,audit:expected.audit,public_arguments:names,full_endpoint_type:statement,full_expanded_audit:audit,accepted_context:{...expected.accepted_context,provenance:V.accepted_private_origin},existing_supplier:{...expected.supplier_context,packet:V.point_supplier.packet,module:I.supplier,endpoint:"physical_one_ten_incoming_nine",status:V.point_supplier.status,full_public_header:head,argument_binding:binding,application:call},copied_helpers:copied,exact_delta:D,file_pins:pins,check_count:tests.length,checks:tests,all_checks_pass:true,finding_count:findings.length,findings,source_corrections_requested:[],execution:{independent_javascript_executed:true,author_programs_executed:false,host_probes:0,lean_invocations:0,checker_invocations:0,old_native_invocations:0,new_native_invocations:0,provider_original_acquisitions:0,carry_assignment_searches:0,orbit_searches:0,ref_mutations:0},limitations:["Native elaboration and the exact transitive dependency closure remain for the authorized gate.","Accepted source identity is bound to the supplied original source and custody metadata; no original provider receipt was reacquired.","No carry-assignment search or global orbit conclusion was performed."]};
}
