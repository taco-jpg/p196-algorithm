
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


function reviewBoundedBase(packetRaw,H){
 const checks=[],P=s=>{const b=H.utf8(s);return{bytes:b.length,sha256:H.sha256(b),git_blob:H.gitBlob(b)};},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pe=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]),count=(s,t)=>s.split(t).length-1;
 const ck=(n,v,e)=>{checks.push({name:n,pass:!!v,...(e===undefined?{}:{evidence:e})});if(!v)throw Error(n);};
 const expected={packet:{bytes:102875,sha256:"3a2e7df91cc5ebac7a9e0a0e09f2fae6868ae269e6091b0f9d5c076fe2a18186",git_blob:"3aaf9eab56f484423e337c7feace8f9aa9765c11"},source:{bytes:12636,sha256:"50929a28e427f44241649fca4d9799176716817c15193237a3a22a2545af8d18",git_blob:"f0e3ae7d50cf939cb2cecd427d5eb2413ad3a532"},audit:{bytes:3423,sha256:"a2af69c08403d78c32444b2fc91374c76533137c70f32b78b4aba086c9d27d9c",git_blob:"756b78772f9afbd1b39a9f5306062a54ad23bcff"},old_source:{bytes:18440,sha256:"b0cfc3c7589385d5ddefdd7d0be7fbe9b3f7045eb14f85562eddcf0e1bde648e",git_blob:"de9c5c49eab9ae5a2abe3aaa1ea304584db088d8"},old_review:{bytes:18361,sha256:"0b846413d3dd149e9eabfeb19093c2f2248f75b1bc24e50ff6f235af41de45c8",git_blob:"74d982f73aff915fd981cc79da0a6f58edbc9f98"}};
 ck("complete current packet integrity",pe(P(packetRaw),expected.packet));const K=JSON.parse(packetRaw),F=K.files,I=JSON.parse(F["BUILD_INPUTS.json"].content),D=JSON.parse(F["DELTA.json"].content),R=JSON.parse(F["context/ORIGINAL_ROOT_REVIEW.json"].content),V=JSON.parse(F["PROVENANCE.json"].content),source=F["ElevenFiveFourMirroredBoundedBaseReturn.lean.txt"].content,audit=F["ImportedAudit.lean.txt"].content,old=F["context/ORIGINAL_GUARDED_PAIR.lean.txt"].content;
 const pins={};ck("exact thirteen source packet files",Object.keys(F).length===13);for(const[n,f]of Object.entries(F)){pins[n]=P(f.content);ck("file integrity: "+n,pe(pins[n],f));}
 ck("current source and audit pins",pe(P(source),expected.source)&&pe(P(audit),expected.audit)&&pe(K.source,expected.source)&&pe(K.audit,expected.audit));
 ck("complete original source pin",pe(P(old),expected.old_source));
 ck("complete original independent Root report pin",pe(P(F["context/ORIGINAL_ROOT_REVIEW.json"].content),expected.old_review));
 ck("original report binds exact original source and pending status",pe(R.source,expected.old_source)&&R.checks_passed===99&&R.findings_count===19&&R.status==="PASS_SOURCE_API_AND_LOCAL_MATHEMATICS_NATIVE_PENDING"&&R.packet.git_blob==="81c78fae3855c40cbd141819b39a0d65237beb1e");
 ck("provenance preserves actual original review rather than current relabel",V.original_review===expected.old_review.git_blob&&V.original_review_checks===99&&V.original_review_findings===19&&V.dependency.status==="SOURCE_REVIEWED_NATIVE_PENDING");
 function top(s,op){let d=0;for(let j=0;j<s.length;j++){if("([{".includes(s[j]))d++;if(")]}".includes(s[j]))d--;if(!d&&s.startsWith(op,j))return j;}return-1;}
 function binders(s){const a=[];for(let i=0;i<s.length;){if(s[i]!=="("&&s[i]!=="{"){i++;continue;}const b=i,o=s[i],c=o==="("?")":"}";let d=1;for(i++;i<s.length&&d;i++){if(s[i]===o)d++;if(s[i]===c)d--;}const g=s.slice(b+1,i-1),q=top(g,":");if(q<0)throw Error("Binder missing colon");for(const n of g.slice(0,q).trim().split(/\s+/))a.push({name:n,type:g.slice(q+1).trim()});}return a;}
 const args=binders(I.args),names=args.map(x=>x.name),oldNames=binders(D.original.args).map(x=>x.name);
 ck("complete thirty-three public parameters unchanged",names.length===33&&same(names,oldNames));
 const oldPremise="(hBase : base=5 ∨ base=7)",newPremise="(hBase : 4≤base ∧ base≤9)";
 ck("unique original base premise",count(D.original.args,oldPremise)===1);
 ck("only public premise generalization",D.original.args.replace(oldPremise,newPremise)===I.args);
 ck("exact public premise inverse",I.args.replace(newPremise,oldPremise)===D.original.args);
 ck("complete original result is identical",I.goal===D.original.goal);
 ck("full original public statement exists in original source",old.includes(D.original.head+" := by\n"+D.original.proof));
 ck("old head and argument/result metadata agree",D.original.head==="theorem physical_seven_five_nine_pair\n"+D.original.args+" :\n"+D.original.goal);
 const originalCall="physical_eight_seventeen_nine_pair",qualified="ElevenFiveFourMirroredSevenFiveReturn."+originalCall;
 ck("unique original pair invocation",count(D.original.proof,originalCall)===1);
 ck("only public proof change is import qualification",D.original.proof.replace(originalCall,qualified)===I.proof);
 ck("exact public proof inverse",I.proof.replace(qualified,originalCall)===D.original.proof);
 ck("base premise used only through the new private adapter",count(I.proof,"hBase")===1&&I.proof.includes("base_parameters base hBase"));
 const copyNames=Object.keys(I.copies),copyPins={};
 ck("exact thirteen private declarations",copyNames.length===13&&copyNames.includes("base_parameters"));
 for(const n of copyNames){const body=I.copies[n];copyPins[n]=P(body);ck("current source includes full private helper "+n,source.includes(body));if(n!=="base_parameters")ck("literal original helper "+n,old.includes(body));}
 ck("old base adapter preserved as exact original context",old.includes(D.original.base_parameters));
 const oldBase=D.original.base_parameters,newBase=I.copies.base_parameters;
 const conclusion=s=>s.slice(s.indexOf(" :\n")+3,s.indexOf(" := by\n"));
 ck("private adapter exact seven-field conclusion retained",conclusion(oldBase)===conclusion(newBase));
 ck("new private adapter statement has exactly the intended bound",newBase.startsWith("private theorem base_parameters (base : Nat) (hBase : 4≤base ∧ base≤9) :\n"));
 ck("new private proof only destructs bounds and applies arithmetic",newBase.slice(newBase.indexOf(" := by\n"))===" := by\n  rcases hBase with ⟨hLower,hUpper⟩\n  omega\n\n");
 const seven=conclusion(newBase).split("∧").map(x=>x.trim());
 ck("exact seven Nat subtraction obligations",same(seven,["3≤base","1≤10-base","10-base≤8","(10-base)+base=10","2≤base-2","base-2≤8","(base-2)+(10-base)=8"]));
 const statement="theorem "+I.endpoint+"\n"+I.args+" :\n"+I.goal;
 ck("literal current public type sidecar",F["public/"+I.endpoint+".lean.txt"].content===statement+"\n");
 ck("literal current proof sidecar",F["proofs/"+I.endpoint+".lean.txt"].content===I.proof);
 const built="import "+I.supplier+"\n\n/-! Actual guarded pair descent for every base from4 through9. The first U9 guard and room remain explicit; the second point is derived. -/\nnamespace "+I.module+"\n"+I.settings+copyNames.map(n=>I.copies[n]).join("")+statement+" := by\n"+I.proof+"\nend "+I.module+"\n\n#print axioms "+I.module+"."+I.endpoint+"\n";
 ck("independent complete source construction",built===source);
 const builtAudit="import "+I.module+"\n\n"+I.settings+"example\n"+I.args+" :\n"+I.goal+" := by\n  exact "+I.module+"."+I.endpoint+" "+names.join(" ")+"\n\n#print axioms "+I.module+"."+I.endpoint+"\n";
 ck("independent complete full1 imported audit",builtAudit===audit);
 ck("single new public theorem and single full audit",(source.match(/^theorem /gm)||[]).length===1&&(audit.match(/^example$/gm)||[]).length===1);
 ck("one named supplier import",same(source.match(/^import .+$/gm),["import "+I.supplier]));
 ck("unchanged options and resource caps",same(source.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]));
 const lex=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("no placeholders, new axioms or unsupported/custom execution",!/\b(sorry|admit|axiom|unsafe|native_decide|elab|run_tac|run_cmd|implemented_by|by_contra)\b|#eval/.test(lex));
 ck("public proof uses existing small helpers only",!/\bomega\b/.test(I.proof));
 const hs=old.indexOf("theorem physical_eight_seventeen_nine_pair\n"),he=old.indexOf(" := by\n",hs),header=old.slice(hs,he),colon=top(header,":"),dependencyArgs=binders(header.slice(header.indexOf("\n")+1,colon));
 ck("public supplier exists under exact imported namespace",hs>=0&&old.includes("namespace "+I.supplier+"\n"));
 const expectedDep=["e","u","E","L","k","he","hu","hLE","heg","heu","hRoom","hEPrevious","hELow","hU0","hT0","hR0","hUL","hUB","hTL","hTB","hRL","hRB","hUNine"];
 ck("complete twenty-three dependency arguments",same(dependencyArgs.map(x=>x.name),expectedDep));
 const call=qualified+" e u E L k he hu hLE heg heu\n    hRoomE hEPrevious hELow hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hUNine";
 ck("exact full dependency call once",count(I.proof,call)===1);
 ck("room is unchanged and sufficient for both A columns",I.args.includes("(hRoom : k+2<A)")&&I.proof.includes("pair_room_a A E k hEA hRoom"));
 ck("first U9 guard remains explicit exactly once",count(I.args,"(hUNine : u (k+1)=9)")===1);
 ck("no second U9 or next-Q guard is added",!/\(\w+ : (?:u|Q) \(\(?k\+1\)?\+1\)=9\)/.test(I.args)&&names.at(-1)==="hUNine");
 ck("complete first-pair result retained",I.proof.includes("exact ⟨hPair,hAlpha,hBackP,hBackQ,hInnerQ,hOriginalP,hOriginalQ,"));
 ck("actual A carry equations retained at both columns",I.proof.includes("regular_incoming_data a e A E k base")&&I.proof.includes("regular_incoming_data a e A E p (10-base)")&&I.proof.includes("incoming_column_balance a e A E k")&&I.proof.includes("incoming_column_balance a e A E p"));
 ck("first scalar call receives offset and base bounds from seven-field adapter",I.proof.includes("base (10-base) hAP hAlpha hInnerP hOffset hFirstBase hFirstBase8 hSum"));
 ck("second scalar call receives exact terminal offset bounds",I.proof.includes("(10-base) (base-2) hAQ hBackP hInnerQ hBackQ hLastBase hLastBase8\n    hLastSum"));
 ck("both correlated E cuts selected from retained complete cases",I.proof.includes("select_ten (e p) (carry e (E-p)) (carry e (p+1))")&&I.proof.includes("select_eight (e q) (carry e (E-q)) (carry e (q+1))"));
 ck("result retains both exact A balances",I.goal.includes("a p+carry a p+a k+carry a (A-p)=")&&I.goal.includes("a q+carry a q+a p+carry a (A-q)="));
 ck("all original E aliases remain in retained pair",I.goal.includes("(e p=1 ∧")&&I.goal.includes("(e p=10 ∧")&&I.goal.includes("(e q=8 ∧")&&I.goal.includes("(e q=17 ∧"));
 ck("new refined E10/E8 values and actual carries are literal",I.goal.includes("e p=10 ∧ carry e (E-p)=1 ∧ carry e q=1")&&I.goal.includes("e q=8 ∧ carry e (E-q)=0 ∧ carry e (q+1)=0"));
 ck("actual A profiles retain both carry branches",I.goal.includes("a p=(10-base)+9*carry a (A-p)")&&I.goal.includes("a q=(base-2)+9*carry a (A-q)"));
 const findings=[
 "The new physical theorem retains all33 original public arguments and the entire original guarded-pair conclusion. Only the base premise changes from base5/7 to the explicit range4..9.",
 "The only changed private declaration is base_parameters. Its seven-field result is identical; twelve other private helper declarations are copied literally from the reviewed source.",
 "For4<=base<=9, Nat subtraction is nontruncated in both10-base andbase-2. The first base lies in1..6 and the terminal base in2..7, satisfying every original scalar-helper bound.",
 "The identities (10-base)+base=10 and (base-2)+(10-base)=8 are valid over that same range. The adapted seven-field lemma supplies exactly the prior proof interface.",
 "The public proof is otherwise byte-identical after qualifying the imported physical_eight_seventeen_nine_pair name. No branch classification or carry-assignment search is added.",
 "The existing23-argument supplier receives the same rows, actual six inlet cuts, width histories, room and first U9 guard. It derives the second all9 point; no second U9 or Q selector is assumed.",
 "The original physical room k+2<A is retained. Its narrow helper derives both A-column room obligations and the E-room needed by the supplier internally.",
 "The two actual A-growth balances and reflected/low carry recurrences remain intact. The first scalar removes E1 using offset>=3, then gives E10 with A base10-base.",
 "The second scalar removes E17 because the resulting base+9 is at least11 while actual coefficient and carry bounds remain unchanged. It gives E8 with terminal A basebase-2.",
 "All complete intermediate E1/10 and E8/17 alternatives remain in the retained pair; the added correlated refinements select E10/E8 without weakening the parent fields.",
 "Both A carry branches and every next actual carry remain explicit. The upper endpointbase9 is handled by the same bounded helpers, with first base1 and terminal base7.",
 "The new module's imported full1 audit is fully expanded and reconstructed with all33 arguments, complete old conclusion and the unchanged axiom query.",
 "The source is mathematically/API consistent as a guarded two-column physical theorem. It does not assert a closed induction, global orbit realization or original196 occurrence.",
 "The original guarded-pair dependency remains source-reviewed and native-pending in this lane. No Lean, checker, old-object execution or runtime improvement is claimed."
 ];
 return{schema:"p196-support-bounded-base-independent-source-review-v1",status:"PASS_INDEPENDENT_FULL1_SOURCE_API_REVIEW_NATIVE_PENDING",reviewer:"/root/support_witness_lean",source_author:"/root",module:I.module,endpoints:[I.module+"."+I.endpoint],packet:expected.packet,source:expected.source,audit:expected.audit,original:{packet:R.packet,source:expected.old_source,review:expected.old_review,review_checks:99,review_findings:19,status:R.status},public_arguments:names,full_endpoint_type:statement,full_expanded_audit:audit,dependency:{module:I.supplier,endpoint:"physical_eight_seventeen_nine_pair",full_header:header,argument_names:expectedDep,application:call,status:V.dependency.status},private_copies:copyPins,exact_delta:D,seven_parameter_obligations:seven,file_pins:pins,check_count:checks.length,checks,all_checks_pass:true,finding_count:findings.length,findings,source_corrections_requested:[],execution:{independent_javascript_executed:true,author_programs_executed:false,host_probes:0,lean_invocations:0,checker_invocations:0,old_native_invocations:0,new_native_invocations:0,provider_original_acquisitions:0,carry_assignment_searches:0,orbit_searches:0,ref_mutations:0},limitations:["Source/API review does not establish Lean elaboration, resource behavior or canonical acceptance.","The existing complete source and independent report are reused only for their unchanged bytes and recorded context.","The physical range and first U9 guard remain explicit; no unguarded recurrence is proved."]};
}
