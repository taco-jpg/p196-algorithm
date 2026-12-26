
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


function reviewReturnedTwelve(input,H){
 const {utf8,sha256,gitBlob}=H,checks=[],findings=[],cache=new Map();
 const body=x=>typeof x==="string"?x:x.content,J=x=>JSON.stringify(x),same=(a,b)=>J(a)===J(b);
 const P=s=>{if(cache.has(s))return cache.get(s);const b=utf8(s),p={bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};cache.set(s,p);return p;};
 const ck=(name,ok,evidence)=>{checks.push({name,pass:!!ok,...(evidence===undefined?{}:{evidence})});if(!ok)throw Error("REVIEW_CHECK_FAILED "+name);};
 const pin=(name,s,p)=>{const q=P(s);ck(name,["bytes","sha256","git_blob"].every(k=>p[k]===q[k]),q);return q;};
 const count=(s,t)=>s.split(t).length-1,norm=s=>s.replace(/\s+/g,"").replace(/;+/g,";");
 function top(s,op){let depth=0;for(let i=0;i<s.length;i++){if("([{⟨".includes(s[i]))depth++;if(")]}⟩".includes(s[i]))depth--;if(depth===0&&s.startsWith(op,i))return i;}return-1;}
 function strip(s){s=s.trim();for(;;){if(s[0]!=="(")return s;let d=0,j;for(j=0;j<s.length;j++){if(s[j]==="(")d++;if(s[j]===")"&&--d===0)break;}if(j!==s.length-1)return s;s=s.slice(1,-1).trim();}}
 function noLets(s){s=strip(s);while(s.startsWith("let ")){let j=s.indexOf("\n");if(j<0)throw Error("Unexpected let format");s=strip(s.slice(j+1));}return s;}
 function split(s,op){s=strip(s);const out=[];for(;;){let i=top(s,op);if(i<0){out.push(s.trim());return out;}out.push(s.slice(0,i).trim());s=s.slice(i+op.length);}}
 function project(s,path){for(const p of path){s=noLets(s);let i=top(s,"∧");if(i<0)throw Error("Projection without conjunction "+path);s=p===1?s.slice(0,i):s.slice(i+1);}return strip(s);}
 function clean(s){let out="",i=0,depth=0;while(i<s.length){if(depth){if(s.slice(i,i+2)==="/-"){depth++;i+=2;}else if(s.slice(i,i+2)==="-/"){depth--;i+=2;}else{i++;}continue;}if(s.slice(i,i+2)==="/-"){depth=1;i+=2;continue;}if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n")i++;continue;}if(s[i]==='"'){i++;while(i<s.length){if(s[i]==="\\"){i+=2;continue;}if(s[i++]==='"')break;}continue;}out+=s[i++];}if(depth)throw Error("Unterminated comment");return out;}
 function theoremParts(source,name,args){const marker="theorem "+name+"\n"+args+" :\n",at=source.indexOf(marker);ck("Unique literal theorem boundary "+name,at>=0&&count(source,marker)===1);const start=at+marker.length,end=source.indexOf(" := by\n",start);ck("Public proof boundary after complete result "+name,end>start);return{head:source.slice(at,end),goal:source.slice(start,end),proof:source.slice(end+8,source.indexOf("\n#print axioms ",end))};}
 function binders(head){let s=head.slice(head.indexOf("\n")),names=[];for(let i=0;i<s.length;i++){if(s[i]!=="("&&s[i]!=="{")continue;const start=i,open=s[i],close=open==="("?")":"}";let d=1;while(++i<s.length&&d){if(s[i]===open)d++;if(s[i]===close)d--;}const g=s.slice(start+1,i),colon=top(g,":");if(colon<0)continue;names.push(...g.slice(0,colon).trim().split(/\s+/));}return names;}
 const E={
  packet:{bytes:8802031,sha256:"46ea8db9c943b7619f3c899a35951de9ab41772a4138b46be3728498f4d44354",git_blob:"08178e75e2d19cab9fe0f211b123fc4a1cd8ac6f"},
  source:{bytes:764646,sha256:"e01010eb11c9345ff9e53c5f4716388d45897cc3f062f19851887f7be70481c7",git_blob:"7d0f6555de960db4b750f3c40849e0288aef4ede"},
  audit:{bytes:1521137,sha256:"c3fa097a20104c3bbfd6afaa0557df437bc47a48fe0efbb42c03c2ca21d27335",git_blob:"18b5a755b6a8bd49a098765f47648410f099de75"},
  parentSource:{bytes:670316,sha256:"3ba1562f8b1b0e447fd1c850ec3b66966966db3c4d4b10a995ad0463087b5d77",git_blob:"152c9c4418ba20672783b38fcf4ca46a45da0372"},
  parentAudit:{bytes:1395968,sha256:"c2feed6655e963153ff485724a8215084d054eca0aafa32de7b38c9b5652e17d",git_blob:"ac2e3314601469d913b602d19e4909b04297fc7e"},
  parentReview:{bytes:77071,sha256:"60156b6d264a1e178d191d839defc8bc1f8a4b92fba1d796b38110f45b8983f9",git_blob:"fef7d1343025ab15b3d108f750b3557b08a61214"},
  supplierSource:{bytes:30674,sha256:"4e67fbfb3c73c24fba0536d14c8138f57b5e128aa2b4e471257de1ce9f97c79d",git_blob:"3dcc6c17e404ac621d828bcd7fef7d49d4383274"},
  supplierReview:{bytes:52581,sha256:"d294e92359ec4180e8c36ff900418de6572e7ccaa78fbed01657e0c251b2a913",git_blob:"69a5d6a0b2071c67df070479c8c7472ba8396126"},
  delta:{bytes:15494,sha256:"1b14339feed28fa787bd3a990d4e7452b6386abf7ea2a202a770fca171c83b9e",git_blob:"44d042e901d19de84069f22a6daf3f6a8f53ddd8"}
 };
 pin("Complete current packet",input.packet_raw,E.packet);pin("Independent complete parent review",input.parent_review_raw,E.parentReview);pin("Independent existing supplier review",input.supplier_review_raw,E.supplierReview);pin("Complete compact author delta",input.delta_raw,E.delta);
 const K=JSON.parse(input.packet_raw),F=Object.fromEntries(Object.entries(K.files).map(([n,v])=>[n,body(v)])),C=JSON.parse(F["CONSTRUCTION.json"]),M=JSON.parse(F["ENDPOINTS.json"]),D=JSON.parse(input.delta_raw),R=JSON.parse(input.parent_review_raw),SR=JSON.parse(input.supplier_review_raw),PC=JSON.parse(F["context/PColumn.CONSTRUCTION.json"]);
 const pins={};ck("Exactly22 source packet files",Object.keys(F).length===22);for(const[n,s]of Object.entries(F))pins[n]=pin("Exact packet file "+n,s,K.files[n]);
 const source=F[M.source.path],audit=F[M.audit.path],parent=F["context/ParentReturn.lean.txt"],parentAudit=F["context/ParentReturn.ImportedAudit.lean.txt"],supplier=F["context/PColumn.lean.txt"];
 pin("Current source full bytes",source,E.source);pin("Current audit full bytes",audit,E.audit);pin("Original whole-parent source",parent,E.parentSource);pin("Original whole-parent expanded audit",parentAudit,E.parentAudit);pin("Existing p-column complete source",supplier,E.supplierSource);
 ck("Own parent review binds exact source/audit",same(R.source,E.parentSource)&&same(R.audit,E.parentAudit)&&R.checks_passed===266&&R.mathematical_findings===20);
 ck("Supplier review binds exact full2 source",same(SR.source,E.supplierSource)&&SR.check_count===214&&SR.finding_count===28&&SR.status==="PASS_STATIC_FULL2_NATIVE_PENDING");
 ck("No prior review relabeled as new source",R.module===C.parent_module&&SR.module===C.core_module&&M.module===C.module&&R.module!==C.module);
 ck("Current metadata complete single endpoint",M.endpoints.length===1&&M.endpoints[0]===C.module+"."+C.name&&M.type_examples.length===1&&same(M.imports,[C.parent_module,C.core_module]));
 ck("All exact current pin descriptors",["bytes","sha256","git_blob"].every(k=>M.source[k]===E.source[k]&&C.source[k]===E.source[k]&&M.audit[k]===E.audit[k]&&C.audit[k]===E.audit[k]));
 ck("Same13 original public arguments",C.original_public_arguments===R.public_arguments&&D.original_public_arguments===C.original_public_arguments);
 const parentParts=theoremParts(parent,C.parent_name,C.original_public_arguments);
 ck("Entire literal parent result first retained",C.retained_parent_goal===parentParts.goal);
 const am="example\n"+C.original_public_arguments+" :\n",ai=parentAudit.indexOf(am),ae=parentAudit.indexOf(" := by\n",ai+am.length);
 ck("Unique original complete audit example",ai>=0&&count(parentAudit,am)===1&&ae>ai);
 ck("Entire literal expanded parent first retained",C.retained_expanded_parent_goal===parentAudit.slice(ai+am.length,ae));
 const cut=top(parentParts.goal,"∧"),oldAdded=parentParts.goal.slice(cut+2),acut=top(C.retained_expanded_parent_goal,"∧"),oldExpandedAdded=C.retained_expanded_parent_goal.slice(acut+2);
 ck("Original parent binary conjunction separators",parentParts.goal.slice(cut,cut+2)==="∧\n"&&C.retained_expanded_parent_goal.slice(acut,acut+2)==="∧\n");
 const tail=" ∧\n            ("+C.new_consequence+"))",etail=" ∧\n            ("+C.expanded_new_consequence+"))";
 ck("Added piece is one extra retained consequence",C.new_piece.endsWith(tail)&&C.expanded_new_piece.endsWith(etail));
 const oldPiece=C.new_piece.slice(0,-tail.length)+")",oldExpandedPiece=C.expanded_new_piece.slice(0,-etail.length)+")";
 ck("Unique complete old consequent location",count(oldAdded,oldPiece)===1&&count(oldExpandedAdded,oldExpandedPiece)===1);
 ck("Strengthened source consequent exact replacement",C.added_conclusion===oldAdded.replace(oldPiece,C.new_piece));
 ck("Strengthened audit consequent exact replacement",C.expanded_added_conclusion===oldExpandedAdded.replace(oldExpandedPiece,C.expanded_new_piece));
 const newProfile="(u (cNext+5)=12 →\n      cNext+6<A ∧ cNext+7<E ∧ selected≤cNext+7 ∧\n      ((columnSum e E) (cNext+5)=4 → selected=cNext+6))";
 ck("Exact narrow U12 conditional profile",C.new_conditional_profile===newProfile&&D.replacement.new_conditional_profile===newProfile);
 ck("Unchanged entire original p-column goal",C.prior_p_column_goal===R.specialized_p_column_goal&&D.replacement.old_goal===C.prior_p_column_goal&&D.replacement.old_expanded_goal===C.prior_expanded_p_column_goal);
 const replacement="(("+C.prior_p_column_goal+") ∧ "+newProfile+")",ereplacement="(("+C.prior_expanded_p_column_goal+") ∧ "+newProfile+")";
 ck("Exactly one final strict-profile extension",count(C.new_consequence,replacement)===1&&count(C.expanded_new_consequence,ereplacement)===1);
 const priorConsequence=C.new_consequence.replace(replacement,"("+C.prior_p_column_goal+")"),priorExpandedConsequence=C.expanded_new_consequence.replace(ereplacement,"("+C.prior_expanded_p_column_goal+")");
 ck("Inverse source extension equals an exact original consequent",count(oldPiece,priorConsequence)===1);
 ck("Inverse audit extension equals an exact original expanded consequent",count(oldExpandedPiece,priorExpandedConsequence)===1);
 const sourceBuilt="import "+C.parent_module+"\nimport "+C.core_module+"\n\n"+C.module_comment+"\nnamespace "+C.module+"\n"+C.opens+C.copied_helpers+C.new_helpers+"\ntheorem "+C.name+"\n"+C.original_public_arguments+" :\n    ("+C.retained_parent_goal+") ∧\n"+C.added_conclusion+" := by\n"+C.public_proof+"\n#print axioms "+C.module+"."+C.name+"\nend "+C.module+"\n";
 ck("Independent full source construction exact",sourceBuilt===source);
 const auditBuilt="import "+C.module+"\n"+C.opens+"example\n"+C.original_public_arguments+" :\n    ("+C.retained_expanded_parent_goal+") ∧\n"+C.expanded_added_conclusion+" := by\n  exact "+C.module+"."+C.name+" t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n\n#print axioms "+C.module+"."+C.name+"\n";
 ck("Independent full expanded audit construction exact",auditBuilt===audit);
 ck("Metadata full imported example exact",M.audit_header+M.type_examples[0]+"\n#print axioms "+M.endpoints[0]+"\n"===audit);
 ck("Supplied new proof/conclusion exact",F["NEW_PROOF.lean.txt"]===C.public_proof&&F["NEW_CONSEQUENCE.lean.txt"]===C.new_consequence+"\n");
 ck("Compact delta exact full helper/proof material",D.new_helpers===C.new_helpers&&D.public_proof===C.public_proof&&D.module===C.module&&D.parent_module===C.parent_module);
 ck("Parent namespace opens retained",parent.includes(C.opens));
 ck("Single new public theorem",clean(source).split("\n").filter(l=>l.startsWith("theorem ")).length===1);
 const helperNames=[...C.new_helpers.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]);
 ck("Five exact new helper declarations",same(helperNames,["initial_successor_low_two","twelve_not_other","twelve_inner_successor_zero","returned_twelve_room","returned_twelve_start"]));
 for(const name of ["reflected_carry","nongrowth_equation"]){const copied=F["copied/"+name+".lean.txt"];ck("Copied primitive occurs literally in current source "+name,C.copied_helpers.includes(copied));ck("Exact supplier primitive body "+name,supplier.includes(copied.trimEnd()));}
 ck("Public proof has no broad arithmetic or native tactic",!/\b(?:omega|native_decide|decide|by_contra)\b/.test(clean(C.public_proof)));
 ck("Source and audit no bypass or new axiom",!/\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b/.test(clean(source+"\n"+audit))&&!/^elab\b/m.test(clean(source)));
 ck("Fixed original source options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(s=>count(source,s)===1&&count(audit,s)===1));
 const publicArgs=binders("theorem t\n"+C.original_public_arguments);
 ck("Complete13 original argument names",same(publicArgs,["t","d","L","hd","hL","hp","hcU","hcT","hcR","hcQ","hcS","hcZ","hpal"]),publicArgs);
 const endpoint=PC.endpoints.find(x=>x.name==="physical_mirrored_twelve_exit_bound");
 pin("Previously reviewed supplier full header",endpoint.head,SR.header_records.find(x=>x.name===endpoint.name).header);
 ck("Complete existing endpoint copied as context",F["context/ShortExitEndpoint.lean.txt"].trimEnd()===(endpoint.head+endpoint.proof).trimEnd()&&supplier.includes(F["context/ShortExitEndpoint.lean.txt"].trimEnd()));
 const apiArgs=binders(endpoint.head),expectedApi=["e","u","E","L","p","t","he","hu","hEL","heg","heu","hU0","hT0","hR0","hp0","hRoom","hPrevious","hELow","hEBackPrevious","hEAliases","hUTwelve","hUL","hUB","hTL","hTB","hRL","hRB","hBefore","hNine"];
 ck("Complete29 supplier arguments",same(apiArgs,expectedApi),apiArgs);
 const application="ElevenFiveFourMirroredNext.physical_mirrored_twelve_exit_bound\n          (columnSum e E) u E L (cNext+5) selected heAdm huAdm hLE heg heu\n          hcU hcT hcR hpPositive hExtraRoom.2 hPrevious hELowZero hPreviousBack\n          hEAliases hUTwelve hULFive hUBFive hTLFive hTBFive hRLFive hRBFive\n          hPBefore hNine";
 ck("Exact29-argument application once",count(C.public_proof,application)===1);
 ck("Parent call once with unchanged caller",C.public_proof.includes(C.parent_module.split(".").at(-1)+"."+C.parent_name+"\n      t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal"));
 ck("Complete parent returned as first conjunct",C.public_proof.includes("refine ⟨hparent,?_⟩"));
 ck("Actual clock aliases normalized",["change carry u L=0 at hcU","change carry T L=0 at hcT","change carry R L=0 at hcR"].every(s=>C.public_proof.includes(s)));
 ck("Same selected witness retained",count(C.new_consequence,"∀ selected,")===1&&!/\b(?:Classical\.choose|Classical\.some|choose)\b/.test(C.public_proof));
 ck("All original equality exits explicitly survive",C.public_proof.includes("· exact Or.inl hAtQ")&&C.public_proof.includes("· exact Or.inl hAt")&&C.new_consequence.includes("cNext+5=selected ∧ (Q (cNext+5)=10 ∨ Q (cNext+5)=11 ∨ Q (cNext+5)=14)"));
 ck("Only strict returned-p U12 arm gains new result",C.public_proof.includes("rcases hPBranch with hAt | ⟨hPBefore,hPProfile⟩")&&C.public_proof.includes("refine Or.inr ⟨hPBefore,hPProfile,?_⟩\n      intro hUTwelve"));

 const pointFour=split(noLets(project(R.specialized_complete_goals[1],[1,2,2,1])),"∧");
 const expectedPointFour=["u q=9","T q=9","R q=9","Q q=9","carry u (L-(q+1))=1","carry T (L-(q+1))=0","carry R (L-(q+1))=1","carry u (q+1)=0","carry T (q+1)=1","carry R (q+1)=0"];
 ck("Fourth actual point exact ten-field projection",same(pointFour.map(norm),expectedPointFour.map(norm)),pointFour);
 const aData=split(noLets(project(R.specialized_complete_goals[1],[2])),"∧");
 ck("Complete second-pair incoming projection has sixteen fields",aData.length===16);
 ck("Actual previous E8 and its two zero cuts are exact projected fields",same(aData.slice(11,14).map(norm),["(columnSum e E) q=8","carry (columnSum e E) (E-q)=0","carry (columnSum e E) (q+1)=0"].map(norm)),aData.slice(11,14));
 ck("Public proof projects correct second-pair fields",C.public_proof.includes("have hPointFour := hSecond.1.2.2.1")&&C.public_proof.includes("have hADataFour := hSecond.2")&&C.public_proof.includes("_hA3,_hALow3,hEEight,hEBackZero,hELowZero,"));
 const pFields=split(noLets(C.prior_p_column_goal),"∧");
 ck("Complete prior p-profile retains eight fields",pFields.length===8);
 ck("Existing four-row predicate is second field",norm(pFields[1])===norm("ElevenFiveFourMirroredNext.MirroredInletFourRows u L p"));
 const pFamilies=split(strip(pFields[7]),"∨"),pf=pFamilies.map(x=>split(x,"∧"));
 ck("All five predecessor incoming aliases remain",pFamilies.length===5&&same(pf.map(x=>norm(x[0])),["u p=9","u p=12","u p=12","u p=13","u p=14"].map(norm)));
 ck("E4 alias retains actual reflected zero",pf[1].length===6&&norm(pf[1][1])===norm("(columnSum e E) p=4")&&norm(pf[1][4])===norm("carry (columnSum e E) (E-p)=0"));
 ck("E13 alias retains actual reflected one and A9 mismatch",pf[2].length===10&&same([pf[2][1],pf[2][2],pf[2][3],pf[2][4],pf[2][8]].map(norm),["(columnSum e E) p=13","(columnSum a A) p=9","back=1","carry (columnSum a A) (p+1)=0","carry (columnSum e E) (E-p)=1"].map(norm)));
 ck("Five-family extraction retains both U12 alternatives",C.public_proof.includes("rcases hFamilies with hNine | hFour | hThirteen | hUThirteen | hFourteen")&&C.public_proof.includes("exact Or.inl ⟨hFour.2.1,hFour.2.2.2.2.1⟩")&&C.public_proof.includes("exact Or.inr ⟨hE,hBackE⟩"));
 const rowBody=PC.parts.fourRowsDef.slice(PC.parts.fourRowsDef.indexOf(":=\n")+3);
 const rows=split(noLets(rowBody),"∨"),rowFields=rows.map(x=>split(x,"∧"));
 ck("Exact existing four actual row alternatives",rows.length===4&&same(rowFields.map(x=>norm(x[0])),["u p=9","u p=12","u p=13","u p=14"].map(norm)));
 ck("U12 row fifth field is theta zero",rowFields[1].length===9&&rowFields[1][4]==="theta=0");
 ck("Theta aliases the actual T reflected successor cut",PC.parts.fourRowsDef.includes("let theta := carry T (L-(p+1))"));
 ck("U12 helper uses only correct existing row projection",C.new_helpers.includes("exact hTwelveRow.2.2.2.2.1"));
 ck("Literal expanded audit retains complete four-row definition",norm(C.prior_expanded_p_column_goal).replace(/;/g,"").includes(norm(rowBody).replace(/;/g,""))&&!C.prior_expanded_p_column_goal.includes("MirroredInletFourRows"));
 const selectedFields=split(R.same_selected_certificate,"∧");
 ck("Same selected certificate retains eleven fields",selectedFields.length===11&&norm(selectedFields[10])===norm("(∀ p, k≤p → p<selected → Q p=9)"));
 ck("Q-nine range is restricted from the retained certificate",C.public_proof.includes("_hExitZLow,_hExitZBack,hSelectedPrefix⟩ := hSelectedData")&&C.public_proof.includes("exact hSelectedPrefix l (Nat.le_trans hAfterStart hl) hBefore"));
 const offsets={i:0,j:2,m:3,k:4,p:5,q:6,v:7,s:8,w:9,z:10,y:11,b:12,c:13,cNext:14,returned_previous:18,returned_current:19,following:20,next_room:21};
 const expectedLets=["let i := ((x+2)+n)","let j := (i+1)+1","let m := j+1","let k := m+1","let p := k+1","let q := p+1","let v := q+1","let s := v+1","let w := s+1","let z := w+1","let y := z+1","let b := y+1","let c := b+1","let cNext := c+1"];
 ck("Same complete offset chain retained",expectedLets.every(x=>C.public_proof.includes(x)));
 ck("Range lower-bound helper matches the actual offsets",C.new_helpers.includes("private theorem returned_twelve_start (i : Nat) : i+4≤i+19")&&C.public_proof.includes("have hAfterStart : k≤cNext+5 := returned_twelve_start i"));
 ck("Positive current index is derived internally",C.public_proof.includes("Nat.succ_le_succ (Nat.zero_le (cNext+4))"));
 ck("No fresh row or selected witness is chosen",!/\b(?:choose|Classical\.choose|Classical\.some|Nat\.find)\b/.test(clean(C.public_proof))&&C.public_proof.includes("n,hn,hFrameN,hExit,hEarlier,hPoints"));
 ck("Canonical admissibility is derived for the same u and E row",C.public_proof.includes("NormalizationBridge.canonical_admissible (orbit 196 t) d L hd")&&C.public_proof.includes("NormalizationBridge.canonical_admissible (orbit 196 (t-1)) e E he"));

 ck("Original prefix is obtained from unchanged hp",C.public_proof.includes("[u 0,u 1,u 2,u 3,u 4,u 5]=[1,7,15,11,6,14] := hp")&&C.public_proof.includes("List.cons.inj hOriginalPrefix")&&C.public_proof.includes("List.cons.inj hFirstPrefix.2"));
 ck("Initial low carries use actual successor recurrences",C.new_helpers.includes("change (u 0+0)/10=0")&&C.new_helpers.includes("change (u 1+carry u 1)/10=0"));
 ck("Actual reflected index1 is reduced using its inner bound",C.new_helpers.includes("carry_bounded u L hu.2.2.1 (L-2) (Nat.sub_le _ _)")&&C.new_helpers.includes("carry u (L-1)=(u 1+carry u (L-2))/10")&&C.new_helpers.includes("have hDiv : (7+carry u (L-2))/10=0"));
 ck("Exact nongrowth balance supplies T1",C.new_helpers.includes("T 1+10*(carry u 2+carry u (L-1))=\n    2*u 1+carry u 1+carry u (L-2)")&&C.new_helpers.includes("rw [hLowTwo,hBack,hSecond,hLowOne] at hColumn"));
 ck("T admissibility follows the actual nongrowing width",C.new_helpers.includes("have hWidth : nextWidth u L=L := by simp [nextWidth,hU0]")&&C.new_helpers.includes("simpa only [hWidth] using NormalizationBridge.admissible_next u L hu"));
 ck("T-low-two conclusion uses its own carry recurrence",C.new_helpers.includes("carry_bounded T L hT.2.2.1 1 (Nat.le_of_lt hi)")&&C.new_helpers.includes("change (T 1+carry T 1)/10=1"));
 ck("Room contradiction uses the exact two physical cuts",C.new_helpers.includes("(hLowTwo : carry T 2=1) (hBack : carry T (L-(p+1))=0)")&&C.new_helpers.includes("have hBoundary : p+1=A := by omega")&&C.new_helpers.includes("have hIndex : L-(p+1)=2")&&C.new_helpers.includes("rw [hIndex,hLowTwo] at hBack"));
 ck("All room inputs originate from current parent and U12 profile",C.public_proof.includes("returned_twelve_room T A E L (cNext+5)\n        hEA hLE hPRoom hTLowTwo hTInner"));
 ck("Existing exit theorem receives derived E room",application.includes("hpPositive hExtraRoom.2 hPrevious"));
 ck("E4 short-exit result is returned without strengthening E13",C.public_proof.trimEnd().endsWith("exact ⟨hExtraRoom.1,hExtraRoom.2,hBound.1,hBound.2⟩")&&newProfile.includes("=4 → selected=cNext+6")&&!newProfile.includes("=13 → selected=cNext+6"));
 const sourceTypeStart=source.indexOf("theorem "+C.name+"\n"),sourceTypeEnd=source.indexOf(" := by\n",sourceTypeStart);
 const fullPublicType=source.slice(sourceTypeStart,sourceTypeEnd),auditType=M.type_examples[0];
 const reportFindings=[
 "The complete previously reviewed parent conclusion is retained literally as the first conjunct. The only strengthened descendant is reconstructed by a unique exact replacement; deleting that extension recovers the old source and expanded-audit consequent.",
 "All thirteen original actual196 caller parameters remain identical. The E, A and U rows, clock hypotheses, x/r/n offsets and universally supplied selected exit are preserved; no replacement history or witness is selected.",
 "The earlier q=selected arm and the returned p=selected Q10/11/14 arm remain intact. The new U12 consequence occurs only in the existing strict p<selected branch, after both original U9 guards.",
 "Canonical admissibility is obtained for the same original u=columnSum d L and the same supplied E row. No public free carry, age, room or coefficient premise is added.",
 "The original u0=1,u1=7 prefix gives carry u1=carry u2=0. Actual reflection and the bound on the inner carry give carry u(L-1)=0.",
 "The exact nongrowth balance then gives T1=14+carry u(L-2). The bounded actual T-low1 and the successor recurrence force carry T2=1.",
 "The U12 disjunct of the already reviewed four-row predicate has theta=0, where theta is exactly carry T(L-(p+1)). The proof uses the correct fifth field and eliminates only the U9/U13/U14 alternatives.",
 "If p+1=A, the retained widths E=A+1 and L=E+1 identify that reflected cut with index2, contradicting the original-prefix result. Thus p+1<A and p+2<E are derived internally.",
 "The second guarded pair's exact fourth point supplies all six incoming U/T/R cuts at the returned p. Its sixteen-field A/E refinement supplies previous E8, reflected E0 and low E0 at the same indices.",
 "The previous E4 and E13 branches of the retained p profile both survive. The E13 branch retains its A9/back1/next-low0 mismatch and actual reflected E1; it is not collapsed to E4.",
 "All preceding profile fields in the retained selected-run proof are passed through unchanged. New work adds only the final conditional room and short-exit result.",
 "The fixed offset chain makes original k=i+4 and returned p=i+19. The retained selected certificate therefore restricts to the required Q-nine interval without changing its endpoint or choosing a different exit.",
 "The imported physical_mirrored_twelve_exit_bound receives exactly its complete twenty-nine arguments. It has no A3 public premise; the source supplies its actual E8 predecessor, E4/E13 alternatives, physical cuts and derived room.",
 "That existing endpoint proves selected<=p+2 and E_p4 implies selected=p+1. The current theorem preserves the full result and makes no equality claim in the E13 case.",
 "Both primitive reflection and nongrowth helpers are copied exactly from the reviewed supplier. No finite classifier, original native proof or arithmetic search is rerun.",
 "The full expanded imported audit is independently reconstructed, retaining the entire expanded parent and all four row alternatives before adding the exact narrow U12 conclusion.",
 "The public proof uses normalized actual clock aliases and no broad omega block. The five new private helpers contain only bounded prefix/carry arithmetic and the explicit physical boundary contradiction.",
 "This is a source/API review only. No Lean elaboration, checker replay, resource behavior, canonical acceptance, global orbit occurrence or unbounded recurrence is established."
 ];
 return {
  schema:"p196-support-returned-twelve-exit-independent-source-review-v1",
  status:"PASS_INDEPENDENT_FULL1_SOURCE_API_REVIEW_NATIVE_PENDING",
  reviewer:"/root/support_witness_lean",source_author:"/root/direct196_frontier",
  module:C.module,endpoints:M.endpoints,packet:E.packet,source:E.source,audit:E.audit,
  metadata:P(F["ENDPOINTS.json"]),
  parent:{packet:R.packet,module:C.parent_module,name:C.parent_name,source:E.parentSource,audit:E.parentAudit,review:E.parentReview,review_count:266,findings:20},
  existing_supplier:{packet:SR.packet,module:C.core_module,name:endpoint.name,source:E.supplierSource,review:E.supplierReview,review_count:214,findings:28,public_header:endpoint.head,public_arguments:apiArgs,application},
  retrieval:{complete_packet_reconstructed_from_exact_six_raw_parts:true,parent_packet_refetched:false,provider_original_acquisition:false},
  public_arguments:C.original_public_arguments,public_argument_names:publicArgs,
  full_type_bindings:{public_declaration:P(fullPublicType),expanded_example:P(auditType),expanded_example_complete:true,source_path:M.source.path,audit_path:M.audit.path},
  retained_parent_goal_pin:P(C.retained_parent_goal),retained_expanded_parent_goal_pin:P(C.retained_expanded_parent_goal),
  exact_new_conditional_profile:newProfile,new_consequence:C.new_consequence,new_proof:C.public_proof,new_helpers:C.new_helpers,
  same_selected_certificate:R.same_selected_certificate,original_prefix:[1,7,15,11,6,14],
  projection_evidence:{fourth_point:pointFour,incoming_e_fields:aData.slice(11,14),p_profile_field_count:pFields.length,p_families:pFamilies,u12_row:rowFields[1]},
  index_offsets:offsets,file_pins:pins,
  check_count:checks.length,checks,all_checks_pass:true,finding_count:reportFindings.length,findings:reportFindings,
  source_corrections_requested:[],
  execution:{independent_javascript_executed:true,author_programs_executed:false,host_probes:0,lean_invocations:0,checker_invocations:0,old_native_invocations:0,new_native_invocations:0,provider_original_acquisitions:0,carry_assignment_searches:0,orbit_searches:0,ref_mutations:0},
  verification_history:["Preparation preflight corrected the review harness for a terminal LF in NEW_CONSEQUENCE and the supplier proof field already containing its ':= by' delimiter. These were not source defects.","The current complete review is newly executed against the preserved exact packet; no lost pre-reset verdict is asserted."],
  native_acceptance_claimed:false,
  limitations:["All proof-elaboration and runtime claims await an authorized canonical native gate.","The large complete parent is retained and verified by exact bytes with its prior independent review, rather than re-proved.","The new theorem is conditional on the same actual hypotheses and selected run; no actual196 counterexample or global realization is claimed."]
 };
}
