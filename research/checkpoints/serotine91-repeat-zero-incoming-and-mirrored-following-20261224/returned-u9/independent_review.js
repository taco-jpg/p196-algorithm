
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


function reviewReturnedNine(input,H){
 const cache=new Map(),P=s=>{if(cache.has(s))return cache.get(s);const b=H.utf8(s),p={bytes:b.length,sha256:H.sha256(b),git_blob:H.gitBlob(b)};cache.set(s,p);return p;};
 const checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pe=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]),count=(s,t)=>s.split(t).length-1,norm=s=>s.replace(/\s+/g,"");
 const ck=(n,v,e)=>{checks.push({name:n,pass:!!v,...(e===undefined?{}:{evidence:e})});if(!v)throw Error(n);};
 function top(s,op){let d=0;for(let i=0;i<s.length;i++){if("([{⟨".includes(s[i]))d++;if(")]}⟩".includes(s[i]))d--;if(d===0&&s.startsWith(op,i))return i;}return-1;}
 function strip(s){s=s.trim();while(s.startsWith("(")){let d=0,idx=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")"&&--d===0){idx=i;break;}}if(idx!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}
 function noLets(s){s=strip(s);while(s.startsWith("let ")){s=strip(s.slice(s.indexOf("\n")+1));}return s;}
 function split(s,op){s=strip(s);const out=[];while(true){const k=top(s,op);if(k<0){out.push(s.trim());return out;}out.push(s.slice(0,k).trim());s=s.slice(k+op.length);}}
 function binders(s){const a=[];for(let i=0;i<s.length;){if(s[i]!=="("&&s[i]!=="{"){i++;continue;}const st=i,o=s[i],c=o==="("?")":"}";let d=1;for(i++;i<s.length&&d;i++){if(s[i]===o)d++;if(s[i]===c)d--;}const g=s.slice(st+1,i-1),k=top(g,":");if(k<0)throw Error("Binder missing colon");for(const name of g.slice(0,k).trim().split(/\s+/))a.push({name,type:g.slice(k+1).trim()});}return a;}
 function clean(s){let o="",i=0,d=0;while(i<s.length){if(d){if(s.slice(i,i+2)==="/-"){d++;i+=2;}else if(s.slice(i,i+2)==="-/"){d--;i+=2;}else i++;continue;}if(s.slice(i,i+2)==="/-"){d++;i+=2;continue;}if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n")i++;continue;}if(s[i]==='"'){i++;while(i<s.length){if(s[i]==="\\"){i+=2;continue;}if(s[i++]==='"')break;}continue;}o+=s[i++];}if(d)throw Error("Comment balance");return o;}
 const E={packet:{bytes:10391097,sha256:"075ed955241ec77c2a958f39aaa71f8dcf15bc962cf84be33ee8afb2d014edd9",git_blob:"1dafd8466a2afba69711fec8ed41d65f9063bd6b"},source:{bytes:875387,sha256:"92aedb78579a8bf7a13fd6f938bd5200666e71c55736bcaeaeee7e1a5b1735e3",git_blob:"0672623e505d4a667ce1684f2cef201c94f95d9c"},audit:{bytes:1662398,sha256:"4ae3dba444be944a17b22b2ecb50d1abc8a44c4c862ad41e8a11bbbde9c38d8b",git_blob:"ba07b38bca88e37d4268468372548b5172bd200c"},parent_source:{bytes:764646,sha256:"e01010eb11c9345ff9e53c5f4716388d45897cc3f062f19851887f7be70481c7",git_blob:"7d0f6555de960db4b750f3c40849e0288aef4ede"},parent_audit:{bytes:1521137,sha256:"c3fa097a20104c3bbfd6afaa0557df437bc47a48fe0efbb42c03c2ca21d27335",git_blob:"18b5a755b6a8bd49a098765f47648410f099de75"},parent_review:{bytes:60545,sha256:"e99bf1f074dbd7f01965e92764d9c106e79b40f57358e3c8ed0d73ca7e1a312b",git_blob:"a7d34b354ef689faf7ccf281edd3228a1a121eaa"},one_ten_review:{bytes:25864,sha256:"f5cd7b20d2630fae850b2884d4cd4b0654eda1dff05278e45000bd301a080568",git_blob:"d647ac5b03394484c174264a42c3f1b4a7bec45d"},manifest:{bytes:3215,sha256:"542d2709d6f1b5e9a9d165b1be5aeb5653120132c38194991231e16ed256ee44",git_blob:"3961a1a77a9a81a6196bc2e732359efe3f91ecc9"},delta:{bytes:17227,sha256:"c5e290c79f18138c27bcccc6f0bac472ad20a3bb98ac55a9ba471ae92172ba72",git_blob:"b0138b836ab92fe4c9c56d60e20881a2d063925e"}};
 for(const[k,p]of [["packet_raw",E.packet],["parent_review_raw",E.parent_review],["one_ten_review_raw",E.one_ten_review],["manifest_raw",E.manifest],["delta_raw",E.delta]])ck("exact input "+k,pe(P(input[k]),p));
 const K=JSON.parse(input.packet_raw),F=Object.fromEntries(Object.entries(K.files).map(([n,v])=>[n,v.content])),C=JSON.parse(F["CONSTRUCTION.json"]),M=JSON.parse(F["ENDPOINTS.json"]),D=JSON.parse(input.delta_raw),V=JSON.parse(F["PROVENANCE.json"]),R=JSON.parse(input.parent_review_raw),OR=JSON.parse(input.one_ten_review_raw),MT=JSON.parse(input.manifest_raw),OC=JSON.parse(F["context/OneTenInlet.CONSTRUCTION.json"]),TM=JSON.parse(F["context/TenSevenIncoming.ENDPOINTS.json"]);
 const source=F[M.source.path],audit=F[M.audit.path],parent=F["context/ParentTwelve.lean.txt"],parentAudit=F["context/ParentTwelve.ImportedAudit.lean.txt"],oneTen=F["context/OneTenInlet.lean.txt"],tenSeven=F["context/TenSevenIncoming.lean.txt"];
 ck("exact twenty-nine packet files",Object.keys(F).length===29);const pins={};for(const[n,s]of Object.entries(F)){pins[n]=P(s);ck("file pin "+n,pe(pins[n],K.files[n]));}
 ck("exact current source/audit pins",pe(P(source),E.source)&&pe(P(audit),E.audit)&&pe(M.source,E.source)&&pe(M.audit,E.audit)&&pe(C.source,E.source)&&pe(C.audit,E.audit));
 ck("exact whole parent source and audit",pe(P(parent),E.parent_source)&&pe(P(parentAudit),E.parent_audit));
 ck("fresh parent review bound externally after author freeze",pe(R.source,E.parent_source)&&pe(R.audit,E.parent_audit)&&R.check_count===111&&R.finding_count===18&&R.module===C.parent_module);
 ck("parent pending-review metadata kept as historical freeze record",V.parent.independent_review==="Pending; author128+16 source checks retained"&&V.parent.packet===R.packet.git_blob);
 ck("exact existing one-ten source bound by prior117+18 report",pe(P(oneTen),OR.source)&&OR.check_count===117&&OR.mathematical_finding_count===18&&OR.packet.git_blob===V.one_ten.packet&&V.one_ten.review===E.one_ten_review.git_blob);
 ck("exact TenSeven source and full audit context",pe(P(tenSeven),V.ten_seven.source)&&pe(P(F["context/TenSevenIncoming.ImportedAudit.lean.txt"]),V.ten_seven.audit));
 ck("exact multipart manifest binds complete packet and seven parts",pe(MT.full_packet,E.packet)&&MT.parts.length===7&&MT.parts.reduce((n,p)=>n+p.bytes,0)===E.packet.bytes&&MT.delta_blob===E.delta.git_blob);
 ck("single current endpoint and exact named imports",M.endpoints.length===1&&M.endpoints[0]===C.module+"."+C.name&&same(M.imports,[C.parent_module,C.core_module]));
 ck("original caller block retained unchanged",C.original_public_arguments===R.public_arguments&&D.original_public_arguments===R.public_arguments);
 const pm="theorem "+C.parent_name+"\n"+C.original_public_arguments+" :\n",pi=parent.indexOf(pm),pb=parent.indexOf(" := by\n",pi+pm.length);
 ck("unique complete parent theorem boundary",pi>=0&&count(parent,pm)===1&&pb>pi);
 ck("entire old public result retained first",C.retained_parent_goal===parent.slice(pi+pm.length,pb));
 const am="example\n"+C.original_public_arguments+" :\n",ai=parentAudit.indexOf(am),ab=parentAudit.indexOf(" := by\n",ai+am.length);
 ck("entire old expanded imported result retained first",ai>=0&&count(parentAudit,am)===1&&C.retained_expanded_parent_goal===parentAudit.slice(ai+am.length,ab));
 const cut=top(C.retained_parent_goal,"∧"),oldAdded=C.retained_parent_goal.slice(cut+2),ecut=top(C.retained_expanded_parent_goal,"∧"),oldExpandedAdded=C.retained_expanded_parent_goal.slice(ecut+2);
 ck("old result binary conjunction retained",C.retained_parent_goal.slice(cut,cut+2)==="∧\n"&&C.retained_expanded_parent_goal.slice(ecut,ecut+2)==="∧\n");
 const tail=" ∧\n            ("+C.new_consequence+"))",etail=" ∧\n            ("+C.expanded_new_consequence+"))";
 ck("single appended selected-run consequence",C.new_piece.endsWith(tail)&&C.expanded_new_piece.endsWith(etail));
 const oldPiece=C.new_piece.slice(0,-tail.length)+")",oldExpandedPiece=C.expanded_new_piece.slice(0,-etail.length)+")";
 ck("unique old selected-run location",count(oldAdded,oldPiece)===1&&count(oldExpandedAdded,oldExpandedPiece)===1);
 ck("complete strengthened source consequent exact",C.added_conclusion===oldAdded.replace(oldPiece,C.new_piece));
 ck("complete strengthened audit consequent exact",C.expanded_added_conclusion===oldExpandedAdded.replace(oldExpandedPiece,C.expanded_new_piece));
 ck("retained U12 implication exact",C.prior_conditional_profile===R.exact_new_conditional_profile);
 const oldGroup="(("+C.prior_p_column_goal+") ∧ "+C.prior_conditional_profile+")",oldExpandedGroup="(("+C.prior_expanded_p_column_goal+") ∧ "+C.prior_conditional_profile+")";
 ck("compact delta exactly identifies old p-group",D.old_p_group===oldGroup&&D.old_expanded_p_group===oldExpandedGroup&&D.new_conditional_profile===C.new_conditional_profile);
 ck("old p-group appears once in approved prior consequence",count(R.new_consequence,oldGroup)===1);
 const newGroup="("+oldGroup+" ∧ "+C.new_conditional_profile+")",newExpandedGroup="("+oldExpandedGroup+" ∧ "+C.new_conditional_profile+")";
 ck("source refinement retains old p-profile and U12 bound exactly",C.new_consequence===R.new_consequence.replace(oldGroup,newGroup));
 ck("expanded refinement exact inverse occurs in old expanded result",count(C.expanded_new_consequence,newExpandedGroup)===1&&count(oldExpandedPiece,C.expanded_new_consequence.replace(newExpandedGroup,oldExpandedGroup))===1);
 const sourceBuilt="import "+C.parent_module+"\nimport "+C.core_module+"\n\n"+C.module_comment+"\nnamespace "+C.module+"\n"+C.opens+C.copied_helpers+C.new_helpers+"\ntheorem "+C.name+"\n"+C.original_public_arguments+" :\n    ("+C.retained_parent_goal+") ∧\n"+C.added_conclusion+" := by\n"+C.public_proof+"\n#print axioms "+C.module+"."+C.name+"\nend "+C.module+"\n";
 ck("complete independent source construction",sourceBuilt===source);
 const auditBuilt="import "+C.module+"\n"+C.opens+"example\n"+C.original_public_arguments+" :\n    ("+C.retained_expanded_parent_goal+") ∧\n"+C.expanded_added_conclusion+" := by\n  exact "+C.module+"."+C.name+" t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n\n#print axioms "+C.module+"."+C.name+"\n";
 ck("complete independent expanded audit construction",auditBuilt===audit);
 ck("metadata full example reconstruction",M.type_examples.length===1&&M.audit_header+M.type_examples[0]+"\n#print axioms "+M.endpoints[0]+"\n"===audit);
 ck("proof and consequence sidecars exact",F["NEW_PROOF.lean.txt"]===C.public_proof&&F["NEW_CONSEQUENCE.lean.txt"]===C.new_consequence+"\n");
 ck("compact delta helper/proof fields exact",D.new_helpers===C.new_helpers&&D.public_proof===C.public_proof&&D.module===C.module&&D.parent_module===C.parent_module);
 const publicArgs=binders(C.original_public_arguments).map(x=>x.name);ck("complete thirteen original public parameter names",same(publicArgs,["t","d","L","hd","hL","hp","hcU","hcT","hcR","hcQ","hcS","hcZ","hpal"]));
 ck("single public theorem and full imported audit",(clean(source).match(/^theorem /gm)||[]).length===1&&(audit.match(/^example$/gm)||[]).length===1);
 ck("no bypass, new axiom or custom elaborator",!/\b(sorry|admit|axiom|unsafe|native_decide|elab|run_tac|run_cmd|implemented_by|by_contra)\b|#eval/.test(clean(source)));
 ck("same fixed source options",same(source.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]));
 ck("public proof contains no broad arithmetic or enumeration",!/\b(omega|decide|native_decide|interval_cases)\b/.test(clean(C.public_proof)));

 const copyMap={reflected_carry:"context/PColumn.lean.txt",nongrowth_equation:"context/PColumn.lean.txt",initial_successor_low_two:"context/ParentTwelve.lean.txt",returned_twelve_room:"context/ParentTwelve.lean.txt",selected_nine_is_before:"context/GuardedReturn.lean.txt"};
 ck("all five copied helper records compose literal source prefix",Object.keys(copyMap).map(n=>F["copied/"+n+".lean.txt"]).join("")===C.copied_helpers);
 for(const[n,path]of Object.entries(copyMap)){const copy=F["copied/"+n+".lean.txt"];ck("exact existing helper body "+n,F[path].includes(copy.trimEnd())&&source.includes(copy));}
 ck("prefix and room helper bytes match newly reviewed parent",R.new_helpers.includes(F["copied/initial_successor_low_two.lean.txt"].trimEnd())&&R.new_helpers.includes(F["copied/returned_twelve_room.lean.txt"].trimEnd()));
 ck("only two new private helpers",same([...C.new_helpers.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]),["nine_not_other","nine_next_ports"]));
 const priorFields=split(noLets(C.prior_p_column_goal),"∧"),families=split(priorFields[7],"∨"),familyFields=families.map(x=>split(x,"∧"));
 ck("all five prior E/A families retained",priorFields.length===8&&families.length===5&&same(familyFields.map(x=>norm(x[0])),["u p=9","u p=12","u p=12","u p=13","u p=14"].map(norm)));
 const expectedIncoming=["(columnSum e E) p=10","(columnSum a A) p=7+9*back","carry (columnSum a A) (p+1)=back","carry (columnSum e E) (E-p)=1","carry (columnSum e E) (p+1)=1"];
 ck("the U9 branch supplies exact E10/A7 current profile",same(familyFields[0].slice(1).map(norm),expectedIncoming.map(norm)));
 ck("incoming proof selects that exact family and preserves other branches",C.public_proof.includes("rcases hFamilies with hNine | hFour | hThirteen | hUThirteen | hFourteen")&&C.public_proof.includes("· exact hNine.2"));
 const pc=F["context/PColumn.lean.txt"],rowStart=pc.indexOf("def MirroredInletFourRows"),rowEnd=pc.indexOf("\nprivate theorem ",rowStart);
 const rowDecl=pc.slice(rowStart,rowEnd),rowGoal=rowDecl.slice(rowDecl.indexOf(":=\n")+3),rowDisj=split(noLets(rowGoal),"∨"),rowFields=split(rowDisj[0],"∧");
 ck("existing U9 row has complete six correct successor cuts",rowDisj.length===4&&same(rowFields.slice(3).map(norm),["eta=1","theta=0","phi=1","carry u (p+1)=0","carry T (p+1)=1","carry R (p+1)=0"].map(norm)));
 ck("new helper uses only the correct existing projection",C.new_helpers.includes("· exact hNineRow.2.2.2"));
 ck("no additional primitive low/carry classifier",C.new_helpers.includes("rcases hRows with hNineRow | hTwelve | hThirteen | hFourteen")&&!/\b(?:interval_cases|decide|native_decide)\b/.test(C.new_helpers));
 const oneHead="theorem "+OC.names[1]+"\n"+OC.argument_blocks[1]+" :\n"+OC.goals[1];
 ck("one-ten complete existing public declaration head exact",oneTen.includes(oneHead)&&OR.public_full_types[1]===OC.argument_blocks[1]+" :\n"+OC.goals[1]);
 const oneNames=binders(OC.argument_blocks[1]).map(x=>x.name);
 ck("one-ten complete twenty-three arguments",same(oneNames,["e","u","E","L","i","he","hu","hLE","heg","heu","hi0","hiE","hEPrevious","hELow","hU0","hT0","hR0","hULow","hUBack","hTLow","hTBack","hRLow","hRBack"]));
 const oneCall="ElevenFiveFourMirroredFourNineInlet.physical_one_ten_incoming_nine\n          (columnSum e E) u E L (cNext+6) heAdm huAdm hLE heg heu\n          hNextPositive hNextE hPrevious hELow hcU hcT hcR\n          hULow hUBack hTLow hTBack hRLow hRBack";
 ck("one-ten exact actual23-argument application once",count(C.public_proof,oneCall)===1);
 const oneGoal=OC.goals[1].replace(/\b(e|i)\b/g,x=>x==="e"?"(columnSum e E)":"(cNext+6)");
 ck("one-ten complete result instantiated by capture-free substitution",C.specialized_one_ten_goal===oneGoal);
 const tenHeader=F["context/TenSevenEndpoint.lean.txt"],tenColon=top(tenHeader,":"),tenArgs=binders(tenHeader.slice(tenHeader.indexOf("\n")+1,tenColon)),tenNames=tenArgs.map(x=>x.name),tenGoal=tenHeader.slice(tenColon+2);
 ck("TenSeven exact public header is present in full source",tenHeader.startsWith("theorem physical_ten_seven_incoming\n")&&tenSeven.includes(tenHeader));
 ck("TenSeven complete eighteen arguments",same(tenNames,["a","e","A","E","m","ha","he","hAE","hag","heg","hae","hRoom","hEPrevious","hEPreviousBack","hELow","hAPrevious","hALow","hUNine"]));
 ck("existing TenSeven imported full type audit exact",TM.type_examples.length===1&&TM.audit_header+TM.type_examples[0]+"\n#print axioms "+TM.endpoints[0]+"\n"===F["context/TenSevenIncoming.ImportedAudit.lean.txt"]);
 const tenCall="ElevenFiveFourTenSevenIncoming.physical_ten_seven_incoming\n          (columnSum a A) (columnSum e E) A E (cNext+5) haAdm heAdm\n          hEA hag heg hae hExtraRoom.1 hETen hEBack hELowAt\n          hASevenAt hALowAt hUNineNext";
 ck("TenSeven exact actual18-argument application once",count(C.public_proof,tenCall)===1);
 const specializedTen=tenGoal.replace(/\b(a|e|m)\b/g,x=>x==="a"?"(columnSum a A)":x==="e"?"(columnSum e E)":"(cNext+5)");
 ck("TenSeven complete result instantiated without capture",C.specialized_ten_seven_goal===specializedTen);
 const newProfile="(u (cNext+5)=9 →\n      cNext+6<A ∧ cNext+7<E ∧ cNext+6<selected ∧\n      ("+C.specialized_one_ten_goal+") ∧ ("+C.specialized_ten_seven_goal+"))";
 ck("exact complete added U9 profile",C.new_conditional_profile===newProfile);
 ck("all original caller arguments passed unchanged to parent",C.public_proof.includes(C.parent_module.split(".").at(-1)+"."+C.parent_name+"\n      t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal"));
 ck("entire parent returned first",C.public_proof.includes("refine ⟨hparent,?_⟩"));
 ck("original x r n selected are retained without a new choice",C.public_proof.includes("hL30,x,r,hxr,hx13,hcenter")&&C.public_proof.includes("n,hn,hFrameN,hExit,hEarlier,hPoints")&&!/\b(?:choose|Classical\.choose|Classical\.some|Nat\.find)\b/.test(C.public_proof));
 ck("complete preceding profile tuple including U12 result is returned unchanged",C.public_proof.includes("hIncomingModes,hSevenFive,hTwelveExit,?_⟩"));
 ck("earlier and current equality exits survive",C.public_proof.includes("· exact Or.inl hAtQ")&&C.public_proof.includes("· exact Or.inl hAt"));
 ck("complete old U12 implication returned in strict branch",C.public_proof.includes("rcases hPBranch with hAt | ⟨hPBefore,hPProfile,hTwelveBound⟩")&&C.public_proof.includes("refine Or.inr ⟨hPBefore,⟨hPProfile,hTwelveBound⟩,?_⟩"));
 ck("new current-U9 guard only on the conclusion side",C.public_proof.includes("intro hUPNine")&&newProfile.startsWith("(u (cNext+5)=9 →")&&!C.original_public_arguments.includes("cNext"));
 ck("same actual canonical a e u histories",C.public_proof.includes("NormalizationBridge.canonical_admissible (orbit 196 (t-2)) a A ha")&&C.public_proof.includes("NormalizationBridge.canonical_admissible (orbit 196 (t-1)) e E he")&&C.public_proof.includes("NormalizationBridge.canonical_admissible (orbit 196 t) d L hd"));
 ck("actual clock aliases explicitly normalized",["change carry u L=0 at hcU","change carry T L=0 at hcT","change carry R L=0 at hcR"].every(x=>C.public_proof.includes(x)));
 ck("same original prefix supplies T-low-two",C.public_proof.includes("[u 0,u 1,u 2,u 3,u 4,u 5]=[1,7,15,11,6,14] := hp")&&C.public_proof.includes("initial_successor_low_two u L huAdm hL hcU\n        hFirstPrefix.1 hSecondPrefix.1"));
 ck("existing room lemma receives U9 actual T-back zero",C.public_proof.includes("nine_next_ports u L (cNext+5) hPProfile.2.1 hUPNine")&&C.public_proof.includes("returned_twelve_room T A E L (cNext+5)\n        hEA hLE hPRoom hTLowTwo hTBack"));
 ck("new E and L room is derived internally",C.public_proof.includes("Nat.lt_trans (Nat.lt_succ_self (cNext+6)) hExtraRoom.2")&&C.public_proof.includes("Nat.lt_of_lt_of_le hNextE hELE"));
 ck("next one-ten previous identity uses actual E10/back1",C.public_proof.includes("rw [hETen,hEBack]")&&C.public_proof.includes("hELowAt.trans hEBack.symm"));
 ck("raw nextColumns U9 passed to TenSeven is derived from same-row agreement",C.public_proof.includes("(heu (cNext+6) hNextL).trans hPoint.1.1"));
 ck("selected strictness uses actual next Q9 and retained exit cover",C.public_proof.includes("have hQNext : Q (cNext+6)=9 := hPoint.1.2.2.2.1")&&C.public_proof.includes("selected_nine_is_before Q (cNext+6) selected\n        (Nat.succ_le_of_lt hPBefore) hQNext hExitAt"));
 ck("all five new conjuncts are returned intact",C.public_proof.trimEnd().endsWith("exact ⟨hExtraRoom.1,hExtraRoom.2,hNextBefore,hPoint,hIncomingNext⟩"));

 const offsetDefinitions=["let i := ((x+2)+n)","let j := (i+1)+1","let m := j+1","let k := m+1","let p := k+1","let q := p+1","let v := q+1","let s := v+1","let w := s+1","let z := w+1","let y := z+1","let b := y+1","let c := b+1","let cNext := c+1"];
 ck("entire original offset chain retained",offsetDefinitions.every(x=>C.public_proof.includes(x)));
 ck("both E8/base1 and E17/A9 actual families retained",specializedTen.includes("(columnSum a A) k=1+9*carry (columnSum a A) (A-k)")&&specializedTen.includes("(columnSum a A) k=9 ∧ carry (columnSum a A) (A-k)=1")&&specializedTen.includes("carry (columnSum a A) (A-(k+1))=1")&&specializedTen.includes("carry (columnSum a A) (k+1)=0"));
 ck("E17 branch keeps all correlated predecessor restrictions",specializedTen.includes("carry (columnSum a A) (A-(cNext+5))=0")&&specializedTen.includes("carry (columnSum a A) k=0")&&specializedTen.includes("(columnSum a A) (cNext+5)=7"));
 const sourceTypeBegin=source.indexOf("theorem "+C.name+"\n"),sourceTypeEnd=source.indexOf(" := by\n",sourceTypeBegin);
 const findings=[
 "The entire previously reviewed U12 actual theorem is retained literally as the first conjunct. Exact inverse replacements recover its original selected-run consequent and expanded imported type.",
 "The original thirteen actual196 parameters, supplied A/E/U histories, x/r/n offsets, and universally supplied selected exit remain unchanged. No replacement witness or global realization is introduced.",
 "The earlier q=selected arm and returned-p=selected exit arm remain intact. The strict returned-p branch retains both its whole p-profile and complete U12 implication before adding the U9 implication.",
 "The only new value guard is current U_p9 on the conclusion side. The next U_(p+1)9 is derived through the existing physical one-ten endpoint, not assumed.",
 "The existing U9 row of MirroredInletFourRows supplies actual inner cuts101 and next-low cuts010. The new small projection helper uses the exact six-field tail and excludes only the other three U values.",
 "The prefix [1,7] helper and room helper are copied exactly from the now independently reviewed U12 source. The proof still derives carry T2=1 from actual nongrowth and carry recurrences.",
 "For U9, the retained row also gives carry T(L-(p+1))=0, so the same physical boundary contradiction applies without any U12 premise. It derives p+1<A and p+2<E internally.",
 "All A/E/U admissibility facts are obtained from the same original canonical rows, with normalized actual U/T/R clock aliases. No new free carry or room premise appears in the public statement.",
 "The current U9 incoming family is exactly E_p10, A_p7+9*A-back_p, A-low_(p+1)=A-back_p and both E cuts1. Every other incoming family remains in the retained parent result.",
 "The one-ten supplier is applied once with all23 arguments. Its predecessor identity and low/back equality are obtained from E_p10 and the two actual one carries at the same physical index.",
 "The complete supplied next point, all six actual cuts and the full E8/E17 profile are retained verbatim under capture-free substitution. No old low001/back111 point theorem is substituted.",
 "The raw nextColumns E value needed by TenSeven is derived by transitivity from the same heu agreement and the newly proved next U9 point.",
 "The TenSeven supplier is applied once with all18 arguments at the same current p, preserving the actual A7 profile and internally derived room.",
 "The E8 branch preserves A1 or10 through its actual reflected bit. The E17 branch preserves A9/back1/inner1/next-low0 together with its required old back0/old A7 restrictions; neither branch is discarded.",
 "The next Q9 value is read from the exact new point. Since p+1<=selected follows from p<selected and the original selected endpoint has Q10/11/14, the existing helper proves p+1<selected without choosing another exit.",
 "All index substitutions preserve the original cNext=i+14 frame. Current p=i+19 and next p+1=i+20 are merely local successor indices.",
 "The full imported audit is reconstructed independently with the complete expanded parent, retained U12 result and both entire physical API conclusions.",
 "Only two new projection/disjoint-value helpers are added. Five existing helper bodies remain exact apart from documented declaration-separator terminal line feeds; no scalar classifier or original native proof is repeated.",
 "This source/API review makes no Lean elaboration, performance, original-object acceptance, unbounded recurrence or actual196 counterexample claim. Frozen pending-parent metadata is preserved historically and supplemented by the fresh external111+18 review."
 ];
 return {
  schema:"p196-support-returned-nine-incoming-independent-source-review-v1",
  status:"PASS_INDEPENDENT_FULL1_SOURCE_API_REVIEW_NATIVE_PENDING",reviewer:"/root/support_witness_lean",source_author:"/root/direct196_frontier",
  module:C.module,endpoints:M.endpoints,packet:E.packet,source:E.source,audit:E.audit,metadata:P(F["ENDPOINTS.json"]),transfer_manifest:E.manifest,compact_delta:E.delta,
  parent:{packet:R.packet,module:C.parent_module,source:E.parent_source,audit:E.parent_audit,review:E.parent_review,review_checks:111,review_findings:18,frozen_pending_metadata_preserved:true},
  public_arguments:C.original_public_arguments,public_argument_names:publicArgs,
  full_type_bindings:{source_public_type:P(source.slice(sourceTypeBegin,sourceTypeEnd)),expanded_example:P(M.type_examples[0]),complete_expanded_example:true,source_path:M.source.path,audit_path:M.audit.path},
  full_new_profile:newProfile,full_new_consequence:C.new_consequence,full_new_proof:C.public_proof,new_helpers:C.new_helpers,copied_helpers:copyMap,
  original_u12_profile:C.prior_conditional_profile,
  one_ten:{packet:OR.packet,source:P(oneTen),review:E.one_ten_review,review_checks:117,review_findings:18,header:oneHead,arguments:oneNames,application:oneCall,specialized_complete_goal:C.specialized_one_ten_goal},
  ten_seven:{packet:V.ten_seven.packet,source:P(tenSeven),audit:P(F["context/TenSevenIncoming.ImportedAudit.lean.txt"]),header:tenHeader,arguments:tenNames,application:tenCall,specialized_complete_goal:specializedTen,native_status_in_this_review:"NO_NEW_NATIVE_OR_ORIGINAL_RECEIPT_BINDING"},
  same_selected_certificate:R.same_selected_certificate,index_offsets:{i:0,k:4,cNext:14,current:19,next:20,extra_E_room:21},
  projection_evidence:{current_u9_family:familyFields[0],actual_next_cuts:rowFields.slice(3)},file_pins:pins,
  check_count:checks.length,checks,all_checks_pass:true,finding_count:findings.length,findings,source_corrections_requested:[],
  execution:{independent_javascript_executed:true,author_programs_executed:false,host_probes:0,lean_invocations:0,checker_invocations:0,old_native_invocations:0,new_native_invocations:0,provider_original_acquisitions:0,carry_assignment_searches:0,orbit_searches:0,ref_mutations:0},
  retrieval:{seven_bounded_raw_parts_verified:true,full_packet_reconstructed_exactly:true,prior_parent_packet_refetched:false},
  limitations:["The unchanged parent is bound to its new111+18 review; no lost pre-reset verdict is asserted.","Transitive native dependency and elaboration claims await Root's authorized canonical gate.","The complete original type is retained and checked by exact byte reconstruction; no global word or orbit is inferred."]
 };
}
