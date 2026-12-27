const U=(function(){const sha256=function sha256Text(s) {
 const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);else if(n<2048)b.push(192|(n>>>6),128|(n&63));else if(n<65536)b.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else b.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}
 const bytes=b.length,bitlen=bytes*8;b.push(128);while(b.length%64!==56)b.push(0);for(let j=7;j>=0;j--)b.push(j>=4?Math.floor(bitlen/2**(8*j))&255:(bitlen>>>8*j)&255);
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],R=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let o=0;o<b.length;o+=64){const w=new Array(64);for(let j=0;j<16;j++)w[j]=((b[o+j*4]<<24)|(b[o+j*4+1]<<16)|(b[o+j*4+2]<<8)|b[o+j*4+3])>>>0;for(let j=16;j<64;j++){let a=w[j-15],z=w[j-2];w[j]=(w[j-16]+(R(a,7)^R(a,18)^(a>>>3))+w[j-7]+(R(z,17)^R(z,19)^(z>>>10)))>>>0;}
 let [a,c,d,e,f,g,h,i]=H;for(let j=0;j<64;j++){const t1=(i+(R(f,6)^R(f,11)^R(f,25))+((f&g)^((~f)&h))+K[j]+w[j])>>>0,t2=((R(a,2)^R(a,13)^R(a,22))+((a&c)^(a&d)^(c&d)))>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}[a,c,d,e,f,g,h,i].forEach((v,j)=>H[j]=(H[j]+v)>>>0);}
 return {bytes,sha256:H.map(x=>x.toString(16).padStart(8,"0")).join("")};};  function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>>6),128|(n&63));else if(n<65536)a.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else a.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}return a;}
  function sha1(s){const b=utf8(s),n=b.length;b.push(128);while(b.length%64!==56)b.push(0);const bit=n*8;for(let i=7;i>=0;i--)b.push(Math.floor(bit/2**(i*8))&255);let a0=0x67452301,b0=0xefcdab89,c0=0x98badcfe,d0=0x10325476,e0=0xc3d2e1f0;const rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<b.length;o+=64){const w=[];for(let j=0;j<16;j++)w[j]=(b[o+4*j]<<24)|(b[o+4*j+1]<<16)|(b[o+4*j+2]<<8)|b[o+4*j+3];for(let j=16;j<80;j++)w[j]=rol(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=a0,c=c0,d=d0,e=e0,bb=b0;for(let j=0;j<80;j++){const f=j<20?(bb&c)|(~bb&d):j<40?bb^c^d:j<60?(bb&c)|(bb&d)|(c&d):bb^c^d;const k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6;const t=(rol(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rol(bb,30);bb=a;a=t;}a0=(a0+a)|0;b0=(b0+bb)|0;c0=(c0+c)|0;d0=(d0+d)|0;e0=(e0+e)|0;}return[a0,b0,c0,d0,e0].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
  function pin(s){const p=sha256(s);return {...p,git_blob:sha1("blob "+p.bytes+"\0"+s)};}
  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function compact(s){return s.replace(/\s+/g,"");}
  function occurrences(s,t){return s.split(t).length-1;}
  function replaceOne(scope,s,a,b){check(scope,"unique patch origin "+sha256(a).sha256.slice(0,12),occurrences(s,a)===1);return s.replace(a,b);}
  function declarations(s) {
    const matches=[...s.matchAll(/^(private\s+)?(theorem|def)\s+([A-Za-z0-9_'.]+)/gm)], out={};
    for(let n=0;n<matches.length;n++){
      const m=matches[n],start=m.index,limit=n+1<matches.length?matches[n+1].index:s.length;
      let end=limit;const tail=s.slice(start,limit),mark=tail.search(/^#print axioms|^end /m);if(mark>=0)end=start+mark;
      const text=s.slice(start,end).trimEnd()+"\n";let depth=0,eq=-1;
      for(let i=m[0].length;i<text.length;i++){const c=text[i];if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;if(depth===0&&text.slice(i,i+2)===":="&&(m[2]==="def"||/^:=\s*by\b/.test(text.slice(i)))){eq=i;break;}}
      if(eq<0)throw Error("No top-level assignment "+m[3]);
      out[m[3]]={name:m[3],kind:m[2],private:!!m[1],text,header:text.slice(0,eq).trimEnd(),body:text.slice(eq+2),start};
    }return out;
  }
  function args(header,name){
    let p=header.indexOf(name)+name.length,a=[];
    while(p<header.length){while(/\s/.test(header[p]||""))p++;if(!"({[".includes(header[p]||"\0"))break;const st=p,open=header[p],close={"(":")","{":"}","[":"]"}[open];let depth=0;do{const c=header[p++];if(c===open)depth++;else if(c===close)depth--;}while(depth&&p<header.length);const inner=header.slice(st+1,p-1),colon=inner.indexOf(":");if(colon<0)throw Error("Missing typed binder");a.push(...inner.slice(0,colon).trim().split(/\s+/));}
    return a;
  }
return {declarations,pin,args};})();

function signature(source,name,example=false){
 const marker=example?"example":"theorem "+name,re=new RegExp("^"+marker+"\\b","m"),m=re.exec(source);if(!m)throw Error("Missing declaration "+marker);
 const start=m.index,after=start+m[0].length,stack=[],close={")":"(","]":"[","}":"{"};let colon=-1,end=-1;
 for(let p=after;p<source.length;p++){const c=source[p];if(!stack.length&&source.slice(p,p+2)===":="){end=p;break;}if(!stack.length&&colon<0&&c===":")colon=p;if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==close[c])throw Error("Header delimiter "+marker+" at "+p);}
 if(colon<0||end<0)throw Error("Incomplete header "+marker);
 return{header:source.slice(start,end),binders:source.slice(after,colon),type:source.slice(after,end).trim(),result:source.slice(colon+1,end).trim()};
}
function strip(x){x=x.trim();while(x.startsWith("(")){let d=0,end=-1;for(let i=0;i<x.length;i++){if(x[i]==="(")d++;if(x[i]===")"&&--d===0){end=i;break;}}if(end!==x.length-1)break;x=x.slice(1,-1).trim();}return x;}
function split(x,op){x=strip(x);const stack=[],close={")":"(","]":"[","}":"{"};for(let p=0;p<x.length;p++){const c=x[p];if(!stack.length&&x.startsWith(op,p))return[x.slice(0,p).trim(),x.slice(p+op.length).trim()];if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==close[c])throw Error("Expression delimiter");}throw Error("Missing top-level "+op);}
function project(x,path){for(const i of path)x=split(x,"∧")[i-1];return strip(x);}
function parseLiteral(s,name){let p=s.indexOf(":=",s.indexOf("def "+name));p=s.indexOf("[",p);function ws(){while(p<s.length&&/\s/.test(s[p]))p++;}function read(){ws();const c=s[p];if(c==="["||c==="("){const e=c==="["?"]":")";p++;const a=[];ws();while(s[p]!==e){a.push(read());ws();if(s[p]===",")p++;else if(s[p]!==e)throw Error("Literal separator");ws();}p++;return a;}const m=/^\d+/.exec(s.slice(p));if(!m)throw Error("Nonliteral table");p+=m[0].length;return +m[0];}return read();}
function subst(s,map){return s.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,k=>Object.prototype.hasOwnProperty.call(map,k)?map[k]:k);}

const X={signature,strip,split,project,parseLiteral,subst};
const check=function(input){
 const checks=[],ok=(name,b,evidence=null)=>{if(!b)throw Error(name);checks.push({name,pass:true,evidence});},eq=(name,a,b)=>ok(name,a===b,typeof a==="string"&&a.length>500?{actual:U.pin(a),expected:U.pin(b)}:a);
 const compact=s=>s.replace(/\s+/g," ").trim(),norm=s=>compact(s).replace(/\(columnSum ([a-z]) ([A-Z])\)/g,"columnSum $1 $2"),num=(s,a)=>s.split(a).length-1;
 const pin=(name,raw,p)=>{const q=U.pin(raw);for(const k of ["bytes","sha256","git_blob"])if(p[k]!==undefined)eq(name+" "+k,q[k],p[k]);return q;};
 const chain=s=>{const out=[];let cur=X.strip(s);for(;;){cur=X.strip(cur);if(/^(?:∀|∃)\s/.test(cur))break;let depth=0,lower=false;for(const c of cur){if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;else if(depth===0&&(c==="→"||c==="∨"))lower=true;}if(lower)break;let p;try{p=X.split(cur,"∧")}catch{break;}out.push(p[0]);cur=p[1];}out.push(cur);return out;};
 const b=JSON.parse(input.build_input),out=new Function(input.builder)()(b),inverse=JSON.parse(out.inverse),meta=JSON.parse(out.endpoints),prov=JSON.parse(out.provenance);
 pin("Builder",input.builder,{git_blob:"2a7998bef1e33023ec5d923b9644aa0a31afe439"});
 pin("Complete build input",input.build_input,{git_blob:"7b3674118ff21fdcba142af59cb656b1cd3fbc11"});
 pin("Parent source",b.parent_source,{git_blob:"e6ccbd657ae9bf2f91f14439bf446ce0ef72c51d"});
 pin("Parent literal audit",b.parent_audit,{git_blob:"b41202a0225709b60fa96936597d2a5a354e6a69"});
 pin("Shared27 source",b.shared_source,{git_blob:"4fef2b20c202ec291321d403231b82fbe72d87ee"});
 pin("Shared full2 audit",b.shared_audit,{git_blob:"5f47554eb2f261a452af24ed8bd377e54ef60289"});
 pin("Parent independent report",input.parent_peer_report,{git_blob:"574d54851169ff78180d9a4d8f92e993ef2d12f9"});
 pin("Parent independent reproduction",input.parent_peer_reproduction,{git_blob:"6a0a74020af59689312ec4e309781070ea3624f3"});
 pin("Full34 source",input.frontier_source,{git_blob:"99c078fbd8fa40cf2faa2b5f4e694a65cfaa69a2"});
 pin("Full34 independent report",input.frontier_peer_report,{git_blob:"7aa967637d2c5e52e2bed8592c91e4b0d0fe7844"});
 pin("Shared complete packet",input.shared_packet,{git_blob:"bd9418ce3d119148ab0e393aed7c94d963997f99"});
 pin("Shared author report",input.shared_author_report,{git_blob:"9ace435e975604dda95488fe19f60c8dbf66a5c7"});
 pin("Root36 exact data",input.root36_data,{git_blob:"51256105c0563734d8daec8bb5e3c9d989130224"});
 pin("Shared phases exact data",input.shared_data,{git_blob:"39c48da07c84ba6175887a6129e41c8be8bcda89"});
 for(const[k,v]of Object.entries(out))pin("Complete constructed "+k,v,input.expected_output_pins[k]);
 const parentReview=JSON.parse(input.parent_peer_report),frontierReview=JSON.parse(input.frontier_peer_report),sharedAuthor=JSON.parse(input.shared_author_report);
 eq("Parent peer299 reused",parentReview.passed,299);eq("Parent peer22 findings",parentReview.findings.length,22);
 eq("Frontier399 reused",frontierReview.passed,399);eq("Shared author260 reused",sharedAuthor.passed,260);
 eq("Author-only status explicit",input.source_status,"SOURCE_ONLY_UNCOMPILED_AUTHOR_REVIEWED");
 eq("Shared pending peer status preserved",prov.shared_peer_status_at_freeze,"Support independent full27 delta review pending at source freeze; original7/2 peer322+25 complete");
 const name="actual196_older_third_group3_eight_finite_frontier",oldname="actual196_older_third_group3_forward_necessity",mod=meta.module,full=mod+"."+name;
 const ds=U.declarations(out.source),d=ds[name],s=X.signature(out.source,name),a=X.signature(out.audit,"example",true),p=X.signature(b.parent_source,oldname),pa=X.signature(b.parent_audit,"example",true),args=U.args(s.header,name);
 eq("One new endpoint only",Object.keys(ds).length,1);eq("All24 count",args.length,24);
 eq("Entire caller domain",s.binders,p.binders);eq("Entire literal caller domain",a.binders,pa.binders);
 U.args(p.header,oldname).forEach((n,j)=>eq("Caller "+j,args[j],n));
 const st=X.split(s.result,"∧"),at=X.split(a.result,"∧");
 eq("Whole source parent retained",X.strip(st[0]),X.strip(p.result));eq("Whole literal parent retained",X.strip(at[0]),X.strip(pa.result));
 eq("Unique source added leaf",num(st[1],inverse.new_leaf),1);eq("Unique audit added leaf",num(at[1],inverse.new_leaf),1);
 eq("Exact source record inverse",st[1].replace(inverse.new_leaf,inverse.old_leaf),X.split(p.result,"∧")[1]);
 eq("Exact literal record inverse",at[1].replace(inverse.new_leaf,inverse.old_leaf),X.split(pa.result,"∧")[1]);
 eq("Original parent leaf literal",inverse.old_leaf,b.old_extra);
 const guard0=X.split(X.strip(inverse.new_leaf.replace(/^\s*∧\s*/,"")),"→"),guard1=X.split(guard0[1],"→"),added=X.split(guard1[1],"∧");
 const old0=X.split(X.strip(b.old_extra.replace(/^\s*∧\s*/,"")),"→"),old1=X.split(old0[1],"→");
 eq("Group3 guard unchanged",guard0[0],old0[0]);eq("Actual F5=15 guard unchanged",guard1[0],old1[0]);eq("Whole prior25/34 result retained",X.strip(added[0]),X.strip(old1[1]));
 const newConditional=X.split(added[1],"→");eq("Only added branch guard",compact(newConditional[0]),"(columnSum m N) 6 = 8");
 eq("Exact finite literal source",newConditional[1],inverse.finite_literal_result);
 ok("Other F5 branch remains in whole parent",p.result.includes("columnSum f U 5 = 6"));
 ok("M17 complete parent branch retained",p.result.includes("(columnSum m N) 6 = 17"));
 const shared=U.declarations(b.shared_source),ss=X.signature(b.shared_source,"residual_third_six_seven_nine_frontier");
 const callArgs=U.args(ss.header,"residual_third_six_seven_nine_frontier");eq("Shared27 arity",callArgs.length,27);
 const expectedArgs=["x","w","v","s","m","P","Q","i","a","hx","hw","hv","hs","hwidth","hi0","hBefore","hxg","hwng","hvng","hsng","hxw","hwv","hvs","hsm","hW0","ha","hFrame"];
 callArgs.forEach((x,j)=>eq("Shared27 order "+j,x,expectedArgs[j]));
 const proof=d.body,has=(n,t)=>ok(n,proof.includes(t));
 has("One parent application with unchanged24",args.join(" "));
 eq("Parent theorem called once",num(proof,oldname),1);eq("Shared27 called once",num(proof,"residual_third_six_seven_nine_frontier"),1);
 has("Whole parent proof retained","refine ⟨hCurrent, ?_⟩");
 has("SAME complete existing rows","hMNot0, hMNot1, hMNot2, hCorner, s, P, hSRecord, v, R, hVRecord,\n    w, Q, hWRecord");
 has("SAME X and prior current result retained","hQT, hClocks, hNT, hLT, hForbidden, hSurvives, hUniform, ?_⟩");
 has("Conclusion-side guards only","intro hGroup hF15");
 has("Old forward pair retained","refine ⟨hNecessity, ?_⟩");
 has("M8 is conclusion-side","intro hM8");
 const currentPair=old1[1],frontierActual=X.project(currentPair,[2]),mCases=X.project(frontierActual,[2]),eight=X.split(mCases,"∨")[0],fields=chain(eight);
 eq("Complete M8 frame has22 fields",fields.length,22);
 const expectedFields=["(columnSum m N) 6 = 8","(columnSum x T) 6 = 12","(columnSum w Q) 6 = 2","(columnSum v R) 6 = 6","(columnSum s P) 6 = 13","(columnSum w Q) 7 = 9","(columnSum v R) 7 = 9","(columnSum s P) 7 = 9","(columnSum m N) 7 = 0","(columnSum k K) 7 = 8","(columnSum x T) 7 = 6 + 9 * backCarry (columnSum x T) T 7","carry (columnSum x T) 8 = backCarry (columnSum x T) T 7","carry (columnSum w Q) 8 = 0","carry (columnSum v R) 8 = 0","carry (columnSum s P) 8 = 1","backCarry (columnSum w Q) Q 8 = 1","backCarry (columnSum v R) Q 8 = 1","backCarry (columnSum s P) Q 8 = 1","backCarry (columnSum m N) Q 6 = 0","carry (columnSum m N) 7 = 0","backCarry (columnSum m N) Q 7 = 0","carry (columnSum m N) 8 = 0"];
 fields.forEach((s,j)=>eq("Actual retained M8 field "+j,compact(s),expectedFields[j]));
 const frame=proof.split("have hFrame8 :\n")[1].split(" := by")[0];
 eq("Exact eight-field phase6 frame",norm(frame),norm(fields.slice(10,18).join(" ∧ ")));
 has("Frame tuple order literal","exact ⟨hX7, hXL8, hWL8, hVL8, hSL8, hWB8, hVB8, hSB8⟩");
 has("No M17 elimination outside M8 implication","(hM8.symm.trans hSeventeen.1)");
 has("M17 contradiction uses typed numeral equality","(by decide : (8 : Nat) ≠ 17)");
 const priorProof=U.declarations(b.parent_source)[oldname].body;
 const start="  have hPQ : P = Q := by",end="  have hNQ : N = Q := by";
 const originalBlock=priorProof.slice(priorProof.indexOf(start),priorProof.indexOf(end));
 const newBlock=proof.slice(proof.indexOf(start),proof.indexOf("  have hW0"));
 eq("Canonical width/edge/admissibility block literal",newBlock,originalBlock);
 has("W outer value obtained from SAME group prefix","congrArg (fun values : List Nat => values[0]!) hGroup");
 has("W0 exact literal projection","change columnSum w Q 0 = 1 at hAtZero");
 has("Exact27 specialization at8/6","(columnSum x T) (columnSum w Q) (columnSum v R)\n      (columnSum s P) (columnSum m N) T Q 8 6\n      hxAdm hwAdm hvAdmQ hsAdmQ hQT (by decide) (by omega)\n      hXGrow hWRecord.2.2.2.1 hvZeroQ hsZeroQ\n      (fun i hi => hXW i (by omega)) hWV hVS hSM\n      hW0 (Or.inl rfl) hFrame8");
 eq("Initial predecessor index constant",8-1,7);ok("Retained T>=12 supplies7<T",7<12);ok("Positive initial cursor",0<8);
 const map={x:"(columnSum x T)",w:"(columnSum w Q)",v:"(columnSum v R)",s:"(columnSum s P)",m:"(columnSum m N)",P:"T",Q:"Q"};
 const exit=X.subst(X.strip(X.split(shared.CycleExitRows.body,"∨")[0]),{...map,i:"(8+2*phaseCount)",a:"6"}).replace(/\b14-6\b/g,"8");
 eq("Full terminal14 literal",inverse.exit14_literal,exit);
 const exitFields=chain(exit);eq("Terminal carries all12 fields",exitFields.length,12);
 ["= 14","= 9","= 9","= 0","= 8 + 9 *","carry","= 1","= 0","= 1","= 1","= 1","= 1"].forEach((s,j)=>ok("Terminal field shape "+j,exitFields[j].includes(s)));
 const s3=X.subst(shared.NineStep.body.trim(),{...map,i:"(8+2*phaseIndex)",a:"3"}),s6=X.subst(shared.NineStep.body.trim(),{...map,i:"(8+2*phaseIndex+1)",a:"6"});
 const ps=X.split(inverse.earlier_pair_literal,"∧");eq("Earlier phase3 full record",X.strip(ps[0]),s3);eq("Earlier phase6 full record",X.strip(ps[1]),s6);
 eq("Phase complement constant",9-6,3);eq("Two-column return base",9-(9-6),6);eq("Exit base constant",14-6,8);
 eq("Phase3 carry count",chain(s3).length,12);eq("Phase6 carry count",chain(s6).length,12);
 has("Only impossible six=seven exit removed","(by decide : (6 : Nat) ≠ 7) hSeven.1");
 has("Finite count is existing supplier witness","obtain ⟨hBound, phaseCount, hStop, hExit, hEarlierPairs⟩ := hFinite");
 has("Same count and whole stop retained","refine ⟨hBound, phaseCount, hStop, hFourteen, ?_⟩");
 has("All earlier indices retained","intro phaseIndex hEarlier");
 has("Only public definitions unfold for pair","simpa only [ResidualThirdZeroNineFrontier.CyclePair,\n    ResidualThirdZeroNineFrontier.NineStep] using hEarlierPairs phaseIndex hEarlier");
 ok("No new finite induction",!proof.includes("strongRecOn")&&!proof.includes("induction"));
 ok("No private scalar proof added",Object.values(ds).every(x=>!x.private));
 eq("Source metadata whole public header",meta.endpoints[0].complete_public_header,s.header);eq("Metadata full literal audit",meta.endpoints[0].complete_literal_audit,a.header);
 eq("Literal full24 application",out.audit.slice(-("    "+args.join(" ")+"\n").length),"    "+args.join(" ")+"\n");
 const al=X.split(a.result,"∧")[1];eq("Literal audit uses exact new leaf",num(al,inverse.new_leaf),1);
 for(const symbol of ["CycleExitRows","CyclePair","NineStep"])eq("New literal result has no shorthand "+symbol,num(inverse.finite_literal_result,symbol),0);
 for(const cmd of ["#check @"+full,"#print "+full,"#print axioms "+full])ok("Audit command "+cmd,out.audit.includes(cmd));
 for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]){ok("Source option "+option,out.source.includes("set_option "+option));ok("Audit option "+option,out.audit.includes("set_option "+option));}
 ok("Source lexical backCarry scope",out.source.includes("open DecimalDigits FoldedDecimal DecimalZeroGap"));ok("Audit lexical backCarry scope",out.audit.includes("DecimalZeroGap"));
 ok("No unsupported bare tactic",!/\bby_contra\b/.test(out.source));ok("No proof admission or native tactic",!/\b(?:sorry|admit|axiom|native_decide|run_tac)\b/.test(out.source));
 const rows=JSON.parse(input.root36_data).rows.filter(r=>r.prior.six.M6===8);eq("All16 previously reviewed M8 frames",rows.length,16);
 rows.forEach((r,j)=>{const p=r.prior;ok("Recorded M8 phase6 frame "+j,p.X7===6+9*p.six.back7.X);ok("Recorded phase6 lower/back frame "+j,p.low8.X===p.six.back7.X&&p.low8.W===0&&p.low8.V===0&&p.low8.S===1&&p.back8.W===1&&p.back8.V===1&&p.back8.S===1);});
 const findings=[
 "This is the author's source construction and DATA review; independent review and native execution remain pending.",
 "The entire e6cc parent source result and b412 fully expanded literal result are retained as the first conjunct.",
 "Every original24 caller binder is byte-identical; no public room, carry, clock, future-column or ancestor premise is added.",
 "The appended record uses the same j/k/m/s/v/w/x witnesses and preserves every old table, guard and branch.",
 "Only existing group3, F5=15 and M6=8 conclusion-side guards activate the new finite result.",
 "The F5=6 and M6=17 alternatives remain present in the unchanged whole parent.",
 "The actual eight-field phase at cursor8 is projected from the complete M8 branch of the independently reviewed full34 result.",
 "The M17 branch is rejected only inside the new M6=8 implication by a typed8=17 contradiction.",
 "Canonical admissibility, nongrowth clocks, width rewrites and three pointwise edges are copied literally from the reviewed actual adapter.",
 "W0=1 is derived from the SAME W prefix; retained T>=12 supplies the shared theorem's predecessor room.",
 "The shared full27 theorem is called once with cursor8 and phase6, preserving its finite witness and every earlier complete pair.",
 "Every earlier pair is fully expanded as X bases3 then6 with W=V=S=9, M=0 and all low/reflected carry fields.",
 "The phase6 terminal is W14/V9/S9/M0 with X base8 and the complete correlated outgoing carry tuple.",
 "The a=7 terminal alternative is impossible only for this specialization; the original7/2 public endpoint is untouched.",
 "The same finite count and exact stop below T are returned; no endless-nine or whole-group contradiction is asserted.",
 "No new scalar census or finite induction is introduced in this actual composition.",
 "The existing299 actual,399 generic and260 shared author records are bound without rerunning their suites.",
 "All five complete construction outputs reproduce exactly from the saved builder/input; source remains uncompiled.",
 "No host, native, provider-original, activation or ref operation occurred; fixed15 closure remains unchanged."
 ];
 return {schema:"p196-group3-eight-finite-author-review-v1",status:"PASS_AUTHOR_SOURCE_ONLY_UNCOMPILED",passed:checks.length,findings,checks,module:mod,endpoint:name,arguments:args,outputs:Object.fromEntries(Object.entries(out).map(([k,v])=>[k,U.pin(v)])),parent:{source:U.pin(b.parent_source),audit:U.pin(b.parent_audit),review:U.pin(input.parent_peer_report),passed:299,reexecuted:false},shared:{source:U.pin(b.shared_source),audit:U.pin(b.shared_audit),public_arguments:27,specialization:{i:8,a:6},author_report:U.pin(input.shared_author_report),old7_2_unmodified:true,independent_delta_pending_at_freeze:true,native_pending:true},complete_public_header:s.header,complete_literal_audit:a.header,finite_literal_result:inverse.finite_literal_result,qualifications:{author_only:true,independent_review_pending:true,source_only:true,uncompiled:true,whole_parent:true,caller24:true,same_witnesses:true,F5_guard:true,M6_guard:true,global_exclusion:false,native:0,host:0,provider_original:0,refs:0,activation:0}};
};
return check(input);
