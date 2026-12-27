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
const checks=[],C=(n,v,e=null)=>{if(!v)throw Error(n);checks.push({name:n,pass:true,evidence:e});},E=(n,a,b)=>C(n,a===b,typeof a==="string"&&a.length>700?{actual:U.pin(a),expected:U.pin(b)}:a),W=s=>s.replace(/\s+/g,"");
const I=JSON.parse(input.build_inputs),B=I.bodies,O=input.outputs,P=input.output_pins;
E("Builder input pin",U.pin(input.build_inputs).git_blob,"f64904cb3e1711774691d328b7142d689bffc7b5");
for(const[n,raw]of Object.entries(B))E("Exact input "+n,U.pin(raw).git_blob,I.pins[n]);
for(const[n,raw]of Object.entries(O))for(const k of ["bytes","sha256","git_blob"])E("Output "+n+" "+k,U.pin(raw)[k],P[n][k]);
const gs=O["ResidualThirdThreeTwelveColumnSeven.lean.txt"],ga=O["GenericImportedAudit.lean.txt"],cs=O["ResidualThirdThreeTwelveContinuation.lean.txt"],ca=O["ContinuationImportedAudit.lean.txt"];
const g=X.signature(gs,I.generic_endpoint),c=X.signature(cs,I.consumer_endpoint),a=X.signature(ga,"example",true),b=X.signature(ca,"example",true),p=X.signature(B.root66,"residual_third_f6_three_twelve"),pa=X.signature(B.root66audit,"example",true);
E("Generic35",U.args(g.header,I.generic_endpoint).length,35);E("Consumer66",U.args(c.header,I.consumer_endpoint).length,66);
E("Whole66 original caller",c.binders,p.binders);E("Whole66 imported caller",b.binders,pa.binders);
E("Generic full literal domain",a.binders,g.binders);E("Generic full literal result",a.result,g.result);
const cp=X.split(c.result,"∧"),cap=X.split(b.result,"∧");
E("Whole66 source parent",W(X.strip(cp[0])),W(p.result));E("Whole66 audit parent",W(X.strip(cap[0])),W(pa.result));
E("Added SAME-Q source result",W(X.strip(cp[1])),W(X.subst(g.result,{N:"Q"})));E("Added SAME-Q literal result",W(X.strip(cap[1])),W(X.subst(g.result,{N:"Q"})));
const inv=JSON.parse(O["PARENT_INVERSE.json"]),copy=JSON.parse(O["COPIED_HELPERS.json"]),endpoints=JSON.parse(O["ENDPOINTS.json"]);
E("Parent independent160",JSON.parse(B.root66review).passed,160);E("Parent independent160 source",JSON.parse(B.root66review).source.git_blob,U.pin(B.root66).git_blob);
E("Common independent333",JSON.parse(B.common_review).passed,333);E("Root common270",JSON.parse(B.common30_review).passed,270);
E("Ten literal copied helpers",copy.copies.length,10);for(const x of copy.copies){C("Literal original helper "+x.name,B.common.includes(x.body.trim()));C("Literal current helper "+x.name,gs.includes(x.body));E("Copied helper digest "+x.name,U.pin(x.body).git_blob,x.pin.git_blob);}
C("Exact two analytic helper bodies",gs.includes(I.templates.newHelpers));E("Whole generic domain template",W(g.binders),W(I.templates.genericBinders));E("Whole generic result template",W(g.result),W(I.templates.genericResult));
E("Full35 supplier arguments",inv.supplier_arguments.length,35);
C("Exact one supplier call",cs.includes("ResidualThirdThreeTwelveColumnSeven."+I.generic_endpoint+"\n    "+inv.supplier_arguments.join(" ")));
E("Single new supplier application",cs.split("ResidualThirdThreeTwelveColumnSeven."+I.generic_endpoint).length-1,1);
C("M6 guard from returned parent",cs.includes("hBBack6 hOld.2"));
C("All SAME66 parent arguments",cs.includes("ResidualThirdForwardZeroExclusion.residual_third_f6_three_twelve\n    "+U.args(p.header,"residual_third_f6_three_twelve").join(" ")));
C("Whole parent retained tuple",cs.includes("exact ⟨hOld,hStep⟩"));
C("LowM6 derived from existing M5",cs.includes("rw [hm5] at heq"));
C("No shadowed C-to-B map",!gs.includes("have hCB :="));C("Bound name distinct",gs.includes("have hCBackBounds := back_bounds"));C("C-to-B map intact",gs.includes("rw [hCB 7 h7"));
for(const q of ["K","J","C","B"])C("Column-six carry normalization "+q,gs.includes("simp only [Nat.reduceAdd] at h"+q));
for(const q of ["K","J","C","B"])C("Return carry normalization "+q,gs.includes("simp only [Nat.reduceAdd] at hR"+q));
for(const k of ["hKE","hJE","hCE","hML hMB"])C("Balance normalization "+k,gs.includes("simp only [Nat.reduceAdd] at "+k));
C("M previous-column exact balance",gs.includes("m 6 + carry m 7 = 3 + 10*backCarry m N 6"));
C("M current-column exact balance",gs.includes("k 7 + 10*carry m 8 = m 7 + 3 + backCarry m N 7"));
C("Both M6 branches remain",g.binders.includes("m 6=3 ∨ m 6=12"));
C("No F/A/E scalar generic premise",!/\([A-Za-z_]\w* : (?:f|a|e) [0-9]/.test(g.binders));
C("Free M-back8 not concluded",!g.result.includes("backCarry m N 8"));
for(const[src,audit,module,name]of [[gs,ga,I.generic_module,I.generic_endpoint],[cs,ca,I.consumer_module,I.consumer_endpoint]]){
C("Source axiom suffix "+name,src.includes("#print axioms "+name));C("Audit axiom suffix "+name,audit.includes("#print axioms "+module+"."+name));
C("No unsafe/admitted source "+name,!/\b(?:sorry|admit|axiom|native_decide|run_tac|by_contra)\b/.test(src));
for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]){C("Option source "+name+opt,src.includes("set_option "+opt));C("Option audit "+name+opt,audit.includes("set_option "+opt));}
C("Source scope "+name,src.includes("CarryHistory DecimalZeroGap"));C("Audit scope "+name,audit.includes("CarryHistory DecimalZeroGap"));
}

const bits=[0,1],digit=n=>Number.isInteger(n)&&0<=n&&n<=9;
function options(q,l,b){const out=[];if(q<0||q>18)return out;for(const lo of bits)for(const inner of bits){const d=q+l-10*lo,r=q+inner-10*b;if(digit(d)&&digit(r))out.push({lo,inner,d,r});}return out;}
const scalar=[];for(let q=0;q<=18;q++)for(const bit of bits)for(const lo of bits)for(const back of bits)for(const inner of bits)for(const out of [4,5,6,9]){
if(10*lo<=q+bit&&q+bit<=10*lo+9&&10*back<=q+inner&&q+inner<=10*back+9&&out+10*lo===q+3+back){C("New analytic scalar "+scalar.length,lo===back&&[[1,4],[2,5],[3,6],[6,9]].some(([b,k])=>q===b+9*lo&&out===k));scalar.push({q,g:bit,lo,back,inner,out});}}
E("Complete supplemental scalar cases",scalar.length,32);
for(const bit of bits){const one=options(9,bit,1-bit);E("Nine point unique lower"+bit,one.length,1);E("Nine point next lower"+bit,one[0].lo,bit);E("Nine point next back"+bit,one[0].inner,1-bit);E("Nine point result"+bit,one[0].d+one[0].r,9);}
for(const m6 of [3,12])for(const g0 of bits)for(const mb7 of bits){const lo=m6===3?0:1,mb6=lo,mb5=g0,m5=6+9*g0;C("Both-g common frame "+[m6,g0,mb7],digit(m6+g0-10*lo)&&digit(m6+mb7-10*mb6)&&m6+g0-10*lo+m5+mb6-10*mb5===9);}
const rows=[],low=[1,0,1,0],back=[0,1,0,1];
for(const m6 of [3,12]){const ml7=m6===3?0:1,mb6=ml7;for(let m7=0;m7<=18;m7++)for(const mb7 of bits)for(const mb8 of bits)for(const ml8 of bits){const out=m7+ml7-10*ml8,ref=m7+mb8-10*mb7,prev=m6+mb7-10*mb6;if(!digit(out)||!digit(ref)||!digit(prev))continue;
function forward(j,q,l,b){for(const o of options(q[j],low[j],back[j])){const next=o.d+o.r;if(j===3)rows.push({M6:m6,M7:m7,KJCBF7:q.concat(next),Mlow7:ml7,Mback6:mb6,Mlow8:ml8,Mback7:mb7,Mback8:mb8,KJCBlow8:l.concat(o.lo),KJCBback8:b.concat(o.inner)});else forward(j+1,q.concat(next),l.concat(o.lo),b.concat(o.inner));}}
forward(0,[out+prev],[],[]);}}
E("All uniform physical port states",rows.length,176);
const data=JSON.parse(B.data_report),fields=["M6","M7","KJCBF7","Mlow7","Mback6","Mlow8","Mback7","Mback8","KJCBlow8","KJCBback8"],normal=r=>JSON.stringify(Object.fromEntries(fields.map(k=>[k,r[k]])));
E("All retained upstream port projections covered",JSON.stringify(rows.map(normal).sort()),JSON.stringify(data.canonical_rows.map(normal).sort()));
function holds(expr,env){expr=X.strip(expr);for(const op of ["→","∨","∧"]){let p;try{p=X.split(expr,op);}catch{continue;}return op==="→"?(!holds(p[0],env)||holds(p[1],env)):op==="∨"?(holds(p[0],env)||holds(p[1],env)):(holds(p[0],env)&&holds(p[1],env));}
const text=expr.replace(/backCarry\s+([mkjcbf])\s+(?:\(N\+1\)|N)\s+(\d+)/g,(_,q,i)=>String(env.back[q+"_"+i])).replace(/carry\s+([mkjcbf])\s+(\d+)/g,(_,q,i)=>String(env.low[q+"_"+i])).replace(/\b([mkjcbf])\s+(\d+)/g,(_,q,i)=>String(env.q[q+"_"+i])).replace(/\s/g,"");
const m=/^(.+?)(≠|=|≤)(.+)$/.exec(text);if(!m||!/^[0-9+*()]+$/.test(m[1])||!/^[0-9+*()]+$/.test(m[3]))throw Error("Unmapped public atom "+text);
const a=new Function("return ("+m[1]+")")(),b=new Function("return ("+m[3]+")")();return m[2]==="="?a===b:m[2]==="≠"?a!==b:a<=b;}
for(let i=0;i<rows.length;i++){const r=rows[i],env={q:{m_6:r.M6,m_7:r.M7},low:{m_8:r.Mlow8},back:{m_7:r.Mback7}};[..."kjcbf"].forEach((q,j)=>{env.q[q+"_6"]=9;env.q[q+"_7"]=r.KJCBF7[j];if(j<4){env.low[q+"_7"]=low[j];env.back[q+"_7"]=back[j];env.low[q+"_8"]=r.KJCBlow8[j];env.back[q+"_8"]=r.KJCBback8[j];}});
C("Whole generic public result "+i,holds(g.result,env));C("Whole generic literal audit "+i,holds(a.result,env));}
const vals=a=>[...new Set(a)].sort((a,b)=>a-b);
for(const m6 of [3,12]){const r=rows.filter(x=>x.M6===m6);E("All M7 survivors branch"+m6,JSON.stringify(vals(r.map(x=>x.M7))),"[1,2,3,6,10,11,12,15]");E("All K7 survivors branch"+m6,JSON.stringify(vals(r.map(x=>x.KJCBF7[0]))),"[4,5,6,9]");E("M-back8 stays free branch"+m6,JSON.stringify(vals(r.map(x=>x.Mback8))),"[0,1]");}

for(let i=0;i<2;i++){const ep=endpoints.endpoints[i],sig=i?c:g;E("Metadata arity"+i,ep.arity,i?66:35);E("Metadata domain"+i,ep.domain,sig.binders);E("Metadata result"+i,ep.conclusion,sig.result);}
const findings=[
"Two new source-only endpoints: physical35 and whole-parent66; neither is natively verified.",
"The original66 caller domain is byte-exact, and both its source conclusion and fully expanded imported audit are retained in their entirety.",
"The66 consumer uses the SAME m/k/j/c/b/f witnesses and Q width; its M6 case comes only from the existing parent result.",
"The only new generic branch assumption is explicit M6=3 or12; the66 consumer adds no public premise.",
"Common30 is called directly, and its333/270 reviews are reused without arithmetic-suite execution.",
"All ten copied helper bodies are literal from eccf2927, including the existing four_six_nine_corner proof.",
"The two M6 frames yield exactly the same analytic preceding-column balance M6+lowM7=3+10*backM6.",
"The full K/J/C/B6=9 frame, lower7=1010 and reflected7=0101 is returned alongside F6=9.",
"Three actual NG balances imply K7 in4,5,6,9 through the existing corner helper.",
"The actual growing M relation gives K7+10*lowM8=M7+3+backM7.",
"The new scalar proof uses three analytic size cases; the32 finite arithmetic states are supplemental DATA and are not imported by Lean.",
"Four exact correlations retain all eight M7 values with their actual carry, and imply M7 is neither0 nor9.",
"The K7=9 arm returns J7=C7=B7=F7=9 with the complete lower8/reflected8 frame and M7=6+9*lowM8.",
"The other K7 arms remain; no endless recurrence or uniform contradiction is claimed.",
"All176 uniform physical port states satisfy every new public-result field and full literal audit; both M6 branches and free M-back8 survive.",
"The old151 upstream states project onto these same176 distinct ports; no width census or earlier graph was expanded.",
"All numeral carry indices used before omega are normalized, and the C-to-B map remains unshadowed.",
"All35/66 statement and audit bindings, applications and metadata agree exactly.",
"Two author-only construction issues are preserved: duplicated binder whitespace and a prepublication local-name collision. Neither is a native failure.",
"No host/native/provider-original/ref/controller/activation action occurred; parent and dependency admission status remains unchanged."
];
return{schema:"p196-group3-m3-m12-column7-author-review-v1",status:"PASS_AUTHOR_DATA_SOURCE_ONLY_UNCOMPILED",author:"verification_route",passed:checks.length,findings,checks,source_scope:[{module:I.generic_module,endpoint:I.generic_endpoint,arguments:35,source:U.pin(gs),audit:U.pin(ga)},{module:I.consumer_module,endpoint:I.consumer_endpoint,arguments:66,source:U.pin(cs),audit:U.pin(ca)}],complete_public_types:[g.header,c.header],complete_literal_audits:[a.header,b.header],copied_helpers:copy,parent_bindings:{root66:U.pin(B.root66),root66audit:U.pin(B.root66audit),root66review:U.pin(B.root66review),common:U.pin(B.common),common_review:U.pin(B.common_review)},new_scalar_cases:scalar,complete_uniform_physical_rows:rows,old_DATA:U.pin(B.data_report),qualification:{independent_review_pending:true,native:0,host:0,provider_original:0,activation:0,refs:0,old_certificate_reruns:0,no_global_completion:true,no_actual196_occurrence_claim:true,code_inputs_saved_before_execution:true}};
};
return check(input);
