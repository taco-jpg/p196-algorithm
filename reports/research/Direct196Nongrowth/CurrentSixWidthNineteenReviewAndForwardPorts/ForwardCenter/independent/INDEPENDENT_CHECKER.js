const H=(()=>{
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

function textPin(s){const a=utf8(s);return {bytes:a.length,sha256:sha256(a),git_blob:gitBlob(a)};}
;return {textPin,b64decode,sha256,gitBlob};})();
const U=(()=>{function p196TwelveTools(H) {
  const json = x => JSON.stringify(x, null, 2) + "\n";
  const esc = x => x.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  const count = (s,x) => s.split(x).length-1;
  function one(s,oldText,newText,label) {
    if (count(s,oldText)!==1) throw Error(label+": expected one occurrence");
    return s.replace(oldText,newText);
  }
  function balanced(s) {
    const stack=[], close={")":"(","]":"[","}":"{"};
    for (let i=0;i<s.length;i++) {
      const c=s[i];
      if ("([{".includes(c)) stack.push(c);
      else if (")]}".includes(c)) {
        if(stack.pop()!==close[c]) throw Error("unbalanced delimiters at "+i);
      }
    }
    if(stack.length) throw Error("unclosed delimiters");
    return true;
  }
  function signature(s, name, kind="theorem") {
    const re = kind==="example" ? /^example\b/gm : new RegExp("^(?:private )?"+kind+" "+esc(name)+"\\b","gm");
    const m=re.exec(s); if(!m) throw Error("declaration absent "+name);
    const start=m.index, after=start+m[0].length;
    const stack=[], close={")":"(","]":"[","}":"{"};
    let colon=-1, end=-1;
    for(let i=after;i<s.length;i++) {
      const c=s[i];
      if(!stack.length && colon<0 && c===":" && s[i+1]!=="=") colon=i;
      if(!stack.length && s.slice(i,i+5)===":= by") { end=i; break; }
      if("([{".includes(c)) stack.push(c);
      else if(")]}".includes(c)) {
        if(stack.pop()!==close[c]) throw Error("header mismatch "+name+" at "+i);
      }
    }
    if(colon<0||end<0) throw Error("header boundary "+name);
    const binderText=s.slice(after,colon), names=[], groups=[];
    for(let i=0;i<binderText.length;) {
      if(/\s/.test(binderText[i])) {i++;continue;}
      if(!"([{".includes(binderText[i])) throw Error("unexpected binder token "+name);
      const b=i, st=[binderText[i++]];
      while(st.length && i<binderText.length) {
        const c=binderText[i++];
        if("([{".includes(c)) st.push(c);
        else if(")]}".includes(c) && st.pop()!==close[c]) throw Error("binder mismatch");
      }
      const g=binderText.slice(b,i), j=g.indexOf(":");
      if(j<0) throw Error("untyped binder "+g);
      const ns=g.slice(1,j).trim().split(/\s+/);
      names.push(...ns);groups.push(g);
    }
    return {start,after,colon,end,header:s.slice(start,end),binderText,groups,names,
      source_type:s.slice(after,end).trim(),returnType:s.slice(colon+1,end).trim()};
  }
  function decl(s,name) {
    const re=new RegExp("^(?:private )?(?:theorem|def) "+esc(name)+"\\b","gm");
    const m=re.exec(s);if(!m) throw Error("missing helper "+name);
    const n=/^(?:(?:private )?(?:theorem|def)\b|#print\b|end\b)/gm;
    n.lastIndex=m.index+m[0].length;
    const next=n.exec(s),end=next?next.index:s.length;
    return s.slice(m.index,end).trimEnd()+"\n";
  }
  function replaceNames(s,map) {
    return s.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,x=>Object.prototype.hasOwnProperty.call(map,x)?map[x]:x);
  }
  function exactPin(text,pin,label) {
    const a=H.textPin(text);
    for(const k of ["bytes","sha256","git_blob"]) if(pin[k]!==undefined&&a[k]!==pin[k]) throw Error(label+" "+k);
    return a;
  }
  return {json,esc,count,one,balanced,signature,decl,replaceNames,exactPin};
}
;return p196TwelveTools;})()(H);




return function reviewForwardPair(R) {
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim();
 function check(name,ok,evidence){if(!ok)throw Error(name);checks.push({name,passed:true,...(evidence===undefined?{}:{evidence})});}
 function pin(name,raw,p){check(name,eq(H.textPin(raw),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}),p);}
 function split(s){let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;if(")]}".includes(s[i]))d--;if(!d&&s[i]==="∧")return[s.slice(0,i).trim(),s.slice(i+1).trim()];}throw Error("No top conjunction");}
 function examples(s){return[...s.matchAll(/^example\b/gm)].map(m=>U.signature(s.slice(m.index),"audit","example"));}
 function spans(s){const ds=[...s.matchAll(/^(?:(?:private|protected|noncomputable)\s+)?(?:def|theorem|lemma|abbrev)\s+([A-Za-z0-9_']+)/gm)].map(m=>({name:m[1],at:m.index})),o={};for(let i=0;i<ds.length;i++){let e=ds[i+1]?.at??s.indexOf("#print axioms",ds[i].at);if(e<0)e=s.length;o[ds[i].name]=s.slice(ds[i].at,e).trimEnd()+"\n";}return o;}
 pin("Whole exact author packet",R.packet_raw,R.packet_pin);
 pin("Prior NG875 review",R.parent_review_raw,R.parent_review_pin);
 pin("Prior W1048 review",R.w_review_raw,R.w_review_pin);
 check("Expected previous independent identities",R.parent_review_pin.git_blob==="664a43e1a66b535c231cec1616c0c30c463ef184"&&R.w_review_pin.git_blob==="74199c546cb46c3687af8b695b0c0b6c42dd054f");
 const P=JSON.parse(R.packet_raw),F={};
 for(const[path,v]of Object.entries(P.files)){F[path]=typeof v==="string"?v:v.content??v.text;pin("Packet member "+path,F[path],P.file_pins[path]);}
 check("All19 genuine immutable packet members retained",Object.keys(F).length===19&&P.native===0&&P.modules.length===2);
 const A=JSON.parse(F["COMPLETE_INPUTS.json"]),C=A.contexts;
 for(const[k,v]of Object.entries(C))pin("Exact raw context "+k,v,A.context_pins[k]);
 const s=F["generic/OlderThirdWidthEighteenForwardCenter.lean.txt"],a=F["generic/ImportedAudit.lean.txt"],as=F["actual/ActualElevenOlderThirdWidthFourteenForward.lean.txt"],aa=F["actual/ImportedAudit.lean.txt"];
 const beforeS=F["history/GenericBeforeScope.lean.txt"],beforeA=F["history/AuditBeforeScope.lean.txt"],beforeAS=F["history/ActualBeforeOrbitNamespace.lean.txt"];
 const moduleG="P196.Direct196Nongrowth.OlderThirdWidthEighteenForwardCenter",moduleA="P196.Direct196Nongrowth.ActualElevenOlderThirdWidthFourteenForward";
 check("Generic source sole scope delta",U.one(s,"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization","open DecimalDigits FoldedDecimal DecimalZeroGap","scope inverse")===beforeS&&H.textPin(s).bytes-H.textPin(beforeS).bytes===27);
 check("Generic audit sole scope delta",U.one(a,"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization","open DecimalDigits FoldedDecimal DecimalZeroGap","audit scope inverse")===beforeA&&H.textPin(a).bytes-H.textPin(beforeA).bytes===27);
 check("Actual proof sole namespace delta",U.one(as,"LychrelCertificates.orbit_add","Lychrel196.orbit_add","actual inverse")===beforeAS&&H.textPin(as).bytes-H.textPin(beforeAS).bytes===9);
 check("Actual literal audit unchanged",H.textPin(aa).git_blob==="080b644eca12ce694772e24b8b10ce40ff045ffc");
 const f=C.foundation,ip=f.indexOf("def iterPairs ");
 check("Exact active namespace at iterPairs",ip>=0&&f.lastIndexOf("namespace OverflowCarryNormalization",ip)>f.lastIndexOf("end OverflowCarryNormalization",ip));
 check("Foundation no iterPairs export alias",!f.split("\n").some(l=>/^export/.test(l)&&l.includes("iterPairs")));
 const op=f.indexOf("theorem orbit_add ");
 check("Exact orbit_add namespace",op>=0&&f.lastIndexOf("namespace LychrelCertificates",op)>f.lastIndexOf("end LychrelCertificates",op));
 for(const[tag,src,imports]of [["generic",s,["P196.Foundations.LychrelDigitSums"]],["actual",as,["P196.Direct196Nongrowth.ActualElevenOlderThirdFourNongrowingHistory",moduleG]]]){
  check(tag+" exact imports",eq([...src.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),imports));
  for(const o of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])check(tag+" option "+o,src.includes("set_option "+o));
  const body=src.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").replace(/^#print axioms.*$/gm,"");
  check(tag+" no unchecked proof or execution directive",!/\b(sorry|admit|native_decide|unsafe|axiom)\b|#eval|run_cmd|IO\.Process/.test(body));
 }
 const genericNames=["physical_normalized_fourteen_center","physical_fourteen_center_forward"],gEx=examples(a),endpoints=[];
 check("Exactly two generic public endpoints",eq([...s.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),genericNames)&&gEx.length===2);
 const literal="[[10,11,8,5,6,6],[10,11,8,5,6,15],\n   [10,11,8,5,15,6],[10,11,8,5,15,15]]";
 check("Four exact input prefixes",norm(U.decl(s,"fourteenIncomingPrefixes")).includes(norm(literal)));
 for(let i=0;i<2;i++){
  const n=genericNames[i],sig=U.signature(s,n),old=U.signature(beforeS,n);
  check("Generic "+n+" full arity",sig.names.length===[4,3][i],sig.names);
  check("Generic "+n+" type unchanged",sig.source_type===old.source_type);
  check("Generic "+n+" full literal audit",norm(gEx[i].source_type)===norm(sig.source_type.replace(/\bfourteenIncomingPrefixes\b/g,literal)));
  check("Generic "+n+" audit application",a.includes("exact "+moduleG+"."+n+" "+sig.names.join(" ")));
  check("Generic "+n+" axiom query",U.count(a,"#print axioms "+moduleG+"."+n)===1);
  endpoints.push({module:moduleG,name:n,argument_count:sig.names.length,arguments:sig.names,source_type:sig.source_type,literal_audit_type:gEx[i].source_type});
 }
 const gd=spans(s),ad=spans(as);check("All49 generic declarations reviewed",Object.keys(gd).length===49);
 for(const[n,p]of Object.entries(R.reviewed_generic_declarations))pin("Reviewed generic body "+n,gd[n],p);
 for(const[n,p]of Object.entries(R.reviewed_actual_declarations))pin("Reviewed actual body "+n,ad[n],p);
 for(const[n,v]of Object.entries(R.api)){check("Accepted API full header "+n,U.signature(f,n).header===v.header&&eq(U.signature(f,n).names,v.arguments));pin("Accepted API body "+n,U.decl(f,n),v.body);}
 const normalized=[];
 for(let z=0;z<=18;z++)for(let beta=0;beta<=1;beta++){const c7=Math.floor((z+beta)/10),c8=Math.floor((z+c7)/10),x=(z+c7)%10,left=(z+beta)%10+(6+9*beta+c8)%10;check("Normalized z="+z+" beta="+beta,left===6+x&&x<=9&&(x!==3||z===3||z===12),{z,beta,c7,c8,x,left});normalized.push({z,beta,c7,c8,x,left});}
 check("Finite kernel certificate ranges exactly over Fin10",norm(U.signature(s,"center_fifth_forces_three").returnType)==="∀ x : Fin 10, centerFifth x.val = 14 → x.val = 3"&&U.decl(s,"center_fifth_forces_three").includes(":= by\n  decide"));
 function head(p,b,grow){let low=0;const lows=[0];for(let i=0;i<5;i++){low=Math.floor((p[i]+low)/10);lows.push(low);}const back=[0,0,0,0,b];for(let i=3;i>=0;i--)back[i]=Math.floor((p[i+1]+back[i+1])/10);const clock=Math.floor((p[0]+back[0])/10),out=p.map((a,i)=>i===0&&grow?a%10+1:(a+lows[i])%10+(grow?(p[i-1]+back[i-1])%10:(a+back[i])%10));return{out,lows,back,clock};}
 const heads=[];
 for(let alpha=0;alpha<2;alpha++)for(let beta=0;beta<2;beta++){const p=[10,11,8,5,6+9*alpha],h=head(p,beta,true),fifth=(6+9*beta+alpha)%10+(6+9*alpha+beta)%10;check("Initial alpha="+alpha+" beta="+beta,eq(h.out,[1,3,10,13,11])&&h.lows[5]===alpha&&fifth===12&&h.clock===1,{alpha,beta,...h,fifth});heads.push({alpha,beta,...h,fifth});}
 for(const[p,b,out,lo]of [[[1,3,10,13,11],1,[2,7,1,8,4],1],[[2,7,1,8,4],0,[4,14,2,16,8],0],[[4,14,2,16,8],1,[9,8,6,12,18],0],[[9,8,6,12,18],0,[18,16,13,5,17],1]]){const h=head(p,b,false);check("Nongrowing head "+p.join(","),eq(h.out,out)&&h.clock===0&&h.lows[5]===lo,h);heads.push({p,b,...h});}
 for(const b of [0,1])for(const[p,out]of [[[18,16,13,5,17],[9,16,11,9,13]],[[9,16,11,9,13],[10,6,9,2,4]]]){const h=head(p,b,true);check("Growing head "+p.join(",")+" back="+b,eq(h.out,out)&&h.clock===1&&h.lows[5]===1,h);heads.push({p,b,...h});}
 check("E low5 is zero",head([10,6,9,2,4],0,true).lows[5]===0);

 function step(width,grow,win,low,four,n){const q={4:four};for(let i=0;i<win.length;i++)q[5+i]=win[i];for(let i=5;i<=width-6;i++)if(q[i]===undefined)q[i]=q[width-1-i];const c={5:low};for(let i=5;i<=width-6;i++)c[i+1]=Math.floor((q[i]+c[i])/10);const out=[];for(let i=5;i<5+n;i++)out.push((q[i]+c[i])%10+(grow?(q[i-1]+c[width-i])%10:(q[i]+c[width-1-i])%10));return{out,columns:q,carries:c};}
 const form={
 ng:(l,p)=>{let c6=Math.floor((p[0]+l)/10),c7=Math.floor((p[1]+c6)/10),c8=Math.floor((p[2]+c7)/10),c9=Math.floor((p[1]+c8)/10);return[(p[0]+l)%10+(p[0]+c9)%10,(p[1]+c6)%10+(p[1]+c8)%10,2*((p[2]+c7)%10)];},
 odd:(f,l,p)=>{let c6=Math.floor((p[0]+l)/10),c7=Math.floor((p[1]+c6)/10),c8=Math.floor((p[2]+c7)/10),c9=Math.floor((p[1]+c8)/10),c10=Math.floor((p[0]+c9)/10);return[(p[0]+l)%10+(f+c10)%10,(p[1]+c6)%10+(p[0]+c9)%10,(p[2]+c7)%10+(p[1]+c8)%10];},
 even:(f,l,p)=>{let c6=Math.floor((p[0]+l)/10),c7=Math.floor((p[1]+c6)/10),c8=Math.floor((p[2]+c7)/10),c9=Math.floor((p[2]+c8)/10),c10=Math.floor((p[1]+c9)/10),c11=Math.floor((p[0]+c10)/10);return[(p[0]+l)%10+(f+c11)%10,(p[1]+c6)%10+(p[0]+c10)%10,(p[2]+c7)%10+(p[1]+c9)%10,2*((p[2]+c8)%10)];},
 last:(f,l,p)=>{let c6=Math.floor((p[0]+l)/10),c7=Math.floor((p[1]+c6)/10),c8=Math.floor((p[2]+c7)/10),c9=Math.floor((p[3]+c8)/10),c10=Math.floor((p[2]+c9)/10),c11=Math.floor((p[1]+c10)/10),c12=Math.floor((p[0]+c11)/10);return[(p[0]+l)%10+(f+c12)%10];}
 };
 const chains=[],final=[13,5,6,14,7,7,9,10,11,12];
 for(let x=0;x<10;x++){const row=[x,[12,6+x,2*x]];let p=row[1];for(const[name,w,g,lo,four,n,kind]of [["J",15,false,1,11,3,"ng"],["C",15,false,0,4,3,"ng"],["B",15,false,0,8,3,"ng"],["F",15,false,1,18,3,"ng"],["A",15,true,1,17,3,"odd"],["E",16,true,1,13,4,"even"],["D5",17,true,0,4,1,"last"]]){const r=step(w,g,p,lo,four,n),translated=kind==="ng"?form[kind](lo,p):form[kind](four,lo,p);check("Local window x="+x+" stage="+name,eq(r.out,translated)&&r.out.every(v=>Number.isInteger(v)&&v>=0&&v<=18)&&Object.values(r.carries).every(v=>v===0||v===1),{width:w,growth:g,low:lo,four,input:p,output:r.out});row.push(n===1?r.out[0]:r.out);p=r.out;}
  check("Exact complete chain x="+x,eq(row,R.expected_chains[x]),row);
  check("Current fifth value x="+x,row[8]===final[x]);
  check("Actual fifth bounds x="+x,row[2][0]>=5&&row[2][0]<=6&&row[3][0]>=10&&row[3][0]<=13&&row[4][0]<=7);
  chains.push(row);
 }
 check("Only normalized center3 yields14",eq(chains.filter(x=>x[8]===14).map(x=>x[0]),[3]));
 const core=U.decl(s,"forward_center_core"),widths=[14,15,15,15,15,15,16,17,18],rows=["m","k","j","c","b","f","a","e","d"],cn=["hM1","hKZero","hJZero","hCZero","hBZero","hFOne","hAOne","hEOne"],clocks=[1,0,0,0,0,1,1,1];
 check("Original iterate0 is M",core.includes("have hIter0 : iterPairs m 14 0 = (14,m) := rfl"));
 for(let j=1;j<=8;j++){const part=core.slice(core.indexOf("have hIter"+j+" :"),j<8?core.indexOf("have hIter"+(j+1)+" :"):core.indexOf("\n  constructor"));check("Actual iterPairs step"+j,part.includes("iterPairs m 14 "+j+" = ("+widths[j]+","+rows[j]+")")&&part.includes("rw [hIter"+(j-1)+"]")&&part.includes("nextWidth "+rows[j-1]+" "+widths[j-1])&&part.includes(cn[j-1]),{from:rows[j-1],to:rows[j],width:widths[j-1],next_width:widths[j],clock:clocks[j-1]});}
 check("B outer9 nongrowth derived",core.includes("have hBZero : carry b 15 = 0 := by")&&core.includes("rw [hBHead,hBBack] at hOuter\n    exact hOuter"));
 check("A outer9 growth derived",core.includes("exact hOuter.trans (a_clock_template ⟨carry a 11,hBit⟩)"));
 check("Chronological local window chain",core.includes("rw [hEFour,hELow,hEWindow,hAWindow,hFWindow,hBWindow,hCWindow,hJWindow] at hAt"));
 check("SAME current fifth joins center classifier",core.includes("simpa only [hIter8] using hCurrent")&&core.includes("hDValue.symm.trans hD14")&&core.includes("exact hBack hX3"));
 const an="actual196_older_third_width_fourteen_forward",pn="actual196_older_third_four_nongrowing_history",sig=U.signature(as,an),parent=U.signature(C.ng_source,pn),ae=examples(aa),pe=examples(C.ng_audit);
 check("Actual sole theorem full24",eq([...as.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[an])&&sig.names.length===24);
 check("Actual full24 original binders",sig.binderText===parent.binderText);
 check("Actual full type unchanged by API correction",sig.source_type===U.signature(beforeAS,an).source_type);
 check("Actual one literal example",ae.length===1&&pe.length===1);
 check("Actual audit original binders",ae[0].binderText.trim()===pe[0].binderText.trim());
 const oldTail="N = T+1 ∧ L = T+5",newTail=oldTail+" ∧\n                  (L = 18 → columnSum m N 6 = 3 ∨ columnSum m N 6 = 12)";
 for(const[label,next,prev]of [["source",sig,parent],["audit",ae[0],pe[0]]]){const a=split(next.returnType),b=split(prev.returnType);check("Whole "+label+" parent literally retained",a[0].slice(1,-1)===prev.returnType);check("Exact "+label+" conclusion-only inverse",U.one(a[1],newTail,oldTail,label+" suffix inverse")===b[1]);}
 check("Actual complete audit application",aa.includes("exact "+moduleA+"."+an+" "+sig.names.join(" ")));
 check("Actual axiom query",U.count(aa,"#print axioms "+moduleA+"."+an)===1);
 check("L18 guard only on conclusion",!sig.binderText.includes("18")&&sig.returnType.includes("(L = 18 → columnSum m N 6 = 3 ∨ columnSum m N 6 = 12)"));
 const qt=U.decl(C.w_source,"fiveQuadruples"),quads=JSON.parse(qt.slice(qt.indexOf(":=")+2).trim().replaceAll("(","[").replaceAll(")","]")),ng=quads.filter(q=>q[0][1]===11).map(q=>q[0]);
 check("Exact fiveQuadruples guarded projection",quads.length===5&&eq(ng,[[10,11,8,5,6,6],[10,11,8,5,6,15],[10,11,8,5,15,6],[10,11,8,5,15,15]]));
 for(const q of quads)check("M1 guard preserves complete old row "+q[0].join(","),q[0][1]!==11||ng.some(n=>eq(n,q[0])));
 const proof=U.decl(as,an),cf=U.decl(as,"canonical_forward_center"),time=U.decl(as,"current_eighteen_time");
 check("Parent called once with original arguments",U.count(proof,"ActualElevenOlderThirdFourNongrowingHistory."+pn)===1&&proof.includes("t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent"));
 check("All SAME J/K/M/S/V/W witnesses returned",proof.includes("refine ⟨hA14,hE9,j,k,J,K,hRows,m,N,hM,\n    hMNot0,hMNot1,hMNot2,hCorner,s,P,hSRecord,v,R,hVRecord,\n    w,Q,hWRecord,?_⟩"));
 check("SAME X and complete history returned",proof.includes("refine ⟨x,T,hx,hT12,hXW,hPred,hSixCut,hFiveCut,hPairs,\n    hXGrow,hQT,hClocks,hNT,hLT,?_⟩"));
 check("Actual N14 derived internally",proof.includes("have hLN : L = N+4 := hM.2.2.1")&&proof.includes("have hN14 : N = 14 := by omega")&&18===14+4);
 check("Exact same-record membership projection",proof.includes("hWRecord.2.2.2.2")&&proof.includes("hProfile hM11"));
 for(const r of ["hN14 ▸ hM.1","hL18 ▸ hd","hN14 ▸ hPrefixN","hL18 ▸ hD5"])check("Exact dependent width transport "+r,proof.includes(r));
 check("Actual exact generic3 call",cf.includes("physical_fourteen_center_forward\n      M hM hPrefix"));
 check("Actual admissibility from SAME canonical M",cf.includes("NormalizationBridge.canonical_admissible (orbit 196 (t-8)) m 14 hm"));
 check("SAME eight-step canonical representation",cf.includes("iterPairs_representation (orbit 196 (t-8)) m M 14 8 hm (fun _ _ => rfl)"));
 check("Correct accepted orbit_add application",cf.includes("(LychrelCertificates.orbit_add 196 (t-8) 8).symm"));
 check("Actual current canonical uniqueness join",cf.includes("DecimalPrefixObstruction.canonical_columns_agree\n    (orbit 196 t) z d 18 18 hzCurrent hd")&&cf.includes("hRep5.symm.trans ((hSame.2 5 (by decide)).trans hCurrent)"));
 check("Width18 derives time29 and eight-step room",time.includes("DecimalWidthGrowth.numeric196_width_bounds t")&&time.includes("have hWidth : 18 = W")&&2*18-7===29&&29>=8);
 check("Actual result returned at original N",proof.includes("simpa only [hN14] using hCenter14"));
 const api=U.signature(C.canonical_api,"canonical_columns_agree");check("Canonical uniqueness exact accepted7 API",api.names.length===7&&api.returnType==="L = W ∧ ∀ i, i < L → columnSum d L i = columnSum e W i");
 endpoints.push({module:moduleA,name:an,argument_count:24,arguments:sig.names,source_type:sig.source_type,literal_audit_type:ae[0].source_type});

 for(const[path,src,aud]of [["generic/ENDPOINTS.json",s,a],["actual/ENDPOINTS.json",as,aa]]){
  const md=JSON.parse(F[path]);check(path+" exact current pins",eq(md.source,H.textPin(src))&&eq(md.audit,H.textPin(aud)));
  check(path+" exact literal imports",eq(md.literal_imports,[...src.matchAll(/^import (\S+)$/gm)].map(m=>m[1])));
  check(path+" source-only status",md.status==="SOURCE_ONLY_UNCOMPILED"&&md.native===0);
  for(const e of md.endpoints){const n=e.name.split(".").at(-1),p=U.signature(src,n);check(path+" complete "+n,eq(e.arguments,p.names)&&norm(e.domain)===norm(p.binderText)&&norm(e.result)===norm(p.returnType));}
 }
 check("Generic metadata Foundation alone",eq(Object.keys(JSON.parse(F["generic/ENDPOINTS.json"]).dependencies),["foundation"]));
 check("Actual NG native status remains pending",JSON.parse(F["actual/ENDPOINTS.json"]).dependencies.nongrowing_parent.status==="SOURCE_REVIEWED_NATIVE_NOT_CLAIMED");
 check("Author checker is DATA-only",!/\btools\.|\bfetch\(|\brequire\(|\bimport\(|\bprocess\.|while\s*\(true\)/.test(F["AUTHOR_CHECKER.js"]));
 const author=new Function(F["AUTHOR_CHECKER.js"])()(A),ar=JSON.stringify(author,null,2)+"\n";
 check("Author566+21 report replay exact",ar===F["AUTHOR_REVIEW.json"]&&author.passed===566&&author.findings_count===21);
 for(const[path,raw]of Object.entries(author.generated_files))check("Whole author output exact "+path,raw===F[path]);
 return{
 schema:"p196-independent-forward-center-pair-review-v2",status:"PASS",reviewer:"support_witness_lean",
 scope:{generic:{module:moduleG,full_endpoints:2,argument_counts:[4,3],source:H.textPin(s),audit:H.textPin(a)},actual:{module:moduleA,full_endpoints:1,argument_counts:[24],source:H.textPin(as),audit:H.textPin(aa)},source_only:true,native:0,host:0,provider_original:0,ref_changes:0,admission:false},
 packet:R.packet_pin,check_count:checks.length,findings_count:R.findings.length,checks,findings:R.findings,
 public_endpoints:endpoints,normalized_center_states:normalized,head_transitions:heads,ten_correlated_chains:chains,
 iteration:{rows,widths,clocks},previous_reviews:{nongrowing875:R.parent_review_pin,W1048:R.w_review_pin},
 namespace_corrections:{generic_source_and_audit:{bytes_each:27,old_source:H.textPin(beforeS),old_audit:H.textPin(beforeA)},actual_proof:{bytes:9,old_source:H.textPin(beforeAS)},native_failure_claimed:false},
 reviewer_history:R.reviewer_history,
 author_reproduction:{checks:566,findings:21,whole_report_exact:true,whole_generated_outputs:Object.keys(author.generated_files)},
 precise_consequence:"The retained r=6/current-six14/third H-prefix/M1=11 branch, additionally guarded by conclusion-side L=18, forces SAME M6=3 or12. The standalone forward source does not exclude L18.",
 limitations:["No Lean elaboration, native compile/replay/audit, provider-original acquisition or ref mutation by this reviewer.","The ten normalized center states are local arithmetic, not a full-word or actual196 census.","The separately reviewed backward center supplier is required for the L18 contradiction; all current predecessor native statuses remain distinct."]};
};
