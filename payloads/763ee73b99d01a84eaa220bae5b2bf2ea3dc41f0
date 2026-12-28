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

  function block(src,name){const m=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m").exec(src);if(!m)throw Error("Missing "+name);const tail=src.slice(m.index),next=/\n(?:private )?(?:theorem|def|abbrev|structure|namespace|end|#print)\b/.exec(tail);return tail.slice(0,next?next.index:tail.length).trimEnd();}
  function signature(src,name,example=false){
    const marker=example?"example":"theorem "+name,m=new RegExp("^"+marker+"\\b","m").exec(src);
    if(!m)throw Error("Missing "+marker);
    const start=m.index,after=start+m[0].length,stack=[],C={")":"(","]":"[","}":"{"};let colon=-1,end=-1;
    for(let p=after;p<src.length;p++){
      const c=src[p];
      if(!stack.length&&/^:=\s*by\b/.test(src.slice(p))){end=p;break;}
      if(!stack.length&&colon<0&&c===":")colon=p;
      if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==C[c])throw Error("Header delimiter "+marker);
    }
    if(colon<0||end<0)throw Error("Incomplete "+marker);
    return{header:src.slice(start,end),binders:src.slice(after,colon),result:src.slice(colon+1,end).trim(),type:src.slice(after,end).trim()};
  }
  function binders(h,name){const sig=h.slice(h.indexOf(name)+name.length),out=[];let p=0;while(p<sig.length){while(/\s/.test(sig[p]||""))p++;if(!"({[".includes(sig[p]||"\0"))break;const st=p,stack=[],C={")":"(","]":"[","}":"{"};do{const c=sig[p++];if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==C[c])throw Error("Binder delimiter");}while(stack.length);const inner=sig.slice(st+1,p-1),at=inner.indexOf(":");for(const n of inner.slice(0,at).trim().split(/\s+/))out.push({name:n,type:inner.slice(at+1).trim()});}return out;}
  function chain(s){const out=[];for(;;){let p;try{p=X.split(s,"∧");}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;out.push(X.strip(s));return out;}out.push(X.strip(p[0]));s=p[1];}}
  function words(s){let start=-1,stack=[],out=[];const C={")":"(","]":"[","}":"{"};for(let p=0;p<=s.length;p++){const c=s[p]||" ";if(start<0&&!/\s/.test(c))start=p;if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==C[c])throw Error("Call delimiter");if(/\s/.test(c)&&!stack.length&&start>=0){out.push(s.slice(start,p));start=-1;}}if(stack.length)throw Error("Unclosed call");return out;}

const H={signature,block,binders,chain,words};

function reviewGrowing22BitSplit(I){
 const checks=[],findings=[],mathChecks=[],F={};
 function ck(id,ok,evidence){if(!ok)throw Error("CHECK FAILED "+id+(evidence===undefined?"":" "+JSON.stringify(evidence)));checks.push({id,status:"PASS",...(evidence===undefined?{}:{evidence})});}
 function eq(id,a,b){ck(id,JSON.stringify(a)===JSON.stringify(b),typeof a==="string"&&a.length>700?{actual:U.pin(a),expected:U.pin(b)}:{actual:a,expected:b});}
 function norm(s){return X.strip(s).replace(/\s+/g,"");}
 for(const [k,v]of Object.entries(I.files)){for(const p of["git_blob","bytes","sha256"])eq("input."+k+"."+p,U.pin(v.raw)[p],v.pin[p]);F[k]=v.raw;}
 const s=F.source,o=F.oldSource,a=F.audit,A=JSON.parse(F.authorInput),mod="P196.Direct196Nongrowth.HighSeventeenOneTwoNineTen",pub="three_growing_two_small_nine_ten",helper="narrow_two_seven_rows";
 eq("selected.source",U.pin(s).git_blob,"8c706a0dbf7fe45cd4f5cd988b368180f791a765");
 eq("selected.old",U.pin(o).git_blob,"d88704bc6e8e3fc32bbf2d79866d7bd7d03d3c2d");
 eq("selected.audit",U.pin(a).git_blob,"e201647f6e241b722845dcd15f037f7a6628c91b");
 eq("author.old_whole",A.old_source.raw,o);eq("author.new_whole",A.source.raw,s);eq("author.audit_whole",A.audit.raw,a);
 const ins="  have hFNCases : fn=0 ∨ fn=1 := by omega\n";
 const edits=[
  ["rcases hA with hTwo | hEleven <;> omega","rcases hA with hTwo | hEleven <;> rcases hFNCases with hFnZero | hFnOne <;> omega"],
  ["rcases hA with hThree | hTwelve <;> omega","rcases hA with hThree | hTwelve <;> rcases hFNCases with hFnZero | hFnOne <;> omega"]
 ];
 eq("author.insert",A.insert,ins);eq("author.edits",A.edits,edits);
 let inverse=s;eq("delta.insert_unique",s.split(ins).length-1,1);inverse=inverse.replace(ins,"");
 for(const[x,y]of edits){eq("delta.new_unique."+x,s.split(y).length-1,1);eq("delta.old_unique."+x,o.split(x).length-1,1);inverse=inverse.replace(y,x);}
 eq("delta.whole_inverse",inverse,o);
 let forward=o,oldBlock=H.block(o,helper),newBlock=H.block(s,helper);
 const anchor=oldBlock.indexOf(" := by")+6;eq("delta.helper_assignment_found",anchor>6,true);
 const edited=oldBlock.slice(0,anchor)+"\n"+ins+oldBlock.slice(anchor+1);
 forward=forward.replace(oldBlock,edited);
 for(const[x,y]of edits)forward=forward.replace(x,y);
 eq("delta.whole_forward",forward,s);eq("delta.net_bytes",U.pin(s).bytes-U.pin(o).bytes,128);
 const names=[...o.matchAll(/^(?:private )?theorem (\w+)/gm)].map(m=>m[1]);
 eq("inventory.literal",[...s.matchAll(/^(?:private )?theorem (\w+)/gm)].map(m=>m[1]),names);
 const hs=H.signature(newBlock.replace(/^private /,""),helper),ho=H.signature(oldBlock.replace(/^private /,""),helper);
 eq("scalar.whole_header",hs.header,ho.header);eq("scalar.full22",H.binders(hs.header,helper).length,22);
 for(const n of names)if(n!==helper)eq("literal.declaration."+n,H.block(s,n),H.block(o,n));
 const ps=H.signature(s,pub),po=H.signature(o,pub),pbs=H.binders(ps.header,pub);
 eq("public.full22",pbs.length,22);eq("public.full_header",ps.header,po.header);eq("public.whole_proof",H.block(s,pub),H.block(o,pub));
 eq("import.literal",s.split("\n")[0],o.split("\n")[0]);eq("import.foundation",s.split("\n")[0],"import P196.Foundations.LychrelDigitSums");
 const pos=a.indexOf("example"),end=a.indexOf("\n#print axioms",pos),ex=a.slice(pos,end).trim(),as=H.signature(ex,"",true);
 eq("audit.all_binders",norm(as.binders),norm(ps.binders));eq("audit.whole_result",norm(as.result),norm(ps.result));
 eq("audit.complete22_application",norm(ex.slice(as.header.length)),norm(":= by exact "+mod+"."+pub+" "+pbs.map(x=>x.name).join(" ")));
 ck("audit.axioms_fully_qualified",a.includes("#print axioms "+mod+"."+pub));
 ck("source.no_escape",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(s));
 eq("source.unchanged_options",s.match(/^set_option .*$/gm),o.match(/^set_option .*$/gm));
 const peer=JSON.parse(F.parentReproduction);
 eq("reuse.pin",U.pin(F.parentReproduction).git_blob,I.reuse.reproduction);
 const sel=peer.selected||peer;eq("reuse.source",sel.source,U.pin(o));eq("reuse.audit",sel.audit,U.pin(a));
 const metrics=peer.review||peer.expected||peer;eq("reuse.checks",metrics.checks,326);eq("reuse.findings",metrics.findings,16);eq("reuse.replay",I.reuse.execution,"NOT_REPLAYED");
 const bs=H.binders(hs.header,helper);
 const vars=["f","a","e","fn","fb","fbn","an","ab"];
 const hypotheses=[
  ["_hFlo","3≤f"],["_hFhi","f≤10"],["_hFn","fn≤1"],["_hFb","fb≤1"],["_hFbn","fbn≤1"],["_hAn","an≤1"],
  ["_hFLowLo","10*fn≤f"],["_hFLowHi","f≤10*fn+9"],["_hFBackLo","10*fb≤f+fbn"],["_hFBackHi","f+fbn≤10*fb+9"],
  ["_hFMap","a+10*fn=f+2+fb"],["_hAMatched","an=ab"],["_hAMap","e+10*an=a+7+ab"],["_hE","e=9 ∨ e=10"]
 ];
 eq("scalar.names",bs.map(x=>x.name),vars.concat(hypotheses.map(x=>x[0])));
 for(let i=0;i<vars.length;i++)eq("scalar.nat."+vars[i],bs[i].type,"Nat");
 hypotheses.forEach(([n,t],i)=>eq("scalar.premise."+n,norm(bs[vars.length+i].type),norm(t)));
 const rows=[
 "f=9 ∧ a=11 ∧ e=9 ∧ fn=0 ∧ fb=0 ∧ an=1 ∧ ab=1",
 "f=9 ∧ a=12 ∧ e=10 ∧ fn=0 ∧ fb=1 ∧ an=1 ∧ ab=1",
 "f=10 ∧ a=3 ∧ e=10 ∧ fn=1 ∧ fb=1 ∧ an=0 ∧ ab=0"
 ];
 eq("scalar.three_rows",norm(hs.result),norm(rows.map(r=>"("+r+")").join(" ∨ ")));
 const expectedBody=":= by\n"+ins+
 "  rcases _hE with hNine | hTen\n"+
 "  · have hA : a=2 ∨ a=11 := by omega\n"+
 "    "+edits[0][1]+"\n"+
 "  · have hA : a=3 ∨ a=12 := by omega\n"+
 "    "+edits[1][1];
 eq("delta.complete_new_helper_body",newBlock.slice(newBlock.indexOf(":=",newBlock.indexOf("(_hE"))),expectedBody);
 const N=JSON.parse(A.failed_native_result.raw);
 eq("history.failed_result_pin",U.pin(A.failed_native_result.raw),A.failed_native_result.pin);
 eq("history.failed_source",N.source.git_blob,U.pin(o).git_blob);
 eq("history.failed_status",N.results[0].status,"FAILED");
 ck("history.two_diagnostics",N.results[0].stdout.includes(":74:38: error: omega")&&N.results[0].stdout.includes(":76:40: error: omega"));
 eq("history.native_calls_received",N.native_calls,1);
 eq("history.active_received",N.active_seconds,A.scope.active_consumed);
 eq("history.cleanup_received",N.cleanup_seconds,A.scope.cleanup_consumed);
 ck("history.no_retry_performed",I.limits.native===0&&I.limits.host===0);
function gcdInt(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){const r=a%b;a=b;b=r;}return a;}
  function floorDiv(a,b){if(b<=0n)throw Error("nonpositive divisor");return a>=0n?a/b:-((-a+b-1n)/b);}
  function addPoly(a,b){return a.map((v,i)=>v+b[i]);}
  function scalePoly(a,k){return a.map(v=>v*k);}
  function subPoly(a,b){return addPoly(a,scalePoly(b,-1n));}
  function constantPoly(vars,c){return [...vars.map(()=>0n),BigInt(c)];}
  function arith(raw,vars){
    const s=raw.replace(/\s+/g,""),tokens=s.match(/[A-Za-z_][A-Za-z0-9_]*|\d+|[()+*]/g)||[];
    if(tokens.join("")!==s)throw Error("Scalar arithmetic token "+raw);
    let at=0;
    function atom(){const t=tokens[at++];if(t==="("){const p=sum();if(tokens[at++]!==")")throw Error("arithmetic close");return p;}if(/^\d+$/.test(t||""))return constantPoly(vars,t);const j=vars.indexOf(t);if(j<0)throw Error("Unknown scalar variable "+t);const p=constantPoly(vars,0);p[j]=1n;return p;}
    function prod(){let p=atom();while(tokens[at]==="*"){at++;const q=atom(),pc=p.slice(0,-1).every(v=>v===0n),qc=q.slice(0,-1).every(v=>v===0n);if(!pc&&!qc)throw Error("Nonlinear scalar expression");p=pc?scalePoly(q,p[p.length-1]):scalePoly(p,q[q.length-1]);}return p;}
    function sum(){let p=prod();while(tokens[at]==="+"){at++;p=addPoly(p,prod());}return p;}
    const p=sum();if(at!==tokens.length)throw Error("Unused scalar tokens");return p;
  }
  function splitMaybe(s,op){try{return X.split(s,op);}catch(e){if(String(e).includes("Missing top-level"))return null;throw e;}}
  function formula(s,vars){
    s=X.strip(s);for(const op of["∨","∧"]){const p=splitMaybe(s,op);if(p)return{op,left:formula(p[0],vars),right:formula(p[1],vars)};}
    let depth=0;for(let i=0;i<s.length;i++){if(s[i]==="(")depth++;else if(s[i]===")")depth--;else if(depth===0&&["=","≤","<"].includes(s[i]))return{op:s[i],left:arith(s.slice(0,i),vars),right:arith(s.slice(i+1),vars),text:s};}
    throw Error("Unknown scalar proposition "+s);
  }
  function dnfJoin(a,b){const o=[];for(const x of a)for(const y of b)o.push([...x,...y]);return o;}
  function asDNF(p,truth){
    if(p.op==="∧"||p.op==="∨"){const and=truth?p.op==="∧":p.op==="∨";const a=asDNF(p.left,truth),b=asDNF(p.right,truth);return and?dnfJoin(a,b):[...a,...b];}
    const d=subPoly(p.right,p.left),one=constantPoly(p.left.slice(0,-1),-1);
    if(p.op==="=")return truth?[[d,scalePoly(d,-1n)]]:[[addPoly(d,one)],[addPoly(scalePoly(d,-1n),one)]];
    if(p.op==="≤")return truth?[[d]]:[[addPoly(scalePoly(d,-1n),one)]];
    if(p.op==="<")return truth?[[addPoly(d,one)]]:[[scalePoly(d,-1n)]];
    throw Error("Unknown relation");
  }
  function showPoly(p,vars){return{coefficients:Object.fromEntries(vars.map((v,i)=>[v,p[i].toString()]).filter(([,c])=>c!=="0")),constant:p[p.length-1].toString(),relation:">=0"};}
  function roundPoly(p){let g=0n;for(const c of p.slice(0,-1))g=gcdInt(g,c);return g>1n?[...p.slice(0,-1).map(c=>c/g),floorDiv(p[p.length-1],g)]:p;}
  function canonicalPolys(list){
    const m=new Map();
    for(const raw of list){
      const p=roundPoly(raw),allzero=p.slice(0,-1).every(c=>c===0n);
      if(allzero&&p[p.length-1]>=0n)continue;
      const key=p.slice(0,-1).join(","),old=m.get(key);
      if(!old||p[p.length-1]<old[old.length-1])m.set(key,p);
    }
    return [...m.entries()].sort((a,b)=>(a[0]<b[0]?-1:a[0]>b[0]?1:0)).map(x=>x[1]);
  }
  function proveInfeasible(raw,vars){
    let ps=canonicalPolys(raw),active=vars.map((_,i)=>i);const steps=[];
    for(;;){
      const contradiction=ps.find(p=>p.slice(0,-1).every(v=>v===0n)&&p[p.length-1]<0n);
      if(contradiction)return{proved:true,contradiction:showPoly(contradiction,vars),steps};
      if(active.length===0)return{proved:false,residual:ps.map(p=>showPoly(p,vars)),steps};
      const choices=active.map(i=>{
        const unary=ps.filter(p=>p.slice(0,-1).every((v,j)=>j===i||v===0n));
        const lows=unary.filter(p=>p[i]>0n).map(p=>-floorDiv(p[p.length-1],p[i]));
        const highs=unary.filter(p=>p[i]<0n).map(p=>floorDiv(p[p.length-1],-p[i]));
        const low=lows.length?lows.reduce((a,b)=>a>b?a:b):null,high=highs.length?highs.reduce((a,b)=>a<b?a:b):null;
        return{i,positive:ps.filter(p=>p[i]>0n).length,negative:ps.filter(p=>p[i]<0n).length,constant:low!==null&&high!==null&&low>=high};
      }).sort((a,b)=>Number(b.constant)-Number(a.constant)||a.i-b.i);
      const c=choices[0],pos=ps.filter(p=>p[c.i]>0n),neg=ps.filter(p=>p[c.i]<0n),zero=ps.filter(p=>p[c.i]===0n),next=zero.slice();
      for(const a of pos)for(const b of neg)next.push(addPoly(scalePoly(a,-b[c.i]),scalePoly(b,a[c.i])));
      const before=ps.length;ps=canonicalPolys(next);active=active.filter(i=>i!==c.i);
      steps.push({variable:vars[c.i],input_count:before,positive_count:pos.length,negative_count:neg.length,nonnegative_combinations:pos.length*neg.length,rounded_remaining:ps.map(p=>showPoly(p,vars))});
      if(ps.length>4000)throw Error("Independent elimination size limit");
    }
  }

  
  function abs(s){return norm(s);}
  function prove(id,positive,target,bits=[]){
    const es=[...positive,target].map(abs),vars=[...new Set(es.flatMap(s=>s.match(/[A-Za-z_][A-Za-z0-9_]*/g)||[]))].sort();
    let clauses=[[]];for(const h of positive)clauses=dnfJoin(clauses,asDNF(formula(abs(h),vars),true));clauses=dnfJoin(clauses,asDNF(formula(abs(target),vars),false));
    const actualBits=bits.map(abs);for(const b of actualBits)ck("math."+id+".binary_bound_"+b,positive.some(h=>abs(h)===b+"≤1"),{variable:b});
    let cases=[{}];for(const b of actualBits)cases=cases.flatMap(c=>[{...c,[b]:0},{...c,[b]:1}]);
    const naturals=vars.map((_,i)=>{const p=constantPoly(vars,0);p[i]=1n;return p;}),runs=[];
    for(const choice of cases)for(let ci=0;ci<clauses.length;ci++){
      const raw=[...naturals,...clauses[ci]].map(p=>{const r=p.slice();for(const[v,val]of Object.entries(choice)){const j=vars.indexOf(v);r[r.length-1]+=r[j]*BigInt(val);r[j]=0n;}return r;}),proof=proveInfeasible(raw,vars);
      ck("math."+id+"."+runs.length,proof.proved,{binary_case:choice,counterexample_clause:ci,contradiction:proof.contradiction,steps:proof.steps.length});
      runs.push({binary_case:choice,counterexample_clause:ci,initial:canonicalPolys(raw).map(p=>showPoly(p,vars)),...proof});
    }
    mathChecks.push({id,positive,target,complete_binary_partition:actualBits,variables:vars,runs});return target;
  }


 prove("new_partition_from_Nat_bit",["fn≤1"],"fn=0 ∨ fn=1");
 const premises=hypotheses.filter(([n])=>n!=="_hE").map(x=>x[1]);
 const branchCases=[
  {e:9,a:2,fn:0,row:-1},{e:9,a:2,fn:1,row:-1},
  {e:9,a:11,fn:0,row:0},{e:9,a:11,fn:1,row:-1},
  {e:10,a:3,fn:0,row:-1},{e:10,a:3,fn:1,row:2},
  {e:10,a:12,fn:0,row:1},{e:10,a:12,fn:1,row:-1}
 ];
 for(const b of branchCases)prove("explicit_leaf_e"+b.e+"_a"+b.a+"_fn"+b.fn,premises.concat(["e="+b.e,"a="+b.a,"fn="+b.fn]),b.row<0?"0=1":rows[b.row]);
 findings.push(
  {id:"scope",text:"Only the exact private fn partition and its two distribution sites are reviewed as a new delta; prior326+16 is reused without replay."},
  {id:"inverse",text:"The complete new source has an exact three-span inverse to d887 and a128-byte net addition."},
  {id:"public",text:"The complete public22 header, three correlated rows and proof are byte-identical."},
  {id:"private",text:"Every other declaration and every scalar helper header is byte-identical."},
  {id:"audit",text:"The complete imported audit is unchanged and applies all22 original arguments."},
  {id:"partition",text:"The explicit fn=0 or1 partition follows the existing Nat fn≤1 premise; no hypothesis is added."},
  {id:"branches",text:"All eight explicit new terminal branches are checked as universal integer implications: three return a preserved row and five are contradictory."},
  {id:"method",text:"Independent exact BigInt linear elimination checks the new leaves. It is not Lean elaboration or a runtime/performance guarantee."},
  {id:"history",text:"The received d887 failure at two omega sites and its exact charged times remain historical. No native retry or original acquisition occurred in this review."},
  {id:"status",text:"The selected source remains SOURCE_ONLY_UNCOMPILED pending its native owner."}
 );
 return{schema:"p196.independent.growing22-fn-bit.report.v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",scope:I.scope,source:U.pin(s),audit:U.pin(a),parent_source:U.pin(o),check_count:checks.length,finding_count:findings.length,checks,findings,full_public_type:ps.type,delta:{insert:ins,edits,net_bytes:128,whole_inverse:true},new_branches:branchCases,mathematical_certificates:mathChecks,reuse:I.reuse,source_corrections:0,reviewer_corrections:0,native_history:{received_result:A.failed_native_result.pin,failed_source:N.source,active_seconds:N.active_seconds,cleanup_seconds:N.cleanup_seconds,remaining_scope:A.scope,independent_native_custody_review:false},execution:{host:0,native:0,author_runs:0,old_suites:0,data_producers:0}};
}
