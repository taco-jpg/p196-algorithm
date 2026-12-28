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





function groups(sig){return sig.groups.map(g=>{const z=g.slice(1,-1),c=z.indexOf(":");return {names:z.slice(0,c).trim().split(/\s+/),type:z.slice(c+1).trim()};});}
function tokenize(s){const out=[],re=/\s*(≤|≥|≠|∧|∨|=|<|>|\+|\*|-|\(|\)|[A-Za-z_][A-Za-z0-9_']*|[0-9]+)/y;let p=0;while(p<s.length){if(/^\s*$/.test(s.slice(p)))break;re.lastIndex=p;const m=re.exec(s);if(!m)throw Error("expression token "+s.slice(p));out.push(m[1]);p=re.lastIndex;}return out;}
const bp={"∨":1,"∧":2,"=":3,"≤":3,"≥":3,"<":3,">":3,"≠":3,"+":4,"-":4,"*":5};
function expr(s){const t=tokenize(s);let p=0;function go(min=0){let x;if(t[p]==="("){p++;x=go();if(t[p++]!==")")throw Error("close "+s);}else{const z=t[p++];if(z===undefined)throw Error("empty "+s);x=/^[0-9]+$/.test(z)?{n:Number(z)}:{v:z};}while(p<t.length&&bp[t[p]]>=min){const op=t[p++],r=go(bp[op]+((op==="∧"||op==="∨")?0:1));x={op,l:x,r};}return x;}const r=go();if(p!==t.length)throw Error("trailing "+s);return r;}
function ev(a,v){if(a.n!==undefined)return a.n;if(a.v!==undefined){if(a.v==="False")return false;if(!(a.v in v))throw Error("variable "+a.v);return v[a.v];}const l=ev(a.l,v),r=ev(a.r,v);switch(a.op){case"+":return l+r;case"-":return Math.max(0,l-r);case"*":return l*r;case"=":return l===r;case"≤":return l<=r;case"≥":return l>=r;case"<":return l<r;case">":return l>r;case"≠":return l!==r;case"∧":return l&&r;case"∨":return l||r;default:throw Error(a.op);}}
function affine(a){if(a.n!==undefined)return {$:a.n};if(a.v!==undefined)return {[a.v]:1};if(a.op==="+")return add(affine(a.l),affine(a.r));if(a.op==="*"){if(a.l.n!==undefined)return scale(affine(a.r),a.l.n);if(a.r.n!==undefined)return scale(affine(a.l),a.r.n);}throw Error("nonaffine");}
function add(a,b){const c={...a};for(const[k,v]of Object.entries(b))c[k]=(c[k]||0)+v;return clean(c);}
function scale(a,s){return clean(Object.fromEntries(Object.entries(a).map(([k,v])=>[k,s*v])));}
function clean(a){return Object.fromEntries(Object.entries(a).filter(([,v])=>v!==0).sort(([a],[b])=>a.localeCompare(b)));}
function diff(eq){if(eq.op!=="=")throw Error("not equality");return add(affine(eq.l),scale(affine(eq.r),-1));}
function parseTerms(s,limit=Infinity){const out=[];let i=0;while(i<s.length&&out.length<limit){while(i<s.length&&/\s/.test(s[i]))i++;if(i>=s.length)break;const start=i;if("([{⟨".includes(s[i])){const st=[s[i++]];const close={")":"(","]":"[","}":"{","⟩":"⟨"};while(st.length&&i<s.length){const c=s[i++];if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)&&st.pop()!==close[c])throw Error("term delimiters");}}else{while(i<s.length&&!/\s/.test(s[i]))i++;}out.push(s.slice(start,i));}return out;}
function stripParens(s){s=s.trim();while(s[0]==="("&&s[s.length-1]===")"){let d=0,whole=true;for(let i=0;i<s.length-1;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0){whole=false;break;}}if(!whole)break;s=s.slice(1,-1).trim();}return s;}
function tree(s){s=stripParens(s);for(const[op,key]of [["∨","or"],["∧","and"]]){let d=0;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")")d--;else if(d===0&&s[i]===op)return{op:key,l:tree(s.slice(0,i)),r:tree(s.slice(i+1)),raw:s};}}return{raw:s};}

const I=typeof input==="string"?JSON.parse(input):input,checks=[],findings=[];
function ok(name,condition,detail){if(!condition)throw Error("K7 independent review: "+name);checks.push({name,status:"PASS",...(detail===undefined?{}:{detail})});}
const S=I.raws.source,A=I.raws.audit,P=I.raws.helper_parent,meta=JSON.parse(I.raws.metadata),compact=s=>s.replace(/\s/g,"");
for(const[k,raw]of Object.entries(I.raws))ok("whole input pin "+k,U.json(H.textPin(raw))===U.json(I.pins[k]));
ok("expected source identity",I.pins.source.git_blob==="1ba61e7aeee0b7da2adb101733db557225d00ad6");
ok("expected audit identity",I.pins.audit.git_blob==="4720bc02b9e62c4605068c3fd335de3834a6175b");
ok("Foundation physical module only",JSON.stringify([...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify(["P196.Foundations.LychrelDigitSums"]));
ok("accepted Foundation source identity",I.pins.foundation.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
ok("global namespace scope",S.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization")&&!/open P196\.(?:Lychrel196|DecimalDigits|FoldedDecimal|DecimalZeroGap)/.test(S+A));
ok("autoImplicit disabled",S.includes("set_option autoImplicit false")&&A.includes("set_option autoImplicit false"));
ok("no asynchronous elaboration",S.includes("set_option Elab.async false"));
ok("no admitted hole or new axiom",!/^\s*(?:axiom|constant|unsafe)\b|\bsorry\b|\badmit\b|\bnative_decide\b/m.test(S+A));
ok("no unavailable bare contradiction tactic",!/\bby_contra\b/.test(S));
ok("exact namespace",S.includes("namespace P196.Direct196Nongrowth.SevenCorridorOlderInverse"));
ok("one public theorem",JSON.stringify([...S.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]))===JSON.stringify([I.expected.name]));
const sg=U.signature(S,I.expected.name),ag=U.signature(A,"","example"),gs=groups(sg);
ok("full23 explicit names",sg.names.length===23&&JSON.stringify(sg.names)===JSON.stringify(I.expected.args));
ok("complete public binder list",JSON.stringify(gs.map(x=>[x.names.join(" "),compact(x.type)]))===JSON.stringify(I.expected.groups.map(([n,t])=>[n,compact(t)])));
ok("complete correlated public result",compact(sg.returnType)===compact(I.expected.result));
ok("metadata full23 agrees",meta.publics.length===1&&meta.publics[0].arity===23&&JSON.stringify(meta.publics[0].arguments)===JSON.stringify(sg.names)&&compact(meta.publics[0].header)===compact(sg.header)&&compact(meta.publics[0].returnType)===compact(sg.returnType));
ok("metadata source/audit exact",U.json(meta.source)===U.json(I.pins.source)&&U.json(meta.audit)===U.json(I.pins.audit));
ok("one imported example",[...A.matchAll(/^example\b/gm)].length===1);
ok("imported complete binder list",compact(ag.binderText)===compact(sg.binderText));
ok("imported complete result",compact(ag.returnType)===compact(sg.returnType));
const applied="exact P196.Direct196Nongrowth.SevenCorridorOlderInverse."+I.expected.name+" "+sg.names.join(" ");
ok("imported fully applied full23",A.includes(applied)&&!A.includes("exact @"));
ok("one source query",JSON.stringify([...S.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]))===JSON.stringify([I.expected.name]));
ok("one imported query",JSON.stringify([...A.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]))===JSON.stringify(["P196.Direct196Nongrowth.SevenCorridorOlderInverse."+I.expected.name]));
ok("imported own module only",A.startsWith("import P196.Direct196Nongrowth.SevenCorridorOlderInverse\n"));
for(const n of I.helper_names){
 ok("literal physical helper baeb "+n,U.decl(S,n)===U.decl(P,n));
 ok("literal physical helper reviewed Root36 "+n,U.decl(S,n)===U.decl(I.raws.reused_review_source,n));
}
const parentReport=JSON.parse(I.raws.reused_review_report);
ok("held parent167 review identity",I.pins.reused_review_report.git_blob==="d06bd729b445f520c52847ca69979b0025fd6e4c");
ok("parent helper review is167/18",parentReport.checks===167&&parentReport.findings===18);
ok("helper provenance is exact baeb",meta.helper_origin===I.pins.helper_parent.git_blob&&meta.helper_origin==="baebf67fd1ffeb4af679109341523654e4fd6817");
const authorInput=JSON.parse(I.raws.author_input);
ok("author source copies exact custody",authorInput.source===S&&authorInput.audit===A&&authorInput.helperParent===P);
ok("author execution explicitly one old linear run",JSON.parse(I.raws.author_execution).linear_mathematical_runs===1);
ok("old producers and linear checker not executed",I.activity.author_builder===0&&I.activity.author_checker===0&&I.activity.parent_suite===0&&I.activity.old_census===0);
function upper(a,v){
 if(a.op==="∧")return Math.min(upper(a.l,v),upper(a.r,v));
 if(a.op==="∨")return Math.max(upper(a.l,v),upper(a.r,v));
 if(a.op==="≤"&&a.l.v===v&&a.r.n!==undefined)return a.r.n;
 if(a.op==="="&&a.l.v===v&&a.r.n!==undefined)return a.r.n;
 if(a.op==="="&&a.r.v===v&&a.l.n!==undefined)return a.l.n;
 return Infinity;
}
const scalar=[];
for(const c of I.scalar_domains){
 const sig=U.signature(S,c.name),gr=groups(sig),data=gr.filter(x=>x.type==="Nat").flatMap(x=>x.names),hyp=gr.filter(x=>x.type!=="Nat"),parsed=hyp.map(x=>({name:x.names[0],type:x.type,ast:expr(x.type)})),result=expr(sig.returnType),bounds=c.bounds;
 ok(c.name+" four exact Nat variables",data.length===4&&JSON.stringify(data)===JSON.stringify(Object.keys(bounds)));
 ok(c.name+" exact return specification",compact(sig.returnType)===compact(c.result));
 for(const n of data){const h=parsed.find(h=>h.name===c.bound_justifications[n]);ok(c.name+" complete source-derived bound "+n,h!==undefined&&upper(h.ast,n)===bounds[n],{hypothesis:h?.type,bound:bounds[n]});}
 ok(c.name+" four-natural omega body",U.decl(S,c.name).trim().endsWith(":= by\n  omega"));
 let tested=0,eligible=0;const satisfying=[];
 function rec(pos,v){if(pos===data.length){tested++;if(parsed.every(p=>ev(p.ast,v))){eligible++;if(!ev(result,v))throw Error(c.name+" counterexample "+JSON.stringify(v));satisfying.push({...v});}return;}const n=data[pos];for(let x=0;x<=bounds[n];x++)rec(pos+1,{...v,[n]:x});}
 rec(0,{});
 ok(c.name+" all bounded source implications",eligible>0,{tested,satisfying:eligible});
 scalar.push({name:c.name,data,bounds,completeness:"Each variable bound is structurally extracted from a named source premise; all remaining premises and the exact source conclusion are parsed and evaluated.",hypotheses:parsed.map(x=>({name:x.name,type:x.type})),conclusion:sig.returnType,tested,satisfying});
}

const pointRows=[];
function column(x,l,b,a){if(x<0||x>18||Math.floor((x+a)/10)!==b)return null;return Math.floor((x+l)/10);}
for(let k=0;k<=18;k++)for(let kb=0;kb<=1;kb++)for(let jb=0;jb<=1;jb++)for(let cb=0;cb<=1;cb++)for(let bb=0;bb<=1;bb++){
 const kn=column(k,1,0,kb);if(kn===null)continue;
 const j=2*k+1+kb-10*kn,jn=column(j,0,1,jb);if(jn===null)continue;
 const c=2*j+jb-10*(jn+1),cn=column(c,1,1,cb);if(cn===null)continue;
 const b=2*c+1+cb-10*(cn+1),bn=column(b,1,0,bb);if(bn===null)continue;
 const f=2*b+1+bb-10*bn;
 if(!((3<=f&&f<=5)||(12<=f&&f<=14)))continue;
 pointRows.push({k,j,c,b,f,nextlow:[kn,jn,cn,bn],nextback:[kb,jb,cb,bb]});
}
const expectedRows=[
 {k:7,j:15,c:10,b:1,f:3,nextlow:[0,1,1,0],nextback:[0,0,0,0]},
 {k:7,j:15,c:10,b:1,f:4,nextlow:[0,1,1,0],nextback:[0,0,0,1]},
 {k:7,j:15,c:10,b:2,f:5,nextlow:[0,1,1,0],nextback:[0,0,1,0]},
 {k:7,j:16,c:12,b:5,f:12,nextlow:[0,1,1,0],nextback:[1,0,0,1]},
 {k:7,j:16,c:12,b:6,f:13,nextlow:[0,1,1,0],nextback:[1,0,1,0]},
 {k:7,j:16,c:12,b:6,f:14,nextlow:[0,1,1,0],nextback:[1,0,1,1]}
];
ok("independent necessary point has exact six correlated rows",U.json(pointRows)===U.json(expectedRows));
ok("both reflected K choices retained",new Set(pointRows.map(x=>x.nextback[0])).size===2);
ok("both reflected C/B choices retained",new Set(pointRows.map(x=>x.nextback[2])).size===2&&new Set(pointRows.map(x=>x.nextback[3])).size===2);
ok("all four nongrowing maps used",S.includes("rw [hKJ,hKL,hKB] at eK")&&S.includes("rw [hJC,hJL,hJB] at eJ")&&S.includes("rw [hCB,hCL,hCBk] at eC")&&S.includes("rw [hBF,hBL,hBB] at eB"));
const contracts={},ctx={},callRecords=[],projectionRecords=[];
for(const m of S.matchAll(/^private theorem (\w+)/gm))contracts[m[1]]=U.signature(S,m[1]);
for(const g of gs)for(const n of g.names)ctx[n]=g.type;
const body=S.slice(sg.end+5,S.indexOf("\n#print axioms",sg.end));
for(const[name,c]of Object.entries(contracts)){
 const re=new RegExp("\\b"+name+"\\b","g");let m;
 while((m=re.exec(body))){
  const args=parseTerms(body.slice(m.index+name.length),c.names.length);
  ok("public call "+name+" arity at"+m.index,args.length===c.names.length&&!args.some(x=>/^(have|exact|rcases|refine|end)$/.test(x)));
  callRecords.push({callee:name,position:m.index,arguments:args,expected_arguments:c.names});
  const lm=/have\s+([A-Za-z0-9_']+)\s*:=\s*$/.exec(body.slice(0,m.index));
  if(lm)ctx[lm[1]]=U.replaceNames(c.returnType,Object.fromEntries(c.names.map((n,k)=>[n,args[k]])));
 }
}
for(const m of body.matchAll(/have\s+([A-Za-z0-9_']+)\s*:(?!=)\s*([\s\S]*?)\s*:= by/g))ctx[m[1]]=m[2].trim();
function project(text){
 const m=/^([A-Za-z0-9_']+)((?:\.[12])*)$/.exec(text);if(!m||!(m[1]in ctx))throw Error("unbound proof term "+text);
 let t=tree(ctx[m[1]]);for(const z of m[2].split(".").filter(Boolean)){if(t.op!=="and")throw Error("bad conjunction projection "+text);t=z==="1"?t.l:t.r;}return t.raw;
}
for(const m of body.matchAll(/\b([A-Za-z0-9_']+)((?:\.[12])+)/g))projectionRecords.push({expression:m[0],type:project(m[0])});
ok("all forty complete conjunction projections",projectionRecords.length===40,{count:projectionRecords.length});
const expectedCalls=[
 {callee:"narrow_b_corridor_inverse",args:["(b i)","(f i)","(carry b (i+1))","(backCarry b N (i+1))","hBCol.1","hBCol.2.2.1","hBCol.2.2.2.2.1","bLo","bHi","bBack","eB'","hF"]},
 {callee:"narrow_c_corridor_inverse",args:["(c i)","(b i)","(carry c (i+1))","(backCarry c N (i+1))","hCCol.1","hCCol.2.2.1","hCCol.2.2.2.2.1","cLo","cHi","cBack","eC","bRow.2.1"]},
 {callee:"narrow_j_corridor_inverse",args:["(j i)","(c i)","(carry j (i+1))","(backCarry j N (i+1))","hJCol.1","hJCol.2.2.1","hJCol.2.2.2.2.1","jLo","jHi","jBack","eJ'","cRow.2.1"]},
 {callee:"narrow_k_corridor_inverse",args:["(k i)","(j i)","(carry k (i+1))","(backCarry k N (i+1))","hKCol.1","hKCol.2.2.1","hKCol.2.2.2.2.1","kLo","kHi","kBack","eK'","jRow.2.2.1"]}
];
function atomize(s){
 s=compact(s);
 for(const q of ["k","j","c","b","f"]){
  for(const [from,to]of [
   ["backCarry"+q+"N(i+1)","BNext_"+q],["backCarry"+q+"Ni","B_"+q],
   ["carry"+q+"(i+1)","LNext_"+q],["carry"+q+"i","L_"+q],
   ["nextColumns"+q+"Ni","Out_"+q],[q+"i","Val_"+q]
  ])s=s.split(from).join(to);
 }
 return s;
}
const frame={L_k:1,L_j:0,L_c:1,L_b:1,B_k:0,B_j:1,B_c:1,B_b:0,Out_k:"Val_j",Out_j:"Val_c",Out_c:"Val_b",Out_b:"Val_f"};
function simplify(t){
 if(t.n!==undefined)return t;
 if(t.v!==undefined){if(!(t.v in frame))return t;const v=frame[t.v];return typeof v==="number"?{n:v}:{v};}
 const l=simplify(t.l),r=simplify(t.r);
 if(l.n!==undefined&&r.n!==undefined&&["+","*","-"].includes(t.op))return{n:ev({...t,l,r},{})};
 if(t.op==="+"&&l.n===0)return r;if(t.op==="+"&&r.n===0)return l;
 if(t.op==="*"&&(l.n===0||r.n===0))return{n:0};
 if(t.op==="*"&&l.n===1)return r;if(t.op==="*"&&r.n===1)return l;
 return{op:t.op,l,r};
}
const canon=s=>U.json(simplify(expr(atomize(s))));
const typeChecks=[];
for(const c of expectedCalls){
 const hit=callRecords.filter(x=>x.callee===c.callee);
 ok("complete exact call "+c.callee,hit.length===1&&hit[0].arguments.map(compact).join("|")===c.args.map(compact).join("|"));
 const sig=contracts[c.callee],map=Object.fromEntries(sig.names.map((n,i)=>[n,c.args[i]])),g=groups(sig);
 for(const x of g.filter(x=>x.type!=="Nat"))for(const n of x.names){
  const target=U.replaceNames(x.type,map),actual=project(map[n]);
  ok(c.callee+" exact proof argument "+n,canon(target)===canon(actual));
  typeChecks.push({callee:c.callee,binder:n,argument:map[n],expected:target,actual});
 }
}
const finalMatch=/exact\s+⟨([\s\S]*?)⟩\s*$/.exec(body);
ok("final proof explicit tuple",finalMatch!==null);
const finalTerms=finalMatch[1].split(",").map(x=>x.trim()),finalFields=[];
let remaining=tree(sg.returnType);
while(remaining.op==="and"){finalFields.push(remaining.l.raw);remaining=remaining.r;}finalFields.push(remaining.raw);
ok("thirteen final fields retained",finalTerms.length===13&&finalFields.length===13);
for(let i=0;i<finalTerms.length;i++)ok("final field "+(i+1)+" exact proof type",canon(project(finalTerms[i]))===canon(finalFields[i]));
const simpaRecords=[];
for(const m of body.matchAll(/have\s+([A-Za-z0-9_']+)\s*:(?!=)\s*([\s\S]*?)\s*:= by\s*\n\s*simpa only \[([^\]]*)\] using ([A-Za-z0-9_'.]+)/g)){
 const target=m[2].trim(),actual=project(m[4]);
 ok("typed local simpa "+m[1],canon(target)===canon(actual));
 simpaRecords.push({name:m[1],target,source:m[4],source_type:actual,simplifications:m[3].split(",").map(x=>x.trim())});
}
ok("all fifteen typed simplifications present",simpaRecords.length===15,{count:simpaRecords.length});

ok("public proof has no broad omega",!/\bomega\b/.test(body));
ok("index equality boundary retained",gs.find(x=>x.names[0]==="hi").type==="i<N"&&!sg.names.some(x=>/Room|NextRoom|Positive/.test(x)));
ok("no zero-less index assumption",!sg.source_type.includes("0<i")&&!sg.source_type.includes("0 < i"));
ok("no F admissibility caller",!sg.source_type.includes("Admissible N f"));
ok("no palindrome guard caller",!sg.source_type.includes("Palindrome")&&!sg.source_type.includes("DoubleLowGuard"));
ok("no M or actual orbit hypothesis",!sg.source_type.includes("orbit196")&&!sg.names.includes("m"));
ok("only actual next reflected J fixed",sg.returnType.includes("backCarry j N (i+1)=0")&&!sg.returnType.includes("backCarry c N (i+1)=0")&&!sg.returnType.includes("backCarry b N (i+1)=0"));
ok("source and metadata remain source-only",S.includes("SOURCE_ONLY_UNCOMPILED")&&meta.status==="SOURCE_ONLY_UNCOMPILED"&&meta.native_calls===0&&meta.global_claim===false);
findings.push(
"The single full23 endpoint preserves the complete local domain and all thirteen correlated result fields.",
"The source imports the accepted Foundation module only; all four physical helper declarations are byte-identical to baeb and the independently reviewed Root36 copies.",
"The prior167/18 review is reused for literal helpers only. No parent proof, old arithmetic suite, author checker or producer is executed.",
"Four new four-natural scalar contracts are independently parsed from source and checked over complete source-bounded domains.",
"The bounds for every enumerated variable are derived from explicit source hypotheses; these local checks are not a finite-width or orbit census.",
"The independent single-column calculation yields exactly six correlated necessary rows, one for each F value3/4/5/12/13/14.",
"K=7, J=15/16, C=10/12 and B=1/2/5/6 follow in the stated backward order.",
"The outgoing lower frame is exactly0110, while next reflectedK/C/B retain the correlations encoded by the three affine relations.",
"The J reflected-after carry is forced zero; the remaining after-carry bits are not silently fixed or identified.",
"All four SAME nongrowing maps and all four admissibility witnesses are consumed at the same current index.",
"Every scalar application uses its complete argument list, and every conjunction projection and final result field is checked structurally and by its instantiated type.",
"The fifteen explicit simp bridges normalize the four physical balance equations and actual lower/reflected carry substitutions.",
"The public proof avoids a broad arithmetic tactic; each new omega proof is isolated to four Nat variables.",
"The only index hypothesis is i<N; no0<i or strict next-column room is added, and i+1=N remains within the helper's allowed carry domain.",
"No F admissibility, growing M history, palindrome guard, or actual196 occurrence is introduced.",
"The complete imported full23 example applies all arguments and retains the entire public type; source1/audit1 axiom queries are present.",
"The necessary local rows do not assert a realizable finite word or actual orbit. This review provides no Lean/native acceptance claim.",
"New artifact creation and external GET readback status are tracked separately because the shared Git GET403 limit began after all candidate/source dependencies were fully read."
);
return U.json({schema:"p196-k7-inverse-independent-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",source:I.pins.source,audit:I.pins.audit,checks:checks.length,findings:findings.length,check_results:checks,findings_detail:findings,arity:23,source_axiom_reports:1,audit_axiom_reports:1,scalar_contracts:scalar,necessary_point_rows:pointRows,call_records:callRecords.sort((a,b)=>a.position-b.position),projection_records:projectionRecords,scalar_argument_types:typeChecks,final_arguments:finalTerms,typed_simp_records:simpaRecords,source_corrections:0,audit_corrections:0,reviewer_corrections:[{"kind":"REVIEWER_ONLY_TYPED_HAVE_PARSER_CORRECTION","previous_checker":{"bytes":27307,"sha256":"fa8cf1db9142bb1bd70f02fb96df0c0c99d006d681760f6ad506341fefb9ae7f","git_blob":"1eb1ef7ebd27bc1559118c48aa7843dbc0263888"},"failure":{"bytes":771,"sha256":"bca0e1a808dec2eb9312dba4c6dca1ccb420faba7a08f3a9d03451a9ca0a9d32","git_blob":"c89d9325bedb83df260e684f150970045e7d90fb"},"detail":"The typed-have parser matched the colon in an inferred ':=' declaration, overwriting a scalar conjunction type. Both typed-have scans now exclude ':=' at the declaration colon. Candidate source/audit, scalar mathematics and input are unchanged.","source_corrections":0,"audit_corrections":0,"native_calls":0}],parent_reused:{report:I.pins.reused_review_report,reproduction:I.pins.reused_review_reproduction,checks:167,findings:18,replayed:false,scope:I.basis.scope},activity:I.activity});
