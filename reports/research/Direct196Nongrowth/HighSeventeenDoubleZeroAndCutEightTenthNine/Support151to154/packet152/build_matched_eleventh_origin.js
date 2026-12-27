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




function build(I){
 const checks=[],findings=[];
 const check=(ok,name)=>{if(!ok)throw Error(name);checks.push({name,pass:true});};
 const note=(name,statement)=>findings.push({name,statement});
 const D=Object.fromEntries(I.dependencies.map(d=>[d.id,d]));
 for(const d of I.dependencies){check(H.textPin(d.raw).git_blob===d.expected_git,"exact dependency "+d.id);check(U.json(H.textPin(d.raw))===U.json(d.pin),"complete dependency pin "+d.id);}
 const helperBodies=I.helpers.map(n=>({name:n,raw:U.decl(D.helpers.raw,n)}));
 check(helperBodies.length===7,"seven literal carry helpers");
 const oldHead=U.signature(D.point_header.raw,"small_following_nine_corridor_step").binderText;
 check(U.one(oldHead,"backCarry b (N+1) i=1)","backCarry b (N+1) i=0)","point bit inverse")===I.point.binder_text,"point differs from corridor header only in current B back bit");
 const opening="open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\n";
 const options="set_option autoImplicit false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 0\n\n";
 const make=(mod,imports,body)=>imports.map(x=>"import "+x).join("\n")+"\n\n"+options+"namespace "+mod+"\n\n"+opening+body+"\nend "+mod+"\n";
 const pointDecl="theorem "+I.point.name+I.point.binder_text+":\n    "+I.point.result+" := by\n"+I.point.proof;
 const point=make(I.point.module,[D.foundation.module],helperBodies.map(x=>x.raw).join("\n")+"\n"+pointDecl);
 const ps=U.signature(D.parent.raw,I.consumer.parent_name);
 const consumerDecl="theorem "+I.consumer.name+ps.binderText+I.consumer.binder_suffix+":\n    ("+ps.returnType+") ∧\n    "+I.consumer.append_type+" := by\n"+I.consumer.proof;
 const consumer=make(I.consumer.module,[D.parent.module,I.point.module],consumerDecl);
 const O={point_source:point,consumer_source:consumer};
 for(const [id,mod,name,src,arity]of [["point",I.point.module,I.point.name,point,30],["consumer",I.consumer.module,I.consumer.name,consumer,32]]){
   const s=U.signature(src,name),full=mod+"."+name;
   check(s.names.length===arity,id+" exact full arity");
   check(U.balanced(src),id+" balanced delimiters");
   check(!/\bsorry\b|\badmit\b|\bsorryAx\b|\bunsafe\b|native_decide|\baxiom\b/.test(src),id+" ordinary source");
   const au="import "+mod+"\n\n"+opening+"example "+s.source_type+" := by\n  exact @"+full+" "+s.names.join(" ")+"\n\n#print axioms "+full+"\n";
   check(U.signature(au,"","example").source_type===s.source_type,id+" full literal audit type");
   check(au.includes("exact @"+full+" "+s.names.join(" ")+"\n"),id+" all audit arguments applied");
   O[id+"_audit"]=au;
   O[id+"_metadata"]=U.json({schema:"p196-source-endpoints-v1",module:mod,status:"SOURCE_ONLY_UNCOMPILED",source:H.textPin(src),audit:H.textPin(au),endpoints:[{name,fully_qualified_name:full,argument_count:arity,arguments:s.names,statement:s.source_type,literal_audit:au}]});
 }
 for(const h of helperBodies)check(U.decl(point,h.name)===h.raw,"literal helper "+h.name);
 const cs=U.signature(consumer,I.consumer.name);
 check(cs.names.slice(0,-1).join(" ")===ps.names.join(" "),"exact previous31 arguments");
 check(cs.names.at(-1)==="hBFSecond","sole added generic map argument");
 check(cs.binderText===ps.binderText+I.consumer.binder_suffix,"full binder inverse");
 check(cs.returnType.startsWith("("+ps.returnType+") ∧"),"whole previous31 result retained");
 check(I.consumer.proof.includes("hOld.1.1.2.1")&&I.consumer.proof.includes("hOld.1.2.1")&&I.consumer.proof.includes("hOld.2 hSeven"),"three exact retained-frame projections");
 check(I.consumer.proof.includes("hPreviousIndex : i+2-1=i+1"),"explicit predecessor-index normalization");
 check(I.consumer.proof.includes("hPrevious hMLowTwo hMBackTwo"),"SAME actual M previous and both carry fields");
 check(I.consumer.proof.includes("⟨hKBackTwo,hJBackTwo,hCBackTwo,hBBackTwo⟩"),"actual reflected 1010 frame");
 check(I.consumer.proof.includes("hMKAll (i+2)")&&I.consumer.proof.includes("hKJ (i+2)")&&I.consumer.proof.includes("hJC (i+2)")&&I.consumer.proof.includes("hCB (i+2)"),"all same-row maps at i+2");
 check(I.point.result.startsWith("((2≤f i ∧ f i≤5) ∨ (11≤f i ∧ f i≤14)) →"),"interval retained conclusion-side");
 check(I.point.frame.includes("(m i=2 ∨ m i=3)"),"two M origins");
 check(I.point.frame.includes("(m i=2 → f i≤5 ∨ f i=11)"),"M2 final F alternatives retained");
 check(I.point.frame.includes("(m i=3 → 12≤f i ∧ f i≤14)"),"M3 final F interval retained");
 check(!I.point.frame.includes("backCarry m N (i+1)="),"next M reflected carry unassigned");
 check(I.point.proof.includes("hPrevIndex")&&I.point.proof.includes("hPrevBack"),"growing delayed term derived from SAME predecessor");
 check(I.point.proof.includes("hCNotNine")&&I.point.proof.includes("hJNotNine")&&I.point.proof.includes("hKNotNine"),"three nine wraps excluded by actual equations");
 check(I.point.proof.includes("hKBounds : 12≤k i ∧ k i≤13"),"bounded K origin precedes M conclusion");
 note("source","This is an ordinary Lean source proposal; author DATA does not assert elaboration or a native proof.");
 note("point-domain","The full30 point keeps the corridor's actual width, five maps, growth and four nongrowth clocks, changing only current B-back from1 to0.");
 note("interval","The F interval is conclusion-side and comes from the separately saved SAME-guard canonical7 supplier when attached.");
 note("same-M","The delayed growing M term is M(i-1)=9 from the retained frame, not a newly selected ancestor.");
 note("nine-wrap","C9 forces B9; J9 forces C9; K9 forces J9. The actual lower F interval excludes this chain.");
 note("origin","K is12 or13, hence M is2 or3 under the actual growing equation and low/back M1/0.");
 note("M2","The M2 branch allows F≤5 or F11; no choice between surviving values is made.");
 note("M3","The M3 branch forces F between12 and14.");
 note("ports","All same next low carries and four affine reflected-port equations are returned.");
 note("free-port","The next reflected M carry remains free.");
 note("consumer","The full32 consumer retains the entire preceding matched31 strengthening and adds only B-to-F at i+2 as an ordinary generic map.");
 note("actual","At i9, an actual24 attachment must derive that map internally. This packet changes no actual24 source.");
 note("phase","Neither original M8 phase is selected.");
 note("authority","The exact old full31 independent846+22 receipt is bound without replay; the new matched-eighteen packet remains author-only until peer/native.");
 O.provenance=U.json({schema:"p196-matched-eleventh-origin-provenance-v1",status:"SOURCE_ONLY_UNCOMPILED",dependencies:I.dependencies.map(({raw,...d})=>d),helper_copies:helperBodies.map(h=>({name:h.name,pin:H.textPin(h.raw),supplier:D.helpers.pin})),point_header_inverse:{old:oldHead,current:I.point.binder_text},parent_inverse:{old_return:ps.returnType,current_return:cs.returnType},later_peer:I.later_peer,scope:I.scope});
 O.report=U.json({schema:"p196-matched-eleventh-origin-author-v1",status:"AUTHOR_DATA_PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,items:checks,analysis:findings,outputs:Object.fromEntries(Object.entries(O).map(([k,v])=>[k,H.textPin(v)])),activity:{native:0,host:0,provider:0,refs:0,old_suite:0,census:0,actual24_edits:0}});
 return O;
}

return build(input);
