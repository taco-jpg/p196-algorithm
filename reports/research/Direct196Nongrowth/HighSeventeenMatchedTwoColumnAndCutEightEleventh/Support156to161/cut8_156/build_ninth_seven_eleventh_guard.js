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
 const checks=[],findings=[];const check=(v,n)=>{if(!v)throw Error(n);checks.push({name:n,pass:true});};
 const note=(name,statement)=>findings.push({name,statement});
 const D=Object.fromEntries(I.dependencies.map(d=>[d.id,d]));
 for(const d of I.dependencies){check(H.textPin(d.raw).git_blob===d.expected_git,"exact dependency "+d.id);check(U.json(H.textPin(d.raw))===U.json(d.pin),"whole pin "+d.id);}
 const P=U.signature(D.parent.raw,I.parent_name),hs=I.helpers.map(n=>({name:n,raw:U.decl(D.adjacent.raw,n)}));
 check(I.append_prefix.includes("hGuard")===false,"literal predicate prefix not proof identifiers");
 check(P.returnType.includes(I.append_prefix),"prior exact guard prefix retained");
 let bounds="",records=[];
 for(const row of I.typed_bound_rows){
   const q=row.q,W=row.W,ha=row.admissible;
   for(const j of row.bits){const raw="  have hBackBit_"+q+"_"+j+" : backCarry "+q+" "+W+" "+j+"≤1 := back_bit "+q+" "+W+" "+j+" "+ha+"\n";bounds+=raw;records.push({q,index:j,kind:"reflected-bit",raw});}
   for(const j of row.low){const raw="  have hLowBounds_"+q+"_"+j+" : 10*carry "+q+" "+(j+1)+"≤"+q+" "+j+"+carry "+q+" "+j+" ∧\n      "+q+" "+j+"+carry "+q+" "+j+"≤10*carry "+q+" "+(j+1)+"+9 := low_bounds "+q+" "+j+"\n";bounds+=raw;records.push({q,index:j,next:j+1,kind:"low",raw});}
   for(const j of row.back){const raw="  have hBackBounds_"+q+"_"+j+" : 10*backCarry "+q+" "+W+" "+j+"≤"+q+" "+j+"+backCarry "+q+" "+W+" "+(j+1)+" ∧\n      "+q+" "+j+"+backCarry "+q+" "+W+" "+(j+1)+"≤10*backCarry "+q+" "+W+" "+j+"+9 := back_bounds "+q+" "+W+" "+j+" "+ha+" (by omega)\n";bounds+=raw;records.push({q,index:j,next:j+1,kind:"reflected",raw});}
   if(row.column){const raw="  have hColumn_"+q+"_11 : output "+q+" 11+10*carry "+q+" 12="+q+" 11+carry "+q+" 11 := column_equation "+q+" 11\n";bounds+=raw;records.push({q,index:11,next:12,kind:"column",raw});}
 }
 const opens="open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\n";
 const decl="theorem "+I.name+P.binderText+":\n    ("+P.returnType+") ∧\n    ("+I.append_prefix+I.append_result+") := by\n"+I.proof_start+bounds+I.proof_finish;
 const source="import "+D.parent.module+"\n\nset_option autoImplicit false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 0\n\nnamespace "+I.module+"\n\n"+opens+hs.map(h=>h.raw).join("\n")+"\n"+I.new_helper+"\n"+decl+"\nend "+I.module+"\n";
 const s=U.signature(source,I.name),full=I.module+"."+I.name;
 const audit="import "+I.module+"\n\n"+opens+"example "+s.source_type+" := by\n  exact @"+full+" "+s.names.join(" ")+"\n\n#print axioms "+full+"\n";
 check(s.names.length===7&&s.binderText===P.binderText,"exact full7 callers");
 check(s.returnType.startsWith("("+P.returnType+") ∧"),"entire old result retained");
 check(U.signature(audit,"","example").source_type===s.source_type,"full literal audit type");
 check(audit.includes("exact @"+full+" "+s.names.join(" ")+"\n"),"all7 audit arguments applied");
 check(U.balanced(source)&&U.balanced(audit),"balanced delimiters");
 check(!/\bsorry\b|\badmit\b|\bsorryAx\b|native_decide|\bunsafe\b|\baxiom\b/.test(source),"ordinary source");
 for(const h of hs)check(U.decl(source,h.name)===h.raw,"literal helper "+h.name);
 for(const r of records){check(source.includes(r.raw),"typed main specialization "+r.q+" "+r.kind+" "+r.index);if(r.next!==undefined)check(r.next===r.index+1,"main literal next index "+r.q+" "+r.kind);}
 check(I.new_helper.includes("hW : 13≤W"),"private exact room12<W");
 check(I.new_helper.includes("[nextWidth,hNG,if_true]"),"actual same-width next admissibility");
 check(I.new_helper.includes("hV8 : v 8≤3")&&I.new_helper.includes("hV9 : v 9=10")&&I.new_helper.includes("hV10 : v 10=9"),"actual forward three-column carry bridge");
 check(I.new_helper.includes("hV11Low : carry v 11=1"),"next-row low carry11 derived");
 check(I.new_helper.includes("hIndex : W-1-11=W-12"),"exact reflected guard index normalization");
 check(I.new_helper.includes("unfold _root_.Direct196Nongrowth.DoubleLowGuard"),"literal guard applied");
 check(I.new_helper.includes("hBothZero")&&I.new_helper.includes("hS12Low"),"twelve/seventeen actual source and next reflected zero");
 check(I.new_helper.includes("ng_relation s W 12")&&I.new_helper.includes("hSL13Zero"),"actual twelfth transition bound");
 check(I.new_helper.includes("hV12Nine")&&I.new_helper.includes("backCarry v W 13=0"),"complete nine-valued boundary return");
 check(I.proof_finish.includes("hR11Bounds")&&I.proof_finish.includes("hQ11Upper")&&I.proof_finish.includes("hS11Upper"),"three actual next-coefficient ranges");
 check(I.proof_finish.includes("hSNG hS8 hS9 hS10 hSB11"),"same helper inputs derived from retained rows");
 check(I.append_result.includes("DoubleLowGuard (s 11)"),"one new conclusion-side S11 guard");
 check(!P.binderText.includes("DoubleLowGuard"),"no public guard caller added");
 note("scope","Original full7 caller and whole previous result retained; one SAME S11 guard is added only inside the new conclusion implication.");
 note("canonical-use","The canonical parent supplies every in-range future guard, so its later attachment needs no new caller.");
 note("ranges","Actual U/R/Q equations give R11 in9..17, Q11 at most16, and S11 in9..17.");
 note("carry-bridge","From S8=11,S9=4,S10=9 and reflected S11=1, the next row has V8 at most3,V9=10,V10=9 and low V11=1.");
 note("guard-hole","The existing DoubleLowGuard definition excludes S11=13.");
 note("nine-fourteen","S11=9 or14 forces reflected S12 one.");
 note("twelve-seventeen","S11=12 or17 forces reflected S12 and next-row V12 both zero.");
 note("next-small","Those two zeros and the actual S-to-V equation force S12 at most4, except the exact nine-valued return.");
 note("nine-return","At the exception S12=9, both reflected S13 and V13 are zero.");
 note("free-ports","Other next reflected bits and tail coefficients remain unconstrained.");
 note("phases","Both F10 alternatives and both original M8 phases are preserved.");
 note("source","Author construction checks do not claim Lean compilation, kernel acceptance, or native admission.");
 note("history","All dependencies and prior packet bytes remain immutable; pending peer status is retained.");
 note("activity","No old census, producer, graph, old suite, host, native, ref or actual24 mutation.");
 const metadata=U.json({schema:"p196-source-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:I.module,source:H.textPin(source),audit:H.textPin(audit),endpoints:[{name:I.name,fully_qualified_name:full,argument_count:7,arguments:s.names,statement:s.source_type,literal_audit:audit}]});
 const provenance=U.json({schema:"p196-ninth-seven-eleventh-guard-provenance-v1",status:"SOURCE_ONLY_UNCOMPILED",dependencies:I.dependencies.map(({raw,...d})=>d),helper_copies:hs.map(h=>({name:h.name,pin:H.textPin(h.raw),supplier:D.adjacent.pin})),new_private_helper:H.textPin(I.new_helper),typed_specializations:records,parent_inverse:{binder_text_equal:true,old_return:P.returnType,current_return:s.returnType,guard_prefix:I.append_prefix},scope:I.scope});
 const O={source,audit,metadata,provenance};O.report=U.json({schema:"p196-ninth-seven-eleventh-guard-author-v1",status:"AUTHOR_DATA_PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,items:checks,analysis:findings,outputs:Object.fromEntries(Object.entries(O).map(([k,v])=>[k,H.textPin(v)])),activity:{native:0,host:0,refs:0,census:0,old_suite:0,actual24_edits:0}});return O;
}

return build(input);
