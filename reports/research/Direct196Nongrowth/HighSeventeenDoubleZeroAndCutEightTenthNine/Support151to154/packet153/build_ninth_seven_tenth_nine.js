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
 for(const d of I.dependencies){check(H.textPin(d.raw).git_blob===d.expected_git,"exact dependency "+d.id);check(U.json(H.textPin(d.raw))===U.json(d.pin),"complete pin "+d.id);}
 const hs=I.helpers.map(n=>({name:n,raw:U.decl(D.adjacent.raw,n)}));
 const P=U.signature(D.parent.raw,I.parent_name);
 const boundary=P.returnType.indexOf("12≤L ∧");
 check(boundary>=0&&P.returnType.slice(0,boundary)===I.append_prefix,"exact old let/guard/alternative prefix");
 let bounds="",boundRecords=[];
 for(const r of I.typed_bound_rows){
   const q=r.q,W=r.W,ha=r.admissible;
   for(const j of r.bits){const t="  have hBackBit_"+q+"_"+j+" : backCarry "+q+" "+W+" "+j+"≤1 := back_bit "+q+" "+W+" "+j+" "+ha+"\n";bounds+=t;boundRecords.push({row:q,kind:"back-bit",index:j,text:t});}
   for(const j of r.low){const t="  have hLowBounds_"+q+"_"+j+" : 10*carry "+q+" "+(j+1)+"≤"+q+" "+j+"+carry "+q+" "+j+" ∧\n      "+q+" "+j+"+carry "+q+" "+j+"≤10*carry "+q+" "+(j+1)+"+9 := low_bounds "+q+" "+j+"\n";bounds+=t;boundRecords.push({row:q,kind:"low-equation-bound",index:j,next:j+1,text:t});}
   for(const j of r.back){const t="  have hBackBounds_"+q+"_"+j+" : 10*backCarry "+q+" "+W+" "+j+"≤"+q+" "+j+"+backCarry "+q+" "+W+" "+(j+1)+" ∧\n      "+q+" "+j+"+backCarry "+q+" "+W+" "+(j+1)+"≤10*backCarry "+q+" "+W+" "+j+"+9 := back_bounds "+q+" "+W+" "+j+" "+ha+" (by omega)\n";bounds+=t;boundRecords.push({row:q,kind:"reflected-equation-bound",index:j,next:j+1,text:t});}
   if(r.coefficient){const t="  have hCoeff_"+q+"_11 : "+q+" 11≤18 := "+ha+".2.2.1 11 (by omega)\n";bounds+=t;boundRecords.push({row:q,kind:"actual-coefficient-bound",index:11,text:t});}
   if(r.column){const t="  have hColumn_"+q+"_11 : output "+q+" 11+10*carry "+q+" 12="+q+" 11+carry "+q+" 11 := column_equation "+q+" 11\n";bounds+=t;boundRecords.push({row:q,kind:"column-equation",index:11,next:12,text:t});}
 }
 const opening="open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\n";
 const decl="theorem "+I.name+P.binderText+":\n    ("+P.returnType+") ∧\n    ("+I.append_prefix+I.extra_result+") := by\n"+I.proof_start+bounds+I.proof_finish;
 const source="import "+D.parent.module+"\n\nset_option autoImplicit false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 0\n\nnamespace "+I.module+"\n\n"+opening+hs.map(h=>h.raw).join("\n")+"\n"+decl+"\nend "+I.module+"\n";
 const s=U.signature(source,I.name),full=I.module+"."+I.name;
 const audit="import "+I.module+"\n\n"+opening+"example "+s.source_type+" := by\n  exact @"+full+" "+s.names.join(" ")+"\n\n#print axioms "+full+"\n";
 check(s.names.length===7,"unchanged full7 callers");
 check(s.binderText===P.binderText,"all original hypotheses byte exact");
 check(s.returnType.startsWith("("+P.returnType+") ∧"),"whole prior F11 result retained");
 check(U.signature(audit,"","example").source_type===s.source_type,"complete literal imported audit");
 check(audit.includes("exact @"+full+" "+s.names.join(" ")+"\n"),"all7 audit arguments applied");
 check(U.balanced(source)&&U.balanced(audit),"balanced source and audit");
 check(!/\bsorry\b|\badmit\b|\bsorryAx\b|\bunsafe\b|native_decide|\baxiom\b/.test(source),"ordinary source only");
 for(const h of hs)check(U.decl(source,h.name)===h.raw,"literal helper "+h.name);
 for(const r of boundRecords){check(source.includes(r.text),"explicit typed "+r.row+" "+r.kind+" "+r.index);if(r.next!==undefined)check(r.next===r.index+1,"literal index normalization "+r.row+" "+r.kind+" "+r.index);}
 check(I.proof_start.includes("hRange.2.2.2.1")&&I.proof_start.includes("hRange.2.2.2.2.1"),"exact D11 bound projections");
 check(I.proof_start.includes("hFrameParent.1.2")&&I.proof_start.includes("hFrameParent.2"),"both actual retained frame projections");
 check(I.proof_finish.includes("hD11Nine")&&I.proof_finish.includes("hR11Eighteen"),"backUzero forces D9/U9/R18");
 check(I.proof_finish.includes("hSeven")&&I.proof_finish.includes("hS11Lower"),"same S-backzero contradicts S11 at least15");
 check(I.proof_finish.includes("hD11Five")&&I.proof_finish.includes("hR11Upper"),"D11 five rejected through actual R-backone");
 check(I.proof_finish.includes("hU11Choice")&&I.proof_finish.includes("hNineReturn"),"remaining finite interval and exact nine return exposed");
 check(!I.append_prefix.includes("s 11"),"no new S11 guard premise");
 check(I.append_prefix.includes("(f 10=0 ∨ f 10=18)"),"both F10 arms remain in forward theorem");
 note("scope","The complete prior full7 result and all original conclusion-side assumptions are retained verbatim.");
 note("guards","Only the old S8/S9/S10 guards are used. No S11 guard is assumed.");
 note("actual-rows","All D/U/R/Q/S rows are the same successive nextColumns functions with derived admissibility and clocks.");
 note("zero-back","If U-back11 is zero, D11=U11=9 and R11=18 follow from D11 in5..9 and actual low/reflected equations.");
 note("six-exit","R11=18 contradicts the S10=6 frame's R-back11 zero.");
 note("seven-exit","The S10=7 frame then has Q11=17 or18, forcing S11 at least15 despite its actual reflected carry11 zero.");
 note("nine-exit","Consequently S10=9, R10=Q10=18 and U/R/S reflected carries11 are all one.");
 note("D-range","D11=5 would imply R11 at most5 with reflected R carry11 one, hence D11 is6..9.");
 note("U-range","The actual U11 coefficient is9 or14..18.");
 note("return","For U11=9 or14, the same equations give R11=9, Q11=0, S11=9.");
 note("free-ports","No unobserved tail coefficient or next reflected carry is fixed.");
 note("M-phases","This forward theorem does not select either original M8 phase.");
 note("authority","Prior pending-source labels are preserved. This packet does not promote dependency native status.");
 note("verification","Source construction and exact imported type checks are author DATA, not Lean elaboration.");
 note("activity","No graph, census, old source suite, native, host, provider or ref action occurs.");
 const metadata=U.json({schema:"p196-source-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:I.module,source:H.textPin(source),audit:H.textPin(audit),endpoints:[{name:I.name,fully_qualified_name:full,argument_count:7,arguments:s.names,statement:s.source_type,literal_audit:audit}]});
 const provenance=U.json({schema:"p196-ninth-seven-tenth-nine-provenance-v1",status:"SOURCE_ONLY_UNCOMPILED",dependencies:I.dependencies.map(({raw,...d})=>d),helper_copies:hs.map(h=>({name:h.name,pin:H.textPin(h.raw),supplier:D.adjacent.pin})),typed_bound_records:boundRecords,parent_inverse:{binder_text_equal:true,old_return_type:P.returnType,current_return_type:s.returnType,original_guard_prefix:I.append_prefix},scope:I.scope});
 const O={source,audit,metadata,provenance};
 O.report=U.json({schema:"p196-ninth-seven-tenth-nine-author-v1",status:"AUTHOR_DATA_PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,items:checks,analysis:findings,outputs:Object.fromEntries(Object.entries(O).map(([k,v])=>[k,H.textPin(v)])),activity:{native:0,host:0,provider:0,refs:0,census:0,old_suite:0,actual24_edits:0}});
 return O;
}

return build(input);
