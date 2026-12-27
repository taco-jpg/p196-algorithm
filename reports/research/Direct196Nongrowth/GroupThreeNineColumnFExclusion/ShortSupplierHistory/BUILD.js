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




return function buildShort(I) {
  const checks=[],changes=[],copied=[];
  const ok=(n,v)=>{if(!v)throw Error(n);checks.push({name:n,passed:true});};
  const norm=s=>s.replace(/\s+/g," ").trim();
  const list=a=>"["+a.join(", ")+"]";
  const vars=(q,n)=>"["+Array.from({length:n},(_,i)=>q+" "+i).join(", ")+"]";
  for(const [k,s] of Object.entries(I.sources))U.exactPin(s,I.pins[k],k);
  const z=I.sources.zero,mid=I.sources.mid,core=I.sources.core;
  function transform(original,name,fn){
    const edits=[];
    const edit=(s,a,b,label)=>{const out=U.one(s,a,b,name+": "+label);edits.push({label,offset:s.indexOf(a),old:a,new:b});return out;};
    const out=fn(original,edit);
    let inv=out;for(const e of edits.slice().reverse()){if(inv.slice(e.offset,e.offset+e.new.length)!==e.new)throw Error(name+" inverse "+e.label);inv=inv.slice(0,e.offset)+e.old+inv.slice(e.offset+e.new.length);}
    ok(name+" exact inverse",inv===original);
    changes.push({name,original:H.textPin(original),current:H.textPin(out),edits});
    return out;
  }
  function block(d,name){
    const m=new RegExp("^  have "+name+"\\b","m").exec(d);if(!m)throw Error("Missing block "+name);
    const re=/^  (?:have|exact)\b/gm;re.lastIndex=m.index+m[0].length;const next=re.exec(d);
    return d.slice(m.index,next?next.index:d.length);
  }
  function frameHead(name,prefix,min,grow,next,extra,lowTail=false){
    const fields=["carry q L = "+grow,"nextWidth q L = "+(grow?"L + 1":"L"),"Admissible ("+(grow?"L + 1":"L")+") (nextColumns q L)",vars("nextColumns q L",next.length)+" = "+list(next)];
    if(lowTail)fields.push("carry q 7 = 0");
    return "private theorem "+name+"\n    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : "+min+" ≤ L)\n    (hp : "+vars("q",prefix.length)+" = "+list(prefix)+")\n    "+extra+" :\n    "+fields.join(" ∧\n    ")+" ";
  }
  const f0old=U.decl(z,"frame_F");
  const f0=transform(f0old,"frame_zero_ten",(d,e)=>e(d,U.signature(d,"frame_F").header,frameHead("frame_zero_ten",I.prefixes.F10,10,1,[9,16,11,9,13,14,15,18,18,18],"(hBack6 : backCarry q L 6 = 0)"),"shorter header only"));
  ok("Zero frame proof body unchanged",f0.slice(U.signature(f0,"frame_zero_ten").end)===f0old.slice(U.signature(f0old,"frame_F").end));
  const f1=transform(f0old,"frame_one_nine",(d,e)=>{
    d=e(d,U.signature(d,"frame_F").header,frameHead("frame_one_nine",I.prefixes.F9,9,1,I.prefixes.A9,"(hBack6 : backCarry q L 6 = 1)",true),"nine-prefix header");
    for(const n of ["hp9","hl10","hb9","hy9"])d=e(d,block(d,n),"","remove unused "+n);
    for(const i of [6,7,8])d=e(d,"have hb"+i+" : backCarry q L "+i+" = 0","have hb"+i+" : backCarry q L "+i+" = 1","actual one back"+i);
    for(const [i,a,b] of [[6,15,16],[7,18,9],[8,18,9]])d=e(d,"have hy"+i+" : nextColumns q L "+i+" = "+a,"have hy"+i+" : nextColumns q L "+i+" = "+b,"one-case output"+i);
    d=e(d,"exact ⟨hClock, hWidth, hNext, by rw [hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8, hy9]⟩","exact ⟨hClock, hWidth, hNext, by rw [hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8], hl7⟩","retain low7");
    return d;
  });
  const aOld=U.decl(z,"frame_A");
  const a1=transform(aOld,"frame_a_nine_zero",(d,e)=>{
    d=e(d,U.signature(d,"frame_A").header,frameHead("frame_a_nine_zero",I.prefixes.A9,9,1,I.prefixes.E9,"(hBack7 : backCarry q L 7 = 0)"),"shorter actual A frame");
    for(const n of ["hp9","hl10","hb9","hy9","hb8"])d=e(d,block(d,n),"","remove unused "+n);
    for(const [i,a,b] of [[6,15,16],[7,18,9],[8,18,9]])d=e(d,"have hp"+i+" : q "+i+" = "+a,"have hp"+i+" : q "+i+" = "+b,"A coefficient"+i);
    const b7=block(d,"hb7");
    d=e(d,b7,"  have hb7 : backCarry q L 7 = 0 := hBack7\n  have hb8 : backCarry q L 8 = 0 :=\n    (back_nine_step q L 7 hq (by omega) hp7).symm.trans hb7\n","actual A-back7 and propagated8");
    for(const [i,a,b] of [[6,11,12],[7,15,6],[8,18,9]])d=e(d,"have hy"+i+" : nextColumns q L "+i+" = "+a,"have hy"+i+" : nextColumns q L "+i+" = "+b,"short A output"+i);
    d=e(d,"exact ⟨hClock, hWidth, hNext, by rw [hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8, hy9]⟩","exact ⟨hClock, hWidth, hNext, by rw [hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8]⟩","short output tuple");
    return d;
  });
  const primitiveNames=["back_bit","back_step","back_high","back_small","back_nine_step","growing_balance","nongrowing_balance"];
  const literals=primitiveNames.concat(["frame_A","frame_E","frame_D","frame_U","frame_R"]).map(n=>{const d=U.decl(z,n);copied.push({name:n,donor:I.pins.zero,copy:H.textPin(d)});return d;});
  const frees=["free_e_prefix","free_d_prefix"].map(n=>{const d=U.decl(mid,n);copied.push({name:n,donor:I.pins.mid,copy:H.textPin(d)});return d;});

  const zeroOld=U.decl(z,"six_back_zero_forces_fifth_thirteen");
  const zeroSig=U.signature(zeroOld,"six_back_zero_forces_fifth_thirteen");
  const zeroPublic=transform(zeroOld,"ten_prefix_back_zero_future",(d,e)=>{
    const head="theorem ten_prefix_back_zero_future\n    (f : Nat → Nat) (L : Nat) (hf : Admissible L f) (hL : 10 ≤ L)\n    (hp : "+vars("f",10)+" = "+list(I.prefixes.F10)+")\n    (hBack6 : backCarry f L 6 = 0) :\n    "+zeroSig.returnType+" ";
    d=e(d,zeroSig.header,head,"ten-prefix public header");
    d=e(d,"frame_F f L hf hL hp hBack6","frame_zero_ten f L hf hL hp hBack6","short F frame only");
    d=e(d,"q_fourteen_prefix_forces_fifth_thirteen q (L + 3)","GroupThreeBackZeroFuture.q_fourteen_prefix_forces_fifth_thirteen q (L + 3)","qualified existing public Q5");
    return d;
  });
  const middleOld=U.decl(mid,"f_back_one_a_back_zero_future");
  const middleSig=U.signature(middleOld,"f_back_one_a_back_zero_future");
  const tailMarker="  obtain ⟨hEGrow,hDPrefix,hD8⟩ :=";
  ok("Middle exact suffix boundary",U.count(middleOld,tailMarker)===1);
  const middleTail=middleOld.slice(middleOld.indexOf(tailMarker));
  const middleHead="theorem nine_prefix_back_one_future\n    (f : Nat → Nat) (L : Nat) (hf : Admissible L f) (hL : 9 ≤ L)\n    (hp : "+vars("f",9)+" = "+list(I.prefixes.F9)+")\n    (hFBack6 : backCarry f L 6 = 1) :\n    "+middleSig.returnType+" := by\n";
  const middlePublic=middleHead+I.middle_proof_start+middleTail;
  changes.push({name:"nine_prefix_back_one_future",original:I.pins.mid,original_declaration:H.textPin(middleOld),current_declaration:H.textPin(middlePublic),retained_suffix:H.textPin(middleTail),suffix_boundary:tailMarker,new_prefix:middleHead+I.middle_proof_start,old_prefix:middleOld.slice(0,middleOld.indexOf(tailMarker))});
  ok("Entire middle suffix retained",middlePublic.endsWith(middleTail));
  const supplierModule="P196.Direct196Nongrowth.GroupThreeShortPrefixFuture";
  const imports=["P196.Direct196Nongrowth.GroupThreeBackZeroFuture","P196.Direct196Nongrowth.GroupThreeUNineFuture","P196.Direct196Nongrowth.GroupThreeShortCarryBridge"];
  const options="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n";
  const supplier=imports.map(x=>"import "+x).join("\n")+"\n\n"+options+"namespace "+supplierModule+"\n\n"+
    literals.join("\n")+"\n"+f0+"\n"+f1+"\n"+a1+"\n"+frees.join("\n")+"\n"+zeroPublic+"\n"+middlePublic+
    "\n#print axioms ten_prefix_back_zero_future\n#print axioms nine_prefix_back_one_future\nend "+supplierModule+"\n";
  function makeAudit(src,module,names){
    return "import "+module+"\n\nset_option autoImplicit false\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\n"+
      names.map(name=>{const sig=U.signature(src,name);return sig.header.replace("theorem "+name,"example").trimEnd()+" := by\n  exact "+module+"."+name+" "+sig.names.join(" ");}).join("\n\n")+"\n\n"+
      names.map(n=>"#print axioms "+module+"."+n).join("\n")+"\n";
  }
  const supplierNames=["ten_prefix_back_zero_future","nine_prefix_back_one_future"];
  const supplierAudit=makeAudit(supplier,supplierModule,supplierNames);

  ok("Source balanced",U.balanced(supplier));ok("Audit balanced",U.balanced(supplierAudit));
  ok("No admitted placeholders",!/\b(?:sorry|admit|unsafe|native_decide)\b/.test(supplier));
  ok("Only two current public endpoints",JSON.stringify([...supplier.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]))===JSON.stringify(supplierNames));
  ok("Zero complete return remains literal",U.signature(supplier,supplierNames[0]).returnType===zeroSig.returnType);
  ok("Middle complete ten-field return remains literal",U.signature(supplier,supplierNames[1]).returnType===middleSig.returnType);
  for(const n of supplierNames){
    const sig=U.signature(supplier,n);
    ok(n+" full6",sig.names.length===6);
    ok(n+" complete imported application",supplierAudit.includes("exact "+supplierModule+"."+n+" "+sig.names.join(" ")+"\n"));
    ok(n+" axiom query",supplierAudit.includes("#print axioms "+supplierModule+"."+n));
  }
  ok("Audit has no unapplied @ term",!/:=\s*@/.test(supplierAudit));
  ok("Exactly two complete audit examples",(supplierAudit.match(/^example\b/gm)||[]).length===2);
  for(const c of copied)ok("Exact copied declaration "+c.name,H.textPin(U.decl(supplier,c.name)).git_blob===c.copy.git_blob);
  ok("No omitted A-back7 caller",!U.signature(supplier,"nine_prefix_back_one_future").binderText.includes("hABack7"));
  ok("Actual A-back7 follows finite bridge",supplier.includes("GroupThreeShortCarryBridge.growing_nine_zero_low_forces_next_back_zero\n      f L hf (by omega) hf0 hf6 hLow7 hFBack6"));
  ok("Middle consumes unchanged Root7",middleTail.includes("GroupThreeUNineFuture.u_eight_prefix_bounded_ninth_forces_thirteen"));
  ok("All old seven-step widths remain",middleTail.includes("have hSameQ : iterPairs f L 6 = (L + 3,q)")&&middleTail.includes("have hSameS : iterPairs f L 7 = (L + 4,s)"));
  const profiles=[
    {name:"frame_zero_ten",prefix:I.prefixes.F10,back_index:6,back_value:0,outputs:[9,16,11,9,13,14,15,18,18,18]},
    {name:"frame_one_nine",prefix:I.prefixes.F9,back_index:6,back_value:1,outputs:I.prefixes.A9},
    {name:"frame_a_nine_zero",prefix:I.prefixes.A9,back_index:7,back_value:0,outputs:I.prefixes.E9}
  ],windows=[];
  for(const spec of profiles){
    const d=U.decl(supplier,spec.name),p=spec.prefix,l=[0];
    for(const x of p)l.push(Math.floor((x+l[l.length-1])/10));
    const rows=[];
    for(const tail of [0,1]){
      const b=Array(p.length+1);b[p.length]=tail;
      for(let i=p.length-1;i>=0;i--)b[i]=Math.floor((p[i]+b[i+1])/10);
      if(b[spec.back_index]!==spec.back_value)continue;
      const out=p.map((x,i)=>i===0?x+1-10*l[1]:x+p[i-1]+l[i]+b[i]-10*(l[i+1]+b[i-1]));
      ok(spec.name+" grows for boundary "+tail,b[0]===1);
      ok(spec.name+" all output coefficients boundary "+tail,JSON.stringify(out)===JSON.stringify(spec.outputs));
      for(const m of d.matchAll(/have hp(\d+) : q (\d+) = (\d+) :=/g))ok(spec.name+" actual coefficient "+m[1],+m[1]===+m[2]&&p[+m[1]]===+m[3]);
      for(const m of d.matchAll(/have hl(\d+) : carry q (\d+) = (\d+) :=/g))ok(spec.name+" actual low "+m[1],+m[1]===+m[2]&&l[+m[1]]===+m[3]);
      for(const m of d.matchAll(/have hb(\d+) : backCarry q L (\d+) = (\d+) :=/g))ok(spec.name+" actual back "+m[1],+m[1]===+m[2]&&b[+m[1]]===+m[3]);
      for(const m of d.matchAll(/have hy(\d+) : nextColumns q L (\d+) = (\d+) :=/g))ok(spec.name+" actual output proof "+m[1],+m[1]===+m[2]&&out[+m[1]]===+m[3]);
      rows.push({tail,low:l,back:b,output:out});
    }
    ok(spec.name+" complete binary boundary resolution",rows.length===1);
    windows.push({name:spec.name,arbitrary_width_domain:p.length,actual_reflected_condition:{index:spec.back_index,value:spec.back_value},rows,qualification:"Necessary local carry windows; not a full-word realization or width enumeration."});
  }
  ok("Zero caller drops only unused prefix entries",U.signature(supplier,supplierNames[0]).groups.some(g=>norm(g)==="(hL : 10 ≤ L)")&&U.signature(supplier,supplierNames[0]).binderText.includes(vars("f",10)));
  ok("Middle caller uses only fixed nine prefix",U.signature(supplier,supplierNames[1]).groups.some(g=>norm(g)==="(hL : 9 ≤ L)")&&U.signature(supplier,supplierNames[1]).binderText.includes(vars("f",9)));
  ok("Middle new frame low7 is explicitly returned",U.signature(f1,"frame_one_nine").returnType.endsWith("carry q 7 = 0"));
  const findings=[
    "The zero branch now requires exactly the ten fixed F coefficients already used by its unchanged first-frame proof.",
    "All old zero A/E/D/U/R frame bodies and the public Q14 cascade are reused literally.",
    "The middle branch requires only nine fixed F coefficients and actual reflected F6=1.",
    "The new finite carry bridge derives actual A-back7=0 without adding a caller hypothesis.",
    "The private middle F/A proofs use the same actual growing balance, with exact changed constants and shorter projections.",
    "Only actual carried bits are propagated; no interior or future coefficient is selected.",
    "The old free E-back8 and D-back9 remain unassigned in the unchanged middle suffix.",
    "Both complete original public result shapes remain literal, including SAME iterPairs7 and the free zero-branch R8 edge.",
    "Both audit examples explicitly apply all six caller arguments; the old middle audit finding is retained as history only.",
    "The three local binary boundary windows corroborate only their fixed carry equations, not finite full-word realizations.",
    "Root owns the separate exhaustive physical, actual196 and SAME-stop<10 composition; it is not duplicated here.",
    "Old frozen sources are immutable; every source transformation has an exact inverse or retained-suffix binding.",
    "All new sources remain uncompiled, peer review pending; no native, host, ref or provider-original action."
  ];
  const metadata={schema:"p196-short-prefix-future-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:supplierModule,imports,source:H.textPin(supplier),audit:H.textPin(supplierAudit),endpoints:supplierNames.map(n=>{const q=U.signature(supplier,n);return{name:n,fully_qualified_name:supplierModule+"."+n,argument_count:q.names.length,arguments:q.names,complete_type:q.source_type};}),dependency_source_pins:I.pins,authority:I.current_authority};
  return {source:supplier,audit:supplierAudit,metadata,edit_recipes:{schema:"p196-short-prefix-source-recipes-v1",changes,copied,old_sources_unchanged:true},report:{schema:"p196-short-prefix-author-source-data-review-v1",status:"PASS_SOURCE_DATA_ONLY",checks:checks.length,findings:findings.length,source:H.textPin(supplier),audit:H.textPin(supplierAudit),details:checks,interpretation:findings,complete_local_windows:windows,native:false}};
};
