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
 const checks=[];function ck(ok,label,evidence){if(!ok)throw Error(label);checks.push({label,pass:true,...(evidence===undefined?{}:{evidence})});}
 U.exactPin(I.helpers.raw,I.helpers.pin,"primitive source");
 U.exactPin(I.matched.raw,I.matched.pin,"literal matched helper carrier");
 const hs=[...I.matched.helper_names.map(name=>({name,raw:U.decl(I.matched.raw,name),source:I.matched.pin})),...I.helper_names.map(name=>({name,raw:U.decl(I.helpers.raw,name),source:I.helpers.pin}))];
 const opens="open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization";
 const source="import "+I.foundation.module+"\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\nnamespace "+I.module+"\n\n"+opens+"\nopen Direct196Nongrowth\n\n"+hs.map(x=>x.raw).join("\n")+"\n"+I.endpoint.header+" := by\n"+I.endpoint.proof+"\nend "+I.module+"\n";
 const sig=U.signature(source,I.endpoint.name),fq=I.module+"."+I.endpoint.name;
 ck(sig.names.length===29,"complete full29 caller count");
 ck(U.balanced(sig.header),"balanced complete correlated statement");
 const audit="import "+I.module+"\n\n"+opens+"\nopen P196.Direct196Nongrowth\n\nexample"+sig.header.slice(("theorem "+I.endpoint.name).length)+" := by\n  exact @"+fq+" "+sig.names.join(" ")+"\n\n#print axioms "+fq+"\n";
 ck(U.signature(audit,"","example").source_type===sig.source_type,"literal complete full29 imported type");
 ck(audit.includes("exact @"+fq+" "+sig.names.join(" ")),"all29 audit arguments applied");
 ck((source.match(/^import /gm)||[]).length===1&&source.startsWith("import P196.Foundations.LychrelDigitSums\n"),"Foundation-only exact import");
 ck((source.match(/^theorem /gm)||[]).length===1,"one public endpoint");
 ck((source.match(/^#print axioms /gm)||[]).length===0,"source0 reports");
 ck((audit.match(/^#print axioms /gm)||[]).length===1,"audit1 report");
 ck(!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(source),"ordinary Lean proof");
 for(const h of hs)ck(U.decl(source,h.name)===h.raw,"literal helper "+h.name,H.textPin(h.raw));
 ck(source.includes("obtain ⟨hKB,hJB,hCBackIn,hBB⟩"),"incoming reflected label does not shadow C->B map");
 ck(source.includes("simpa only [hCB] using (ng_relation c"),"C->B uses original actual map");
 ck(source.includes("have hBefore : i-1+1=i"),"explicit previous-index normalization");
 ck(source.includes("have hPreviousWrap : backCarry m N (i-1)=1 → backCarry m N i=1"),"previous reflected-one persistence derived internally");
 ck(source.includes("have hBNotNine : b i≠9"),"B9 boundary explicitly excluded by F6/15");
 for(const offset of [7,8])ck(source.includes("physical_matched_growing_offset m N i 0 "+offset),"literal matched14 applied at base0 offset"+offset);
 ck(!sig.binderText.includes("k i=7")&&!sig.binderText.includes("k i=8"),"K7/8 are conclusions");
 ck(sig.binderText.includes("carry k i=0 ∧ carry j i=0 ∧ carry c i=1 ∧ carry b i=1"),"exact current lower0011");
 ck(sig.binderText.includes("backCarry k (N+1) i=0 ∧ backCarry j (N+1) i=1"),"exact current reflected0110");
 const rows=[];
 for(const f of I.data.families)for(const [p,h]of I.data.allowed_previous_current_bits)for(const afterM of [0,1]){
   const m=f.offset+9*h,previous=9*p,kjcb=[f.k,f.j,f.c,f.b],low=[0,0,1,1],back=[0,1,1,0],after=f.after;
   const next=kjcb.map((x,j)=>Math.floor((x+low[j])/10));
   const images=[f.j,f.c,f.b,f.f];
   const balances=kjcb.map((x,j)=>images[j]+10*(next[j]+back[j])===2*x+low[j]+after[j]);
   const mBalance=f.k+10*p===(m+p)%10+previous+h;
   const previousBack=Math.floor((previous+h)/10)===p,currentBack=Math.floor((m+afterM)/10)===h,nextM=Math.floor((m+p)/10)===h;
   const backs=kjcb.every((x,j)=>Math.floor((x+after[j])/10)===back[j]);
   ck(balances.every(Boolean)&&mBalance&&previousBack&&currentBack&&nextM&&backs&&JSON.stringify(next)==="[0,1,1,0]","displayed conclusion valuation "+rows.length,{family_F:f.f,previous_phase:p,current_phase:h,afterM,values:[m,...kjcb,f.f],after});
   rows.push({family_F:f.f,previous_phase:p,current_phase:h,afterM,values:[m,...kjcb,f.f],next_low_M:h,next_lower_KJCB:next,next_reflected_KJCB:after});
 }
 ck(rows.length===12,"all12 displayed-conclusion valuations");
 ck(rows.some(x=>x.previous_phase===0&&x.current_phase===0)&&rows.some(x=>x.previous_phase===0&&x.current_phase===1)&&rows.some(x=>x.previous_phase===1&&x.current_phase===1),"all three allowed old/new M phase pairs retained");
 ck(!rows.some(x=>x.previous_phase===1&&x.current_phase===0),"excluded wrap pair agrees with actual previous reflected recurrence");
 ck(new Set(rows.map(x=>x.afterM)).size===2,"M after-reflected bit remains free");
 const findings=[
 "Only the exact Foundation module is imported; nine helper declarations are copied literally with full provenance.",
 "The full29 domain keeps the same actual M/K/J/C/B/F maps, growing M clock and four nongrowing clocks.",
 "Current lowerK/J/C/B0011 and reflected0110 are explicit, distinct from the earlier1100/0011 frame.",
 "Previous M equals9 times its actual reflected carry; its current lower is that same carry.",
 "The previous reflected recurrence forces reflectedPrevious1 -> reflectedCurrent1 without adding a phase caller.",
 "B reflected0 and F6/15 rule out the special B9 boundary, so nextlowerB0 is derived.",
 "The F6 row forces K7/J15/C10/B2 with outgoing lower0110 and reflected1011.",
 "The F15 row forces K8/J16/C13/B7 with outgoing lower0110 and reflected0100.",
 "The unchanged matched-offset14 body is applied only at base0 and offsets7/8, within its exact1..8 domain.",
 "Current M remains7/16 or8/17 with its actual reflected carry, and nextlowerM equals that carry.",
 "Both original predecessor phases survive subject to the proved correlation; M after-reflected carry stays free.",
 "The12 displayed-conclusion validations are not a search, arbitrary-width completeness proof or actual history certificate.",
 "The intended index20 application still requires internal actual room20<olderN and the SAME preceding F19six branch.",
 "No actual24 source, old source suite, graph or producer is changed or replayed.",
 "Every full29 imported example applies all arguments; source0/audit1 reporting is explicit.",
 "SOURCE_ONLY_UNCOMPILED; independent source and native review remain pending."
 ];
 const out={source,audit};
 out.metadata=U.json({schema:"p196-source-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:I.module,source:H.textPin(source),audit:H.textPin(audit),source_print_axioms:0,imported_audit_print_axioms:1,endpoints:[{name:I.endpoint.name,fully_qualified_name:fq,argument_count:29,arguments:sig.names,statement:sig.source_type,literal_audit:audit}]});
 out.data=U.json({schema:"p196-support-231-conclusion-valuations-v1",scope:I.data.scope,rows,number:rows.length,necessary_implication_proof:"Ordinary Lean source; valuations validate the displayed consequence only."});
 out.provenance=U.json({schema:"p196-support-231-provenance-v1",foundation:I.foundation,literal_helpers:hs.map(x=>({name:x.name,source:x.source,copy:H.textPin(x.raw)})),matched_original:I.matched.original,scope:I.scope,history:I.history});
 out.report=U.json({schema:"p196-support-231-author-v1",status:"AUTHOR_DATA_PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,items:checks,findings_detail:findings,outputs:Object.fromEntries(Object.entries(out).map(([k,v])=>[k,H.textPin(v)])),activity:{native:0,host:0,refs:0,old_suite:0,old_census:0,actual24_edits:0}});
 return out;
}
return build(input);
