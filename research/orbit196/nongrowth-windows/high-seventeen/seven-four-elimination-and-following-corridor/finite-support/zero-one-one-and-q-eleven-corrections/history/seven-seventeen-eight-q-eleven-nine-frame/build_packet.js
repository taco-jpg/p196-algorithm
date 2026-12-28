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






const I=input,items=[];
function ok(label,value,detail=null){if(!value)throw Error(label);items.push({label,pass:true,...(detail===null?{}:{detail})});}
U.exactPin(I.primitive_source.raw,I.primitive_source.pin,"primitive source");
U.exactPin(I.matched.raw,I.matched.pin,"matched carrier");
const helpers=[...I.primitive_source.names.map(name=>({name,raw:U.decl(I.primitive_source.raw,name),source:I.primitive_source.pin})),...I.matched.helper_names.map(name=>({name,raw:U.decl(I.matched.raw,name),source:I.matched.pin}))];
ok("eight distinct literal helpers",helpers.length===8&&new Set(helpers.map(x=>x.name)).size===8);
for(const h of helpers)ok("literal helper "+h.name,h.raw===U.decl(h.source.git_blob===I.primitive_source.pin.git_blob?I.primitive_source.raw:I.matched.raw,h.name));
const source="import P196.Foundations.LychrelDigitSums\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\nnamespace "+I.module+"\n\nopen Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nopen Direct196Nongrowth\n\n"+helpers.map(h=>h.raw.trimEnd()).join("\n\n")+"\n\n"+I.header+" := "+I.proof+"\nend "+I.module+"\n";
U.balanced(source);const sig=U.signature(source,I.name);
ok("full42 exact header",sig.names.length===42&&I.arity===42&&sig.header.trim()===I.header.trim(),sig.names);
ok("nine SAME functions",sig.names.slice(0,9).join(",")==="f,a,e,d,u,r,q,s,v");
ok("all eight actual maps",["hFA","hAE","hED","hDU","hUR","hRQ","hQS","hSV"].every(x=>sig.names.includes(x)));
ok("all eight clocks",["hFGrow","hAGrow","hEGrow","hDNG","hUNG","hRNG","hQGrow","hSNG"].every(x=>sig.names.includes(x)));
ok("strict room",I.header.includes("(hRoom : 0<i ∧ i<N)"));
ok("no extra guard caller",!sig.names.some(x=>/Guard|Not|Small|Bound/.test(x)));
ok("no M or K caller",!sig.names.includes("m")&&!sig.names.includes("k"));
ok("seven literal matched applications",(I.proof.match(/physical_matched_growing_offset /g)||[]).length===7);
ok("Q offset2-to7",I.proof.includes("physical_matched_growing_offset q (N+3) i 2 7 1"));
ok("derived A and E lower bounds",I.proof.includes("hALower : 7≤a i")&&I.proof.includes("hELower : 7≤e i"));
ok("derived S upper bound",I.proof.includes("hSUpper : s i≤11"));
ok("explicit S-next0/1 partition",I.proof.includes("rcases hSNextCases with hZero | hOne <;> omega"));
ok("explicit Q reflected0/1 partition",I.proof.includes("rcases hQCases with hQBack | hQBack"));
ok("explicit R and U carry partitions",(I.proof.match(/rcases hRNextCases/g)||[]).length===2&&(I.proof.match(/rcases hUNextCases/g)||[]).length===2);
ok("no proof placeholders",!/(^|\W)(sorry|admit|native_decide)(\W|$)/.test(source));
ok("Foundation-only",source.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Foundations.LychrelDigitSums");
const literal="example "+sig.source_type+" := by\n  exact @"+I.module+"."+I.name+" "+sig.names.join(" ")+"\n";
const audit="import "+I.module+"\n\nset_option autoImplicit false\nset_option Elab.async false\n\nopen P196\nopen P196.Lychrel196 P196.DecimalDigits P196.FoldedDecimal\nopen P196.DecimalZeroGap P196.OverflowCarryNormalization\nopen P196.Direct196Nongrowth\n\n"+literal+"\n#print axioms "+I.module+"."+I.name+"\n";
U.balanced(audit);
ok("fully applied full42 audit",literal.trimEnd().endsWith("exact @"+I.module+"."+I.name+" "+sig.names.join(" ")));
ok("source0 audit1 reports",(source.match(/^#print axioms /gm)||[]).length===0&&(audit.match(/^#print axioms /gm)||[]).length===1);
const qsv=[],qsv_trials=[];
for(let q=0;q<=18;q++)for(let aq=0;aq<=1;aq++)for(let as=0;as<=1;as++)for(let av=0;av<=1;av++){
  const ql=Math.floor((q+1)/10),qb=Math.floor((q+aq)/10),s=q+12+qb-10*(ql+1),sl=Math.floor(s/10),v=2*s+as-10*(sl+1),vl=Math.floor(v/10);
  const pass=s>=0&&s<=18&&v>=0&&v<=18&&Math.floor((s+as)/10)===1&&Math.floor((v+av)/10)===1;
  qsv_trials.push({q,aq,as,av,s,v,pass});
  if(pass)qsv.push({q,s,v,next_low:{q:ql,s:sl,v:vl},back:{q:qb,s:1,v:1},after:{q:aq,s:as,v:av}});
}
ok("complete152 QSV inputs",qsv_trials.length===152);
ok("four necessary QSV states",qsv.length===4);
for(const r of qsv)ok("QSV reduction "+qsv.indexOf(r),r.s===9&&r.v===9&&r.next_low.s===0&&r.next_low.v===0&&r.after.s===1&&r.after.v===1&&(r.q===7||r.q===16)&&r.q===7+9*r.back.q&&r.next_low.q===r.back.q,r);
const stages=[{name:"Q/S/V",considered:qsv_trials.length,rows:qsv}];
let rows=qsv;
function inverseNG(input,outKey,inKey,low,back){
  const out=[];let considered=0;
  for(const row of input)for(let x=0;x<=18;x++)for(let after=0;after<=1;after++){
    considered++;const next=Math.floor((x+low)/10);
    if(Math.floor((x+after)/10)!==back)continue;
    if(2*x+low+after-10*(next+back)!==row[outKey])continue;
    out.push({...row,[inKey]:x,next_low:{...row.next_low,[inKey]:next},back:{...row.back,[inKey]:back},after:{...row.after,[inKey]:after}});
  }
  stages.push({name:inKey+"->"+outKey,considered,rows:out});return out;
}
rows=inverseNG(rows,"q","r",1,0);rows=inverseNG(rows,"r","u",1,0);rows=inverseNG(rows,"u","d",1,1);
ok("four necessary D/U/R/Q states",rows.length===4);
function inverseG(input,outKey,inKey,previous,low,previousBack,derivedLower){
  const out=[];let considered=0;
  for(const row of input)for(let x=0;x<=18;x++)for(let after=0;after<=1;after++){
    considered++;const next=Math.floor((x+low)/10),back=Math.floor((x+after)/10);
    if(x<derivedLower)continue;
    if(x+previous+low+back-10*(next+previousBack)!==row[outKey])continue;
    out.push({...row,[inKey]:x,next_low:{...row.next_low,[inKey]:next},back:{...row.back,[inKey]:back},after:{...row.after,[inKey]:after}});
  }
  stages.push({name:inKey+"->"+outKey,considered,derived_lower:derivedLower,rows:out});return out;
}
rows=inverseG(rows,"d","e",8,0,0,7);rows=inverseG(rows,"e","a",17,1,1,7);rows=inverseG(rows,"a","f",7,0,0,0);
ok("sixty-four complete necessary local states",rows.length===64);
for(const [idx,r]of rows.entries()){
  const x=I.branch_constants[r.back.q];
  ok("correlated complete row "+idx,r.a===x.a&&r.e===x.e&&r.d===x.d&&r.u===x.u&&r.r===x.r&&r.q===x.q&&r.f===x.fbase+9*r.back.f&&r.next_low.f===r.back.f&&r.next_low.a===1&&r.next_low.e===1&&r.next_low.d===1&&r.next_low.u===0&&r.next_low.r===0&&r.next_low.q===x.qbit&&r.back.a===1&&r.back.e===1&&r.after.d===0&&r.after.u===0&&r.after.r===x.rAfter,r);
}
const fvals=[...new Set(rows.map(x=>x.f))].sort((a,b)=>a-b);
ok("both wrapped F pairs retained",JSON.stringify(fvals)==="[5,6,14,15]");
for(const k of ["f","a","e","q"])ok("actual after-"+k+" remains free",new Set(rows.map(x=>x.after[k])).size===2);
const data={schema:"p196-support-237-local-balances-v1",status:"NECESSARY_LOCAL_VALUATIONS_ONLY",algorithm:I.algorithm,qsv_trials,stages,final_rows:rows,f_values:fvals,necessary_states:rows.length,completeness:"Each actual q and its actual reflected-after Q/S/V bits appears in the152 terminal inputs; each preceding coefficient and its one actual after-bit appears in the exact inverse cells. The only extra scalar filters A>=7 and E>=7 are derived inside the ordinary Lean proof. This is a new local transfer check, not a whole-word or orbit search.",actual_realization_claim:false,old_producers:0};
const metadata={schema:"p196-support-237-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:I.module,source:H.textPin(source),audit:H.textPin(audit),source_print_axioms:0,imported_audit_print_axioms:1,endpoints:[{name:I.name,fully_qualified_name:I.module+"."+I.name,argument_count:42,arguments:sig.names,statement:sig.source_type,literal_example:literal}]};
const provenance={schema:"p196-support-237-provenance-v1",status:"SOURCE_ONLY_UNCOMPILED",foundation:I.foundation,helpers:helpers.map(h=>({name:h.name,source:h.source,body:H.textPin(h.raw)})),matched_original:I.matched.original,matched_old_classification_replays:0,scope:I.scope,ordinary_proof:"Actual S/V reflected-one recurrences and Q previous11 force S=V9. The literal matched14 result gives Q7/16; exact NG balances invert D/U/R, and three literal matched calls return the correlated F/A/E values. All ordinary maps and room remain explicit.",native:0};
const findings=[
"Full42 exposes all nine SAME functions and exact four widths.",
"All eight growth/nongrowth clocks and actual maps are explicit.",
"The room is0<i<N with no added future room premise.",
"Previous F/A/E7/17/8 and previous reflected010 are unchanged.",
"Current lowerFAEDURQSV010111100 is explicit.",
"Current reflectedDURSV10011 is explicit.",
"Previous Q11/back1 is retained.",
"The current S/V frame derives S=V9 without an additional guard.",
"Both S/V next lower carries are0 and both next reflected carries1.",
"The existing matched14 helper is copied literally and used seven times.",
"Q reflected0 gives A12/E11/D10/U1/R3/Q7/F5-or14.",
"Q reflected1 gives A13/E12/D11/U3/R7/Q16/F6-or15.",
"All three nongrowing following carries are correlated in each branch.",
"F/A/E/Q reflected-after bits remain free.",
"The64 necessary local states preserve all four F coefficients.",
"No complete-word realization or actual196 occurrence is inferred.",
"No M8 phase is removed or replaced.",
"Foundation is the sole import and the full42 audit is completely applied.",
"Code/input precede two intended deterministic author executions.",
"Direct386 owns the eventual actual24 joins; no actual caller has been changed."
];
const report={schema:"p196-support-237-author-report-v1",status:"AUTHOR_DATA_PASS_SOURCE_ONLY_UNCOMPILED",checks:items.length,findings:findings.length,items,findings_detail:findings,arithmetic:{stage_counts:stages.map(s=>({name:s.name,considered:s.considered,necessary:s.rows.length})),necessary_states:rows.length,f_values:fvals},outputs:{source:H.textPin(source),audit:H.textPin(audit)},activity:{native:0,host:0,refs:0,old_classifier:0,old_producers:0,actual24_edits:0}};
return {source,audit,metadata:U.json(metadata),data:U.json(data),provenance:U.json(provenance),report:U.json(report)};
