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




const checks=[];
function ck(name,condition,evidence){if(!condition)throw new Error(name);checks.push({name,status:"PASS",evidence});}
const sig=U.signature(X.dependencies.actual.raw,X.dependencies.actual.endpoint);
for(const [name,d] of Object.entries(X.dependencies)){
 const pin=H.textPin(d.raw);ck("whole input "+name,JSON.stringify(pin)===JSON.stringify(d.pin),pin);
}
ck("24 original callers",sig.names.length===24&&JSON.stringify(sig.names)===JSON.stringify(X.context.public_callers),sig.names);
ck("whole original header",sig.header===X.context.public_header,H.textPin(sig.header));
function unwrap(s){s=s.trim();for(;;){if(s[0]!=="("||s.at(-1)!==")")return s;let d=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0){end=i;break;}}if(end!==s.length-1)return s;s=s.slice(1,-1).trim();}}
function splitAnd(s){s=unwrap(s);let p=0,b=0,c=0;for(let i=0;i<s.length;i++){const a=s[i];if(a==="(")p++;else if(a===")")p--;else if(a==="[")b++;else if(a==="]")b--;else if(a==="{")c++;else if(a==="}")c--;else if(a==="∧"&&!p&&!b&&!c)return[s.slice(0,i).trim(),s.slice(i+1).trim()];}throw new Error("missing top conjunction");}
let ancestor=sig.returnType;
for(const field of X.context.ancestry_projection.split(".").slice(1))ancestor=splitAnd(ancestor)[Number(field)-1];
ck("exact inherited OlderForks projection",unwrap(ancestor)===unwrap(X.context.ancestry_type),{path:X.context.ancestry_projection,pin:H.textPin(ancestor)});
const table=JSON.parse(X.context.table_literal);
ck("literal sixteen rows",table.length===16&&table.every(r=>r.length===5),H.textPin(X.context.table_literal));
for(let i=0;i<table.length;i++)ck("retained outer row "+i,table[i][0]===10,table[i]);
ck("expanded prior audit contains exact table",X.dependencies.expanded_ancestor_audit.raw.includes(X.context.table_literal),X.dependencies.expanded_ancestor_audit.pin);
ck("named membership is in exact inherited type",X.context.ancestry_type.includes("wordPrefix (columnSum m N) 5 ∈ OldestFiveIncomingFork.forkSources"),"The proof expands this membership before extracting the first coefficient.");
ck("SAME actual M join",X.fragments.oldest_join.includes("(orbit 196 (t-8)) m0 m N0 N hm0 hm")&&X.fragments.oldest_join.includes("(hSameMColumns 0 (by omega)).symm.trans hOldMOuter"),"Canonical column equality joins old m0 to retained current m; function identity is not assumed.");
ck("all sixteen equality alternatives handled",(X.fragments.oldest_join.match(/ h \|/g)||[]).length===15,"One branch per literal row, each projected with getD 0 0.");
const helperNames=["same_canonical_next_columns","same_canonical_next_width","same_actual_previous_step","equal_next_width_carry_zero","growing_next_width_carry_one"];
ck("all five helper bodies literal",helperNames.map(n=>U.decl(X.dependencies.actual.raw,n)).join("\n")===X.fragments.canonical_helpers,helperNames);
ck("all five canonical map blocks literal",X.dependencies.actual.raw.includes(X.fragments.canonical_edges),H.textPin(X.fragments.canonical_edges));
for(const edge of ["hMK","hKJ","hJC","hCB","hBF"])ck("complete actual map "+edge,X.fragments.canonical_edges.includes("have "+edge+" : ∀ i, i<N+1"),edge);
for(const clock of ["hMGrow","hKNG","hJNG","hCNG","hBNG"])ck("actual clock "+clock,X.fragments.canonical_edges.includes("have "+clock+" : carry"),clock);
ck("derived room from original midpoint",X.fragments.setup.startsWith("  have hN : 16≤N := by omega"),"matchedStop=8 and 2*matchedStop≤N.");
ck("time bound comes from actual numeric width",X.fragments.setup.includes("DecimalWidthGrowth.numeric196_width_bounds t")&&X.fragments.setup.includes("have ht : 8≤t"),"No added time caller.");
const ps=U.signature(X.dependencies.ports.raw,X.dependencies.ports.endpoint);
const cs=U.signature(X.dependencies.corridor.raw,X.dependencies.corridor.endpoint);
for(const [key,s,n]of[["ports31",ps,31],["corridor30",cs,30]]){
 const rows=X.context.argument_maps[key];ck(key+" complete argument order",rows.length===n&&JSON.stringify(rows.map(x=>x[0]))===JSON.stringify(s.names),rows);
 for(let z=0;z<rows.length;z++)ck(key+" bound "+z,typeof rows[z][1]==="string"&&rows[z][1].length>0,{parameter:rows[z][0],actual:rows[z][1]});
}
ck("prior Pal projection adjustment",X.fragments.entry_preparation.includes("hExisting.1.1.1.2.2.2.2 hAtEight"),"Three preserved wrappers precede the b9e26 Pal result.");
ck("both M8 phases retained",!X.fragments.entry_preparation.includes("hM8")&&!X.fragments.ports_and_finite.includes("hM8"),X.scope.preserved_phases);
ck("F9=8 remains a conclusion guard",X.fragments.ports_and_finite.includes("hPorts.2.2.2 hF9Eight"),"No original caller is added.");
ck("complete small and eight projections",X.fragments.ports_and_finite.includes("hPorts.1.2.1 (by omega)")&&X.fragments.ports_and_finite.includes("hPorts.2.1 (by omega)"),"M10=9, lowM11=1, backM11=0 and K/J frame.");
ck("lower frame 0100",X.fragments.ports_and_finite.includes("carry (columnSum k K) 11=0 ∧ carry (columnSum j J) 11=1 ∧")&&X.fragments.ports_and_finite.includes("carry (columnSum c C) 11=0 ∧ carry (columnSum b B) 11=0"),"All four exact same-row carries.");
ck("reflected frame 1011",X.fragments.ports_and_finite.includes("backCarry (columnSum k K) (N+1) 11=1 ∧")&&X.fragments.ports_and_finite.includes("backCarry (columnSum j J) (N+1) 11=0 ∧")&&X.fragments.ports_and_finite.includes("backCarry (columnSum c C) (N+1) 11=1 ∧")&&X.fragments.ports_and_finite.includes("backCarry (columnSum b B) (N+1) 11=1"),"No reflected M inner bit is invented.");
ck("new finite caller has no outer premise",!cs.names.includes("hOuterNotNine"),"The 30-input successor derives the inequality from M growth and K nongrowth.");
ck("outer evidence still derived separately",X.fragments.oldest_join.includes("have hMOuter : columnSum m N 0=10"),"The exact older table join requested for the actual witness remains explicit.");
ck("new stop distinguished",X.fragments.ports_and_finite.includes("not the original matchedStop"),"The new existential cut is not identified with the existing selected stop.");
ck("six total point families",X.scope.repeat_families===1&&X.scope.terminal_families===5,X.scope);
const preamble="/- SOURCE_FRAGMENT_ONLY_UNCOMPILED. This is an additive proof fragment for the sole actual24 owner.\nRequired local context is recorded in CALLER_LEDGER.json. It does not replace or modify the f100 source.\nThe original matchedStop and all eight witnesses remain unchanged. -/\n\n";
const fragment=preamble+X.fragments.setup+"\n"+X.fragments.canonical_edges+"\n"+X.fragments.oldest_join+"\n"+X.fragments.entry_preparation+"\n"+X.fragments.ports_and_finite;
ck("fragment contains no placeholder proof",!/(sorry|admit|axiom|unsafe)/.test(fragment),"No Lean execution or standalone theorem claim.");
const findings=[
"Original public 24 callers are preserved literally in the ledger.",
"The fragment requires the existing rich group3/F6/Pal/stop8/F8=10/F9=8 conclusion context.",
"The inherited OlderForks projection is identified by an exact conjunction path in f100.",
"The named old table is expanded to its existing sixteen literal rows before the coefficient projection.",
"The old canonical M and retained current M are joined only through canonical_columns_agree.",
"The five complete same-row maps and all five clocks are inherited literal constructions.",
"Midpoint gives 16≤N, hence every new column10/11 map is in range.",
"The full31 port application supplies the complete i=11 entry frame.",
"The new full30 finite theorem does not require an extra outer caller.",
"The separate M0=10 join remains available to the actual owner.",
"The finite exit is distinct from the original matchedStop and preserves all earlier complete rows.",
"The five terminal families and free reflected M boundary are retained.",
"No actual24 source, native evidence, accepted ledger or branch ref was changed.",
"The source fragment remains uncompiled; final actual integration belongs to Direct.",
"An input-display-only type error occurred before remote publication; it is recorded without a source correction."
];
const ledger={schema:"p196-same-m-nine-corridor-caller-ledger-v1",status:X.status,actual_parent:{module:X.dependencies.actual.module,endpoint:X.dependencies.actual.endpoint,source:X.dependencies.actual.pin,header:sig.header,argument_count:24,arguments:sig.names},context:X.context,ports:{source:X.dependencies.ports.pin,endpoint:X.dependencies.ports.endpoint,complete_type:ps.source_type},corridor:{source:X.dependencies.corridor.pin,endpoint:X.dependencies.corridor.endpoint,complete_type:cs.source_type},scope:X.scope};
const bindings={schema:"p196-same-m-nine-corridor-bindings-v1",dependencies:Object.fromEntries(Object.entries(X.dependencies).map(([k,v])=>[k,{pin:v.pin,module:v.module,endpoint:v.endpoint,packet:v.packet}])),fragment:H.textPin(fragment),helpers:H.textPin(X.fragments.canonical_helpers),fragment_sources:Object.fromEntries(Object.entries(X.fragments).map(([k,v])=>[k,H.textPin(v)])),preexecution_history:X.preexecution_history};
const report={schema:"p196-same-m-nine-corridor-author-v1",status:"PASS_SOURCE_FRAGMENT_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,actions:{native:0,host:0,refs:0,census:0,actual_source_changes:0}};
return{fragment,helpers:X.fragments.canonical_helpers,ledger:U.json(ledger),bindings:U.json(bindings),report:U.json(report)};
