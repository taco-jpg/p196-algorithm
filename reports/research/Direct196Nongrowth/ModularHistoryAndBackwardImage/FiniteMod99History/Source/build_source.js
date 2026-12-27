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
 const checks=[],findings=[],C=s=>s.replace(/\s+/g,"");
 function ck(name,passed,evidence){checks.push({name,passed:!!passed,...(evidence===undefined?{}:{evidence})});if(!passed)throw Error(name);}
 function pin(raw,want,label){const p=H.textPin(raw);for(const k of["bytes","sha256","git_blob"])ck(label+" "+k,p[k]===want[k]);}
 pin(I.data_report_raw,I.pins.data,"fixed mod11 DATA");pin(I.modular_report_raw,I.pins.modular_data,"fixed modular DATA");
 pin(I.original_witness_source_raw,I.pins.original_witness,"reviewed proof-pattern source");pin(I.original_witness_review_raw,I.pins.original_independent_review,"independent502 report");pin(I.foundation_raw,I.pins.foundation,"Foundation");
 const data=JSON.parse(I.data_report_raw),mod=JSON.parse(I.modular_report_raw),w=data.witnesses[0],rows=w.rows,names=rows.map(r=>r.name);
 ck("one exact finite witness",data.status==="EXACT_MOD11_COMPATIBLE_FINITE_HISTORY"&&data.witnesses.length===1&&rows.length===13);
 ck("all source-only boundaries retained",data.scope.new_graph_states===0&&data.scope.new_graph_edges===0&&data.scope.native===0&&data.cycle_route_executed===false);
 ck("all exact modular rows aligned",mod.rows.length===13&&mod.rows.every((r,i)=>r.integer===rows[i].integer&&r.index===i));
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function reverse(n){let r=0n;for(let x=n;x>0n;x/=10n)r=10n*r+x%10n;return r;}
 function value(ds){let n=0n,p=1n;for(const d of ds){n+=BigInt(d)*p;p*=10n;}return n;}
 const oldCan=I.original_witness_source_raw.match(/private theorem canX0[\s\S]*?:= by\n([\s\S]*?)\n\nprivate theorem rowX0/);
 ck("reviewed canonical proof pattern held",!!oldCan);
 const api=JSON.parse(I.foundation_api_raw);
 for(const a of api)ck("exact Foundation API "+a.name,I.foundation_raw.slice(a.offset,a.offset+a.body.length)===a.body);
 const modBy=Object.fromEntries(mod.rows.map(r=>[r.index,r]));
 const rowType=(r,i)=>{
   const m=modBy[i],q="q"+r.name;
   return `Canonical ${r.integer} digits${r.name} ${r.width} ∧\n    Admissible ${r.width} ${q} ∧\n    (List.range ${r.width}).map ${q} = ${JSON.stringify(r.q)} ∧\n    (List.range ${r.width+1}).map (carry ${q}) = ${JSON.stringify(r.carry)} ∧\n    (List.range ${r.width+1}).map (fun i => backCarry ${q} ${r.width} i) = ${JSON.stringify(r.back)} ∧\n    ${r.integer} % 3 = ${m.mod3} ∧ ${r.integer} % 9 = ${m.mod9} ∧\n    ${r.integer} % 11 = 0 ∧ ${r.integer} % 99 = ${m.mod99} ∧\n    DecimalDigits.value ${q} ${r.width} % 11 = 0`;
 };
 let source=`import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED. One fixed positive thirteen-row finite history.
Every canonical digit, folded column, lower/reflected carry and mod3/9/11/99
residue is explicit. The first K-non9 column at or after7 is15, the exact
midpoint of M-width30. The saved graph supplied a path; this certificate uses
only exact Foundation APIs and ordinary kernel arithmetic on fixed values.
No actual196 reachability, actual time, backward predecessor, periodic orbit
or arbitrary-width realization is asserted. Native verification is pending.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
namespace ${I.module}

`;
 for(let i=0;i<rows.length;i++){
  const r=rows[i],m=mod.rows[i],n=BigInt(r.integer),ds=r.integer.split("").reverse().map(Number);
  ck("exact canonical digits "+r.name,same(ds,r.digits_little_endian)&&ds.length===r.width&&ds[ds.length-1]>0);
  ck("exact folded word "+r.name,same(ds.map((d,j)=>d+ds[ds.length-1-j]),r.q));
  ck("admissible full word "+r.name,r.q[0]>0&&r.q.every((v,j)=>v>=0&&v<=18&&v===r.q[r.width-1-j]&&(j!==r.width-1-j||v%2===0)));
  const carry=[0];for(const a of r.q)carry.push(Math.floor((a+carry[carry.length-1])/10));
  ck("exact lower/reflected carries "+r.name,same(carry,r.carry)&&same(carry.slice().reverse(),r.back));
  ck("exact four integer residues "+r.name,[3,9,11,99].every(d=>Number(n%BigInt(d))===m["mod"+d])&&m.mod3!==0&&m.mod11===0);
  ck("exact folded value mod11 "+r.name,value(r.q)%11n===0n);
  if(i<12)ck("exact arithmetic next step "+r.name,n+reverse(n)===BigInt(rows[i+1].integer)&&value(r.q)===BigInt(rows[i+1].integer));
  const digitsDef=`def digits${r.name} : Nat → Nat\n`+ds.map((d,j)=>`  | ${j} => ${d}`).join("\n")+"\n  | _ => 0\n";
  const canonicalProof=`  refine ⟨by decide, ?_, by decide, by decide⟩\n  have hDigits : ∀ i : Fin ${r.width}, digits${r.name} i ≤ 9 := by decide\n  intro i hi\n  exact hDigits ⟨i, hi⟩`;
  const transformedPattern=oldCan[1].replace(/digitsX0/g,"digits"+r.name).replace(/\b25\b/g,String(r.width));
  ck("canonical proof pattern transport "+r.name,C(canonicalProof)===C(transformedPattern));
  source+=digitsDef+`\ndef q${r.name} : Nat → Nat := columnSum digits${r.name} ${r.width}\n\nprivate theorem can${r.name} : Canonical ${r.integer} digits${r.name} ${r.width} := by\n${canonicalProof}\n\n`;
  source+=`private theorem row${r.name} :\n    ${rowType(r,i)} := by\n  exact ⟨can${r.name}, NormalizationBridge.canonical_admissible ${r.integer} digits${r.name} ${r.width} can${r.name}, ${Array(8).fill("by decide").join(", ")}⟩\n\n`;
 }
 for(let i=0;i<12;i++){
  const r=rows[i],next=rows[i+1];
  source+=`private theorem step${r.name} : Lychrel196.step ${r.integer} = ${next.integer} := by\n  exact (FoldedDecimal.step_eq_word_value ${r.integer} digits${r.name} q${r.name} ${r.width}\n    can${r.name} (fun _ _ => rfl)).trans (by decide)\n\n`;
 }
 const seed=rows[0].integer,cut=w.first_K_non_nine,N=w.N,M=rows[4],seedMod=mod.rows[0];
 ck("fixed positive seed with compatible mod99",BigInt(seed)>0n&&seed!=="196"&&seedMod.mod3===1&&seedMod.mod9===7&&seedMod.mod11===0&&seedMod.mod99===88);
 for(let i=0;i<13;i++){
  source+=`private theorem orbit_${i} : orbit ${seed} ${i} = ${rows[i].integer} := by\n`;
  source+=i===0?"  rfl\n\n":`  change Lychrel196.step (orbit ${seed} ${i-1}) = ${rows[i].integer}\n  exact (congrArg Lychrel196.step orbit_${i-1}).trans step${rows[i-1].name}\n\n`;
 }
 const finiteType=`∀ k, k ≤ 12 → orbit ${seed} k % 11 = 0 ∧\n      orbit ${seed} k % 99 = (88 * 2^k) % 99`;
 source+=`private theorem finite_modular_trace :\n    ${finiteType} := by\n  intro k hk\n  have hCases : ${Array.from({length:13},(_,i)=>"k = "+i).join(" ∨ ")} := by omega\n  rcases hCases with ${Array(13).fill("rfl").join(" | ")}\n`;
 for(let i=0;i<13;i++){
  ck("closed finite mod99 formula "+i,mod.rows[i].mod99===Number((88n*(2n**BigInt(i)))%99n));
  source+=`  · exact ⟨(congrArg (fun n : Nat => n % 11) orbit_${i}).trans (by decide),\n      (congrArg (fun n : Nat => n % 99) orbit_${i}).trans (by decide)⟩\n`;
 }
 source+="\n";
 const historyType=`0 < ${seed} ∧ ${seed} ≠ 196 ∧\n    ${seed} % 3 = 1 ∧ ${seed} % 9 = 7 ∧\n    ${seed} % 11 = 0 ∧ ${seed} % 99 = 88 ∧\n    (`+rows.map((r,i)=>`orbit ${seed} ${i} = ${r.integer}`).join(" ∧\n      ")+`) ∧\n    (${finiteType})`;
 const realizationType=rows.map((r,i)=>"("+rowType(r,i)+")").join(" ∧\n    ");
 const prefixSpecs=[["X",6],["W",6],["V",6],["S",6],["M",6],["K",7],["J",7],["C",7],["B",7],["F",7],["D",12]];
 const rowBy=Object.fromEntries(rows.map(r=>[r.name,r]));
 const centerParts=prefixSpecs.map(([name,length])=>`(List.range ${length}).map q${name} = ${JSON.stringify(rowBy[name].q.slice(0,length))}`);
 centerParts.push("["+rows.slice(0,12).map(r=>`carry q${r.name} ${r.width}`).join(",")+"] = "+JSON.stringify(I.expected_clock||[1,0,0,0,1,0,0,0,0,1,1,1]));
 for(const [name,index,value]of[["M",6,12],["M",7,15],["F",5,6],["K",5,12],["D",5,14]]){ck("retained exact point "+name+index,rowBy[name].q[index]===value);centerParts.push(`q${name} ${index} = ${value}`);}
 const beforeIndex=centerParts.length;
 centerParts.push(`(∀ i, 7 ≤ i → i < ${cut} → qK i = 9)`,`qK ${cut} ≠ 9`);
 for(const[name,v]of[["K",6],["J",14],["C",8],["B",18],["F",16]]){ck("same central tuple "+name,rowBy[name].q[cut]===v);centerParts.push(`q${name} ${cut} = ${v}`);}
 centerParts.push(`qM ${cut-1} = 12`,`qM ${cut} = 12`,`carry qM ${cut} = 1`,`carry qM ${cut+1} = 1`,`backCarry qM ${N} ${cut} = 1`,`2*${cut} = ${N}`,`${cut} < ${N}-5`,`DecimalDigits.value qX ${rows[0].width} % 11 = 0`,`${seed} % 99 = 88`);
 ck("same central M equality and carries",M.q[cut-1]===12&&M.q[cut]===12&&M.carry[cut]===1&&M.carry[cut+1]===1&&M.back[cut]===1);
 ck("first K exit exact domain",rowBy.K.q[6]===9&&Array.from({length:cut-7},(_,j)=>rowBy.K.q[j+7]).every(v=>v===9)&&rowBy.K.q[cut]!==9&&2*cut===N&&cut<N-5);
 ck("full clock",rows.slice(0,12).map(r=>r.grow).join("")==="100010000111");
 const centerType=centerParts.join(" ∧\n    "),types=[historyType,realizationType,centerType];
 source+=`theorem ${I.endpoints[0]} :\n    ${historyType} := by\n  exact ⟨${Array(6).fill("by decide").join(", ")},\n    ⟨${rows.map((r,i)=>"orbit_"+i).join(", ")}⟩, finite_modular_trace⟩\n\n`;
 source+=`theorem ${I.endpoints[1]} :\n    ${realizationType} := by\n  exact ⟨${names.map(n=>"row"+n).join(", ")}⟩\n\n`;
 source+=`theorem ${I.endpoints[2]} :\n    ${centerType} := by\n  have hBefore : ∀ i, 7 ≤ i → i < ${cut} → qK i = 9 := by\n    have hFinite : ∀ i : Fin ${cut}, 7 ≤ i.val → qK i.val = 9 := by decide\n    intro i hLow hHigh\n    exact hFinite ⟨i, hHigh⟩ hLow\n  exact ⟨${centerParts.map((_,i)=>i===beforeIndex?"hBefore":"by decide").join(", ")}⟩\n\n`;
 source+=I.endpoints.map(n=>"#print axioms "+n).join("\n")+`\nend ${I.module}\n`;
 let audit=`import ${I.module}\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\nopen Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap\nopen ${I.module}\n\n`;
 for(let i=0;i<3;i++)audit+=`example :\n    ${types[i]} := ${I.endpoints[i]}\n\n`;
 audit+=I.endpoints.map(n=>`#check @${I.module}.${n}\n#print axioms ${I.module}.${n}`).join("\n")+"\n";
 for(let i=0;i<3;i++){
  ck("whole public type exact "+I.endpoints[i],source.includes(`theorem ${I.endpoints[i]} :\n    ${types[i]} := by`));
  ck("literal imported audit exact "+I.endpoints[i],audit.includes(`example :\n    ${types[i]} := ${I.endpoints[i]}`));
  ck("full name and axiom query "+I.endpoints[i],audit.includes(`#check @${I.module}.${I.endpoints[i]}`)&&audit.includes(`#print axioms ${I.module}.${I.endpoints[i]}`));
 }
 ck("only Foundation import",same([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]));
 ck("exact three zero-argument public endpoints",same([...source.matchAll(/^theorem (\w+)\s*:/gm)].map(x=>x[1]),I.endpoints));
 ck("no unsafe proof mechanism",!/\b(sorry|admit|axiom|native_decide|implemented_by|unsafe|run_tac)\b/.test(source.replace(/\/-[\s\S]*?-\//g,"")));
 ck("all13 numeric canonical rows retained",names.every(n=>source.includes("private theorem row"+n+" :")));
 ck("all12 numeric steps retained",names.slice(0,12).every(n=>source.includes("private theorem step"+n+" :")));
 findings.push(
  "One exact saved-parent path supplies a finite history; no graph state or edge was regenerated.",
  "The new X word uses the third frozen prefix and is distinct from the two mod11-obstructed old words.",
  "The seed and current have residues mod3=1, mod9=7, mod11=0 and mod99=88.",
  "Every one of13 canonical rows exposes all four integer residues and folded value mod11 zero.",
  "All12 arithmetic steps are explicit Foundation applications on the same canonical digits and folded words.",
  "The 13 orbit equalities use primitive recursion and congrArg; no unbounded reverseFuel evaluation is used by decide.",
  "The finite modular trace uses13 explicit bounded Nat cases and the same proved orbit equalities.",
  "The exact first K-non9 position at or after7 is15 with M-width30.",
  "The center tuple is6/14/8/18/16 and M14=M15=12, with all three matched center carries1.",
  "The entire clock100010000111 and current D prefix are literal conclusion fields.",
  "The only project import is Foundation; the earlier finite source supplies a reviewed proof pattern rather than a native-accepted dependency.",
  "All three public endpoints have zero arguments and complete literal imported audits.",
  "All fixed modular facts are retained; no actual196 time or reachability is inferred.",
  "Ordinary kernel decide is used only on fixed finite arithmetic; source compilation and actual axiom output remain pending.",
  "No backward predecessor, recurrent orbit, complete graph or arbitrary-width realization claim is made."
 );
 const metadata={schema:"p196-mod99-finite-center-endpoints-v1",module:I.module,status:"SOURCE_ONLY_UNCOMPILED",source:H.textPin(source),audit:H.textPin(audit),literal_imports:["P196.Foundations.LychrelDigitSums"],full_endpoints:3,endpoints:I.endpoints.map((name,i)=>({name,fully_qualified_name:I.module+"."+name,explicit_arguments:0,complete_type:types[i],literal_audit_example:`example :\n    ${types[i]} := ${name}`})),native_acceptance:null};
 const report={schema:"p196-mod99-finite-center-author-data-review-v1",status:"PASS_AUTHOR_SOURCE_ONLY",checks,passed:checks.length,findings,findings_count:findings.length,source:H.textPin(source),audit:H.textPin(audit),seed,current:rows[12].integer,clock:w.clock,first_K_exit:cut,N,source_only:true,native:0,graph_census:0,actual196_reachability_claim:false};
 const provenance={schema:"p196-mod99-finite-center-provenance-v1",data:I.pins.data,modular_data:I.pins.modular_data,original_source_pattern:I.pins.original_witness,pattern_independent_review:I.pins.original_independent_review,foundation:I.pins.foundation,data_reproduction:I.pins.data_reproduction,native:false,actual_time_unbound:true,exact_source_scope:I.scope};
 const files={"GroupThreeModNinetyNineFiniteCenterWitness.lean":source,"ImportedAudit.lean":audit,"ENDPOINTS.json":U.json(metadata),"EXACT_ROWS.json":U.json({rows,steps:w.steps,modular_rows:mod.rows,path_state_ids:w.path_state_ids,ending_edge:w.ending_edge}),"PROVENANCE.json":U.json(provenance),"AUTHOR_REVIEW.json":U.json(report),"FOUNDATION_API.json":I.foundation_api_raw};
 return {source,audit,metadata,report,files};
}
