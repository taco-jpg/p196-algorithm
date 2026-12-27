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




function buildFourteenCertificate(I) {
 const checks=[];const ck=(name,v,evidence=null)=>{checks.push({name,passed:!!v,evidence});if(!v)throw new Error(name);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),lst=a=>"["+a.join(",")+"]";
 for(const [name,key] of [["data_report","data_report_raw"],["data_reproduction","data_reproduction_raw"],["foundation","foundation_raw"],["prior_certificate_source","prior_certificate_source_raw"]])
   ck("Exact complete "+name,H.textPin(I[key]).git_blob===I.pins[name].git_blob);
 const R=JSON.parse(I.data_report_raw),w=R.witnesses[0],rows=w.rows,names=rows.map(r=>r.name),seed=rows[0].integer,last=rows.at(-1).integer,N=w.N,cut=w.first_K_non_nine;
 ck("Exactly one saved positive witness",R.status==="EXPLICIT_FOURTEEN_ROW_MOD99_HISTORY"&&R.witnesses.length===1);
 ck("Fourteen fixed rows and thirteen steps",rows.length===14&&w.steps.length===13);
 ck("Expected exact saved candidate",w.ending_edge===1765&&w.prefix_index===2&&R.new_targets===30&&R.inverse_runs===7);
 ck("Expected full row order",eq(names,["Y","X","W","V","S","M","K","J","C","B","F","A","E","D"]));
 ck("Explicit failed candidate differs",rows[1].q[8]===1);
 ck("Exact intended center",N===54&&cut===27&&eq(w.center_tuple,[6,14,8,18,16]));
 const val=a=>{let n=0n;for(let i=a.length-1;i>=0;i--)n=n*10n+BigInt(a[i]);return n;};
 const rev=n=>BigInt(n.toString().split("").reverse().join(""));
 const cols=d=>d.map((v,i)=>v+d[d.length-1-i]);
 const rowTypes={},rowProofs={},parts=[];
 for(let ri=0;ri<rows.length;ri++){
  const r=rows[ri],name=r.name,ds=r.digits,q=r.q,L=r.width,n=BigInt(r.integer);
  ck("Canonical exact digits "+name,ds.length===L&&ds.at(-1)>0&&ds.every(d=>Number.isInteger(d)&&0<=d&&d<=9)&&val(ds)===n);
  ck("Exact complete folded columns "+name,eq(cols(ds),q));
  ck("Complete symmetric admissible word "+name,q.length===L&&q[0]>0&&q.every((c,i)=>0<=c&&c<=18&&c===q[L-1-i]&&(i!==L-1-i||c%2===0)));
  let carry=[0],output=[];for(const c of q){output.push((c+carry.at(-1))%10);carry.push(Math.floor((c+carry.at(-1))/10));}
  ck("Complete actual carry and output "+name,eq(carry,r.carry)&&eq(output,r.output)&&carry.at(-1)===r.grow);
  ck("Ordinary reverse-add value "+name,val(q)===n+rev(n));
  ck("Exact four modular residues "+name,r.residues.mod3===Number(n%3n)&&r.residues.mod9===Number(n%9n)&&r.residues.mod11===Number(n%11n)&&r.residues.mod99===Number(n%99n));
  ck("All necessary late phases "+name,n%3n!==0n&&n%11n===0n&&Number(n%99n)===[88,77,55,11,22,44][(5+ri)%6]);
  ck("Fixed full folded residue "+name,Number(val(q)%99n)===r.folded_value_residue&&val(q)%11n===0n);
  if(ri<13){const next=rows[ri+1];ck("Exact new numeric transition "+name,n+rev(n)===BigInt(next.integer));ck("Exact next folded row "+name,eq(cols(output.concat(r.grow?[r.grow]:[])),next.q));}
  const digitsDef="def digits"+name+" : Nat → Nat\n"+ds.map((d,i)=>"  | "+i+" => "+d).join("\n")+"\n  | _ => 0\n";
  const qDef="def q"+name+" : Nat → Nat := columnSum digits"+name+" "+L+"\n";
  const can="private theorem can"+name+" : Canonical "+r.integer+" digits"+name+" "+L+" := by\n"+
   "  refine ⟨by decide, ?_, by decide, by decide⟩\n"+
   "  have hDigits : ∀ i : Fin "+L+", digits"+name+" i ≤ 9 := by decide\n"+
   "  intro i hi\n  exact hDigits ⟨i, hi⟩\n";
  const t="Canonical "+r.integer+" digits"+name+" "+L+" ∧\n"+
   "    Admissible "+L+" q"+name+" ∧\n"+
   "    (List.range "+L+").map q"+name+" = "+lst(q)+" ∧\n"+
   "    (List.range "+(L+1)+").map (carry q"+name+") = "+lst(carry)+" ∧\n"+
   "    (List.range "+(L+1)+").map (fun i => backCarry q"+name+" "+L+" i) = "+lst(carry.slice().reverse())+" ∧\n"+
   "    "+r.integer+" % 3 = "+r.residues.mod3+" ∧ "+r.integer+" % 9 = "+r.residues.mod9+" ∧\n"+
   "    "+r.integer+" % 11 = 0 ∧ "+r.integer+" % 99 = "+r.residues.mod99+" ∧\n"+
   "    DecimalDigits.value q"+name+" "+L+" % 11 = 0 ∧\n"+
   "    DecimalDigits.value q"+name+" "+L+" % 99 = "+r.folded_value_residue;
  const proof="private theorem row"+name+" :\n    "+t+" := by\n"+
   "  exact ⟨can"+name+", NormalizationBridge.canonical_admissible "+r.integer+" digits"+name+" "+L+" can"+name+", "+Array(9).fill("by decide").join(", ")+"⟩\n";
  rowTypes[name]=t;rowProofs[name]=proof;parts.push(digitsDef+"\n"+qDef+"\n"+can+"\n"+proof);
 }
 const numeric=[];
 for(let i=0;i<13;i++){
  const r=rows[i],next=rows[i+1];
  numeric.push("private theorem step"+r.name+" : Lychrel196.step "+r.integer+" = "+next.integer+" := by\n"+
   "  exact (FoldedDecimal.step_eq_word_value "+r.integer+" digits"+r.name+" q"+r.name+" "+r.width+"\n"+
   "    can"+r.name+" (fun _ _ => rfl)).trans (by decide)\n");
 }
 numeric.push("private theorem orbit_0 : orbit "+seed+" 0 = "+seed+" := by rfl\n");
 for(let i=1;i<14;i++){
  numeric.push("private theorem orbit_"+i+" : orbit "+seed+" "+i+" = "+rows[i].integer+" := by\n"+
   "  change Lychrel196.step (orbit "+seed+" "+(i-1)+") = "+rows[i].integer+"\n"+
   "  exact (congrArg Lychrel196.step orbit_"+(i-1)+").trans step"+rows[i-1].name+"\n");
 }
 const phaseType="∀ k, k ≤ 13 → orbit "+seed+" k % 3 ≠ 0 ∧\n"+
   "      orbit "+seed+" k % 9 = (8 * 2^k) % 9 ∧\n"+
   "      orbit "+seed+" k % 11 = 0 ∧\n"+
   "      orbit "+seed+" k % 99 = (44 * 2^k) % 99";
 const phaseProof="private theorem finite_modular_trace :\n    "+phaseType+" := by\n"+
  "  intro k hk\n  have hCases : "+rows.map((_,i)=>"k = "+i).join(" ∨ ")+" := by omega\n"+
  "  rcases hCases with "+rows.map(()=>"rfl").join(" | ")+"\n"+
  rows.map((r,i)=>"  · exact ⟨(fun h => (by decide : "+r.integer+" % 3 ≠ 0)\n"+
   "      ((congrArg (fun n : Nat => n % 3) orbit_"+i+").symm.trans h)),\n"+
   "      (congrArg (fun n : Nat => n % 9) orbit_"+i+").trans (by decide),\n"+
   "      (congrArg (fun n : Nat => n % 11) orbit_"+i+").trans (by decide),\n"+
   "      (congrArg (fun n : Nat => n % 99) orbit_"+i+").trans (by decide)⟩").join("\n")+"\n";
 const types={};
 types[I.endpoints[0]]="0 < "+seed+" ∧ "+seed+" ≠ 196 ∧\n"+
   "    "+seed+" % 3 = 2 ∧ "+seed+" % 9 = 8 ∧\n"+
   "    "+seed+" % 11 = 0 ∧ "+seed+" % 99 = 44 ∧\n"+
   "    ("+rows.map((r,i)=>"orbit "+seed+" "+i+" = "+r.integer).join(" ∧\n      ")+") ∧\n"+
   "    ("+phaseType+")";
 types[I.endpoints[1]]=rows.map(r=>"("+rowTypes[r.name]+")").join(" ∧\n    ");
 const pointwise="∀ i, i < "+rows[1].width+" → nextColumns qY "+rows[0].width+" i = qX i";
 const before="∀ i, 7 ≤ i → i < "+cut+" → qK i = 9";
 const terms=[
  "nextWidth qY "+rows[0].width+" = "+rows[1].width,
  "(List.range "+rows[1].width+").map (nextColumns qY "+rows[0].width+") = "+lst(rows[1].q),
  "("+pointwise+")",
  "(List.range 9).map qY = "+lst(rows[0].q.slice(0,9)),
  "(List.range 9).map qX = "+lst(rows[1].q.slice(0,9)),
  ...["W","V","S","M"].map(name=>"(List.range 6).map q"+name+" = "+lst(rows[names.indexOf(name)].q.slice(0,6))),
  ...["K","J","C","B","F"].map(name=>"(List.range 7).map q"+name+" = "+lst(rows[names.indexOf(name)].q.slice(0,7))),
  "(List.range 12).map qD = "+lst(rows.at(-1).q.slice(0,12)),
  lst(rows.slice(0,13).map(r=>"carry q"+r.name+" "+r.width))+" = "+lst(w.clock),
  "qM 6 = 12","qM 7 = 15","qF 5 = 6","qK 5 = 12","qD 5 = 14",
  "("+before+")","qK "+cut+" ≠ 9",
  ...["K","J","C","B","F"].map(name=>"q"+name+" "+cut+" = "+rows[names.indexOf(name)].q[cut]),
  "qM "+(cut-1)+" = 12","qM "+cut+" = 12",
  "carry qM "+cut+" = "+rows[5].carry[cut],
  "carry qM "+(cut+1)+" = "+rows[5].carry[cut+1],
  "backCarry qM "+N+" "+cut+" = "+rows[5].carry[N-cut],
  "2*"+cut+" = "+N,cut+" < "+N+"-5",
  seed+" % 99 = 44",rows[1].integer+" % 99 = 88",last+" % 99 = 88"
 ];
 types[I.endpoints[2]]=terms.join(" ∧\n    ");
 const public0="theorem "+I.endpoints[0]+" :\n    "+types[I.endpoints[0]]+" := by\n"+
   "  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,\n"+
   "    ⟨"+rows.map((_,i)=>"orbit_"+i).join(", ")+"⟩, finite_modular_trace⟩\n";
 const public1="theorem "+I.endpoints[1]+" :\n    "+types[I.endpoints[1]]+" := by\n"+
   "  exact ⟨"+names.map(n=>"row"+n).join(", ")+"⟩\n";
 const public2="theorem "+I.endpoints[2]+" :\n    "+types[I.endpoints[2]]+" := by\n"+
   "  have hYX : "+pointwise+" := by\n"+
   "    have hFinite : ∀ i : Fin "+rows[1].width+", nextColumns qY "+rows[0].width+" i.val = qX i.val := by decide\n"+
   "    intro i hi\n    exact hFinite ⟨i, hi⟩\n"+
   "  have hBefore : "+before+" := by\n"+
   "    have hFinite : ∀ i : Fin "+cut+", 7 ≤ i.val → qK i.val = 9 := by decide\n"+
   "    intro i hLow hHigh\n    exact hFinite ⟨i, hHigh⟩ hLow\n"+
   "  exact ⟨"+terms.map(t=>t==="("+pointwise+")"?"hYX":t==="("+before+")"?"hBefore":"by decide").join(", ")+"⟩\n";
 const preamble="import P196.Foundations.LychrelDigitSums\n\n/-!\n"+
  "SOURCE_ONLY_UNCOMPILED. One exact positive fourteen-row finite history.\n"+
  "A consistent nongrowing Y to X predecessor is included, with all canonical\n"+
  "digits, complete folded words, lower/reflected carries and mod3/9/11/99 phases.\n"+
  "The center is cut27 at M-width54. Only saved parent-path data selected this\n"+
  "example; its proofs use Foundation and fixed kernel arithmetic.\n"+
  "No actual196 occurrence, exact actual time, arbitrary-width existence or\n"+
  "further predecessor of Y is asserted. Independent/native review is pending.\n-/\n"+
  "set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n"+
  "open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap\nnamespace "+I.module+"\n\n";
 const source=preamble+parts.join("\n")+numeric.join("\n")+"\n"+phaseProof+"\n"+[public0,public1,public2].join("\n")+"\n"+
   I.endpoints.map(e=>"#print axioms "+e).join("\n")+"\nend "+I.module+"\n";
 const audit="import "+I.module+"\n"+
   "open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap\nopen "+I.module+"\n\n"+
   I.endpoints.map(e=>"example :\n    "+types[e]+" := by\n  exact "+I.module+"."+e+"\n\n#print axioms "+I.module+"."+e).join("\n\n")+"\n";
 const signatures=I.endpoints.map(e=>U.signature(source,e));
 for(let i=0;i<signatures.length;i++){ck("Complete zero-argument endpoint "+I.endpoints[i],signatures[i].binders.length===0);ck("Whole literal audit "+I.endpoints[i],audit.includes("example :\n    "+types[I.endpoints[i]]+" := by"));}
 ck("Foundation-only literal import",source.startsWith("import P196.Foundations.LychrelDigitSums\n")&&(source.match(/^import /gm)||[]).length===1);
 ck("All thirteen step APIs are exact",rows.slice(0,13).every(r=>source.includes("FoldedDecimal.step_eq_word_value "+r.integer+" digits"+r.name+" q"+r.name+" "+r.width)));
 ck("All fourteen canonical APIs are exact",rows.every(r=>source.includes("NormalizationBridge.canonical_admissible "+r.integer+" digits"+r.name+" "+r.width+" can"+r.name)));
 ck("Explicit Y precursor included",types[I.endpoints[2]].includes("nextWidth qY 53 = 53")&&types[I.endpoints[2]].includes("nextColumns qY 53"));
 ck("Public source has no assumptions or executable oracle",!/(^|\s)(sorry|admit|axiom|native_decide|unsafe)\b/m.test(source));
 ck("Three complete audits and axiom queries",(audit.match(/^example /gm)||[]).length===3&&(audit.match(/^#print axioms /gm)||[]).length===3);
 ck("No use of the old graph or source builder",!source.includes("savedPath")&&!source.includes("searchAncestry")&&!source.includes("GroupThreeModNinetyNineFiniteCenterWitness"));
 const apis=["canonical_admissible","step_eq_word_value"];
 for(const api of apis)ck("Actual Foundation API is retained "+api,I.foundation_raw.includes("theorem "+api));
 const metadata={schema:"p196-fourteen-row-mod99-endpoints-v1",module:I.module,status:"SOURCE_ONLY_UNCOMPILED",literal_imports:["P196.Foundations.LychrelDigitSums"],full_endpoints:3,explicit_argument_counts:[0,0,0],
   source:H.textPin(source),audit:H.textPin(audit),endpoints:I.endpoints.map((e,i)=>({name:I.module+"."+e,arguments:[],argument_count:0,complete_public_header:signatures[i].header,complete_type:types[e],literal_audit_example:"example :\n    "+types[e]+" := by\n  exact "+I.module+"."+e})),
   seed,rows:14,steps:13,Y_width:53,X_width:53,N,first_K_non_nine:cut,current:last,current_width:rows.at(-1).width,necessary_Y_time_mod6:5,actual_time_unbound:true};
 const findings=[
 "The source certifies one fixed fourteen-row positive history with an actual Y to X step.",
 "The same 53-column X word is realized by the numeric successor of the displayed Y.",
 "All fourteen digit functions are explicit and canonical, with leading digits checked.",
 "Every complete folded word and all lower/reflected carries are stated literally.",
 "All thirteen integer reverse-add edges use the established Foundation word-value bridge.",
 "Every fixed row retains exact mod3, mod9, mod11 and mod99 residues.",
 "The finite orbit theorem states all fourteen iterates and the full modular phase formula.",
 "The initial Y residue is44; X residue88 and current D residue88 retain the expected time offsets.",
 "The source proves the actual Y nextWidth and complete pointwise nextColumns-to-X map.",
 "X column8 is1, distinct from the already-obstructed target with column8 zero.",
 "The first K-non9 stop is27, with the entire earlier K-nine interval retained.",
 "N54 equals twice that stop; the exact K/J/C/B/F tuple is6/14/8/18/16.",
 "The same M center values are12/12 and all associated carry fields are explicit.",
 "The exact group3 initial rows, F5=6 and current six-column prefix remain.",
 "The saved partial graph is provenance for selecting this witness, not a Lean proof assumption.",
 "The previous six candidates and failed word were not replayed during the new search.",
 "No source builder, graph census, old rank computation or previous finite history was replayed.",
 "This is source-only; it does not assert actual196 reachability or an earlier predecessor of Y."
 ];
 const report={schema:"p196-fourteen-row-mod99-author-review-v1",status:"PASS_AUTHOR_SOURCE_ONLY",checks,passed:checks.length,findings,findings_count:findings.length,source:H.textPin(source),audit:H.textPin(audit),endpoints:metadata.endpoints,data_report:I.pins.data_report,scope:I.scope};
 const provenance={schema:"p196-fourteen-row-mod99-provenance-v1",pins:I.pins,proof_method:I.proof_method,foundation_apis:apis,source_status:"SOURCE_ONLY_UNCOMPILED",source_generation:"Fresh exact fixed-data construction; prior proof patterns inspected but old builder not executed."};
 return {source,audit,metadata,report,files:{"GroupThreeFourteenRowModNinetyNineWitness.lean":source,"ImportedAudit.lean":audit,"ENDPOINTS.json":U.json(metadata),"AUTHOR_REVIEW.json":U.json(report),"PROVENANCE.json":U.json(provenance),"EXACT_WITNESS.json":U.json(w)}};
}
