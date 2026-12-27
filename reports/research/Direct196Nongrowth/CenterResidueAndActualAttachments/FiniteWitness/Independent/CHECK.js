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




function review(I) {
  const checks=[],findings=[],stepEvidence=[],rowEvidence=[],endpointEvidence=[];
  const compact=s=>s.replace(/\s+/g,"");
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function check(name,pass,evidence){checks.push({name,passed:!!pass,...(evidence===undefined?{}:{evidence})});if(!pass)throw Error("CHECK FAILED: "+name);}
  function exact(raw,want,name){const p=H.textPin(raw);for(const k of["bytes","sha256","git_blob"])check(name+" "+k,p[k]===want[k],{actual:p[k],expected:want[k]});return p;}
  function collect(src){
    const re=/^(private )?(def|theorem) ([A-Za-z0-9_]+)\b/gm;
    const hits=[...src.matchAll(re)];
    return hits.map((m,n)=>{
      let end=n+1<hits.length?hits[n+1].index:src.length;
      for(const q of["\n#print ","\n#check ","\nend "]){const p=src.indexOf(q,m.index);if(p>=0&&p<end)end=p;}
      const raw=src.slice(m.index,end).trim();
      const after=raw.slice(m[0].length),assign=after.indexOf(":=");
      return {name:m[3],kind:m[2],private:!!m[1],raw,head:assign<0?after:after.slice(0,assign),body:assign<0?"":after.slice(assign+2).trim()};
    });
  }
  const source=I.source_raw,audit=I.audit_raw,F=I.foundation_raw;
  const packet=JSON.parse(I.packet_raw),provenance=JSON.parse(I.provenance_raw),api=JSON.parse(I.foundation_api_raw);
  exact(source,packet.source,"whole source");
  exact(audit,packet.audit,"whole audit");
  exact(F,packet.source_inputs.foundation,"complete Foundation");
  check("exact source packet identity",H.textPin(I.packet_raw).git_blob===I.subject.source_packet);
  check("explicit source-only packet status",packet.status==="SOURCE_ONLY_UNCOMPILED"&&packet.native_acceptance===null);
  check("three zero-argument packet endpoints",eq(packet.arguments,[0,0,0])&&packet.endpoints.length===3);
  check("only Foundation source import",eq([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]));
  check("only current witness audit import",eq([...audit.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[I.subject.module]));
  check("explicit required namespaces",source.includes("open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap")&&audit.includes("open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap"));
  for(const option of["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])
    check("source and audit option "+option,source.includes(option)&&audit.includes(option));
  const code=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  for(const token of["sorry","admit","axiom","native_decide","run_tac","unsafe","implemented_by","extern"])
    check("no proof escape "+token,!new RegExp("\\b"+token+"\\b").test(code));
  check("no caller variable section",!/^variable\b/m.test(code)&&!/^section\b/m.test(code));
  check("whole namespace closes",source.trim().endsWith("end "+I.subject.module));
  check("old graph input deliberately not consumed",provenance.original_graph_input_consumed===false&&provenance.data_producer_executed===false);
  check("fixed seed provenance",eq(provenance.seeds,["1002004003009699159949359","1030004003009699159942959"]));
  check("fixed current provenance",provenance.common_current==="106925027000007369999972942970");
  check("nine literal Foundation APIs",api.length===9);
  for(const a of api){
    exact(F,a.foundation,"API authority "+a.name);
    check("literal API source slice "+a.name,F.slice(a.offset,a.offset+a.body.length)===a.body,{offset:a.offset,body:H.textPin(a.body)});
    check("API provenance duplicate exact "+a.name,eq(provenance.public_api_calls.find(x=>x.name===a.name),a));
  }
  const neededBodies=[
    "def reverse10 (n : Nat) : Nat := reverseFuel n n 0",
    "def step (n : Nat) : Nat := n + reverse10 n",
    "def orbit (n : Nat) : Nat → Nat\n  | 0 => n\n  | k + 1 => step (orbit n k)",
    "def reflected (d : Nat → Nat) (L : Nat) (i : Nat) : Nat :=\n  d (L - 1 - i)",
    "def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10",
    "def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)",
    "0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i)) ∧\n  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)"
  ];
  for(let n=0;n<neededBodies.length;n++)check("Foundation semantic primitive "+n,F.includes(neededBodies[n]),H.textPin(neededBodies[n]));
  const sourceParts=I.transport.slice(0,2).map(x=>JSON.parse(x.raw));
  for(const p of sourceParts)exact(p.content,p.part,"Serotine source part "+p.part_index);
  check("whole source transport exact",sourceParts.map(p=>p.content).join("")===source&&sourceParts.every(p=>p.whole.git_blob===packet.source.git_blob));
  const transportedFiles={};
  for(const t of I.transport.slice(2))for(const [p,f]of Object.entries(JSON.parse(t.raw).files)){exact(f.content,f,"Serotine "+p);transportedFiles[p]=f.content;}
  check("audit transport exact",transportedFiles["full_type_audit.lean"]===audit);
  check("packet/API/provenance transport exact",transportedFiles["SOURCE_PACKET.json"]===I.packet_raw&&transportedFiles["FOUNDATION_API.json"]===I.foundation_api_raw&&transportedFiles["PROVENANCE.json"]===I.provenance_raw);
  const decls=collect(source),byName=Object.fromEntries(decls.map(d=>[d.name,d]));
  const ids=["X0","W0","V","S","M","K","J","C","B","F","A","E","D","X1","W1"];
  const names=packet.endpoints;
  check("exact public theorem names",eq(decls.filter(d=>d.kind==="theorem"&&!d.private).map(d=>d.name),names));
  check("exact 30 public row definitions",eq(decls.filter(d=>d.kind==="def").map(d=>d.name),ids.flatMap(id=>["digits"+id,"q"+id])));
  check("unique declaration names",new Set(decls.map(d=>d.name)).size===decls.length);
  const rows={};
  function digitsArithmetic(n){const out=[];for(let x=BigInt(n);x>0n;x/=10n)out.push(Number(x%10n));return out;}
  function reverseArithmetic(n){let r=0n;for(let x=BigInt(n);x>0n;x/=10n)r=10n*r+x%10n;return r;}
  function reverseText(n){return BigInt(String(n).split("").reverse().join(""));}
  function weighted(ds){let total=0n,p=1n;for(const d of ds){total+=BigInt(d)*p;p*=10n;}return total;}
  function arrayLiteral(s){if(!/^\[\s*\d+(?:\s*,\s*\d+)*\s*\]$/.test(s))throw Error("Non-numeric literal");return JSON.parse(s);}
  function goal(d){const h=d.head.trim();if(!h.startsWith(":"))throw Error("Unexpected binders for "+d.name);return h.slice(1).trim();}
  function rowType(r){
    return "Canonical "+r.n+" digits"+r.id+" "+r.width+" ∧ Admissible "+r.width+" q"+r.id+" ∧ "+
      "(List.range "+r.width+").map q"+r.id+" = "+JSON.stringify(r.q)+" ∧ "+
      "(List.range "+(r.width+1)+").map (carry q"+r.id+") = "+JSON.stringify(r.low)+" ∧ "+
      "(List.range "+(r.width+1)+").map (fun i => backCarry q"+r.id+" "+r.width+" i) = "+JSON.stringify(r.back);
  }
  for(const id of ids){
    const d=byName["digits"+id],q=byName["q"+id],can=byName["can"+id],row=byName["row"+id];
    check("four exact row declarations "+id,!!d&&!!q&&!!can&&!!row&&can.private&&row.private);
    const m=goal(can).match(/^Canonical (\d+) digits([A-Z][A-Za-z0-9]*) (\d+)$/);
    check("canonical header shape "+id,!!m&&m[2]===id);
    const n=m[1],width=Number(m[3]),digits=digitsArithmetic(n);
    const entries=[...d.raw.matchAll(/^\s*\|\s*(\d+)\s*=>\s*(\d+)\s*$/gm)].map(x=>[Number(x[1]),Number(x[2])]);
    check("all canonical digits independently recomputed "+id,eq(entries,digits.map((v,i)=>[i,v])),{integer:n,digits,width});
    check("positive exact width and leading digit "+id,BigInt(n)>0n&&width===digits.length&&digits[width-1]>0&&digits.every(v=>v>=0&&v<=9));
    check("canonical weighted value "+id,weighted(digits)===BigInt(n));
    check("digit default zero "+id,/\|\s*_\s*=>\s*0\s*$/.test(d.raw));
    check("q is actual columnSum "+id,compact(q.raw)===compact("def q"+id+" : Nat → Nat := columnSum digits"+id+" "+width));
    const folded=digits.map((v,i)=>v+digits[width-1-i]),low=[0];
    for(const v of folded)low.push(Math.floor((v+low[low.length-1])/10));
    const back=Array.from({length:width+1},(_,i)=>low[width-i]);
    const r={id,n,width,digits,q:folded,low,back};rows[id]=r;
    check("Admissible complete folded domain "+id,width>0&&folded[0]>0&&folded.every((v,i)=>v<=18&&v===folded[width-1-i]&&(i!==width-1-i||v%2===0)));
    const literals=[...goal(row).matchAll(/=\s*(\[[0-9,\s]+\])/g)].map(x=>arrayLiteral(x[1]));
    check("exact full folded row literal "+id,eq(literals[0],folded));
    check("exact full lower carry literal "+id,eq(literals[1],low));
    check("exact full reflected carry literal "+id,eq(literals[2],back));
    check("complete row type contains exactly these data "+id,literals.length===3&&compact(goal(row))===compact(rowType(r)));
    const canBody="by refine ⟨by decide, ?_, by decide, by decide⟩ have hDigits : ∀ i : Fin "+width+", digits"+id+" i ≤ 9 := by decide intro i hi exact hDigits ⟨i, hi⟩";
    check("canonical proof finite-domain transport "+id,compact(can.body)===compact(canBody));
    const rowBody="by exact ⟨can"+id+", NormalizationBridge.canonical_admissible "+n+" digits"+id+" "+width+" can"+id+", by decide, by decide, by decide⟩";
    check("row proof exact accepted API and literal facts "+id,compact(row.body)===compact(rowBody));
    rowEvidence.push({...r,definition:H.textPin(d.raw),canonical_header:goal(can),complete_row_statement:goal(row)});
  }
  check("15 distinct canonical integers",new Set(ids.map(id=>rows[id].n)).size===15);
  check("same W folded row permits different canonical integers",rows.W0.n!==rows.W1.n&&eq(rows.W0.q,rows.W1.q)&&eq(rows.W0.low,rows.W1.low)&&eq(rows.W0.back,rows.W1.back));
  const edges=[["X0","W0"],["W0","V"],["V","S"],["S","M"],["M","K"],["K","J"],["J","C"],["C","B"],["B","F"],["F","A"],["A","E"],["E","D"],["X1","W1"],["W1","V"]];
  check("exactly fourteen private step declarations",eq(decls.filter(d=>d.name.startsWith("step")).map(d=>d.name),edges.map(e=>"step"+e[0])));
  for(const [from,to]of edges){
    const r=rows[from],z=rows[to],step=byName["step"+from],rev=reverseArithmetic(r.n),rev2=reverseText(r.n),out=BigInt(r.n)+rev;
    check("independent reversal crosscheck "+from,rev===rev2);
    check("numeric reverse-and-add edge "+from+"→"+to,out===BigInt(z.n),{n:r.n,reverse:rev.toString(),sum:out.toString(),next:z.n});
    check("folded weighted edge "+from+"→"+to,weighted(r.q)===out);
    const outDigits=r.q.map((v,i)=>(v+r.low[i])%10);if(r.low[r.width])outDigits.push(r.low[r.width]);
    check("actual normalized digits and width edge "+from+"→"+to,eq(outDigits,z.digits)&&z.width===r.width+r.low[r.width]);
    check("exact step theorem "+from,compact(goal(step))===compact("Lychrel196.step "+r.n+" = "+z.n));
    const body="by exact (FoldedDecimal.step_eq_word_value "+r.n+" digits"+from+" q"+from+" "+r.width+" can"+from+" (fun _ _ => rfl)).trans (by decide)";
    check("step proof invokes exact Foundation representation "+from,compact(step.body)===compact(body));
    stepEvidence.push({from,to,source:r.n,reverse:rev.toString(),target:z.n,source_width:r.width,target_width:z.width,overflow:r.low[r.width],theorem:step.name});
  }
  const paths=[["X0","W0","V","S","M","K","J","C","B","F","A","E","D"],["X1","W1","V","S","M","K","J","C","B","F","A","E","D"]];
  const actualHistories=[];
  for(let family=0;family<2;family++){
    const path=paths[family],seed=rows[path[0]].n,h=[seed];
    for(let t=0;t<12;t++){const n=h[h.length-1];h.push((BigInt(n)+reverseArithmetic(n)).toString());}
    actualHistories.push(h);
    check("whole independent twelve-step history "+family,eq(h,path.map(id=>rows[id].n)));
    for(let t=0;t<=12;t++){
      const d=byName["orbit"+family+"_"+t];
      check("orbit theorem header "+family+"/"+t,compact(goal(d))===compact("orbit "+seed+" "+t+" = "+h[t]));
      const expected=t===0?"by rfl":"by change Lychrel196.step (orbit "+seed+" "+(t-1)+") = "+h[t]+" exact (congrArg Lychrel196.step orbit"+family+"_"+(t-1)+").trans step"+path[t-1];
      check("orbit primitive recursion transport "+family+"/"+t,compact(d.body)===compact(expected));
    }
  }
  check("both seeds positive distinct and not 196",actualHistories.every(h=>BigInt(h[0])>0n&&h[0]!=="196")&&actualHistories[0][0]!==actualHistories[1][0]);
  check("first join is precisely step two",actualHistories[0][0]!==actualHistories[1][0]&&actualHistories[0][1]!==actualHistories[1][1]&&actualHistories[0][2]===actualHistories[1][2]);
  check("common suffix through step twelve",actualHistories[0].slice(2).every((v,i)=>v===actualHistories[1][i+2]));
  check("current value exactly bound",actualHistories.every(h=>h[12]===provenance.common_current));
  const s0=actualHistories[0][0],s1=actualHistories[1][0];
  const histType=[`0 < ${s0}`,`0 < ${s1}`,`${s0} ≠ ${s1}`,`${s0} ≠ 196`,`${s1} ≠ 196`,
    ...actualHistories.map((h,n)=>"("+h.map((v,t)=>"orbit "+h[0]+" "+t+" = "+v).join(" ∧ ")+")"),
    `orbit ${s0} 2 = orbit ${s1} 2`,`orbit ${s0} 12 = orbit ${s1} 12`].join(" ∧ ");
  check("complete first public type independently reconstructed",compact(goal(byName[names[0]]))===compact(histType));
  const expectedFirstBody="by exact ⟨by decide, by decide, by decide, by decide, by decide, ⟨"+Array.from({length:13},(_,i)=>"orbit0_"+i).join(", ")+"⟩, ⟨"+Array.from({length:13},(_,i)=>"orbit1_"+i).join(", ")+"⟩, orbit0_2.trans orbit1_2.symm, orbit0_12.trans orbit1_12.symm⟩";
  check("first public proof uses exactly saved same histories",compact(byName[names[0]].body)===compact(expectedFirstBody));
  const rowsType=ids.map(id=>"("+rowType(rows[id])+")").join(" ∧ ");
  check("complete second public type reconstructs fifteen rows",compact(goal(byName[names[1]]))===compact(rowsType));
  check("second public proof retains all fifteen rows",compact(byName[names[1]].body)===compact("by exact ⟨"+ids.map(id=>"row"+id).join(", ")+"⟩"));
  const prefixSpecs=[["X0",6],["X1",6],["W0",6],["V",6],["S",6],["M",6],["K",7],["J",7],["C",7],["B",7],["F",7],["D",12]];
  const prefixes=prefixSpecs.map(([id,n])=>"(List.range "+n+").map q"+id+" = "+JSON.stringify(rows[id].q.slice(0,n)));
  const clockIds=paths[0].slice(0,12),clock=clockIds.map(id=>rows[id].low[rows[id].width]);
  check("complete twelve-bit clock",clock.join("")==="100010000111"&&paths[1].slice(0,12).map(id=>rows[id].low[rows[id].width]).join("")===clock.join(""));
  const clockTerm="["+clockIds.map(id=>"carry q"+id+" "+rows[id].width).join(",")+"] = "+JSON.stringify(clock);
  const expectedExit=prefixes.concat(clockTerm,"carry qX1 25 = 1","qM 6 = 12","qM 7 = 15","qF 5 = 6","qK 5 = 12","qD 5 = 14",
      "(∀ i, 7 ≤ i → i < 13 → qK i = 9)","qK 13 ≠ 9","qK 13 = 6","qJ 13 = 14","qC 13 = 8","qB 13 = 18","qF 13 = 16","2*13 = 26","13 < 26-5").join(" ∧ ");
  check("complete third public type independently reconstructed",compact(goal(byName[names[2]]))===compact(expectedExit));
  check("actual K-nine initial and preceding interval",rows.K.q[6]===9&&Array.from({length:6},(_,i)=>rows.K.q[i+7]).every(x=>x===9));
  check("actual first K exit and exact center",rows.K.q[13]!==9&&2*13===rows.M.width&&13<rows.M.width-5);
  check("complete center five-tuple",eq(["K","J","C","B","F"].map(id=>rows[id].q[13]),[6,14,8,18,16]));
  check("M center symmetry and actual carries",rows.M.q[12]===12&&rows.M.q[13]===12&&rows.M.low[13]===1&&rows.M.low[14]===1&&rows.M.back[13]===1);
  check("first-exit point guards are actual data",rows.M.q[6]===12&&rows.M.q[7]===15&&rows.F.q[5]===6&&rows.K.q[5]===12&&rows.D.q[5]===14);
  const before="have hBefore : ∀ i, 7 ≤ i → i < 13 → qK i = 9 := by have hFinite : ∀ i : Fin 13, 7 ≤ i.val → qK i.val = 9 := by decide intro i hLow hHigh exact hFinite ⟨i, hHigh⟩ hLow";
  check("finite interval proof correctly closes Nat domain",compact(byName[names[2]].body).includes(compact(before)));
  const exactExit="exact ⟨"+[...Array(19).fill("by decide"),"hBefore",...Array(8).fill("by decide")].join(", ")+"⟩";
  check("all twenty-eight exit conjuncts supplied in order",compact(byName[names[2]].body).endsWith(compact(exactExit)));
  const examples=[...audit.matchAll(/^example\s*:\s*([\s\S]*?)\s*:=\s*([A-Za-z0-9_.]+)\s*(?=\n\n|$)/gm)];
  check("exact three complete imported examples",examples.length===3);
  for(let i=0;i<names.length;i++){
    const d=byName[names[i]],ex=examples[i],fully=I.subject.module+"."+names[i];
    check("zero explicit arguments "+names[i],d.head.trim().startsWith(":"));
    check("literal imported type equals entire source "+names[i],ex&&ex[1].trim()===goal(d));
    check("audit example applies exact endpoint "+names[i],ex&&ex[2]===names[i]);
    check("audit fully qualified check "+names[i],audit.includes("#check @"+fully));
    check("audit fully qualified axioms query "+names[i],audit.includes("#print axioms "+fully));
    check("source endpoint axioms query "+names[i],source.includes("#print axioms "+names[i]));
    endpointEvidence.push({name:names[i],fully_qualified_name:fully,explicit_arguments:0,complete_statement:goal(d),statement_pin:H.textPin(goal(d)),audit_example_pin:ex?H.textPin(ex[0]):null});
  }
  check("only three audit check queries",([...audit.matchAll(/^#check /gm)]).length===3);
  check("only three audit axiom queries",([...audit.matchAll(/^#print axioms /gm)]).length===3);
  check("no implication or hypothetical caller hidden in first endpoint",!goal(byName[names[0]]).includes("→"));
  check("no actual196 orbit claim",!/\borbit\s+196\b/.test(goal(byName[names[0]])+goal(byName[names[1]])+goal(byName[names[2]])));
  check("no universal seed or width claim",names.every(n=>!/\b(seed|width|N|L)\b/.test(goal(byName[n]))));
  check("no author checker or search execution input",!Object.keys(I).some(k=>/author_builder|graph_raw|search_code/.test(k)));
  findings.push(
    {id:"scope",text:"Three fixed zero-argument endpoints. These certify the named finite histories and data only; no actual196 reachability, infinite behavior or arbitrary-width realization follows."},
    {id:"integer-steps",text:"All fourteen distinct decimal reverse-and-add steps were independently recomputed using BigInt reversal, independently crosschecked by reversed decimal strings, and matched against the literal private step theorems."},
    {id:"canonical",text:"All fifteen distinct integers have their exact least-significant-first canonical digits, positive width and leading digit. The complete folded words and lower/reflected carry traces match independent arithmetic."},
    {id:"histories",text:"Both twelve-step histories were recomputed independently. Their first two integer values differ; they join at step two and share the entire suffix through the named current value."},
    {id:"foundation",text:"The only project import is the exact retained Foundation. Every one of the nine advertised public API excerpts matches its full-source offset and pin."},
    {id:"kernel-strategy",text:"Each private numeric step uses Foundation.step_eq_word_value and ordinary decide on a finite weighted word. It does not ask decide to reduce reverseFuel with a huge numeric fuel."},
    {id:"canonical-proof",text:"The Fin width digit proof is transported to each Nat index with its actual bound; no unconstrained digit or artificial admissibility hypothesis is introduced."},
    {id:"orbit-proof",text:"The 26 private orbit equalities use the exact primitive recursive orbit definition and congrArg step on the preceding equality. Both public join equalities use those same named histories."},
    {id:"fifteen-versus-thirteen",text:"complete_thirteen_row_realization contains thirteen rows of the primary history plus the two distinct alternate-prefix rows, for fifteen distinct canonical integers. The theorem name does not omit the extra two records."},
    {id:"folded-join",text:"W0 and W1 are different canonical integers with equal folded words and both carry traces. This correctly explains the common next integer without identifying the two W integers."},
    {id:"clock",text:"Both exact histories have the complete width-change clock 100010000111. All fourteen normalized output digit arrays and target widths match."},
    {id:"center",text:"K6 and K7 through K12 equal nine; K13 equals six. The same center gives K/J/C/B/F=(6,14,8,18,16), with N=26 and 2*13=N."},
    {id:"M-center",text:"The independently computed M12=M13=12 and lower/reflected center carries all equal one agree with the surviving exact-center family; equality is realized rather than excluded."},
    {id:"finite-domain",text:"The only quantified exit field is checked over Nat indices 7<=i<13 through an exact Fin13 proof, preserving both interval boundaries."},
    {id:"audit",text:"Every imported example contains the entire literal public statement and applies the exact endpoint. Three fully qualified type checks and three axiom queries are present."},
    {id:"native-status",text:"This is independent source/API/data review. Lean elaboration, official object replay, actual axiom output and runtime within the fixed heartbeat cap have not been executed by this reviewer."},
    {id:"search-status",text:"The original graph and author builder were not executed. The review computes only the supplied fifteen row data and fourteen named numeric steps."},
    {id:"correction-history",text:"The saved history distinguishes a read-only inspection-script parse typo from checker/source changes. No source or audit edit is made by this review."}
  );
  return {schema:"p196-independent-finite-center-witness-source-review-v1",status:"PASS_SOURCE_API_DATA_ONLY",reviewer:"/root/support_witness_lean",subject:I.subject,
    source:H.textPin(source),audit:H.textPin(audit),packet:H.textPin(I.packet_raw),foundation:H.textPin(F),
    passed:checks.length,failed:0,findings_count:findings.length,checks,findings,
    complete_endpoints:endpointEvidence,independent_canonical_rows:rowEvidence,independent_distinct_steps:stepEvidence,
    independent_histories:actualHistories,clock:clock.join(""),
    history:{inspection:I.inspection_history,reviewer:I.reviewer_history},native_executed:false,author_builder_executed:false,graph_search_executed:false,host_executed:false,
    qualifications:{source_only:true,compiler_readiness:"No concrete source/API blocker identified by static review; actual Lean compilation remains pending.",original_provider_acquisitions:0,ref_actions:0,github_gets:0,new_leases:0}};
}
