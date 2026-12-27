const U=(function(){const sha256=function sha256Text(s) {
 const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);else if(n<2048)b.push(192|(n>>>6),128|(n&63));else if(n<65536)b.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else b.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}
 const bytes=b.length,bitlen=bytes*8;b.push(128);while(b.length%64!==56)b.push(0);for(let j=7;j>=0;j--)b.push(j>=4?Math.floor(bitlen/2**(8*j))&255:(bitlen>>>8*j)&255);
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],R=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let o=0;o<b.length;o+=64){const w=new Array(64);for(let j=0;j<16;j++)w[j]=((b[o+j*4]<<24)|(b[o+j*4+1]<<16)|(b[o+j*4+2]<<8)|b[o+j*4+3])>>>0;for(let j=16;j<64;j++){let a=w[j-15],z=w[j-2];w[j]=(w[j-16]+(R(a,7)^R(a,18)^(a>>>3))+w[j-7]+(R(z,17)^R(z,19)^(z>>>10)))>>>0;}
 let [a,c,d,e,f,g,h,i]=H;for(let j=0;j<64;j++){const t1=(i+(R(f,6)^R(f,11)^R(f,25))+((f&g)^((~f)&h))+K[j]+w[j])>>>0,t2=((R(a,2)^R(a,13)^R(a,22))+((a&c)^(a&d)^(c&d)))>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}[a,c,d,e,f,g,h,i].forEach((v,j)=>H[j]=(H[j]+v)>>>0);}
 return {bytes,sha256:H.map(x=>x.toString(16).padStart(8,"0")).join("")};};  function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>>6),128|(n&63));else if(n<65536)a.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else a.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}return a;}
  function sha1(s){const b=utf8(s),n=b.length;b.push(128);while(b.length%64!==56)b.push(0);const bit=n*8;for(let i=7;i>=0;i--)b.push(Math.floor(bit/2**(i*8))&255);let a0=0x67452301,b0=0xefcdab89,c0=0x98badcfe,d0=0x10325476,e0=0xc3d2e1f0;const rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<b.length;o+=64){const w=[];for(let j=0;j<16;j++)w[j]=(b[o+4*j]<<24)|(b[o+4*j+1]<<16)|(b[o+4*j+2]<<8)|b[o+4*j+3];for(let j=16;j<80;j++)w[j]=rol(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=a0,c=c0,d=d0,e=e0,bb=b0;for(let j=0;j<80;j++){const f=j<20?(bb&c)|(~bb&d):j<40?bb^c^d:j<60?(bb&c)|(bb&d)|(c&d):bb^c^d;const k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6;const t=(rol(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rol(bb,30);bb=a;a=t;}a0=(a0+a)|0;b0=(b0+bb)|0;c0=(c0+c)|0;d0=(d0+d)|0;e0=(e0+e)|0;}return[a0,b0,c0,d0,e0].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
  function pin(s){const p=sha256(s);return {...p,git_blob:sha1("blob "+p.bytes+"\0"+s)};}
  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function compact(s){return s.replace(/\s+/g,"");}
  function occurrences(s,t){return s.split(t).length-1;}
  function replaceOne(scope,s,a,b){check(scope,"unique patch origin "+sha256(a).sha256.slice(0,12),occurrences(s,a)===1);return s.replace(a,b);}
  function declarations(s) {
    const matches=[...s.matchAll(/^(private\s+)?(theorem|def)\s+([A-Za-z0-9_'.]+)/gm)], out={};
    for(let n=0;n<matches.length;n++){
      const m=matches[n],start=m.index,limit=n+1<matches.length?matches[n+1].index:s.length;
      let end=limit;const tail=s.slice(start,limit),mark=tail.search(/^#print axioms|^end /m);if(mark>=0)end=start+mark;
      const text=s.slice(start,end).trimEnd()+"\n";let depth=0,eq=-1;
      for(let i=m[0].length;i<text.length;i++){const c=text[i];if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;if(depth===0&&text.slice(i,i+2)===":="&&(m[2]==="def"||/^:=\s*by\b/.test(text.slice(i)))){eq=i;break;}}
      if(eq<0)throw Error("No top-level assignment "+m[3]);
      out[m[3]]={name:m[3],kind:m[2],private:!!m[1],text,header:text.slice(0,eq).trimEnd(),body:text.slice(eq+2),start};
    }return out;
  }
  function args(header,name){
    let p=header.indexOf(name)+name.length,a=[];
    while(p<header.length){while(/\s/.test(header[p]||""))p++;if(!"({[".includes(header[p]||"\0"))break;const st=p,open=header[p],close={"(":")","{":"}","[":"]"}[open];let depth=0;do{const c=header[p++];if(c===open)depth++;else if(c===close)depth--;}while(depth&&p<header.length);const inner=header.slice(st+1,p-1),colon=inner.indexOf(":");if(colon<0)throw Error("Missing typed binder");a.push(...inner.slice(0,colon).trim().split(/\s+/));}
    return a;
  }
return {declarations,pin,args};})();

function signature(source,name,example=false){
 const marker=example?"example":"theorem "+name,re=new RegExp("^"+marker+"\\b","m"),m=re.exec(source);if(!m)throw Error("Missing declaration "+marker);
 const start=m.index,after=start+m[0].length,stack=[],close={")":"(","]":"[","}":"{"};let colon=-1,end=-1;
 for(let p=after;p<source.length;p++){const c=source[p];if(!stack.length&&source.slice(p,p+2)===":="){end=p;break;}if(!stack.length&&colon<0&&c===":")colon=p;if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==close[c])throw Error("Header delimiter "+marker+" at "+p);}
 if(colon<0||end<0)throw Error("Incomplete header "+marker);
 return{header:source.slice(start,end),binders:source.slice(after,colon),type:source.slice(after,end).trim(),result:source.slice(colon+1,end).trim()};
}
function strip(x){x=x.trim();while(x.startsWith("(")){let d=0,end=-1;for(let i=0;i<x.length;i++){if(x[i]==="(")d++;if(x[i]===")"&&--d===0){end=i;break;}}if(end!==x.length-1)break;x=x.slice(1,-1).trim();}return x;}
function split(x,op){x=strip(x);const stack=[],close={")":"(","]":"[","}":"{"};for(let p=0;p<x.length;p++){const c=x[p];if(!stack.length&&x.startsWith(op,p))return[x.slice(0,p).trim(),x.slice(p+op.length).trim()];if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==close[c])throw Error("Expression delimiter");}throw Error("Missing top-level "+op);}
function project(x,path){for(const i of path)x=split(x,"∧")[i-1];return strip(x);}
function parseLiteral(s,name){let p=s.indexOf(":=",s.indexOf("def "+name));p=s.indexOf("[",p);function ws(){while(p<s.length&&/\s/.test(s[p]))p++;}function read(){ws();const c=s[p];if(c==="["||c==="("){const e=c==="["?"]":")";p++;const a=[];ws();while(s[p]!==e){a.push(read());ws();if(s[p]===",")p++;else if(s[p]!==e)throw Error("Literal separator");ws();}p++;return a;}const m=/^\d+/.exec(s.slice(p));if(!m)throw Error("Nonliteral table");p+=m[0].length;return +m[0];}return read();}
function subst(s,map){return s.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,k=>Object.prototype.hasOwnProperty.call(map,k)?map[k]:k);}

const X={signature,strip,split,project,parseLiteral,subst};

  const checks=[], findings=[];
  const json=x=>JSON.stringify(x,null,2)+"\n";
  const norm=x=>x.replace(/\s+/g,"");
  function check(name,pass,evidence=null){if(!pass)throw Error(name);checks.push({name,pass:true,evidence});}
  function equal(name,a,b){check(name,a===b,{actual:typeof a==="string"&&a.length>350?U.pin(a):a,expected:typeof b==="string"&&b.length>350?U.pin(b):b});}
  function same(name,a,b){equal(name,norm(a),norm(b));}
  function contains(name,s,t){check(name,s.includes(t),t.length<300?t:U.pin(t));}
  function one(s,a,b,name){check(name+" occurrence",s.split(a).length===2,U.pin(a));return s.replace(a,b);}
  function mul(a,b){return a.reduce((s,v,k)=>s+v*b[k],0);}
  function words(s){const out=[];let start=-1,st=[];const C={")":"(","]":"[","}":"{"};for(let p=0;p<=s.length;p++){let c=s[p]||" ";if(start<0&&!/\s/.test(c))start=p;if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==C[c])throw Error("Argument delimiter");if(/\s/.test(c)&&!st.length&&start>=0){out.push(s.slice(start,p));start=-1;}}if(st.length)throw Error("Argument unclosed");return out;}
  function ex(s){s=X.strip(s);if(!s.startsWith("∃ "))throw Error("Expected existential");let st=[],C={")":"(","]":"[","}":"{"};for(let p=2;p<s.length;p++){const c=s[p];if(!st.length&&c===",")return {binders:s.slice(2,p).trim(),body:s.slice(p+1).trim()};if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==C[c])throw Error("Existential delimiter");}throw Error("Existential end");}
  function chain(s){const out=[];for(;;){const term=X.strip(s);if(/^(?:∀|∃)\s/.test(term)){out.push(term);return out;}let p;try{p=X.split(term,"∧");}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;out.push(term);return out;}let arrow=null;try{arrow=X.split(term,"→");}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;}if(arrow&&arrow[0].length<p[0].length){out.push(term);return out;}out.push(X.strip(p[0]));s=p[1];}}
  function theoremBlock(src,name){const re=new RegExp("^(?:private )?theorem "+name+"\\b","m"),m=re.exec(src);if(!m)throw Error("Theorem "+name);const tail=src.slice(m.index),next=/\n(?:private theorem|theorem|def|abbrev|structure|namespace|end|#print)\b/.exec(tail);return tail.slice(0,next?next.index:tail.length).trimEnd();}
  function binders(header,name){const sig=header.slice(header.indexOf(name)+name.length),out=[];let p=0;while(p<sig.length){while(/\s/.test(sig[p]||""))p++;if(!"({[".includes(sig[p]||"\0"))break;const start=p,st=[],C={")":"(","]":"[","}":"{"};do{const c=sig[p++];if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==C[c])throw Error("Binder");}while(st.length&&p<sig.length);const inner=sig.slice(start+1,p-1),ix=inner.indexOf(":");for(const n of inner.slice(0,ix).trim().split(/\s+/))out.push({name:n,type:inner.slice(ix+1).trim()});}return out;}



const R=JSON.parse(input.data_report),F=input.foundation;
const pinExpected={data_report:"f142706d477390df07e51455367fe1b09e6d2686",data_code:"55d6bc199b9666bb092e8226332d6539755aa3ad",data_reproduction:"ef2bd2fdd8af2203ee48c68674cea2e665d3f7af",foundation:"8a865176625283648a8a20dd2411ed77670eb0a2"};
for(const[k,id]of Object.entries(pinExpected))equal("whole genuine "+k,U.pin(input[k]).git_blob,id);
equal("two fixed witnesses",R.witnesses.length,2);equal("frozen report status",R.status,"EXPLICIT_FINITE_HISTORY_DATA");
const [w0,w1]=R.witnesses,labels=["X","W","V","S","M","K","J","C","B","F","A","E","D"],clocks=[1,0,0,0,1,0,0,0,0,1,1,1];
equal("exact seed0",w0.integers[0],input.seed0);equal("exact seed1",w1.integers[0],input.seed1);
equal("same final0",w0.integers[12],input.current);equal("same final1",w1.integers[12],input.current);
const digits=n=>n.split("").reverse().map(Number);
const rev=n=>BigInt(n.toString().split("").reverse().join(""));
const rows=[];
for(let wi=0;wi<2;wi++){
 const W=R.witnesses[wi];
 equal("complete thirteen rows "+wi,W.rows.length,13);equal("complete thirteen numbers "+wi,W.integers.length,13);
 equal("complete names "+wi,json(W.rows.map(r=>r.name)),json(labels));
 for(let i=0;i<13;i++){
  const r=W.rows[i],ds=digits(W.integers[i]),q=ds.map((v,j)=>v+ds[ds.length-1-j]),c=[0];
  for(const v of q)c.push(Math.floor((v+c[c.length-1])/10));
  equal("actual full column row "+wi+"/"+i,json(q),json(r.q));
  equal("actual full low carry "+wi+"/"+i,json(c),json(r.carry));
  equal("actual final carry "+wi+"/"+i,c[c.length-1],r.grow);
  check("positive canonical integer "+wi+"/"+i,BigInt(W.integers[i])>0n&&ds[ds.length-1]>0&&ds.every(d=>d>=0&&d<=9));
  check("actual folded admissibility "+wi+"/"+i,q.every((v,j)=>v<=18&&v===q[q.length-1-j]&&(j!==q.length-1-j||v%2===0)));
  if(i<12){equal("actual fixed reverse-add step "+wi+"/"+i,(BigInt(W.integers[i])+rev(BigInt(W.integers[i]))).toString(),W.integers[i+1]);equal("actual clock "+wi+"/"+i,r.grow,clocks[i]);}
  if(wi===0||i<2)rows.push({id:i<2?labels[i]+wi:labels[i],index:i,witness:wi,number:W.integers[i],width:q.length,digits:ds,q,carry:c,grow:r.grow});
  if(wi===1&&i>=2)equal("same suffix integer "+i,W.integers[i],w0.integers[i]);
 }
 equal("first K non-nine "+wi,W.rows[5].q.findIndex((v,i)=>i>=7&&v!==9),13);
}
equal("fifteen distinct canonical rows",rows.length,15);
equal("same W folded word",json(w0.rows[1]),json(w1.rows[1]));
const byId=Object.fromEntries(rows.map(r=>[r.id,r]));
const module="P196.Direct196Nongrowth.GroupThreeFiniteCenterWitness";
const list=x=>"["+x.join(",")+"]";
const digit=r=>"digits"+r.id;
const q=r=>"q"+r.id;
const rowType=r=>"Canonical "+r.number+" "+digit(r)+" "+r.width+" ∧\n    Admissible "+r.width+" "+q(r)+" ∧\n    (List.range "+r.width+").map "+q(r)+" = "+list(r.q)+" ∧\n    (List.range "+(r.width+1)+").map (carry "+q(r)+") = "+list(r.carry)+" ∧\n    (List.range "+(r.width+1)+").map (fun i => backCarry "+q(r)+" "+r.width+" i) = "+list(r.carry.slice().reverse());


let body="";
for(const r of rows){
 body+="def "+digit(r)+" : Nat → Nat\n"+r.digits.map((d,i)=>"  | "+i+" => "+d).join("\n")+"\n  | _ => 0\n\n";
 body+="def "+q(r)+" : Nat → Nat := columnSum "+digit(r)+" "+r.width+"\n\n";
 body+="private theorem can"+r.id+" : Canonical "+r.number+" "+digit(r)+" "+r.width+" := by\n  refine ⟨by decide, ?_, by decide, by decide⟩\n  have hDigits : ∀ i : Fin "+r.width+", "+digit(r)+" i ≤ 9 := by decide\n  intro i hi\n  exact hDigits ⟨i, hi⟩\n\n";
 body+="private theorem row"+r.id+" :\n    "+rowType(r)+" := by\n  exact ⟨can"+r.id+", NormalizationBridge.canonical_admissible "+r.number+" "+digit(r)+" "+r.width+" can"+r.id+", by decide, by decide, by decide⟩\n\n";
}
const edgeIds=[];
for(let wi=0;wi<2;wi++){
 for(let i=0;i<12;i++){
  if(wi===1&&i>=2)continue;
  const a=byId[i<2?labels[i]+wi:labels[i]],b=byId[i+1<2?labels[i+1]+wi:labels[i+1]];
  const nm="step"+a.id;edgeIds.push({name:nm,from:a.id,to:b.id,number:a.number,next:b.number});
  body+="private theorem "+nm+" : Lychrel196.step "+a.number+" = "+b.number+" := by\n  exact (FoldedDecimal.step_eq_word_value "+a.number+" "+digit(a)+" "+q(a)+" "+a.width+"\n    can"+a.id+" (fun _ _ => rfl)).trans (by decide)\n\n";
 }
}
const orbits=[[],[]];
for(let wi=0;wi<2;wi++){
 const W=R.witnesses[wi],seed=W.integers[0];
 for(let i=0;i<13;i++){
  const name="orbit"+wi+"_"+i;orbits[wi].push(name);
  body+="private theorem "+name+" : orbit "+seed+" "+i+" = "+W.integers[i]+" := by\n";
  if(i===0)body+="  rfl\n\n";
  else{const prev=i-1<2?labels[i-1]+wi:labels[i-1];body+="  change Lychrel196.step (orbit "+seed+" "+(i-1)+") = "+W.integers[i]+"\n  exact (congrArg Lychrel196.step "+orbits[wi][i-1]+").trans step"+prev+"\n\n";}
 }
}
const historyName="two_positive_twelve_step_histories";
const historyType="0 < "+input.seed0+" ∧ 0 < "+input.seed1+" ∧\n    "+input.seed0+" ≠ "+input.seed1+" ∧\n    "+input.seed0+" ≠ 196 ∧ "+input.seed1+" ≠ 196 ∧\n    ("+w0.integers.map((n,i)=>"orbit "+input.seed0+" "+i+" = "+n).join(" ∧\n      ")+") ∧\n    ("+w1.integers.map((n,i)=>"orbit "+input.seed1+" "+i+" = "+n).join(" ∧\n      ")+") ∧\n    orbit "+input.seed0+" 2 = orbit "+input.seed1+" 2 ∧\n    orbit "+input.seed0+" 12 = orbit "+input.seed1+" 12";
body+="theorem "+historyName+" :\n    "+historyType+" := by\n  exact ⟨by decide, by decide, by decide, by decide, by decide,\n    ⟨"+orbits[0].join(", ")+"⟩,\n    ⟨"+orbits[1].join(", ")+"⟩,\n    orbit0_2.trans orbit1_2.symm, orbit0_12.trans orbit1_12.symm⟩\n\n";
const rowsName="complete_thirteen_row_realization";
const rowsType=rows.map(r=>"("+rowType(r)+")").join(" ∧\n    ");
body+="theorem "+rowsName+" :\n    "+rowsType+" := by\n  exact ⟨"+rows.map(r=>"row"+r.id).join(", ")+"⟩\n\n";


const prefixTerms=[
 ["qX0",6,w0.rows[0].q.slice(0,6)],["qX1",6,w1.rows[0].q.slice(0,6)],
 ...[1,2,3,4].map(i=>["q"+(i===1?"W0":labels[i]),6,w0.rows[i].q.slice(0,6)]),
 ...[5,6,7,8,9].map(i=>["q"+labels[i],7,w0.rows[i].q.slice(0,7)]),
 ["qD",12,w0.rows[12].q.slice(0,12)]
];
const centerName="retained_group_three_center_first_exit";
const centerFields=[
 ...prefixTerms.map(([q,n,vs])=>"(List.range "+n+").map "+q+" = "+list(vs)),
 "["+w0.rows.slice(0,12).map((r,i)=>"carry q"+(i<2?labels[i]+"0":labels[i])+" "+r.q.length).join(",")+"] = "+list(clocks),
 "carry qX1 25 = 1","qM 6 = 12","qM 7 = 15","qF 5 = 6","qK 5 = 12","qD 5 = 14",
 "(∀ i, 7 ≤ i → i < 13 → qK i = 9)","qK 13 ≠ 9",
 "qK 13 = 6","qJ 13 = 14","qC 13 = 8","qB 13 = 18","qF 13 = 16",
 "2*13 = 26","13 < 26-5"
];
const centerType=centerFields.join(" ∧\n    ");
body+="theorem "+centerName+" :\n    "+centerType+" := by\n";
body+="  have hBefore : ∀ i, 7 ≤ i → i < 13 → qK i = 9 := by\n    have hFinite : ∀ i : Fin 13, 7 ≤ i.val → qK i.val = 9 := by decide\n    intro i hLow hHigh\n    exact hFinite ⟨i, hHigh⟩ hLow\n";
body+="  exact ⟨"+centerFields.map(s=>s.startsWith("(∀ i,")?"hBefore":"by decide").join(", ")+"⟩\n\n";
const publicNames=[historyName,rowsName,centerName],publicTypes=[historyType,rowsType,centerType];
const prefix="import P196.Foundations.LychrelDigitSums\n\n/-!\nSOURCE_ONLY_UNCOMPILED. Two fixed positive finite histories from frozen DATA.\nBoth explicitly named seeds reach the same current value after12 reverse-add\nsteps and join after2. All actual canonical digits, full folded words and both\ncarry traces are retained. The first K-non9 column is13, exactly the midpoint.\nNo search is rerun. No actual196 reachability, P196 return cycle, or arbitrary\nfinite-word extension theorem is claimed. Ordinary kernel decide only.\n-/\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\nopen Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap\nnamespace "+module+"\n\n";
const source=prefix+body+publicNames.map(n=>"#print axioms "+n).join("\n")+"\nend "+module+"\n";
const audit="import "+module+"\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\nopen Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap\nopen "+module+"\n\n"+publicNames.map((n,i)=>"example :\n    "+publicTypes[i]+" := "+n+"\n\n").join("")+publicNames.map(n=>"#check @"+module+"."+n+"\n#print axioms "+module+"."+n).join("\n")+"\n";


const APIs={Canonical:{namespace:"DecimalDigits",kind:"def"},step_eq_word_value:{namespace:"FoldedDecimal",kind:"theorem"},canonical_admissible:{namespace:"NormalizationBridge",kind:"theorem"},orbit:{namespace:"Lychrel196",kind:"def"},step:{namespace:"Lychrel196",kind:"def"},value:{namespace:"DecimalDigits",kind:"def"},columnSum:{namespace:"DecimalDigits",kind:"def"},carry:{namespace:"DecimalDigits",kind:"def"},backCarry:{namespace:"DecimalZeroGap",kind:"def"}};
const apiTable=[];
for(const [name,a]of Object.entries(APIs)){
 const re=new RegExp("^"+a.kind+" "+name+"\\b","m"),m=re.exec(F);check("public Foundation API "+name,!!m);
 const before=F.slice(0,m.index),opens=[...before.matchAll(/^(namespace|end)\s+(\S+)/gm)];let scope=[];for(const s of opens){if(s[1]==="namespace")scope.push(s[2]);else scope.pop();}
 equal("exact Foundation namespace "+name,scope[scope.length-1],a.namespace);
 let block=F.slice(m.index);const end=/\n(?:private theorem|theorem|def|instance|#print|\/--|namespace|end)\b/.exec(block.slice(1));block=block.slice(0,end?end.index+1:Math.min(block.length,1200)).trimEnd();
 apiTable.push({name:a.namespace+"."+name,kind:a.kind,offset:m.index,body:block,foundation:input.foundation_pin});
}
equal("one exact Foundation import",json([...source.matchAll(/^import (\S+)$/gm)].map(x=>x[1])),json(["P196.Foundations.LychrelDigitSums"]));
equal("exact public3 membership",json([...source.matchAll(/^theorem (\w+)\b/gm)].map(x=>x[1])),json(publicNames));
equal("exact fourteen unique numeric edges",edgeIds.length,14);
equal("fifteen canonical digit functions",(source.match(/^def digits/gm)||[]).length,15);
equal("fifteen actual column functions",(source.match(/^def q/gm)||[]).length,15);
equal("fifteen private canonical proofs",(source.match(/^private theorem can/gm)||[]).length,15);
equal("fifteen private complete carry records",(source.match(/^private theorem row/gm)||[]).length,15);
equal("fourteen public Foundation step bridges",(source.match(/FoldedDecimal\.step_eq_word_value/g)||[]).length,14);
equal("fifteen public canonical admissibility calls",(source.match(/NormalizationBridge\.canonical_admissible/g)||[]).length,15);
equal("twenty-six fixed orbit identities",(source.match(/^private theorem orbit/gm)||[]).length,26);
check("ordinary kernel decide only",!/\b(?:native_decide|sorry|admit)\b/.test(source+audit));
check("no custom axiom or unsafe definition",!/^\s*(?:axiom|unsafe|opaque)\b/m.test(source));
check("no direct large numeric orbit reduction",!source.includes("by\n  decide")&&!source.includes("reverseFuel"));
const endpoints=[];
const starts=[...audit.matchAll(/^example\b/gm)].map(m=>m.index);
for(let i=0;i<publicNames.length;i++){
 const n=publicNames[i],sig=X.signature(source,n),a=X.signature(audit.slice(starts[i]),"example",true);
 equal(n+" closed zero-argument endpoint",binders(sig.header,n).length,0);
 same(n+" exact full result",sig.result,publicTypes[i]);
 same(n+" imported audit complete type",sig.type,a.type);
 contains(n+" source axiom query",source,"#print axioms "+n);
 contains(n+" audit axiom query",audit,"#print axioms "+module+"."+n);
 endpoints.push({module,endpoint:n,fully_qualified_name:module+"."+n,arguments:0,complete_public_header:sig.header,complete_literal_type:a.header});
}
for(const r of rows){
 contains("actual digits definition "+r.id,source,"def q"+r.id+" : Nat → Nat := columnSum digits"+r.id+" "+r.width);
 contains("finite canonical bound "+r.id,source,"have hDigits : ∀ i : Fin "+r.width+", digits"+r.id+" i ≤ 9 := by decide");
 contains("complete actual carry map "+r.id,source,"(List.range "+(r.width+1)+").map (carry q"+r.id+") = "+list(r.carry));
 contains("complete actual reflected map "+r.id,source,"(List.range "+(r.width+1)+").map (fun i => backCarry q"+r.id+" "+r.width+" i) = "+list(r.carry.slice().reverse()));
}
for(const e of edgeIds){contains(e.name+" actual canonical/value proof",source,"can"+e.from+" (fun _ _ => rfl)).trans (by decide)");}
equal("fixed center tuple",json([5,6,7,8,9].map(i=>w0.rows[i].q[13])),json([6,14,8,18,16]));
equal("actual M width26",byId.M.width,26);equal("actual K width27",byId.K.width,27);
equal("actual X width25",byId.X0.width,25);equal("actual current width30",byId.D.width,30);
equal("center doubled equals M width",2*13,byId.M.width);
check("all six prior K positions are nine",byId.K.q.slice(7,13).every(v=>v===9));
check("center K is non-nine",byId.K.q[13]!==9);
contains("bounded first-exit proof",source,"have hFinite : ∀ i : Fin 13, 7 ≤ i.val → qK i.val = 9 := by decide");
contains("no source196 occurrence asserted",source,"No actual196 reachability");
findings.push(
"Only the two immutable positive seeds from the exact report are used; the partial graph and search program are not executed.",
"All26 stored integer-row occurrences are checked by fixed BigInt reverse-add, and the two histories share the suffix from step2.",
"Fifteen distinct canonical digit rows cover the two initial pairs and all eleven shared subsequent numbers.",
"Canonical proofs use finite digit bounds, a nonzero leading digit and exact DecimalDigits.value; no infinite Nat quantifier is sent directly to decide.",
"Each folded q definition is the actual columnSum of its corresponding canonical digits.",
"Complete lower and reflected carry traces are returned for every distinct row, with no guessed local port substituted.",
"Admissibility follows from the existing public NormalizationBridge.canonical_admissible theorem.",
"Fourteen distinct step identities use the existing public FoldedDecimal.step_eq_word_value, then exact finite decimal evaluation.",
"Twenty-six orbit identities are composed using congrArg step and exact transitivity; no large direct reverseFuel proof is introduced.",
"Both seeds are explicitly positive, distinct, and different from196; their common step2 and step12 values are returned.",
"The thirteen-row clocks are exactly100010000111 and all retained group3 prefixes and current D prefix are explicit.",
"The actual M6=12, M7=15, F5=6, K5=12 and D5=14 guards are returned without external hypotheses.",
"The first K non-nine index after7 is exactly13, with K/J/C/B/F center values6/14/8/18/16.",
"The first-exit index is exactly at the midpoint2*13=N26, preserving the equality case.",
"All three public zero-argument statements have complete imported examples and individual axiom queries.",
"This is an author source construction. Independent source review and all native compilation/replay/kernel-audit outcomes remain pending."
);
const report={schema:"p196-group3-fixed-finite-history-author-review-v1",status:"PASS_SOURCE_CONSTRUCTION_ONLY",passed:checks.length,findings,checks,source:U.pin(source),audit:U.pin(audit),full_endpoints:3,arguments:[0,0,0],fixed_histories:2,actual_integer_rows_checked:26,distinct_canonical_rows:15,distinct_step_proofs:14,graph_search_runs:0,old_data_producer_runs:0,native_runs:0,qualification:"The actual Lean proof is frozen but uncompiled. Ordinary kernel decide is requested; no native_decide, host execution or actual196 reachability claim."};
const provenance={schema:"p196-group3-finite-witness-provenance-v1",status:"SOURCE_ONLY_UNCOMPILED",data_report:input.data_report_pin,data_code:input.data_code_pin,data_reproduction:input.data_reproduction_pin,original_graph_input_locator:input.original_graph_input_locator,original_graph_input_consumed:false,data_producer_executed:false,foundation:input.foundation_pin,public_api_calls:apiTable,seeds:[input.seed0,input.seed1],common_current:input.current,independent_review:"PENDING",native_acceptance:null};
return {files:{"GroupThreeFiniteCenterWitness.lean":source,"full_type_audit.lean":audit,"ENDPOINTS.json":json({schema:"p196-complete-closed-endpoints-v1",module,source:U.pin(source),audit:U.pin(audit),endpoints}),"EXACT_ROWS.json":json({schema:"p196-fixed-thirteen-row-numeric-witness-v1",rows,edges:edgeIds,histories:R.witnesses.map(w=>({integers:w.integers,first_K_non_nine:w.first_K_non_nine})),widths:w0.rows.map(r=>({name:r.name,width:r.q.length})),clocks}),"FOUNDATION_API.json":json(apiTable),"PROVENANCE.json":json(provenance),"AUTHOR_REVIEW.json":json(report)},report};
