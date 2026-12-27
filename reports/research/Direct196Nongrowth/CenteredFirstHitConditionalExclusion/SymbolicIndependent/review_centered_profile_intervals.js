function reviewCenteredProfileIntervals(I) {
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

  const json=x=>JSON.stringify(x,null,2)+"\n";
  const checks=[],findings=[];
  function demand(ok,msg,data=null){if(!ok)throw Error(msg+(data===null?"":" "+JSON.stringify(data)));}
  function ck(id,ok,detail=null){demand(ok,id,detail);checks.push({id,passed:true,detail});}
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function pinCheck(label,raw,pin){const actual=U.pin(raw);ck(label,same(actual,pin),{actual,expected:pin});}
  const root=I.root, input=JSON.parse(root.input.raw), report=JSON.parse(root.report.raw), repro=JSON.parse(root.reproduction.raw);
  pinCheck("whole Root input",root.input.raw,root.input.pin);
  pinCheck("whole Root program read as source only",root.program.raw,root.program.pin);
  pinCheck("whole Root report",root.report.raw,root.report.pin);
  pinCheck("whole Root reproduction",root.reproduction.raw,root.reproduction.pin);
  pinCheck("exact complete Foundation",I.foundation.raw,I.foundation.pin);
  pinCheck("exact DoubleLowGuard source",I.guard.raw,I.guard.pin);
  ck("pinned Root input identity",root.input.pin.git_blob==="f282e42cb09e41f4cb24dcae2d6309fe426217d7");
  ck("pinned Root program identity",root.program.pin.git_blob==="082eefbf3f9d96ffab5d723c9173b7d9239beee8");
  ck("pinned Root report identity",root.report.pin.git_blob==="2cd7bceda45f381c699c0270a981fe77d396af5a");
  ck("pinned Root reproduction identity",root.reproduction.pin.git_blob==="72224ff70b47e154983d8425b4365cc11a0b5252");
  ck("exact source binding from Root input",input.foundation_source===I.foundation.pin.git_blob&&input.double_guard_source===I.guard.pin.git_blob);
  ck("exact Foundation body",I.foundation.pin.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
  ck("exact guard body",I.guard.pin.git_blob==="a10df83304707039c299ff7737d31a057e5f1749");
  ck("all parameter cuts begin at13",input.domain_min===13&&report.parameter_domain==="Every integer cut>=13");
  ck("Root report records328 successful checks",report.passed===true&&report.checks.length===328&&report.checks.every(x=>x.passed===true));
  ck("Root original execution count is bound not repeated",repro.complete_executions===2&&repro.two_whole_reports_identical===true);
  for(const [key,name] of [["input","INPUTS.json"],["program","PROGRAM.js"],["report","REPORT.json"]])ck("Root reproduction pin "+name,same(root[key].pin,repro.files[name]));
  const foundationDefinitions={
    carry:"def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10",
    output:"def output (q : Nat → Nat) (i : Nat) : Nat :=\n  (q i + carry q i) % 10",
    reflected:"def reflected (d : Nat → Nat) (L : Nat) (i : Nat) : Nat :=\n  d (L - 1 - i)",
    columnSum:"def columnSum (d : Nat → Nat) (L : Nat) (i : Nat) : Nat :=\n  d i + reflected d L i",
    extended:"def extended (q : Nat → Nat) (L i : Nat) : Nat :=\n  if i < L then output q i else carry q L",
    nextColumns:"def nextColumns (q : Nat → Nat) (L : Nat) (i : Nat) : Nat :=\n  if carry q L = 0 then columnSum (output q) L i\n  else columnSum (extended q L) (L + 1) i",
    nextWidth:"def nextWidth (q : Nat → Nat) (L : Nat) : Nat :=\n  if carry q L = 0 then L else L + 1",
    backCarry:"def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)"
  };
  for(const [name,raw] of Object.entries(foundationDefinitions))ck("literal Foundation "+name,I.foundation.raw.includes(raw),raw);
  function theorem(src,name){
    const m=new RegExp("^theorem "+name+"\\b","m").exec(src);demand(m,"public theorem "+name);
    const tail=src.slice(m.index),end=/\n(?:theorem|private theorem|def|namespace|end|#print)\b/.exec(tail);
    return tail.slice(0,end?end.index:tail.length).trimEnd();
  }
  const trace=theorem(I.foundation.raw,"forward_trace_unique");
  ck("public carry uniqueness interface",trace.includes("(hzero : a 0 = 0)")&&trace.includes("(hstep : ∀ i, i < k → a (i + 1) = (q i + a i) / 10)")&&trace.includes("∀ i, i ≤ k → a i = carry q i"));
  const guardDef="def DoubleLowGuard (a s t : Nat) : Prop :=\n  a % 5 = 0 ∨\n  (a % 5 = 1 ∧ 2 * s + t ≤ 5) ∨\n  (a % 5 = 2 ∧ s = 0 ∧ t ≤ 1) ∨\n  (a % 5 = 4 ∧ (s = 2 ∨ (s = 1 ∧ 1 ≤ t)))";
  ck("literal complete guard definition",I.guard.raw.includes(guardDef),guardDef);
  ck("four conditional source profiles only",same(input.cases.map(x=>[x.f4,x.f5]),[[8,6],[8,15],[17,6],[17,15]]));
  const ADD=(x,y)=>[x[0]+y[0],x[1]+y[1]];
  const SUB=(x,y)=>[x[0]-y[0],x[1]-y[1]];
  const SHIFT=(x,n)=>[x[0],x[1]+n];
  const EQ=(x,y)=>x[0]===y[0]&&x[1]===y[1];
  const VAL=(x,c)=>BigInt(x[0])*BigInt(c)+BigInt(x[1]);
  const ALL={lo:13,hi:null};
  function validAffine(x){return Array.isArray(x)&&x.length===2&&x.every(Number.isSafeInteger);}
  function leEvery(x,y,d){
    demand(validAffine(x)&&validAffine(y),"integer affine coefficients");
    const delta=SUB(y,x);
    if(d.hi===null&&delta[0]<0)return false;
    const at=delta[0]>=0?d.lo:d.hi;
    return VAL(delta,at)>=0n;
  }
  const eqEvery=(x,y,d)=>leEvery(x,y,d)&&leEvery(y,x,d);
  const ltEvery=(x,y,d)=>leEvery(SHIFT(x,1),y,d);
  function floorDiv(x,y){
    demand(y!==0n,"nonzero divisor");
    if(y<0n){x=-x;y=-y;}
    let q=x/y;if(x%y<0n)q-=1n;return q;
  }
  function parameterDomains(lines){
    const uniq=[...new Map(lines.map(x=>[JSON.stringify(x),x])).values()];
    const cuts=new Set([13]);
    for(let i=0;i<uniq.length;i++)for(let j=i+1;j<uniq.length;j++){
      const a=BigInt(uniq[i][0])-BigInt(uniq[j][0]),b=BigInt(uniq[i][1])-BigInt(uniq[j][1]);
      if(a===0n)continue;
      const k=floorDiv(-b,a);
      for(const t of [k,k+1n])if(t>=13n){
        demand(t<=BigInt(Number.MAX_SAFE_INTEGER),"finite boundary exact integer range");
        cuts.add(Number(t));
      }
    }
    const starts=[...cuts].sort((a,b)=>a-b);
    return starts.map((lo,k)=>({lo,hi:k+1<starts.length?starts[k+1]-1:null}));
  }
  function parts(p,label){
    let at=[0,0];const out=[];
    function emit(v,len,kind){
      demand(Number.isSafeInteger(v)&&validAffine(len),label+" valid piece");
      demand(leEvery([0,0],len,ALL),label+" nonnegative run length",{len});
      const end=ADD(at,len);
      if(!EQ(at,end))out.push({lo:at,hi:end,value:v,kind});
      at=end;
    }
    p.prefix.forEach(v=>emit(v,[0,1],"prefix"));
    emit(p.left.value,[1,p.left.count_offset],"left");
    p.middle.forEach(v=>emit(v,[0,1],"middle"));
    emit(p.right.value,[1,p.right.count_offset],"right");
    p.suffix.forEach(v=>emit(v,[0,1],"suffix"));
    demand(out.length>0&&EQ(out[0].lo,[0,0]),label+" starts at0");
    for(let j=1;j<out.length;j++)demand(EQ(out[j-1].hi,out[j].lo),label+" consecutive partition");
    return {pieces:out,end:at};
  }
  function shifted(p,n){return p.map(s=>({...s,lo:SHIFT(s.lo,n),hi:SHIFT(s.hi,n)}));}
  function reflected(p,width){return p.map(s=>({...s,lo:SUB(width,s.hi),hi:SUB(width,s.lo)})).reverse();}
  function arrangement(lists,width,label){
    const lines=[[0,0],width,...lists.flatMap(p=>p.flatMap(s=>[s.lo,s.hi]))];
    const domains=parameterDomains(lines),strata=[];
    for(const d of domains){
      const unique=[...new Map(lines.map(x=>[JSON.stringify(x),x])).values()];
      unique.sort((a,b)=>{const x=VAL(a,d.lo),y=VAL(b,d.lo);return x<y?-1:x>y?1:a[0]-b[0]||a[1]-b[1];});
      for(let i=1;i<unique.length;i++)demand(leEvery(unique[i-1],unique[i],d),label+" symbolic boundary order",{domain:d,left:unique[i-1],right:unique[i]});
      const groups=[];
      for(const line of unique){
        if(groups.length&&eqEvery(groups[groups.length-1][0],line,d))groups[groups.length-1].push(line);
        else groups.push([line]);
      }
      const bounds=groups.map(g=>g[0]),z=bounds.findIndex(x=>eqEvery(x,[0,0],d)),last=bounds.findIndex(x=>eqEvery(x,width,d));
      demand(z>=0&&last>z,label+" complete0toWidth span",{domain:d,z,last});
      const atoms=[];
      for(let j=z;j<last;j++){
        const lo=bounds[j],hi=bounds[j+1];
        demand(ltEvery(lo,hi,d),label+" nonempty integer atom",{domain:d,lo,hi});
        const selected=lists.map((p,k)=>{
          const good=p.map((s,i)=>({s,i})).filter(x=>leEvery(x.s.lo,lo,d)&&leEvery(hi,x.s.hi,d));
          demand(good.length===1,label+" unique piece cover",{domain:d,lo,hi,list:k,matches:good.length});
          return {piece:good[0].i,value:good[0].s.value};
        });
        atoms.push({lo,hi,selected});
      }
      demand(atoms.length>0&&eqEvery(atoms[0].lo,[0,0],d)&&eqEvery(atoms[atoms.length-1].hi,width,d),label+" no omitted edge interval");
      for(let j=1;j<atoms.length;j++)demand(eqEvery(atoms[j-1].hi,atoms[j].lo,d),label+" no internal gap");
      strata.push({domain:d,ordered_boundaries:bounds,atoms});
    }
    demand(domains[0].lo===13&&domains[domains.length-1].hi===null,label+" all unbounded cuts");
    for(let j=1;j<domains.length;j++)demand(domains[j-1].hi+1===domains[j].lo,label+" no parameter gap");
    return strata;
  }
  function point(part,pos,label){
    const domains=parameterDomains([pos,SHIFT(pos,1),...part.flatMap(s=>[s.lo,s.hi])]),out=[];
    for(const d of domains){
      const good=part.filter(s=>leEvery(s.lo,pos,d)&&ltEvery(pos,s.hi,d));
      demand(good.length===1,label+" exact parameterized point",{d,matches:good.length});
      out.push({domain:d,value:good[0].value});
    }
    return out;
  }
  function rootBlock(cse,field,value){
    const good=report.certificate.filter(x=>same(x.case,[cse.f4,cse.f5])&&same(x[field],value));
    demand(good.length===1,"unique Root certificate block",{case:[cse.f4,cse.f5],field,value,count:good.length});
    return good[0];
  }
  function bindRootCells(strata,cells,kind,label){
    for(const cell of cells){
      demand(cell.c.min===13&&cell.c.max===null,label+" reported cell unbounded cut domain");
      demand(cell.lows.every(validAffine)&&cell.ups.every(validAffine),label+" valid cell boundaries");
    }
    const ledger=[],allUsage=new Set();
    for(const stratum of strata){
      const d=stratum.domain,usage=new Set(),atoms=[];
      for(const atom of stratum.atoms){
        const vals=atom.selected.map(x=>x.value);
        let result,expected;
        if(kind==="carry"){
          expected=vals[2];result=Math.floor((vals[0]+vals[1])/10);
          demand(result===expected,label+" actual carry recurrence",vals);
        }else{
          const low=vals[0]===null?vals[1]:(vals[0]+vals[1])%10;
          const back=vals[2]===null?vals[3]:(vals[2]+vals[3])%10;
          result=low+back;expected=vals[4];
          demand(result===expected,label+" actual output/extended/nextColumns",vals);
        }
        const rootValues=kind==="carry"?vals:[vals[0]===null?vals[1]:(vals[0]+vals[1])%10,vals[2]===null?vals[3]:(vals[2]+vals[3])%10,vals[4]];
        const matches=cells.map((cell,index)=>({cell,index})).filter(({cell})=>
          cell.lows.every(x=>leEvery(x,atom.lo,d))&&cell.ups.every(x=>leEvery(SHIFT(atom.hi,-1),x,d))&&same(cell.values,rootValues));
        demand(matches.length===1,label+" whole Root cell exactly covers atom",{domain:d,lo:atom.lo,hi:atom.hi,rootValues,count:matches.length});
        const r=matches[0].index;usage.add(r);allUsage.add(r);
        atoms.push({lo:atom.lo,hi_exclusive:atom.hi,values:vals,actual:result,expected,root_cell:r});
      }
      demand(usage.size===cells.length,label+" every reported cell has integer points for this entire parameter stratum",{domain:d,used:usage.size,reported:cells.length});
      ledger.push({domain:d,ordered_boundaries:stratum.ordered_boundaries,atoms,all_reported_cells_nonempty:true});
    }
    demand(allUsage.size===cells.length,label+" no uncovered reported cell");
    return ledger;
  }
  const rowNames=["F","A","E","D","U","R","Q","S"],widths=[1,2,3,4,4,4,4,5],grow=[1,1,1,0,0,0,1,0];
  ck("Root certificate60 task records",report.certificate.length===60);
  const carryProofs=[],transitionProofs=[],centerProofs=[],unique=new Map();
  let rootCarryCount=0,rootNextCount=0,independentAtoms=0;
  for(const cse of input.cases){
    const caseLabel=cse.f4+"_"+cse.f5;
    ck(caseLabel+" exact row order",same(cse.profiles.map(x=>x.row),rowNames));
    ck(caseLabel+" exact F-relative times",same(cse.profiles.map(x=>x.time_from_F),[0,1,2,3,4,5,6,7]));
    ck(caseLabel+" widths",same(cse.profiles.map(x=>x.width_delta),widths));
    ck(caseLabel+" complete terminal clocks",same(cse.profiles.map(x=>x.grow),grow));
    ck(caseLabel+" initial full F prefix",same(cse.profiles[0].q.prefix,[18,16,13,5,cse.f4,cse.f5]));
    ck(caseLabel+" initial F center16",same(cse.profiles[0].q.middle,[16]));
    const rows=[];
    for(let k=0;k<8;k++){
      const row=cse.profiles[k],label=caseLabel+"_"+row.row,qp=parts(row.q,label+".q"),cp=parts(row.carry,label+".carry"),L=[2,row.width_delta];
      ck(label+" complete contiguous q partition",EQ(qp.end,L)&&row.q.length_delta===row.width_delta,{end:qp.end,width:L,pieces:qp.pieces.length});
      ck(label+" complete contiguous carry partition",EQ(cp.end,SHIFT(L,1))&&row.carry.length_delta===row.width_delta+1,{end:cp.end,pieces:cp.pieces.length});
      ck(label+" nonnegative run lengths for every cut>=13",[
        row.q.left.count_offset,row.q.right.count_offset,row.carry.left.count_offset,row.carry.right.count_offset
      ].every(x=>13+x>=0),{minimum_lengths_at13:[row.q.left.count_offset,row.q.right.count_offset,row.carry.left.count_offset,row.carry.right.count_offset].map(x=>13+x)});
      ck(label+" actual coefficient bounds and carry bits",qp.pieces.every(x=>x.value>=0&&x.value<=18)&&cp.pieces.every(x=>x.value===0||x.value===1));
      ck(label+" complete symbolic q symmetry",same(row.q.prefix,[...row.q.suffix].reverse())&&row.q.left.value===row.q.right.value&&row.q.left.count_offset===row.q.right.count_offset&&same(row.q.middle,[...row.q.middle].reverse()));
      ck(label+" outer coefficient positive",row.q.prefix[0]>0);
      if(row.width_delta%2===1){
        const middle=point(qp.pieces,[1,(row.width_delta-1)/2],label+".admissible_center");
        ck(label+" every odd-width center is even",middle.every(x=>x.value%2===0),middle);
      }
      const zero=point(cp.pieces,[0,0],label+".zero"),terminal=point(cp.pieces,L,label+".terminal");
      ck(label+" actual carry-zero base",zero.every(x=>x.value===0),zero);
      ck(label+" terminal carry equals declared growth",terminal.every(x=>x.value===row.grow),terminal);
      const strata=arrangement([qp.pieces,cp.pieces,shifted(cp.pieces,-1)],L,label+".carry");
      const rc=rootBlock(cse,"row",row.row).carry_recurrence;
      const proof=bindRootCells(strata,rc,"carry",label+".carry");
      rootCarryCount+=rc.length;independentAtoms+=proof.reduce((n,x)=>n+x.atoms.length,0);
      ck(label+" complete universal carry recurrence",true,{root_cells:rc.length,parameter_strata:proof.length,independent_atoms:proof.reduce((n,x)=>n+x.atoms.length,0)});
      carryProofs.push({case:[cse.f4,cse.f5],row:row.row,width:L,proof});
      const profileRaw=JSON.stringify({row:row.row,time:row.time_from_F,width_delta:row.width_delta,q:row.q,carry:row.carry,grow:row.grow});
      if(!unique.has(profileRaw))unique.set(profileRaw,{row:row.row,width_delta:row.width_delta,grow:row.grow,q:row.q,carry:row.carry,cases:[]});
      unique.get(profileRaw).cases.push([cse.f4,cse.f5]);
      rows.push({row,L,q:qp.pieces,c:cp.pieces});
    }
    for(let k=0;k<7;k++){
      const A=rows[k],B=rows[k+1],H=SHIFT(A.L,A.row.grow),label=caseLabel+"_"+A.row.row+"_to_"+B.row.row;
      ck(label+" nextWidth follows actual terminal carry",EQ(H,B.L),{source:A.L,grow:A.row.grow,target:B.L});
      const padded=A.q.slice();
      if(A.row.grow===1)padded.push({lo:A.L,hi:H,value:null,kind:"extended-terminal-carry"});
      const partitions=[padded,A.c,reflected(padded,H),reflected(A.c,H),B.q];
      const strata=arrangement(partitions,H,label);
      const rc=rootBlock(cse,"edge",[A.row.row,B.row.row]).next_columns;
      const proof=bindRootCells(strata,rc,"next",label);
      rootNextCount+=rc.length;independentAtoms+=proof.reduce((n,x)=>n+x.atoms.length,0);
      ck(label+" complete universal nextColumns equation",true,{root_cells:rc.length,parameter_strata:proof.length,independent_atoms:proof.reduce((n,x)=>n+x.atoms.length,0),reflection:"j -> targetWidth-1-j",overflow_extension:A.row.grow===1});
      transitionProofs.push({case:[cse.f4,cse.f5],edge:[A.row.row,B.row.row],target_width:H,proof});
    }
    const S=rows[7],center=[1,2],qPoint=point(S.q,center,caseLabel+".S-center-q"),cPoint=point(S.c,center,caseLabel+".S-center-carry");
    const expectedQ=cse.f5===6?12:8,expectedCarry=cse.f5===6?1:0;
    ck(caseLabel+" center index is interior",leEvery([0,0],center,ALL)&&ltEvery(center,S.L,ALL));
    ck(caseLabel+" exact fixed center reflection",EQ(SUB(SHIFT(S.L,-1),center),center));
    ck(caseLabel+" universal S center coefficient",qPoint.every(x=>x.value===expectedQ),qPoint);
    ck(caseLabel+" universal S center actual carry",cPoint.every(x=>x.value===expectedCarry),cPoint);
    const sum=2*expectedCarry,r=expectedQ%5;
    ck(caseLabel+" DoubleLowGuard fails for arbitrary future inlet sum",(r===2&&sum!==0)||r===3,{coefficient:expectedQ,actual_same_center_inlet_sum:sum,residue:r});
    centerProofs.push({case:[cse.f4,cse.f5],width:S.L,center,reflected_center:SUB(SHIFT(S.L,-1),center),coefficient:expectedQ,actual_carry:expectedCarry,actual_mirrored_sum:sum,guard_failure:cse.f5===6?"residue2 requires mirrored source inlet sum0, but it is2":"residue3 occurs in no DoubleLowGuard disjunct",future_carry_sum:"arbitrary natural number",scope:cse.f5===15?"CONDITIONAL_GENERIC_PROFILE; not supplied by current actual-center producer":"GENERIC_PROFILE; actual application still requires exact SAME F-profile binding"});
  }
  ck("all reported742 carry cells covered",rootCarryCount===742,rootCarryCount);
  ck("all reported672 nextColumns cells covered",rootNextCount===672,rootNextCount);
  ck("all eighteen unique complete profiles",unique.size===18,unique.size);
  for(const f5 of [6,15]){
    const a=input.cases.find(x=>x.f4===8&&x.f5===f5),b=input.cases.find(x=>x.f4===17&&x.f5===f5);
    ck("F4 merge after first transition for F5="+f5,same(a.profiles.slice(1),b.profiles.slice(1)));
  }
  ck("four distinct initial F profiles",new Set(input.cases.map(x=>JSON.stringify(x.profiles[0]))).size===4);
  ck("two independent seven-row continuations",unique.size===4+7*2);
  ck("no Root producer evaluation was requested",I.operations.root_program_execution===0&&I.operations.native===0);
  findings.push(
    {id:"independence",result:"Root program was fetched and read, never evaluated. This checker uses exact BigInt affine-boundary ordering, not Root's Cartesian feasible-cell construction."},
    {id:"parameter_domain",result:"All integer cuts>=13 are covered by gap-free integer parameter strata ending in an unbounded interval. No selected-cut sampling establishes any conclusion."},
    {id:"nonnegative_runs",result:"Every symbolic run length and total profile length is verified for the entire domain; all carry tables cover indices0 throughwidth."},
    {id:"spatial_partitions",result:"Ordered affine breakpoints form disjoint half-open index intervals covering exactly0<=i<width. Every source partition has one covering segment on each interval."},
    {id:"integer_feasibility",result:"Each reported Root cell contains a nonempty integer subinterval throughout every parameter stratum; each independently ordered index atom belongs to exactly one reported cell."},
    {id:"carry",result:"The742 reported carry cells satisfy the exact Foundation recurrence with carry0=0. Public forward_trace_unique identifies the supplied trace with actual carries."},
    {id:"output",result:"Output uses remainder modulo10; the final carry is included only by Foundation extended when the old width grows."},
    {id:"reflection",result:"Reflection is i -> nextWidth-1-i. In half-open affine intervals this maps[lo,hi) to[nextWidth-hi,nextWidth-lo)."},
    {id:"next_columns",result:"The672 reported nextColumns cells cover every target index and match the actual low and reflected output digits, including both growing boundary positions."},
    {id:"clock",result:"F-relative rows F/A/E/D/U/R/Q/S have width offsets1/2/3/4/4/4/4/5 and terminal carries11100010."},
    {id:"profile_count",result:"Four initial F profiles merge after one step to two seven-row continuations, giving18 unique profiles."},
    {id:"admissibility",result:"Each folded profile is bounded by18, symmetric and positive at its outer coefficient; each odd-width center coefficient is even."},
    {id:"center_five_six",result:"Under the F5=6 profile, S has width2cut+5, center cut+2, coefficient12 and actual carry1. Both guard inlets are the same carry, so their sum2 violates residue2."},
    {id:"center_five_fifteen",result:"Under the separate conditional F5=15 profile, S center coefficient8 has residue3, so DoubleLowGuard fails for every future inlet sum."},
    {id:"actual_scope",result:"The current actual-center producer supplies only F5=6 under its original group/F6 guards. This review does not promote generic F5=15 to an actual branch."},
    {id:"clock_scope",result:"This is a conditional full-profile forward certificate. It does not replace the SAME canonical-row and global clock binding needed for a terminal application."},
    {id:"data_status",result:"These are independent symbolic DATA checks and public API bindings. The uniform Lean leaf remains a separate Support source/native obligation."},
    {id:"operations",result:"No native, host, provider-original, ref, model/census search, prior graph or Root producer replay occurred."}
  );
  return {report:json({
    schema:"p196-independent-centered-profile-interval-order-review-v1",
    status:"PASS_SYMBOLIC_INTERVAL_DATA_ONLY",
    candidate:{input:root.input.pin,program:root.program.pin,report:root.report.pin,reproduction:root.reproduction.pin},
    foundation:I.foundation.pin,guard_source:I.guard.pin,
    checks_passed:checks.length,findings_count:findings.length,checks,findings,
    method:{arithmetic:"BigInt exact affine order and integer-domain decomposition",parameter:"Every integer cut>=13",Root_program_executions:0,cut_sampling:false,carry_cells_covered:rootCarryCount,nextColumns_cells_covered:rootNextCount,independent_index_atoms:independentAtoms,unique_profiles:unique.size},
    exact_Foundation_definitions:foundationDefinitions,public_forward_trace_unique:trace,complete_DoubleLowGuard:guardDef,
    unique_profiles:[...unique.values()],complete_carry_proofs:carryProofs,complete_nextColumns_proofs:transitionProofs,center_guard_proofs:centerProofs,
    reviewer_history:I.reviewer_history||[],
    operations:{independent_checker_executions:1,Root_producer:0,native:0,host:0,provider_original:0,refs:0,old_graph:0,old_census:0,model_search:0},
    qualification:"Full-profile conditional symbolic DATA only. F5=15 stays conditional; no actual196 occurrence, source compilation, native verification or new unguarded actual theorem is claimed."
  })};

}
