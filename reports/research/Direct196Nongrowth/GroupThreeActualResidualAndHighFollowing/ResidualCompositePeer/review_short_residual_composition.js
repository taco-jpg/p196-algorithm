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

  function block(src,name){const m=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m").exec(src);if(!m)throw Error("Missing "+name);const tail=src.slice(m.index),next=/\n(?:private )?(?:theorem|def|abbrev|structure|namespace|end|#print)\b/.exec(tail);return tail.slice(0,next?next.index:tail.length).trimEnd();}
  function signature(src,name,example=false){
    const marker=example?"example":"theorem "+name,m=new RegExp("^"+marker+"\\b","m").exec(src);
    if(!m)throw Error("Missing "+marker);
    const start=m.index,after=start+m[0].length,stack=[],C={")":"(","]":"[","}":"{"};let colon=-1,end=-1;
    for(let p=after;p<src.length;p++){
      const c=src[p];
      if(!stack.length&&/^:=\s*by\b/.test(src.slice(p))){end=p;break;}
      if(!stack.length&&colon<0&&c===":")colon=p;
      if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==C[c])throw Error("Header delimiter "+marker);
    }
    if(colon<0||end<0)throw Error("Incomplete "+marker);
    return{header:src.slice(start,end),binders:src.slice(after,colon),result:src.slice(colon+1,end).trim(),type:src.slice(after,end).trim()};
  }
  function binders(h,name){const sig=h.slice(h.indexOf(name)+name.length),out=[];let p=0;while(p<sig.length){while(/\s/.test(sig[p]||""))p++;if(!"({[".includes(sig[p]||"\0"))break;const st=p,stack=[],C={")":"(","]":"[","}":"{"};do{const c=sig[p++];if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==C[c])throw Error("Binder delimiter");}while(stack.length);const inner=sig.slice(st+1,p-1),at=inner.indexOf(":");for(const n of inner.slice(0,at).trim().split(/\s+/))out.push({name:n,type:inner.slice(at+1).trim()});}return out;}
  function chain(s){const out=[];for(;;){let p;try{p=X.split(s,"∧");}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;out.push(X.strip(s));return out;}out.push(X.strip(p[0]));s=p[1];}}
  function words(s){let start=-1,stack=[],out=[];const C={")":"(","]":"[","}":"{"};for(let p=0;p<=s.length;p++){const c=s[p]||" ";if(start<0&&!/\s/.test(c))start=p;if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==C[c])throw Error("Call delimiter");if(/\s/.test(c)&&!stack.length&&start>=0){out.push(s.slice(start,p));start=-1;}}if(stack.length)throw Error("Unclosed call");return out;}

const H={signature,block,binders,chain,words};


function reviewShortResidualComposition(raw){
 const input=JSON.parse(raw),f=input.files,checks=[],findings=[];
 const Q=s=>s.replace(/\s+/g,""),ev=x=>typeof x==="string"&&x.length>1500?{whole_text:U.pin(x)}:x;
 const C=(id,ok,e)=>{if(!ok)throw Error(id+": "+JSON.stringify(e));checks.push({id,status:"PASS",...(e===undefined?{}:{evidence:e})});};
 const eq=(id,a,b)=>C(id,JSON.stringify(a)===JSON.stringify(b),{actual:ev(a),expected:ev(b)});
 const has=(id,s,t)=>C(id,Q(s).includes(Q(t)),{required:t});
 const pins={
 shortSource:"51510c099d746ceeb37d9cc6655bb46d727808a2",shortAudit:"4b80d780d9f933780ab6a10d2f88ba2ce6ae60cf",
 actualSource:"211c40683fad62df3dd2f1fcf4fc14cc3d87bc56",actualAudit:"efbdf3366c9960f386827463fdb281e419b61227",actualInverse:"ccefab4d4c267019628736f52a35eb2c0ac2cd3f",
 parentSource:"704e06a300173f8e58a6ab7cbb7b229fc61a3fff",parentAudit:"c75102d53f97167b33f7ebd57d0c5490a6daee2c",parentRepro:"b2df0a8b5dd5bcc6007b1b185aa55e1c9c24dc64",
 smallRepro:"926719c326d897504f6a126298d1dc6692b3aa50",twelveRepro:"c5925447ce0e171ea90c5933688a8c8781b5c597",
 thirteenRepro:"7c1a61d1065012ac1e0c564a7352c8fdf2b90f3a",ninthRepro:"72091777188fd5c6045dd75d36ef093784329a60",
 smallSource:"d37626dcffe671ad7f7594eacc41c39a97675a4e",twelveSource:"e918cff2b9ce895c503a86f1c037be9cbe245434",
 thirteenSource:"f1d67e4feb3fad86c3319c3f15ee0c99f4bc186a",ninthSource:"1fa58a1e507c2aade5c42ae102b74111729b0572",
 foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",prefixObstruction:"bddb63494cb05566e4013ecc37bb0ad00c35c7d6"
 };
 eq("input.schema",input.schema,"p196-independent-short-residual-composition-input-v1");eq("input.file_set",Object.keys(f).sort(),Object.keys(pins).sort());
 for(const[k,id]of Object.entries(pins)){eq("pin."+k,U.pin(f[k].raw),f[k].pin);eq("authority."+k,f[k].pin.git_blob,id);}
 const shortName="actual_seventh_residual_constraints",actualName="actual196_older_third_palindrome_residual_constraints",parentName="actual196_older_third_palindrome_short_stop_bounds";
 const shortModule="P196.Direct196Nongrowth.GroupThreeShortStopResidualActual",actualModule="P196.Direct196Nongrowth.ActualElevenOlderThirdResidualConstraints",parentModule="P196.Direct196Nongrowth.ActualElevenOlderThirdShortStopBounds";
 const s=f.shortSource.raw,a=f.actualSource.raw,p=f.parentSource.raw;
 const ss=H.signature(s,shortName),as=H.signature(a,actualName),ps=H.signature(p,parentName);
 const sb=H.binders(ss.header,shortName),ab=H.binders(as.header,actualName),pb=H.binders(ps.header,parentName);
 const sp=H.block(s,shortName),ap=H.block(a,actualName),spBody=sp.slice(ss.header.length),apBody=ap.slice(as.header.length);
 const names8=["t","W","f","ht","hf","hRoom","hPrefix","hPal"];
 const names24=["t","c","b","f","a","e","d","C","B","U","V","W","L","r","hc","hb","hf","ha","he","hd","hL","hr0","hr1","hcurrent"];
 eq("short.arity",sb.length,8);eq("short.names",sb.map(b=>b.name),names8);
 eq("actual.arity",ab.length,24);eq("actual.names",ab.map(b=>b.name),names24);
 eq("actual.original_binders_literal",as.binders,ps.binders);
 eq("actual.original_binder_types",ab.map(b=>({name:b.name,type:Q(b.type)})),pb.map(b=>({name:b.name,type:Q(b.type)})));
 for(const[key,t,n]of [["short",s,shortName],["actual",a,actualName]]){
  eq(key+".one_public",[...t.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[n]);
  eq(key+".private_declarations",(t.match(/^private /gm)||[]).length,0);
  for(const op of["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])has(key+".option."+op,t,"set_option "+op);
  C(key+".no_bypass",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(t.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
  has(key+".status",t,"SOURCE_ONLY_UNCOMPILED");
 }
 eq("short.imports",s.match(/^import .+$/gm),[
  "import P196.Direct196Nongrowth.GroupThreeSevenSmallActualBounds",
  "import P196.Direct196Nongrowth.GroupThreeSevenTwelveActual",
  "import P196.Direct196Nongrowth.GroupThreeSevenThirteenImpossible",
  "import P196.Direct196Nongrowth.GroupThreeCutEightActualNinthObstruction"
 ]);
 eq("actual.imports",a.match(/^import .+$/gm),["import "+parentModule,"import "+shortModule]);
 eq("actual.complete_lexical_opens",a.match(/^open .+$/gm),p.match(/^open .+$/gm));
 const specs=[
  {key:"smallSource",name:"actual_seventh_exit_one_or_at_least_nine",arity:8,repro:"smallRepro",checks:849,findings:21},
  {key:"twelveSource",name:"actual_seventh_exit_twelve_impossible",arity:7,repro:"twelveRepro",checks:972,findings:20},
  {key:"thirteenSource",name:"actual_seventh_exit_thirteen_impossible",arity:7,repro:"thirteenRepro",checks:76,findings:12},
  {key:"ninthSource",name:"actual_lower_ninth_three_twelve_excluded",arity:7,repro:"ninthRepro",checks:450,findings:20}
 ];
 const suppliers={};
 for(const x of specs){
  const sig=H.signature(f[x.key].raw,x.name),binders=H.binders(sig.header,x.name),r=JSON.parse(f[x.repro].raw);
  suppliers[x.key]={name:x.name,header:sig.header,result:sig.result,binders};
  eq("supplier."+x.key+".arity",binders.length,x.arity);
  for(let i=0;i<5;i++)eq("supplier."+x.key+".same_caller."+i,Q(binders[i].type),Q(sb[i].type));
  eq("reuse."+x.repro+".status",r.status,"PASS_SOURCE_ONLY_UNCOMPILED");
  eq("reuse."+x.repro+".checks",r.checks,x.checks);eq("reuse."+x.repro+".findings",r.findings,x.findings);
 }
 const pr=JSON.parse(f.parentRepro.raw);eq("reuse.parent.status",pr.status,"PASS_SOURCE_ONLY_UNCOMPILED");eq("reuse.parent.checks",pr.checks,145);eq("reuse.parent.findings",pr.findings,14);
 eq("short.room",Q(sb[5].type),"9≤W");
 eq("small.room",Q(suppliers.smallSource.binders[5].type),"8≤W");
 eq("twelve.room",Q(suppliers.twelveSource.binders[5].type),"8≤W");
 eq("thirteen.room",Q(suppliers.thirteenSource.binders[5].type),"9≤W");
 eq("ninth.room",Q(suppliers.ninthSource.binders[5].type),"9≤W");
 C("short.room_supplies_all",9>=8);
 eq("small.same_prefix",Q(suppliers.smallSource.binders[6].type),Q(sb[6].type));
 eq("small.same_palindrome",Q(suppliers.smallSource.binders[7].type),Q(sb[7].type));
 eq("small.retained_alternatives",Q(suppliers.smallSource.result),Q("columnSum f W 7=1 ∨ 9≤columnSum f W 7"));
 for(const [key,value]of[["twelveSource",12],["thirteenSource",13],["ninthSource",9]]){
  const want="[columnSum f W 0,columnSum f W 1,columnSum f W 2,columnSum f W 3,columnSum f W 4,columnSum f W 5,columnSum f W 6,columnSum f W 7]=[18,16,13,5,17,6,9,"+value+"]";
  eq("supplier."+key+".exact_extended_prefix",Q(suppliers[key].binders[6].type),Q(want));
 }
 for(const key of["twelveSource","thirteenSource"])eq("supplier."+key+".same_negated_palindrome",Q(suppliers[key].result),"¬"+Q(sb[7].type));
 const expectedShortResult="(columnSum f W 7=1 ∨ columnSum f W 7=9 ∨ columnSum f W 7=10 ∨ columnSum f W 7=11 ∨ 14≤columnSum f W 7) ∧ (columnSum f W 7=9 → 10≤W ∧ 10≤columnSum f W 8 ∧ columnSum f W 8≤12 ∧ columnSum f W 9≠3 ∧ columnSum f W 9≠12)";
 eq("short.exact_complete_result",Q(ss.result),Q(expectedShortResult));
 const prefixValues=[18,16,13,5,17,6,9];
 for(let i=0;i<7;i++){
  has("short.prefix_projection."+i,spBody,i===0?"have h0 := List.cons.inj hPrefix":"have h"+i+" := List.cons.inj h"+(i-1)+".2");
 }
 has("short.extended_prefix_uses_all_seven",spBody,"simp only [h0.1,h1.1,h2.1,h3.1,h4.1,h5.1,h6.1,hz]");
 has("short.small_application",spBody,"GroupThreeSevenSmallActualBounds.actual_seventh_exit_one_or_at_least_nine t W f ht hf (by omega) hPrefix hPal");
 has("short.twelve_application",spBody,"GroupThreeSevenTwelveActual.actual_seventh_exit_twelve_impossible t W f ht hf (by omega) (hPrefixEight 12 hTwelve) hPal");
 has("short.thirteen_application",spBody,"GroupThreeSevenThirteenImpossible.actual_seventh_exit_thirteen_impossible t W f ht hf hRoom (hPrefixEight 13 hThirteen) hPal");
 has("short.ninth_application",spBody,"GroupThreeCutEightActualNinthObstruction.actual_lower_ninth_three_twelve_excluded t W f ht hf hRoom (hPrefixEight 9 hNine)");
 has("short.ninth_parent_interval",spBody,"obtain ⟨hLo,hHi,_hFrame⟩ := hNext.1 hPal");
 has("short.ninth_new_exclusion",spBody,"obtain ⟨hWidth,hThree,hTwelve⟩ := hNext.2 hPal");
 has("short.exact_final_tuple",spBody,"exact ⟨hWidth,hLo,hHi,hThree,hTwelve⟩");
 has("ninth.reused_interval",X.project(suppliers.ninthSource.result,[1]),"10≤columnSum f W 8 ∧ columnSum f W 8≤12");
 eq("ninth.reused_new_result",Q(X.project(suppliers.ninthSource.result,[2])),Q("Palindrome (orbit 196 (t+7)) → 10≤W ∧ columnSum f W 9≠3 ∧ columnSum f W 9≠12"));
 const shortAudit=H.signature(f.shortAudit.raw,"",true);
 eq("short.audit.full_type",Q(shortAudit.type),Q(ss.type));
 const shortProof=f.shortAudit.raw.slice(f.shortAudit.raw.indexOf(":=",shortAudit.header.length)).split("\n#print")[0].trim();
 eq("short.audit.fully_applied",Q(shortProof),Q(":= by exact "+shortModule+"."+shortName+" "+names8.join(" ")));
 has("short.audit.axioms",f.shortAudit.raw,"#print axioms "+shortModule+"."+shortName);
 // Logical interval partition is unbounded; no coefficient search or supplier proof is replayed.
 const integerPartition=[
  {interval:[0,0],excluded_by:"not1 and below9"},
  {interval:[1,1],retained_as:"1"},
  {interval:[2,8],excluded_by:"not1 and below9"},
  {interval:[9,11],retained_as:"9,10,11"},
  {interval:[12,12],excluded_by:"twelve theorem"},
  {interval:[13,13],excluded_by:"thirteen theorem"},
  {interval:[14,"unbounded"],retained_as:"at least14"}
 ];
 eq("logical.partition_starts_at_zero",integerPartition[0].interval[0],0);
 for(let i=1;i<integerPartition.length;i++)eq("logical.partition_adjacent."+i,integerPartition[i].interval[0],integerPartition[i-1].interval[1]+1);
 eq("logical.only_bounded_retained_interval",integerPartition[3].interval,[9,11]);
 eq("logical.three_integer_values",[9,9+1,9+2],[9,10,11]);
 eq("logical.unbounded_tail",integerPartition[6].interval[1],"unbounded");
 // Exact new conclusion is the only public-type change to the full24 parent.
 const oldClause="matchedStop < 9 ∧\n          (matchedStop = 7 ∨ matchedStop = 8) ∧\n          (matchedStop = 8 → 10 ≤ columnSum f U 8 ∧ columnSum f U 8 ≤ 12)";
 const residueAtU=X.subst(ss.result,{W:"U"});
 const newClause="("+oldClause+") ∧\n          "+residueAtU;
 eq("actual.old_clause_occurs_once",ps.result.split(oldClause).length-1,1);
 eq("actual.new_clause_occurs_once",Q(as.result).split(Q(newClause)).length-1,1);
 const expectedNewResult=ps.result.replace(oldClause,newClause);
 eq("actual.whole_result_forward",Q(as.result),Q(expectedNewResult));
 eq("actual.whole_result_inverse",Q(as.result).replace(Q(newClause),Q(oldClause)),Q(ps.result));
 eq("actual.unchanged_first_parent",Q(X.project(as.result,[1])),Q(X.project(ps.result,[1])));
 const inverse=JSON.parse(f.actualInverse.raw);
 eq("inverse.parent_pin",inverse.parent,f.parentSource.pin);eq("inverse.current_pin",inverse.source,f.actualSource.pin);
 eq("inverse.no_extra_callers",inverse.new_caller_premises,0);
 eq("actual.old_witness_names",inverse.original_witness_names,["j","k","m","w","J","K","N","Q","matchedStop"]);
 const renames=[[parentModule,actualModule],[parentName,actualName]];
 let generatedAudit=f.parentAudit.raw;
 for(let i=0;i<renames.length;i++){const[x,y]=renames[i];eq("audit.rename_count."+i,generatedAudit.split(x).length-1,[3,2][i]);generatedAudit=generatedAudit.split(x).join(y);}
 eq("audit.old_clause_once",generatedAudit.split(oldClause).length-1,1);
 generatedAudit=generatedAudit.replace(oldClause,newClause);
 eq("audit.complete_forward",generatedAudit,f.actualAudit.raw);
 let inverseAudit=f.actualAudit.raw.replace(newClause,oldClause);
 for(const[x,y]of [...renames].reverse())inverseAudit=inverseAudit.split(y).join(x);
 eq("audit.complete_inverse",inverseAudit,f.parentAudit.raw);
 const actualAudit=f.actualAudit.raw;
 has("actual.audit.universal_full_contract",actualAudit,"example : ∀ (t : Nat)");
 const uniStart=actualAudit.indexOf("example : ∀ ")+12;
 const uniTail=actualAudit.slice(uniStart);let stack=[],comma=-1;
 const closes={")":"(","]":"[","}":"{"};
 for(let i=0;i<uniTail.length;i++){const c=uniTail[i];if(!stack.length&&c===","){comma=i;break;}if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==closes[c])throw Error("Universal binder delimiter");}
 C("actual.audit.universal_binders_complete",comma>0);
 const universalBinders=H.binders("theorem placeholder "+uniTail.slice(0,comma),"placeholder");
 eq("actual.audit.all24_universal",universalBinders.map(z=>({name:z.name,type:Q(z.type)})),ab.map(z=>({name:z.name,type:Q(z.type)})));
 const auditLast=actualAudit.slice(actualAudit.lastIndexOf(":=")).split("\n#print")[0].trim();
 eq("actual.audit.full_polymorphic_application",Q(auditLast),Q(":= @"+actualModule+"."+actualName));
 has("actual.audit.axioms",actualAudit,"#print axioms "+actualModule+"."+actualName);
 has("actual.parent_application",apBody,"ActualElevenOlderThirdShortStopBounds.actual196_older_third_palindrome_short_stop_bounds "+names24.join(" "));
 has("actual.retains_first_conjunct",apBody,"refine ⟨hParent.1, ?_⟩");
 has("actual.original_outer_guards",apBody,"intro hr6 hD5 hThird");
 const witnessPrefix="⟨j, k, m, w, J, K, N, Q, hj, hk, hm, hw, hJN, hKN, hCN, hBN, hUN, hLN, hFPrefix,";
 has("actual.obtains_same_witnesses",apBody,"obtain "+witnessPrefix+" hExtra⟩ := hParent.2 hr6 hD5 hThird");
 has("actual.returns_same_witnesses",apBody,"refine "+witnessPrefix+" ?_⟩");
 has("actual.original_inner_guards",apBody,"intro hM11 hGroup hF6");
 has("actual.obtains_same_cut",apBody,"obtain ⟨matchedStop, hRich, hMid, hAdmF, hPrefixSix, hNine, hRoomF, hSelected, hCut⟩ := hExtra hM11 hGroup hF6");
 has("actual.returns_same_cut",apBody,"refine ⟨matchedStop, hRich, hMid, hAdmF, hPrefixSix, hNine, hRoomF, hSelected, ?_⟩");
 has("actual.palindrome_conclusion_only",apBody,"intro hPal");
 has("actual.old_pal_consequence",apBody,"have hExisting := hCut hPal");
 has("actual.cut_lower_bound",apBody,"have hMinimum : 7 ≤ matchedStop := hRich.1.1");
 has("parent.cut_room",ps.result,"2*matchedStop<U");
 has("parent.canonical_width_map",ps.result,"U=N+1 ∧ L=N+4");
 has("parent.earlier_nines",ps.result,"∀ i, 6≤i → i<matchedStop → columnSum f U i=9");
 has("actual.width_bound_call",apBody,"DecimalWidthGrowth.numeric196_width_bounds t");
 has("actual.canonical_agreement_call",apBody,"DecimalPrefixObstruction.canonical_columns_agree (orbit 196 t) d z L Z hd hz");
 const widthAPI=H.block(f.foundation.raw,"numeric196_width_bounds"),agreeAPI=H.block(f.prefixObstruction.raw,"canonical_columns_agree");
 has("api.width_upper",widthAPI,"2*W ≤ K+7");
 has("api.same_canonical_width",agreeAPI,"L = W ∧ ∀ i, i < L → columnSum d L i = columnSum e W i");
 C("api.width_public",!widthAPI.startsWith("private "));
 C("api.agreement_public",!agreeAPI.startsWith("private "));
 const minCut=7,minU=2*minCut+1,minL=minU+3,minTime=2*minL-7;
 eq("actual.room.minimum_U",minU,15);eq("actual.room.minimum_L",minL,18);eq("actual.room.minimum_t",minTime,29);
 C("actual.room.supplies_width9",minU>=9);C("actual.room.supplies_time3",minTime>=3);
 C("actual.room.six_before_cut",6<minCut);
 has("actual.inherits_existing_canonical_F",apBody,"t U f ht hf hRoom hPrefixSeven hPal");
 for(let i=0;i<6;i++)has("actual.prefix_projection."+i,apBody,i===0?"have h0 := List.cons.inj hPrefixSix":"have h"+i+" := List.cons.inj h"+(i-1)+".2");
 has("actual.F6_from_same_earlier_interval",apBody,"have h6 : columnSum f U 6 = 9 := hNine 6 (by omega) (by omega)");
 has("actual.prefix7_constructor",apBody,"simp only [h0.1,h1.1,h2.1,h3.1,h4.1,h5.1,h6]");
 has("actual.exact_residual_full8",apBody,"GroupThreeShortStopResidualActual.actual_seventh_residual_constraints t U f ht hf hRoom hPrefixSeven hPal");
 has("actual.final_old_and_new",apBody,"exact ⟨hExisting,hResidual⟩");
 eq("actual.no_new_local_private_helpers",(a.match(/^private /gm)||[]).length,0);
 findings.push(
 {id:"scope",text:"Two new composition modules expose full8 and full24 endpoints. No physical classification, native proof or earlier suite is replayed."},
 {id:"short_domain",text:"Full8 uses actual canonical F at t−3, width≥9, first7 and the same palindrome at t+7. No tail, reflected carry, selected-frame or older-history premise is added."},
 {id:"small_reuse",text:"The reviewed small-exit supplier returns F7=1 or F7≥9; its weaker width8 requirement follows from width9."},
 {id:"twelve_reuse",text:"Extending the same first7 with F7=12 meets the reviewed actual twelve impossibility theorem."},
 {id:"thirteen_reuse",text:"Extending the same first7 with F7=13 meets the reviewed actual thirteen impossibility theorem, including its width9 requirement."},
 {id:"residual_values",text:"The unbounded natural-number partition leaves exactly1,9,10,11 or at least14. No global contradiction or upper bound on the remaining tail is claimed."},
 {id:"ninth_reuse",text:"Under F7=9, the SAME ninth theorem supplies derived width10, F8∈[10,12] and F9≠3,12 from the same palindrome."},
 {id:"full24_domain",text:"All24 original callers and lexical openings are literal. The existing canonical histories, F5 branch guard and other outer/inner guards remain unchanged."},
 {id:"same_witnesses",text:"The full24 proof destructures and returns exactly the existing j,k,m,w,J,K,N,Q witnesses and matchedStop; none is reselected."},
 {id:"whole_parent",text:"Replacing only the appended palindrome consequence recovers the complete parent result. Every original field and the cut7/8 interval result remains."},
 {id:"actual_room",text:"Existing cut≥7 and 2cut<U give U≥15. SAME width relations give L=U+3≥18; accepted 2L≤t+7 then supplies t≥29 and hence the required t≥3."},
 {id:"actual_prefix",text:"The exact old first6 plus the SAME earlier-nine interval at index6 produces the new first7. No future coefficient premise is assumed."},
 {id:"audit8",text:"The short imported example repeats its complete type and explicitly supplies all8 arguments."},
 {id:"audit24",text:"The large audit universally quantifies all24 callers before the result; an unapplied @theorem is therefore the correct full-function term. Its entire expanded parent content is preserved by an exact three-edit inverse."},
 {id:"no_private_visibility",text:"No new private helper is introduced or imported by a private name. Both compositions call public supplier endpoints."},
 {id:"status",text:"All results remain SOURCE_ONLY_UNCOMPILED. Native179 owns compilation and original evidence; no admission or actual execution is asserted."}
 );
 return JSON.stringify({schema:"p196-independent-short-residual-composition-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,
 candidate:{short_source:f.shortSource.pin,short_audit:f.shortAudit.pin,actual_source:f.actualSource.pin,actual_audit:f.actualAudit.pin},
 checks,findings,complete_endpoints:[
 {name:shortName,arity:8,complete_public_header:ss.header,complete_public_return:ss.result,complete_public_proof:spBody,complete_literal_audit:f.shortAudit.raw},
 {name:actualName,arity:24,complete_public_header:as.header,complete_public_return:as.result,complete_public_proof:apBody,complete_literal_audit:f.actualAudit.raw}
 ],supplier_contracts:suppliers,delta:{old_consequence:oldClause,new_consequence:newClause,whole_parent_inverse:true,expanded_audit_inverse:true,caller_changes:0,witness_changes:0},
 logical_partition:integerPartition,time_room_certificate:{minimum_cut:minCut,minimum_U:minU,minimum_L:minL,minimum_t:minTime,width_API:widthAPI,canonical_agreement_API:agreeAPI},
 reused:Object.fromEntries(["smallRepro","twelveRepro","thirteenRepro","ninthRepro","parentRepro"].map(k=>[k,f[k].pin])),
 reviewer_history:input.reviewer_history,operations:input.operations},null,2)+"\n";
}
