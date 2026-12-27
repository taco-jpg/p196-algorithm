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
const reviewer=function(input){
 const checks=[],check=(name,v,evidence=null)=>{if(!v)throw Error(name);checks.push({name,pass:true,evidence});};
 const eq=(n,a,b)=>check(n,a===b,typeof a==="string"&&a.length>500?{actual:U.pin(a),expected:U.pin(b)}:a);
 const compact=s=>s.replace(/\s+/g,"").trim(),count=(s,p)=>s.split(p).length-1;
 const pin=(n,s,p)=>{const q=U.pin(s);for(const k of ["bytes","sha256","git_blob"])if(p[k]!==undefined)eq(n+" "+k,q[k],p[k]);return q;};
 const declarations=src=>{const hits=[...src.matchAll(/^(private )?theorem (\w+)/gm)],out={};for(let j=0;j<hits.length;j++){const m=hits[j],end=j+1<hits.length?hits[j+1].index:src.length;let txt=src.slice(m.index,end);const stop=txt.search(/\n(?:#print axioms |end )/);if(stop>=0)txt=txt.slice(0,stop);const plain=txt.replace(/^private /,""),sig=X.signature(plain,m[2]);out[m[2]]={private:!!m[1],text:txt.trim(),header:sig.header,binders:sig.binders,result:sig.result,body:plain.slice(sig.header.length+2).trim()};}return out;};
 const P=JSON.parse(input.packet),files=P.files,I=JSON.parse(files["author/INPUTS.json"].content),B=I.bodies;
 pin("Frozen scope packet",input.packet,{bytes:743425,sha256:"e149ea929b65db37bc8d9de0331442c3b98a6292bb17cd1f5f2ca5ebd4bc40c2",git_blob:"aa0043591d241c491bd9ce85bf7a69732332bc3a"});
 for(const[name,v]of Object.entries(files))pin("Complete frozen file "+name,v.content,v);
 for(const[name,v]of Object.entries(B))pin("Complete author context "+name,v,I.pins[name]);
 pin("Root common30 peer report",input.common30_review,{git_blob:"e532f79d61b4383a294a31042f26163c8172cadc"});
 pin("Root common30 peer reproduction",input.common30_reproduction,{git_blob:"530ae9b741397ac7d1942376f4a1d88e3a0fab5d"});
 eq("Same peer report in frozen author input",B.common30_review,input.common30_review);
 const prior=JSON.parse(input.common30_review);eq("Common30 peer270 reused",prior.passed,270);eq("Common30 peer10 findings",prior.findings,10);
 eq("Scope module",P.module,"P196.Direct196Nongrowth.OlderThirdZeroDepartureNineBlock");
 eq("Scope public endpoints",JSON.stringify(P.full_scope.arguments),"[30,48]");
 eq("Frozen source current",U.pin(B.source).git_blob,"eccf2927a7034dac4808edf813b66214567a65b8");
 eq("Frozen literal audit current",U.pin(B.audit).git_blob,"d9394e382838f71c6d18c377bacb1bc2fa2994d2");
 eq("Exact accepted Foundation",U.pin(B.foundation).git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2");
 const ds=declarations(B.source),old=declarations(B.common30),common25=declarations(B.common25),name="physical_zero_zero_nine_block",n0="physical_zero_one_zero_one_forward_cases",d=ds[name],s=X.signature(B.source,name);
 eq("Exactly two public endpoints",Object.values(ds).filter(v=>!v.private).length,2);
 eq("Common30 whole public declaration",ds[n0].text,old[n0].text);
 for(const[n,v]of Object.entries(old))eq("Unchanged common30 declaration "+n,ds[n].text,v.text);
 const foot="\n#print axioms "+n0,oldPos=B.common30.indexOf(foot),oldPrefix=B.common30.slice(0,oldPos),oldFooter=B.common30.slice(oldPos);
 check("Whole common30 prefix literal",B.source.startsWith(oldPrefix));
 eq("Exact original prefix/footer inverse",B.source.slice(0,oldPrefix.length)+oldFooter,B.common30);
 for(const n of ["back_five_bounds","growing_emission_seven","growing_relation_seven"])eq("Literal previously reviewed helper "+n,ds[n].text,common25[n].text);
 const args=U.args(s.header,name),expectedNames=["m","k","j","c","b","f","a","e","N","g","hm","hk","hj","hc","hb","hf","ha","he","hRoom","hMGrow","hKZero","hJZero","hCZero","hBZero","hFGrow","hAGrow","hMK","hKJ","hJC","hCB","hBF","hFA","hAE","hM5","hMLow6","hKLow6","hJLow6","hCLow6","hBLow6","hKBack6","hJBack6","hCBack6","hBBack6","hF5","hA5","hEBack6","hM6","hM7"];
 eq("Full48 arity",args.length,48);args.forEach((n,j)=>eq("Full48 argument "+j,n,expectedNames[j]));
 const expectedDomains={
 hm:"Admissible N m",hk:"Admissible (N+1) k",hj:"Admissible (N+1) j",hc:"Admissible (N+1) c",hb:"Admissible (N+1) b",hf:"Admissible (N+1) f",ha:"Admissible (N+2) a",he:"Admissible (N+3) e",hRoom:"8 < N",
 hMGrow:"carry m N=1",hKZero:"carry k (N+1)=0",hJZero:"carry j (N+1)=0",hCZero:"carry c (N+1)=0",hBZero:"carry b (N+1)=0",hFGrow:"carry f (N+1)=1",hAGrow:"carry a (N+2)=1",
 hMK:"∀ i, i < N+1 → nextColumns m N i=k i",hKJ:"∀ i, i < N+1 → nextColumns k (N+1) i=j i",hJC:"∀ i, i < N+1 → nextColumns j (N+1) i=c i",hCB:"∀ i, i < N+1 → nextColumns c (N+1) i=b i",hBF:"∀ i, i < N+1 → nextColumns b (N+1) i=f i",hFA:"∀ i, i < N+2 → nextColumns f (N+1) i=a i",hAE:"∀ i, i < N+3 → nextColumns a (N+2) i=e i",
 hM5:"m 5=6+9*g",hMLow6:"carry m 6=g",hKLow6:"carry k 6=1",hJLow6:"carry j 6=0",hCLow6:"carry c 6=1",hBLow6:"carry b 6=0",hKBack6:"backCarry k (N+1) 6=0",hJBack6:"backCarry j (N+1) 6=1",hCBack6:"backCarry c (N+1) 6=0",hBBack6:"backCarry b (N+1) 6=1",
 hF5:"f 5=6",hA5:"a 5=14",hEBack6:"backCarry e (N+3) 6=1",hM6:"m 6=0",hM7:"m 7=0"};
 function groups(raw){let p=0,r=[];while(p<raw.length){while(/\s/.test(raw[p]||"")&&p<raw.length)p++;if(p===raw.length)break;if(raw[p]!=="(")throw Error("Binder opener");let depth=1,end=p+1;for(;end<raw.length&&depth;end++){if(raw[end]==="(")depth++;if(raw[end]===")")depth--;}const z=raw.slice(p+1,end-1),j=z.indexOf(":");r.push({names:z.slice(0,j).trim().split(/\s+/),type:z.slice(j+1).trim()});p=end;}return r;}
 const domains={};for(const g of groups(s.binders))for(const n of g.names)domains[n]=g.type;
 for(const[n,v]of Object.entries(expectedDomains))eq("Full48 exact premise "+n,compact(domains[n]),compact(v));
 check("No M backward-six premise",!Object.entries(domains).some(([n,v])=>n!=="hM5"&&/backCarry\s+m\s+N\s+6/.test(v)));
 check("No g fixed value premise",!Object.values(domains).some(v=>/^\s*g\s*=/.test(v)));
 const examples=[...B.audit.matchAll(/^example\b/gm)].map(m=>m.index);
 eq("Two full imported examples",examples.length,2);const audits=examples.map((p,j)=>X.signature(B.audit.slice(p,j+1<examples.length?examples[j+1]:B.audit.length),"example",true));
 const metas=JSON.parse(files["ENDPOINTS.json"].content).endpoints;
 [n0,name].forEach((n,j)=>{const sd=X.signature(B.source,n);eq("Complete imported domain "+n,compact(audits[j].binders),compact(sd.binders));eq("Complete imported result "+n,compact(audits[j].result),compact(sd.result));eq("Metadata domain "+n,compact(metas[j].domain),compact(sd.binders));eq("Metadata result "+n,compact(metas[j].conclusion),compact(sd.result));check("Exact imported application "+n,B.audit.includes("."+n+" "+U.args(sd.header,n).join(" ")));check("Exact axiom suffix "+n,B.audit.includes("#print axioms "+P.module+"."+n));});
 const proof=d.body,has=(n,t)=>check(n,proof.includes(t));
 has("Common30 exact application","m k j c b N g hm hk hj hc hb (by omega)\n    hMGrow hKZero hJZero hCZero\n    (hMK 6 h6) (hKJ 6 h6) (hJC 6 h6) (hCB 6 h6)\n    hM5 hMLow6 hKLow6 hJLow6 hCLow6 hKBack6 hJBack6 hCBack6 hBBack6");
 eq("Common30 called only once",count(proof,n0),1);
 has("M6 zero selects first common arm","rcases hSix with h | h | h | h");
 has("Physical F/A/E point call","six_six_eight_impossible f a e (N+1) hf ha he h6 hFGrow hAGrow\n      (hFA 6 (by omega)) (hAE 6 (by omega)) hF5 hFLow6 hA5 hALow6 hEBack6");
 has("F lower6 derived from F5","(five_lower_carries f (N+1) hf (by omega)).1 (by omega)");
 has("A lower6 derived from A5","(five_lower_carries a (N+2) ha (by omega)).2 (by omega)");
 for(const n of ["hMC6 hMC7","hKC6 hKC7","hKRelation6","hJC6","hKRelation7","hJC7","hJRelation6","hCC6","hJRelation7","hCC7","hCRelation6","hBC6","hCRelation7","hBRelation6","hBBack7Bounds","hBLow7Bounds","hMLow8Bounds","hKBack8Bounds hJBack8Bounds","hKLow8Bounds","hKRelation8","hMBack8Bounds"])has("Numeral carry normalization "+n,"simp only [Nat.reduceAdd] at "+n);
 for(const n of ["column_equation","back_column_equation","carry_bounded","output_bounded","folded_emission_overflow","folded_carry_transition"])check("Exact Foundation API "+n,new RegExp("\\b(?:theorem|def) "+n+"\\b").test(B.foundation));
 const shift7=txt=>txt.replace(/growing_(emission|relation)_seven/g,"growing_$1_eight").replace(/\b[678]\b/g,n=>String(Number(n)+1));
 for(const[k,a,b]of [["emission","growing_emission_seven","growing_emission_eight"],["relation","growing_relation_seven","growing_relation_eight"]])eq("Eight-column helper exact numeral shift "+k,compact(ds[b].text),compact(shift7(ds[a].text)));
 const impossible=ds.six_six_eight_impossible.body;
 for(const t of ["have hA6 : a 6=12 := by omega","have hE6 : e 6=8 := by omega","rw [hE6,hEBack6] at hEBack","have hEBit := back_bit e (P+2) 7 he"])check("Physical exclusion "+t,impossible.includes(t));
 for(const[n,t]of [["small_column_carries","carry q (i+1)=0 ∧ backCarry q L i=0"],["large_column_carries","carry q (i+1)=1 ∧ backCarry q L i=1"],["zero_output_nine_cases","q=9 ∨ q=18"],["upper_ten_nine_corner","k=9"],["ng_nine_zero_low","nextColumns q L i=9 ∧ carry q (i+1)=0 ∧ backCarry q L (i+1)=1"],["ng_nine_one_low","nextColumns q L i=0 ∧ carry q (i+1)=1 ∧ backCarry q L (i+1)=1"]])eq("New analytic helper result "+n,compact(ds[n].result),compact(t));
 has("Growing eighth M relation","rw [hMK 8 h8,hMC7.2,hMC7.1,hM7] at hMRelation8");
 has("K8 bounds use actual J8 lower bound","upper_ten_nine_corner (k 8) (j 8) (carry k 9) (backCarry k (N+1) 9)\n      hK8Lower hK8Upper hJ8Lower hKBack9Bit hKLow8Bounds hKRelation8");
 has("M8 classification uses actual both carries","zero_output_nine_cases (m 8) (carry m 9) (backCarry m N 8) (backCarry m N 9)\n      (hm.2.2.1 8 hRoom) hMBack9Bit hMLow8Bounds hMBack8Bounds hMRelation8");
 for(const[q,n,next]of [["k","hKNine","j"],["j","hJNine","c"],["c","hCNine","b"],["b","hBNine","f"]]){
  has("Actual nine transfer "+q,(q==="b"?"ng_nine_one_low ":"ng_nine_zero_low ")+q+" (N+1) 8");
  has("Same point-map equality direction "+q,").symm.trans "+n+".1");
 }
 const bits=[0,1],digit=n=>n>=0&&n<=9;
 function options(q,low,bfixed){const out=[];if(q<0||q>18)return out;for(const l of bits)for(const b of bits)for(const inner of bits){if(bfixed!==null&&b!==bfixed)continue;const u=q+low-10*l,r=q+inner-10*b;if(digit(u)&&digit(r))out.push({l,b,inner,u,r});}return out;}
 function previousDigits(q,b){const out=[];for(const bp of bits){const r=q+b-10*bp;if(digit(r))out.push(r);}return out;}
 const weight=a=>a.reduce((s,v,j)=>s+v*2**j,0);
 const reports=[];
 for(const g of bits){
  let rows6=[],rows7=[],rows8=[];const low6=[g,1,0,1,0,0,1],fixed=[null,0,1,0,1,null,null,1];
  function six(r,q,low7,back6,back7){
   if(r===7){for(const inner of bits){const b=1,ro=q[r]+inner-10*b;if(q[r]>=0&&q[r]<=18&&digit(ro))rows6.push({g,q:q.slice(),low6:low6.slice(),low7:low7.slice(),back6:back6.concat(b),back7:back7.concat(inner)});}return;}
   for(const o of options(q[r],low6[r],fixed[r])){
    const nexts=(r===0||r>=5)?previousDigits(r===0?6+9*g:r===5?6:14,o.b).map(d=>o.u+d):[o.u+o.r];
    for(const next of nexts)six(r+1,q.concat(next),low7.concat(o.l),back6.concat(o.b),back7.concat(o.inner));
   }
  }
  six(0,[0],[],[],[]);rows6.sort((a,b)=>weight(a.back7)-weight(b.back7));
  rows6.forEach((six,index)=>{
   function seven(r,q,low8,back8){for(const o of options(q[r],six.low7[r],six.back7[r])){
    if(r===4){rows7.push({six_index:index,q:q.slice(),low8:low8.concat(o.l),back8:back8.concat(o.inner)});continue;}
    const prev=six.q[r]+six.back7[r]-10*six.back6[r];
    const next=r===0?o.u+prev:o.u+o.r;
    seven(r+1,q.concat(next),low8.concat(o.l),back8.concat(o.inner));
   }}seven(0,[0],[],[]);
  });
  rows7.sort((a,b)=>a.six_index-b.six_index||weight(a.back8)-weight(b.back8));
  rows7.forEach((seven,index)=>{const six=rows6[seven.six_index];
   function eight(r,q,low9,back9){for(const o of options(q[r],seven.low8[r],seven.back8[r])){
    const prev=seven.q[r]+seven.back8[r]-10*six.back7[r],next=r===0?o.u+prev:o.u+o.r;
    if(r===4){rows8.push({seven_index:index,q:q.concat(next),low9:low9.concat(o.l),back9:back9.concat(o.inner)});continue;}
    eight(r+1,q.concat(next),low9.concat(o.l),back9.concat(o.inner));
   }}
   for(let m8=0;m8<=18;m8++)eight(0,[m8],[],[]);
  });
  rows8.sort((a,b)=>a.seven_index-b.seven_index||a.q[0]-b.q[0]||a.back9[0]-b.back9[0]||weight(a.back9.slice(1))-weight(b.back9.slice(1)));
  reports.push({g,counts:{six:rows6.length,seven:rows7.length,eight:rows8.length},m8_set:[...new Set(rows8.map(r=>r.q[0]))].sort((a,b)=>a-b),rows6,rows7,rows8});
 }
 const expected=JSON.parse(B.data_report);
 for(let g=0;g<2;g++){const r=reports[g],e=expected.reports[g];eq("Independent linear stage6 count g"+g,r.rows6.length,112);eq("Independent linear stage7 count g"+g,r.rows7.length,8);eq("Independent linear stage8 count g"+g,r.rows8.length,12);for(const k of ["rows6","rows7","rows8"])eq("Complete independently rebuilt "+k+" g"+g,JSON.stringify(r[k]),JSON.stringify(e[k]));eq("Both final M8 alternatives g"+g,JSON.stringify(r.m8_set),"[9,18]");}
 function holds(text,env){text=X.strip(text);for(const op of ["∨","∧"]){let p;try{p=X.split(text,op)}catch{continue;}return op==="∨"?(holds(p[0],env)||holds(p[1],env)):(holds(p[0],env)&&holds(p[1],env));}
  let atom=text.replace(/backCarry\s+([mkjcbfae])\s+\(N\+1\)\s+(\d+)/g,(_,q,j)=>String(env.back[q+"_"+j])).replace(/carry\s+([mkjcbfae])\s+(\d+)/g,(_,q,j)=>String(env.low[q+"_"+j])).replace(/\b([mkjcbfae])\s+(\d+)/g,(_,q,j)=>String(env.q[q+"_"+j])).replace(/\s/g,"");
  const m=/^(\d+)(=|≤)(\d+)$/.exec(atom);if(!m)throw Error("Unmapped literal atom "+atom);return m[2]==="="?Number(m[1])===Number(m[3]):Number(m[1])<=Number(m[3]);
 }
 for(const r of reports)r.rows8.forEach((eight,index)=>{const seven=r.rows7[eight.seven_index],six=r.rows6[seven.six_index],env={q:{},low:{},back:{}};for(const[j,q]of [..."mkjcbfae"].entries()){env.q[q+"_6"]=six.q[j];if(j<5){env.q[q+"_7"]=seven.q[j];env.low[q+"_8"]=seven.low8[j];env.low[q+"_9"]=eight.low9[j];env.back[q+"_8"]=seven.back8[j];env.back[q+"_9"]=eight.back9[j];}if(j<6)env.q[q+"_8"]=eight.q[j];}
  check("Whole public48 result g"+r.g+" state"+index,holds(s.result,env),{six:six.q,seven:seven.q,eight:eight.q,low8:seven.low8,low9:eight.low9,back8:seven.back8,back9:eight.back9});
  check("Whole literal48 result g"+r.g+" state"+index,holds(audits[1].result,env));
 });
 const cases=[];for(let q=0;q<=18;q++)for(const lo of bits)for(const back of bits)for(const inner of bits){if(10*lo<=q&&q<=10*lo+9&&10*back<=q+inner&&q+inner<=10*back+9&&9+10*lo===q+back){check("Analytic zero-output-nine scalar "+cases.length,q===9||q===18);cases.push({q,lo,back,inner});}}
 eq("All zero-output-nine scalar cases",JSON.stringify(cases),JSON.stringify([{q:9,lo:0,back:0,inner:0},{q:18,lo:1,back:1,inner:0},{q:18,lo:1,back:1,inner:1}]));
 for(const low of bits){const q=9,b=1,rows=options(q,low,b);eq("Nine helper unique carry state lower"+low,rows.length,1);eq("Nine helper outgoing lower"+low,rows[0].l,low);eq("Nine helper outgoing back"+low,rows[0].inner,1);eq("Nine helper output lower"+low,rows[0].u+rows[0].r,low===0?9:0);}
 const corners=[];for(let k=9;k<=10;k++)for(let j=9;j<=18;j++)for(const lo of bits)for(const inner of bits)if(10*lo<=k&&k<=10*lo+9&&j+10*(lo+1)===2*k+inner)corners.push({k,j,lo,inner});
 eq("Upper-ten corner complete",JSON.stringify(corners),JSON.stringify([{k:9,j:9,lo:0,inner:1}]));
 for(const o of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]){check("Source option "+o,B.source.includes("set_option "+o));check("Audit option "+o,B.audit.includes("set_option "+o));}
 eq("Foundation-only import",JSON.stringify(B.source.match(/^import .+$/gm)),JSON.stringify(["import P196.Foundations.LychrelDigitSums"]));
 check("Actual backCarry lexical scope",B.source.includes("CarryHistory DecimalZeroGap"));
 check("No unsafe or admitted source proof",!/\b(?:sorry|admit|axiom|native_decide|run_tac)\b/.test(B.source));
 check("No unsupported bare by_contra",!/\bby_contra\b/.test(B.source));
 const findings=[
 "The independent scope is the frozen full48 endpoint plus exact retained common30 binding; later52c/full4 work is excluded.",
 "The common30 public declaration and all prior helper bodies remain literal; Root270+10 is reused without rerunning its suite.",
 "All48 arguments and the complete literal imported audit match exactly, including all seven forward maps and their target-width domains.",
 "Both g=0 and g=1 are retained; the carry bit follows from admissibility and the actual lower-six equation.",
 "There is no independent M-back6 premise; M6=0 derives its lower/reflected carries.",
 "The M6=M7=0 branch derives K6=6,K7=0, then the actual K/J/C/B relations give the complete sixth/seventh profiles.",
 "F5=6 and A5=14 derive their lower-six carries; these are not added as hidden public assumptions.",
 "The physical F6=6 case forces A6=12 and E6=8, contradicting the explicit E-back6=1 and its actual inner carry bound.",
 "That physical exclusion fixes F6=7 and all K/J/C/B backward-eight carries to1.",
 "The growing M eighth-column relation uses the previous reflected seventh column, with explicit numeral normalization.",
 "K8 lies in9..10, and the actual J8 lower bound excludes10; the remaining scalar relation allows exactly M8=9 or18.",
 "The public result retains both M8 alternatives and proves the explicit bound9<=M8.",
 "The nine-column transfers preserve every lower-eight/lower-nine and backward-eight/backward-nine correlation and force F8=0.",
 "Independent linear digit/carry traversal reproduces all112/8/12 stage states for each g, matching complete supplied data without executing its producer.",
 "Every full public and imported result holds on all24 final necessary local states; both M8 alternatives are nonvacuous in each g class.",
 "The three reused helpers are literal from the pinned reviewed common25 source; all new eight-column helpers match the precise shifted seven-column equations.",
 "All numeral carry specializations used before omega are explicitly normalized; generic-index helpers keep identical symbolic indices.",
 "The source and audit remain unchanged; no concrete mathematical, API, carry-index or full-type defect was identified.",
 "Necessary local states are not global admissible-word completions or actual196 occurrences; no native acceptance or P196 conclusion is claimed.",
 "No host, native, provider-original, activation or ref operation occurred, and fixed15 scope is unchanged."
 ];
 return {schema:"p196-independent-physical-zero-zero-nine-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",reviewer:"verification_route",passed:checks.length,findings,checks,packet:U.pin(input.packet),module:P.module,scope:{retained_common30:n0,new_endpoint:name,arguments:[30,48],later52c_excluded:true},source:U.pin(B.source),audit:U.pin(B.audit),complete_public_header:s.header,complete_literal_audit:audits[1].header,common30:{source:U.pin(B.common30),report:U.pin(input.common30_review),reproduction:U.pin(input.common30_reproduction),passed:270,findings:10,reexecuted:false,prefix_literal:true},new_helpers:Object.fromEntries(Object.entries(ds).filter(([n])=>!old[n]).map(([n,v])=>[n,{private:v.private,pin:U.pin(v.text)}])),independent_linear_states:reports,scalar_cases:cases,upper_ten_corners:corners,qualification:{source_only:true,uncompiled:true,native:0,host:0,provider_original:0,refs:0,activation:0,prior270_not_rerun:true,author191_not_rerun:true,author_data_program_not_executed:true,actual196_realization:false,fixed15_unchanged:true}};
};
return reviewer(input);
