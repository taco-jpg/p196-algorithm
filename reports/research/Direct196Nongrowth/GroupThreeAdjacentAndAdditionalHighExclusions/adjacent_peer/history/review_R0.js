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

function reviewCutEightAdjacent(raw){
 const input=JSON.parse(raw),f=input.files,checks=[],findings=[],Q=s=>s.replace(/\s+/g,"");
 const ev=x=>typeof x==="string"&&x.length>1800?{whole_text:U.pin(x)}:x;
 const C=(id,ok,e)=>{if(!ok)throw Error(id+": "+JSON.stringify(e));checks.push({id,status:"PASS",...(e===undefined?{}:{evidence:e})});};
 const eq=(id,a,b)=>C(id,JSON.stringify(a)===JSON.stringify(b),{actual:ev(a),expected:ev(b)});
 const has=(id,s,t)=>C(id,Q(s).includes(Q(t)),{required:t});
 const pins={
 source:"b3287b287a378db912fa018eab323bd9a769d43f",audit:"56f3e70ef24284dd56f4ccddd40970acf549f07b",metadata:"ee01754365d146ecc30e77af692eeff7fe4070cf",
 actualSource:"8095042c2647c349b290f7e3afc52be7c4f61a5f",actualAudit:"6fb0226cdb593056d16b379342ef111b701f6d78",actualMetadata:"02f7fb968b406edad1cdaf070ea3f364ab2d1b30",
 packet:"ee5ba960f4a5e3e56f24410c052711853877e87d",authorRepro:"ba23a4792b0312cb03f2634c69806ebf116fd91a",provenance:"0763aa67fc4a16a95c7b20a01c73a9123d812f1b",
 parentRepro:"72091777188fd5c6045dd75d36ef093784329a60",transportRepro:"5dfd5aac6959e1890452043d531ac94cf3a8c92e",
 foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",helperSource:"60a36d598cb38e1036cb4195067e540a844eaff5",
 parentSource:"96bf5d91c3a7aba836c95746213fec8df2bd2016",parentMetadata:"49d8143242980ea8d01181c7ea307c0a7b52f635",
 actualParent:"1fa58a1e507c2aade5c42ae102b74111729b0572",actualParentMetadata:"f2ba3926cd7955d6d44a84d39f051f0fbeda07dd",
 parentAudit:"3096d28cc56f2a4d9a7fd7802fb70ff753edaf1c",actualParentAudit:"70a344adca3fc1bfcb0eae07a8ade8f5728ec386",
 double:"a10df83304707039c299ff7737d31a057e5f1749"
 };
 eq("input.schema",input.schema,"p196-independent-cut-eight-adjacent-input-v1");
 eq("input.file_set",Object.keys(f).sort(),Object.keys(pins).sort());
 for(const[k,id]of Object.entries(pins)){eq("pin."+k,U.pin(f[k].raw),f[k].pin);eq("authority."+k,f[k].pin.git_blob,id);}
 const s=f.source.raw,a=f.actualSource.raw,ps=f.parentSource.raw,pa=f.actualParent.raw;
 const gn="lower_eighth_adjacent_guard_restrictions",an="actual_lower_eighth_adjacent_guards",pgn="lower_ninth_three_twelve_excluded",pan="actual_lower_ninth_three_twelve_excluded";
 const gm="P196.Direct196Nongrowth.GroupThreeCutEightAdjacentGuards",am="P196.Direct196Nongrowth.GroupThreeCutEightActualAdjacentGuards";
 const gs=H.signature(s,gn),as=H.signature(a,an),gps=H.signature(ps,pgn),aps=H.signature(pa,pan);
 const gb=H.binders(gs.header,gn),ab=H.binders(as.header,an),gpb=H.binders(gps.header,pgn),apb=H.binders(aps.header,pan);
 const gbody=H.block(s,gn).slice(gs.header.length),abody=H.block(a,an).slice(as.header.length);
 const genericNames=["f","L","hf","hL","hp","h8lo","h8hi"],actualNames=["t","W","f","ht","hf","hRoom","hPrefix"];
 eq("generic.arity",gb.length,7);eq("actual.arity",ab.length,7);eq("generic.names",gb.map(x=>x.name),genericNames);eq("actual.names",ab.map(x=>x.name),actualNames);
 eq("generic.parent_binders",Q(gs.binders),Q(gps.binders));eq("actual.parent_binders",Q(as.binders),Q(aps.binders));
 eq("generic.parent_binder_types",gb.map(x=>({name:x.name,type:Q(x.type)})),gpb.map(x=>({name:x.name,type:Q(x.type)})));
 eq("actual.parent_binder_types",ab.map(x=>({name:x.name,type:Q(x.type)})),apb.map(x=>({name:x.name,type:Q(x.type)})));
 eq("generic.domain.room",Q(gb[3].type),"10≤L");eq("generic.domain.lower",Q(gb[5].type),"10≤f8");eq("generic.domain.upper",Q(gb[6].type),"f8≤12");
 eq("actual.domain.room_unchanged",Q(ab[5].type),"9≤W");eq("actual.domain.canonical",Q(ab[4].type),"Canonical(orbit196(t-3))fW");
 eq("generic.whole_parent_inverse",Q(X.project(gs.result,[1])),Q(X.strip(gps.result)));
 eq("actual.whole_parent_inverse",Q(X.project(as.result,[1])),Q(X.strip(aps.result)));
 const genericNew=X.project(gs.result,[2]),actualNew=X.project(as.result,[2]);
 function peelLets(t){t=X.strip(t);const lets=[];for(;;){const m=/^let ([A-Za-z_]\w*) := ([^\n]+)\n\s*/.exec(t);if(!m)break;lets.push({name:m[1],value:m[2].trim()});t=t.slice(m[0].length);}return{lets,body:t.trim()};}
 const ge=peelLets(genericNew),actualImp=X.split(actualNew,"→"),ae=peelLets(actualImp[1]);
 eq("actual.new_same_palindrome",Q(actualImp[0]),"Palindrome(orbit196(t+7))");
 eq("generic.same_aliases",ge.lets.map(x=>x.name),["N","a","e","d","u","r","q","s"]);
 eq("actual.same_aliases",ae.lets.map(x=>x.name),["N","a","e","d","u","r","q","s"]);
 eq("actual.alias_transport",ae.lets.map(x=>({name:x.name,value:Q(x.value)})),ge.lets.map(x=>({name:x.name,value:Q(X.subst(x.value,{f:"(columnSum f W)",L:"W"}))})));
 const [gd0,grest]=X.split(ge.body,"→"),[gguard,gresult]=X.split(grest,"→");
 eq("generic.conclusion_guard_D0",Q(gd0),"backCarrydN8=0");
 const guard9="_root_.Direct196Nongrowth.DoubleLowGuard (s 9) (carry s 9+carry s (N+1-1-9)) (carry (nextColumns s (N+1)) 9+carry (nextColumns s (N+1)) (N+1-1-9))";
 eq("generic.conclusion_guard_S9",Q(gguard),Q(guard9));
 const newResult="s 8≠10 ∧ (r 8=11 → backCarry r N 9=1) ∧ (r 8=15 → backCarry r N 9=0)";
 eq("generic.new_correlated_result",Q(gresult),Q(newResult));eq("actual.same_new_result",Q(ae.body),Q(newResult));
 eq("generic.imports",s.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums","import P196.Direct196Nongrowth.GroupThreeCutEightNinthObstruction"]);
 eq("actual.imports",a.match(/^import .+$/gm),["import P196.Direct196Nongrowth.GroupThreeCutEightActualNinthObstruction","import "+gm]);
 const helpers=["ng_emission","low_bounds","back_bounds","ng_relation","low_bit","back_bit","growth_identity"];
 eq("generic.private_inventory",[...s.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]),helpers);
 eq("actual.private_inventory",(a.match(/^private /gm)||[]).length,0);
 for(const name of helpers){eq("helper.literal."+name,H.block(s,name),H.block(f.helperSource.raw,name));eq("helper.parent_reuse."+name,H.block(s,name),H.block(ps,name));}
 for(const[key,src,name]of[["generic",s,gn],["actual",a,an]]){
  eq(key+".single_public",[...src.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[name]);
  for(const opt of["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])has(key+".option."+opt,src,"set_option "+opt);
  const clean=src.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  C(key+".no_bypass",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(clean));
  has(key+".status",src,"SOURCE_ONLY_UNCOMPILED");
  has(key+".lexical_backCarry",src,"open "+(key==="actual"?"Lychrel196 ":"")+"DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");
 }
 const pr=JSON.parse(f.parentRepro.raw),tr=JSON.parse(f.transportRepro.raw);
 eq("reuse.ninth.checks",pr.checks,450);eq("reuse.ninth.findings",pr.findings,20);eq("reuse.ninth.source",pr.candidate.generic_source,f.parentSource.pin.git_blob);eq("reuse.ninth.actual_source",pr.candidate.actual_source,f.actualParent.pin.git_blob);
 eq("reuse.transport.checks",tr.checks,181);eq("reuse.transport.findings",tr.findings,17);
 const packet=JSON.parse(f.packet.raw);eq("frozen.author_pending_status",packet.status,"SOURCE_ONLY_AUTHOR_CHECKED_INDEPENDENT_AND_NATIVE_PENDING");
 const guardDef=H.block(f.double.raw,"DoubleLowGuard").split("\n\n/--")[0].trimEnd(),guardBody=guardDef.slice(guardDef.indexOf(":=")+2).trim();
 eq("guard.definition",Q(guardBody),Q("a%5=0 ∨ (a%5=1 ∧ 2*s+t≤5) ∨ (a%5=2 ∧ s=0 ∧ t≤1) ∨ (a%5=4 ∧ (s=2 ∨ (s=1 ∧ 1≤t)))"));
 function expandGuards(text,label){
  const marker="_root_.Direct196Nongrowth.DoubleLowGuard";let count=0,pos=0;
  for(;;){const at=text.indexOf(marker,pos);if(at<0)break;let end=at+marker.length,args=[];
   for(let k=0;k<3;k++){while(/\s/.test(text[end]||""))end++;const start=end;C(label+".guard_arg."+count+"."+k,text[end]==="(");let dep=0;do{if(text[end]==="(")dep++;if(text[end]===")")dep--;end++;if(end>text.length)throw Error("Guard unterminated");}while(dep);args.push(text.slice(start,end));}
   const replacement="("+X.subst(guardBody,{a:args[0],s:args[1],t:args[2]})+")";text=text.slice(0,at)+replacement+text.slice(end);pos=at+replacement.length;count++;
  }return{text,count};
 }
 const endpoints=[];
 for(const[key,sig,au,metaKey,names,module,parentAu,prior]of[
 ["generic",gs,f.audit.raw,"metadata",genericNames,gm,f.parentAudit.raw,gps],
 ["actual",as,f.actualAudit.raw,"actualMetadata",actualNames,am,f.actualParentAudit.raw,aps]
 ]){
  const meta=JSON.parse(f[metaKey].raw),ep=meta.endpoints[0],auditSig=H.signature(au.replace(/:=\s*@/,":= by\n exact @"),"",true),expanded=expandGuards(sig.type,key);
  eq(key+".metadata.source",meta.source,f[key==="generic"?"source":"actualSource"].pin);eq(key+".metadata.audit",meta.audit,f[key==="generic"?"audit":"actualAudit"].pin);
  eq(key+".metadata.name",ep.name,key==="generic"?gn:an);eq(key+".metadata.arity",ep.argument_count,7);eq(key+".metadata.names",ep.arguments,names);
  eq(key+".metadata.full_type",Q(ep.complete_type),Q(sig.type));
  eq(key+".audit.expanded_complete_type",Q(auditSig.type),Q(expanded.text));eq(key+".metadata.expanded_type",Q(ep.expanded_audit_type),Q(auditSig.type));
  eq(key+".audit.guard_count",expanded.count,key==="generic"?3:1);
  const application=au.slice(au.lastIndexOf(":=")).split("\n#check")[0].replace(/^:=\s*/,"").trim();
  eq(key+".audit.full_application",H.words(application),["@"+ep.fully_qualified_name,...names]);
  has(key+".audit.check",au,"#check @"+ep.fully_qualified_name);has(key+".audit.axioms",au,"#print axioms "+ep.fully_qualified_name);
  const priorAudit=H.signature(parentAu.replace(/:=\s*@/,":= by\n exact @"),"",true);
  eq(key+".audit.whole_expanded_parent",Q(X.project(auditSig.result,[1])),Q(X.strip(priorAudit.result)));
  endpoints.push({name:ep.name,arity:7,complete_public_header:sig.header,complete_public_return:sig.result,complete_public_proof:H.block(key==="generic"?s:a,ep.name).slice(sig.header.length),complete_literal_audit:au,expanded_guards:expanded.count});
 }
 // Every new literal specialization is compared with the exact helper formula.
 const typed=[];
 const callMatches=[...gbody.matchAll(/^[ \t]+(low_bounds|back_bounds|column_equation)[ \t]+[^\n]+$/gm)];
 eq("specializations.complete_count",callMatches.length,28);
 for(const callMatch of callMatches){
  const call=callMatch[0].trim(),words=H.words(call),at=gbody.lastIndexOf("\n    have ",callMatch.index);
  C("specialization.has_declaration."+typed.length,at>=0);
  const declaration=gbody.slice(at+1,callMatch.index+callMatch[0].length);
  const dm=/^[ \t]*have (\w+)\s*:\s*([\s\S]*?)\s*:=\s*([\s\S]*)$/.exec(declaration);
  C("specialization.explicit_type."+typed.length,!!dm,{call});
  const name=dm[1],type=dm[2].trim();eq("specialization.rhs."+name,Q(dm[3]),Q(call));
  let expected,q=words[1],width,index;
  if(words[0]==="low_bounds"){index=Number(words[2]);expected="10 * carry "+q+" "+(index+1)+" ≤ "+q+" "+index+" + carry "+q+" "+index+" ∧ "+q+" "+index+" + carry "+q+" "+index+" ≤ 10 * carry "+q+" "+(index+1)+" + 9";}
  else if(words[0]==="back_bounds"){width=words[2];index=Number(words[3]);expected="10 * backCarry "+q+" "+width+" "+index+" ≤ "+q+" "+index+" + backCarry "+q+" "+width+" "+(index+1)+" ∧ "+q+" "+index+" + backCarry "+q+" "+width+" "+(index+1)+" ≤ 10 * backCarry "+q+" "+width+" "+index+" + 9";}
  else {index=Number(words[2]);expected="output "+q+" "+index+" + 10 * carry "+q+" "+(index+1)+" = "+q+" "+index+" + carry "+q+" "+index;}
  C("specialization.index_integer."+name,Number.isInteger(index)&&index>=7&&index<=9);
  eq("specialization.formula."+name,Q(type),Q(expected));
  typed.push({name,call,literal_type:type,index,successor:index+1});
 }
 const growSpecs=[
 ["hFA9","f","L","a",9,"hFGrow","hf"],["hAE9","a","(L+1)","e",9,"hAGrow","hAdmA"],["hED9","e","(L+2)","d",9,"hEGrow","hAdmE"],
 ["hQS8","q","N","s",8,"hQGrow","hAdmQ"],["hQS9","q","N","s",9,"hQGrow","hAdmQ"]
 ];
 for(const[name,q,width,next,i,clock,adm]of growSpecs){
  has("growth.call."+name,gbody,"have "+name+" := growth_identity "+q+" "+width+" "+i+" "+adm+" "+clock+" (by decide) (by omega)");
  has("growth.literal."+name,gbody,"change "+next+" "+i+"+10*backCarry "+q+" "+width+" "+(i-1)+"= output "+q+" "+i+"+"+q+" "+(i-1)+"+backCarry "+q+" "+width+" "+i+" at "+name);
 }
 for(const[name,q,next,adm,clock]of[["hDU9","d","u","hAdmD","hDNG"],["hUR9","u","r","hAdmU","hUNG"],["hRQ9","r","q","hAdmR","hRNG"]]){
  has("nongrowth.call."+name,gbody,"have "+name+" := ng_relation "+q+" N 9 "+adm+" (by omega) "+clock);
  has("nongrowth.literal."+name,gbody,"change "+next+" 9+10*(carry "+q+" 10+backCarry "+q+" N 9)= 2*"+q+" 9+carry "+q+" 9+backCarry "+q+" N 10 at "+name);
 }
 for(const t of[
 "GroupThreeCutEightNinthObstruction.lower_ninth_three_twelve_excluded f L hf hL hp h8lo h8hi",
 "refine ⟨hParent,?_⟩","intro hD0 hGuard9","have hGen := hParent.1",
 "have hA8 : a 8+10=f 8 := hA8Raw","have hE8 : e 8=f 8 := hE8Raw","have hD8 : d 8+3=f 8 := hD8Raw",
 "have hDOne : backCarry d N 8=1 := hUpper.1","exact False.elim hFalse",
 "have hU8 : u 8=2*d 8+backCarry d N 9 := hU8Raw",
 "have hR8 : r 8+19=2*u 8+backCarry u N 9 := hR8Raw",
 "have hQ7 : q 7=15+backCarry r N 8 := hQ7Raw",
 "have hQ8 : q 8+10*(1+backCarry r N 8)=2*r 8+1+backCarry r N 9 := hQ8Raw",
 "have hD9Bound : d 9+1≤f 8 := by omega",
 "have hBadPatterns : (r 8=11 ∧ backCarry r N 9=0) ∨ (r 8=15 ∧ backCarry r N 9=1) → False := by",
 "have hD9 : d 9=9 := by","by_cases hTen : d 9=10",
 "have hUSmall : u 9≤1 := by omega","have hRSmall : r 9≤4 := by omega",
 "have hDInner : backCarry d N 10=1 := by omega","have hU9 : u 9=9 := by omega",
 "have hUInner : backCarry u N 10=0 := by omega","have hR9 : r 9=9 := by omega",
 "have hRInner : backCarry r N 10=backCarry r N 9 := by omega",
 "have hQSeven : q 7=16 := by omega",
 "have hS9 : s 9=12+backCarry q N 9 := by omega","have hS9 : s 9=3 := by omega",
 "refine ⟨?_,hREleven,hRFifteen⟩","have hQValues : q 8=3 ∨ q 8=12 := by omega"
 ])has("proof.structure."+checks.length,gbody,t);
 // Independent interval derivation of the upper port, with no search/census.
 const upperIntervals=[];
 for(const[lo,hi]of[[0,8],[9,9],[10,12]]){
  const low10=[Math.floor((lo+1)/10),Math.floor((hi+1)/10)];eq("E9.interval."+lo+".low10_fixed",low10[0],low10[1]);
  const outputs=[lo+1-10*low10[0],hi+1-10*low10[1]],back=[Math.floor(lo/10),Math.floor((hi+1)/10)];
  C("E9.interval."+lo+".output_plus_back_bound",outputs[1]+back[1]<=9,{interval:[lo,hi],outputs,back});
  upperIntervals.push({E9:[lo,hi],lowE9:1,lowE10:low10[0],output:outputs,backE9:back,max_output_plus_back:outputs[1]+back[1]});
 }
 eq("E9.interval.cover_start",upperIntervals[0].E9[0],0);eq("E9.interval.cover_end",upperIntervals[2].E9[1],12);
 for(let i=1;i<upperIntervals.length;i++)eq("E9.interval.adjacency."+i,upperIntervals[i].E9[0],upperIntervals[i-1].E9[1]+1);
 const upstreamBound={F8:[10,12],Fback8:1,Foutput9_max:9,Fback9_max:1,A9_max:9+12+1-10,A8:[0,2],Aback8:0,Aoutput9_max:9,Aback9_max:1,E9_max:9+2+1,Eback8:1,D9_max_expression:"F8-1"};
 eq("port.A9_upper",upstreamBound.A9_max,12);eq("port.E9_upper",upstreamBound.E9_max,12);
 eq("port.D9_offset",9-10,-1);
 // The only two additional forbidden R8/reflected-bit patterns are followed symbolically.
 const badEvidence=[];
 for(const[r8,rb9]of[[11,0],[15,1]]){
  const tag="bad.R"+r8,ub9=(r8+19)%2,u8=(r8+19-ub9)/2,db9=u8%2,d8=(u8-db9)/2,x=d8+3;
  eq(tag+".parity_Uback9",ub9,0);eq(tag+".parity_Dback9",db9,1);
  eq(tag+".F8",x,r8===11?10:11);eq(tag+".D8",d8,r8===11?7:8);
  const rb8=Math.floor((r8+rb9)/10);eq(tag+".Rback8",rb8,1);
  for(const[q8,carryExpected,label]of[[d8,0,"D"],[u8,1,"U"],[r8,1,"R"]]){
   eq(tag+".low9."+label+".min",Math.floor(q8/10),carryExpected);eq(tag+".low9."+label+".max",Math.floor((q8+1)/10),carryExpected);
  }
  const d9bounds=[10*db9-1,x-1];eq(tag+".D9_lower",d9bounds[0],9);C(tag+".D9_upper_at_most10",d9bounds[1]<=10,d9bounds);
  if(x===10)C(tag+".D9ten_excluded_by_upper",10>d9bounds[1]);
  else{
   const d10=1,u9range=[0,1],u10=0,r9max=2*u9range[1]+1+1-10*u10;
   eq(tag+".D9ten.lowD10",Math.floor(10/10),d10);eq(tag+".D9ten.U9min",2*10-10*(d10+db9),u9range[0]);
   eq(tag+".D9ten.U9max",2*10+1-10*(d10+db9),u9range[1]);
   eq(tag+".D9ten.lowU10max",Math.floor((u9range[1]+1)/10),u10);
   eq(tag+".D9ten.R9max",r9max,4);C(tag+".D9ten.Rback9_contradiction",r9max+1<10*rb9);
  }
  const d9=9,db10=1,dl9=0,dl10=0,u9=2*d9+dl9+db10-10*(dl10+db9),ul9=1,ub10=0,ul10=1,r9=2*u9+ul9+ub10-10*(ul10+ub9),rl9=1,rb10=rb9,rl10=1;
  eq(tag+".D9nine.back10_min",Math.floor((d9+db10)/10),db9);C(tag+".D9nine.back10_zero_impossible",Math.floor(d9/10)!==db9);
  eq(tag+".Dlow10",Math.floor((d9+dl9)/10),dl10);eq(tag+".U9",u9,9);
  eq(tag+".Uback9_from_zero_inner",Math.floor((u9+ub10)/10),ub9);C(tag+".Uback_inner_one_impossible",Math.floor((u9+1)/10)!==ub9);
  eq(tag+".Ulow10",Math.floor((u9+ul9)/10),ul10);eq(tag+".R9",r9,9);
  eq(tag+".Rback_recurrence",Math.floor((r9+rb10)/10),rb9);C(tag+".Rback_opposite_inner_impossible",Math.floor((r9+1-rb10)/10)!==rb9);eq(tag+".Rlow10",Math.floor((r9+rl9)/10),rl10);
  const q7=15+rb8,q8=2*r8+1+rb9-10*(1+rb8),q9=2*r9+rl9+rb10-10*(rl10+rb9),ql8=1,ql9=Math.floor((q8+1)/10),qb8=Math.floor(q8/10),oq8=q8+1-10*ql9,ql10=Math.floor((q9+ql9)/10),oq9=q9+ql9-10*ql10;
  eq(tag+".Q7",q7,16);eq(tag+".Q8",q8,r8===11?3:12);eq(tag+".Q9",q9,r8===11?9:0);
  eq(tag+".Qback8_free_inner_independent",Math.floor((q8+1)/10),qb8);eq(tag+".OQ8",oq8,r8===11?4:3);eq(tag+".OQ9",oq9,r8===11?9:1);
  const s8=oq8+q7+qb8-10,slo9min=Math.floor(s8/10),slo9max=Math.floor((s8+1)/10);
  eq(tag+".S8",s8,10);eq(tag+".Slow9_min",slo9min,1);eq(tag+".Slow9_max",slo9max,1);
  const qb9range=[Math.floor(q9/10),Math.floor((q9+1)/10)],s9range=qb9range.map(b=>oq9+q8+b-10*qb8);
  eq(tag+".S9range",s9range,r8===11?[12,13]:[3,3]);
  if(r8===11){eq(tag+".G9_residue12",12%5,2);C(tag+".G9_inlet_positive",slo9min>0);eq(tag+".G9_residue13",13%5,3);}
  else eq(tag+".G9_residue3",3%5,3);
  badEvidence.push({R8:r8,Rback9:rb9,F8:x,D8:d8,U8:u8,upstream_reflected_bits:{Dback9:db9,Uback9:ub9,Rback8:rb8},D9_bounds:d9bounds,D9:9,U9:u9,R9:r9,Q7:q7,Q8:q8,Q9:q9,Qlow9:ql9,Qback8:qb8,OQ8:oq8,OQ9:oq9,S8:s8,Slow9:1,S9_range:s9range});
 }
 eq("bad.complete_two_patterns",badEvidence.map(x=>[x.R8,x.Rback9]),[[11,0],[15,1]]);
 // Independent algebraic inverse of S8=10, retaining its actual reflected carry.
 const sTenInverse=[];
 const rZeroS8=[0+15+0-10,0+15+1-10];eq("S10.Rback8_zero_S8range",rZeroS8,[5,6]);C("S10.Rback8_zero_impossible",rZeroS8[1]<10);
 for(const qb8 of[0,1]){
  const oq8=4-qb8,base=oq8-1,q8lo=Math.max(0,10*qb8-1),q8hi=10*qb8+9;
  const lmin=Math.max(0,Math.ceil((q8lo-base)/10)),lmax=Math.floor((q8hi-base)/10);
  eq("S10.Qback"+qb8+".unique_low9",lmin,lmax);
  const q8=base+10*lmin,rb9=(q8+19)%2,r8=(q8+19-rb9)/2;
  eq("S10.Qback"+qb8+".Q8",q8,qb8===0?3:12);eq("S10.Qback"+qb8+".bad_Rpair",[r8,rb9],qb8===0?[11,0]:[15,1]);
  sTenInverse.push({Qback8:qb8,OQ8:oq8,Q8_interval:[q8lo,q8hi],Qlow9:lmin,Q8:q8,R8:r8,Rback9:rb9});
 }
 has("guard.excludes_residue2_positive_low",guardBody,"a%5=2 ∧ s=0");
 C("guard.residue3_absent",!/\b3\b/.test(guardBody));
 for(const [id,t]of[
 ["parent_application","GroupThreeCutEightActualNinthObstruction.actual_lower_ninth_three_twelve_excluded t W f ht hf hRoom hPrefix"],
 ["retains_parent","refine ⟨hParent,?_⟩"],
 ["pal_conclusion_only","intro hPal"],
 ["derived_width10","obtain ⟨hWidth,_hNotThree,_hNotTwelve⟩ := hParent.2 hPal"],
 ["same_parent_frame","obtain ⟨hF8lo,hF8hi,_hLower,hForward⟩ := hParent.1 hPal"],
 ["same_actual_admissibility","NormalizationBridge.canonical_admissible (orbit 196 (t-3)) f W hf"],
 ["same_actual_guard","obtain ⟨hD0,hGuards,_hRestrictions⟩ := hForward"],
 ["exact_new_full7","GroupThreeCutEightAdjacentGuards.lower_eighth_adjacent_guard_restrictions (columnSum f W) W hAdm hWidth hPrefix hF8lo hF8hi"],
 ["guard9_interior","have hGuard9 := hGuards 9 (by dsimp only [N]; omega)"],
 ["final_same_maps","exact hNew.2 hD0 hGuard9"]
 ])has("actual."+id,abody,t);
 const parentPal=X.split(X.project(aps.result,[1]),"→")[1],parentForward=peelLets(X.project(parentPal,[2,2,2]));
 eq("actual.forward_aliases_same",parentForward.lets,ae.lets);
 const D0=X.project(parentForward.body,[1,1]),allGuards=X.project(parentForward.body,[1,2]);
 eq("actual.parent_D0",Q(D0),"backCarrydN8=0");
 has("actual.parent_all_guard_indices",allGuards,"∀ i, i<N+1 →");
 has("actual.parent_same_guard_body",allGuards,X.subst(gguard,{}).replace(/\(s 9\)/g,"(s i)").replace(/carry s 9/g,"carry s i").replace(/-9/g,"-i").replace(/\)\) 9/g,")) i"));
 eq("actual.parent_width10",Q(X.split(X.project(aps.result,[2]),"→")[1]).startsWith("10≤W∧"),true);
 const width=10,N=width+3;C("actual.required_guard9_room",9<N+1);C("generic.F9_interior",9<width);C("generic.all_inner9_interior",9<N);C("generic.low10_available",10<=N);
 for(const t of["carry_congr_upto","output_congr_upto","canonical_admissible"])has("inherited.public_API."+t,f.foundation.raw,t);
 findings.push(
 {id:"scope",text:"The new pair has full7 generic and full7 actual interfaces. It appends adjacent-guard restrictions and makes no complete-word or cut8 impossibility claim."},
 {id:"parent",text:"The entire normalized ninth generic result and entire actual ninth result are the exact first conjuncts. All original arguments, types, lower and upper branches remain."},
 {id:"new_guard",text:"The new generic implication assumes conclusion-side D-back8=0 and the SAME S9 guard. It does not require a new S8 guard; inherited S8 implications remain separately present."},
 {id:"helpers",text:"All seven local helpers are literal copies of the previously reviewed source and ninth parent. No imported private name is used."},
 {id:"literal_types",text:"All28 new low/back bounds and column equations expose explicit7/8/9/10 indices. Five growing and three nongrowing specializations use explicit literal change statements."},
 {id:"widths",text:"The SAME F/A/E/D/U/R/Q/S width chain and clocks1110001 come from the old parent. Width10 supplies every new index9 interior obligation."},
 {id:"upper_port",text:"Three growing maps and output bounds yield A9≤12, E9≤12. With actual lowE9=1, a complete interval split of E9=0..8,9,10..12 gives outputE9+backE9≤9, hence D9+1≤F8."},
 {id:"two_patterns",text:"The two targeted patterns are exactly (R8,backR9)=(11,0) and(15,1). Parity forces backU9=0, backD9=1 and F8=10 or11 respectively."},
 {id:"D9",text:"The reflected D9 recurrence gives D9≥9; the upper port gives D9≤9 or10. The possible10 arm contradicts either that upper bound or the forced R9 reflected carry."},
 {id:"nine_chain",text:"Thus D9=U9=R9=9 with exact low and reflected carries. The R-back10 bit remains equal to its actual R-back9 bit, rather than being reselected."},
 {id:"first_bad_guard",text:"R8=11/backR9=0 gives Q8=3,Q9=9,S8=10,lowS9=1,S9=12+backQ9. Residue2 with positive inlet or residue3 contradicts the SAME S9 guard."},
 {id:"second_bad_guard",text:"R8=15/backR9=1 gives Q8=12,Q9=0 and S9=3, which contradicts every DoubleLowGuard arm."},
 {id:"S8_inverse",text:"Assuming S8=10 first excludes R-back8=0 using the retained zero arm. The two actual Q-back8 bit cases force Q8=3 or12 and exactly the two already excluded R patterns."},
 {id:"reflected_bits",text:"Bit boundedness then yields R8=11⇒backR9=1 and R8=15⇒backR9=0. Other R8 cases and all previous alternatives are untouched."},
 {id:"actual_domain",text:"The actual interface still assumes only t,W,f,t≥3,canonical F at t−3,width≥9 and the exact first8. Its palindrome remains a conclusion-side implication."},
 {id:"actual_width",text:"The actual parent itself supplies width10 under that palindrome; no strengthened width caller is introduced."},
 {id:"actual_same_guard",text:"The old actual forward frame supplies D-back8=0 and all SAME S guards. Its index9 instance directly discharges the new generic antecedent."},
 {id:"audits",text:"Both imported examples fully expand all DoubleLowGuard uses, retain the whole expanded parent result and explicitly apply every one of the seven arguments."},
 {id:"reuse",text:"Independent450/20 and181/17 reports are reused. Neither their suites nor the author's builder, projection or discovery data are replayed."},
 {id:"status",text:"This is SOURCE_ONLY_UNCOMPILED review. No native, host, original intake, ref, activation, graph or census action occurred."}
 );
 return JSON.stringify({schema:"p196-independent-cut-eight-adjacent-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,
 candidate:{source:f.source.pin,audit:f.audit.pin,actual_source:f.actualSource.pin,actual_audit:f.actualAudit.pin},checks,findings,complete_endpoints:endpoints,
 new_generic_conclusion:genericNew,new_actual_conclusion:actualNew,whole_parent_inverses:{generic:true,actual:true,caller_changes:0},typed_specializations:typed,
 independent_interval_certificate:{upstream_bounds:upstreamBound,E9_partition:upperIntervals,bad_patterns:badEvidence,S8_equal_ten_inverse:sTenInverse,whole_carry_census:false},
 reused:{ninth450:f.parentRepro.pin,actual181:f.transportRepro.pin,old_suites_executed:false},reviewer_history:input.reviewer_history,operations:input.operations},null,2)+"\n";
}
