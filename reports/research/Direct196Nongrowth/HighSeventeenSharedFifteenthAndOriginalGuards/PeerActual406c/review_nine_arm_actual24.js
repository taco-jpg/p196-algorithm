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

function reviewNineArmActual24(I){
  const checks=[],findings=[],F={};
  function ck(id,ok,evidence){if(!ok)throw Error("CHECK FAILED "+id+(evidence===undefined?"":" "+JSON.stringify(evidence)));checks.push({id,status:"PASS",...(evidence===undefined?{}:{evidence})});}
  function eq(id,a,b){ck(id,JSON.stringify(a)===JSON.stringify(b),typeof a==="string"&&a.length>500?{actual:U.pin(a),expected:U.pin(b)}:{actual:a,expected:b});}
  function norm(s){return X.strip(s).replace(/\s+/g,"");}
  function same(id,a,b){eq(id,norm(a),norm(b));}
  function has(id,s,t){ck(id,s.includes(t),{required:t});}
  function argsAt(s,n,num){let at=s.indexOf(n);if(at<0)throw Error("Missing call "+n);let p=at+n.length,out=[],st=[],start=-1;const C={")":"(","]":"[","}":"{","⟩":"⟨"};for(;p<=s.length;p++){const c=s[p]||" ";if(start<0&&!/\s/.test(c))start=p;if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)){if(!st.length){if(start>=0){out.push(s.slice(start,p));start=-1;}if(out.length===num)return out;throw Error("Call close "+n);}if(st.pop()!==C[c])throw Error("Call delimiters "+n);}if(/\s/.test(c)&&!st.length&&start>=0){out.push(s.slice(start,p));start=-1;if(out.length===num)return out;}}throw Error("Incomplete call "+n);}
  function body(s,n){const b=H.block(s,n),h=H.signature(b,n).header;return b.slice(h.length);}
  function imports(s){return [...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]);}
  function publics(s){return [...s.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]);}
  function privates(s){return [...s.matchAll(/^private theorem\s+(\w+)/gm)].map(x=>x[1]);}
  function auditExamples(s){const positions=[...s.matchAll(/^example\b/gm)].map(x=>x.index);return positions.map((a,j)=>s.slice(a,j+1<positions.length?positions[j+1]:s.length).split(/\n#print axioms /)[0].trim());}
  function typecheck(id,src,name,expected,result){
    const sig=H.signature(src,name),bs=H.binders(sig.header,name);
    eq(id+".arity",bs.length,expected.length);eq(id+".names",bs.map(b=>b.name),expected.map(b=>b[0]));
    bs.forEach((b,i)=>same(id+".binder."+b.name,b.type,expected[i][1]));
    same(id+".return",sig.result,result);return{sig,binders:bs};
  }
  function application(id,src,name,signature,expected){
    const got=argsAt(src,name,expected.length),decl=signature.header.match(/^theorem\s+(\w+)/)[1],bs=H.binders(signature.header,decl);
    eq(id+".arity",bs.length,expected.length);got.forEach((v,i)=>same(id+".arg."+(i+1),v,expected[i]));
    return{call:name,arguments:bs.map((b,i)=>({position:i+1,name:b.name,type:b.type,argument:got[i]})),return_type:signature.result};
  }

  function seq(s,n){const out=[];for(let i=0;i<n-1;i++){const p=X.split(s,"∧");out.push(X.strip(p[0]));s=p[1];}out.push(X.strip(s));return out;}
  function peelLets(s){const lets=[];s=s.trim();while(s.startsWith("let ")){const end=s.indexOf("\n");if(end<0)throw Error("Unterminated let");lets.push(s.slice(0,end).trim());s=s.slice(end+1).trim();}return{lets,rest:s};}
  function implications(s,n){const guards=[];for(let i=0;i<n;i++){const z=X.split(s,"→");guards.push(X.strip(z[0]));s=z[1];}return{guards,result:X.strip(s)};}
  function psig(s,n){return H.signature(H.block(s,n).replace(/^private /,""),n);}
  function span(s,a,b){const x=s.indexOf(a),y=s.indexOf(b,x);if(x<0||y<x)throw Error("Missing span");return s.slice(x,y);}
  function specialized(s,i){s=X.subst(s,{i:String(i)});for(let j=0;j<3;j++)s=s.replace(/\((\d+)\s*([+-])\s*(\d+)\)/g,(_,a,op,b)=>String(op==="+"?Number(a)+Number(b):Math.max(Number(a)-Number(b),0)));return s;}

  const apps=[],mathChecks=[],projections=[];
  for(const[k,v]of Object.entries(I.files)){const p=U.pin(v.raw);for(const field of["bytes","sha256","git_blob"])eq("identity."+k+"."+field,p[field],v.pin[field]);F[k]=v.raw;}
  const name="actual196_older_third_seventeen_four_following",oldName="actual196_older_third_seventeen_fifteen_twelve",
    mod="P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenFourFollowing",
    oldMod="P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenFifteenTwelve",
    src=F.actualSource,old=F.parentSource,au=F.actualAudit,oldAu=F.parentAudit;
  const cs=H.signature(src,name),ps=H.signature(old,oldName),cb=body(src,name),pb=body(old,oldName),
    bs=H.binders(cs.header,name),obs=H.binders(ps.header,oldName);
  const expectedNames=["t","c","b","f","a","e","d","C","B","U","V","W","L","r","hc","hb","hf","ha","he","hd","hL","hr0","hr1","hcurrent"];
  eq("public.single",publics(src),[name]);eq("domain.original24",bs.length,24);eq("domain.names",bs.map(x=>x.name),expectedNames);
  eq("domain.all_binders_literal",cs.binders,ps.binders);eq("domain.all_types",bs,obs);
  same("domain.current_prefix",bs[23].type,"[columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4]=[1,7,15,11,r]");
  eq("imports.current",imports(src),[oldMod,"P196.Direct196Nongrowth.HighSeventeenFourFiveOlderFollowing","P196.Direct196Nongrowth.HighSeventeenFiveNineNext","P196.Direct196Nongrowth.GrowingMatchedOffset","P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]);
  eq("private.helpers",privates(src),["same_canonical_next_columns","same_canonical_next_width","same_actual_previous_step","equal_next_width_carry_zero","growing_next_width_carry_one"]);
  for(const n of privates(src))eq("private.literal_parent."+n,H.block(src,n),H.block(old,n));
  const opens=s=>[...s.matchAll(/^open (.+)$/gm)].map(m=>m[1]);
  eq("scope.parent_openings",opens(src),opens(old));
  for(const bad of[/\bsorry\b/,/\badmit\b/,/\bnative_decide\b/,/^axiom\s/m])ck("source.no_"+bad.toString(),!bad.test(src));
  function oneReplace(s,from,to,id){eq(id+".occurrences",s.split(from).length-1,1);return s.replace(from,to);}
  function existsPart(s){
    s=X.strip(s);if(!s.startsWith("∃ "))throw Error("Missing existential");const p=X.split(s.slice(2),",");return{binders:p[0],result:X.strip(p[1])};
  }
  function contract(s){
    const base=X.project(s,[1]),rest=X.project(s,[2]),outer=implications(rest,3),ex=existsPart(outer.result),fields=seq(ex.result,12),
      inner=implications(fields[11],3),stop=existsPart(inner.result),stopFields=seq(stop.result,8),pal=implications(stopFields[7],1);
    return{base,outer,ex,fields,inner,stop,stopFields,pal,palText:stopFields[7]};
  }
  const pc=contract(ps.result),cc=contract(cs.result);
  eq("return.parent_base_literal",cc.base,pc.base);eq("return.outer_guards_literal",cc.outer.guards,pc.outer.guards);
  same("return.outer_guards_expected",cc.outer.guards.join(" → "),"r=6 → columnSum d L 5=14 → wordPrefix (columnSum c C) 5=[4,14,2,16,8]");
  eq("return.same_eight_existentials",cc.ex.binders,pc.ex.binders);same("return.witness_names",cc.ex.binders,"(j k m w : Nat → Nat) (J K N Q : Nat)");
  const expectedTuple=[
    "Canonical (orbit 196 (t-6)) j J","Canonical (orbit 196 (t-7)) k K","Canonical (orbit 196 (t-8)) m N","Canonical (orbit 196 (t-11)) w Q",
    "J=N+1","K=N+1","C=N+1","B=N+1","U=N+1","L=N+4","wordPrefix (columnSum f U) 5=[18,16,13,5,17]"
  ];
  for(let j=0;j<11;j++){eq("return.parent_tuple_field_"+j,cc.fields[j],pc.fields[j]);same("return.expected_tuple_field_"+j,pc.fields[j],expectedTuple[j]);}
  eq("return.inner_guards_literal",cc.inner.guards,pc.inner.guards);
  same("return.inner_guards_expected",cc.inner.guards.join(" → "),"columnSum m N 1=11 → wordPrefix (columnSum w Q) 6=[1,6,8,5,6,14] → columnSum f U 5=6");
  eq("return.same_selected_stop",cc.stop.binders,pc.stop.binders);eq("return.selected_name",cc.stop.binders,"matchedStop");
  for(let j=0;j<7;j++)eq("return.parent_stop_field_"+j,cc.stopFields[j],pc.stopFields[j]);
  same("return.same_Pal",cc.pal.guards[0],"Palindrome (orbit 196 (t+7))");
  eq("return.same_Pal_guard",cc.pal.guards,pc.pal.guards);
  const added=X.split(cc.pal.result,"∧");
  eq("return.whole_old_pal_conclusion_literal",X.strip(added[0]),X.strip(pc.pal.result));
  const oldSig=H.signature(F.olderSource,"matched_seven_four_five_following"),
    growSig=H.signature(F.futureSource,"three_growing_five_nine_large_next"),
    ngSig=H.signature(F.futureSource,"nongrowing_one_zero_zero_backs_upper"),
    offsetSig=H.signature(F.offsetSource,"physical_matched_growing_offset"),
    frameSig=H.signature(F.frameSource,"high_seventeen_zero_full_frame");
  const specializedOlder=X.subst(oldSig.result,{m:"(columnSum m N)",k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"(columnSum f U)",i:"14"});
  const expectedExtra="columnSum f U 7=17 → columnSum f U 9=0 → columnSum f U 11=9 → columnSum f U 12=15 → columnSum f U 13=12 → columnSum f U 14=4 ∧ ("+specializedOlder+")";
  same("return.new_exact_guarded_supplier",added[1],expectedExtra);
  eq("return.whole_header_inverse",oneReplace(cs.result,cc.palText,pc.palText,"return.inverse"),ps.result);
  function forallPart(s){
    const es=H.signature(s,"",true),raw=X.strip(es.result);if(!raw.startsWith("∀ "))throw Error("Universal audit required");
    const p=X.split(raw.slice(2),",");return{sig:es,binders:p[0],result:p[1]};
  }
  const ae=auditExamples(au),oa=auditExamples(oldAu);eq("audit.single",ae.length,1);eq("audit.parent_single",oa.length,1);
  const ax=forallPart(ae[0]),op=forallPart(oa[0]),ac=contract(ax.result),oc=contract(op.result);
  same("audit.all24_binders",ax.binders,cs.binders);eq("audit.binders_literal_parent",ax.binders,op.binders);
  same("audit.new_exact_extra",X.split(ac.pal.result,"∧")[1],expectedExtra);
  eq("audit.whole_old_pal_literal",X.strip(X.split(ac.pal.result,"∧")[0]),X.strip(oc.pal.result));
  eq("audit.expanded_return_inverse",oneReplace(ax.result,ac.palText,oc.palText,"audit.return_inverse"),op.result);
  let rebuilt=oldAu.split(oldMod).join(mod).split(oldName).join(name);
  rebuilt=oneReplace(rebuilt,oc.palText,ac.palText,"audit.raw_inverse");
  eq("audit.entire_literal_reconstruction",rebuilt,au);
  same("audit.fully_applied_example",ae[0].slice(ax.sig.header.length),":= by intro "+expectedNames.join(" ")+" exact "+mod+"."+name+" "+expectedNames.join(" "));
  has("audit.qualified_axiom",au,"#print axioms "+mod+"."+name);
  eq("audit.all_namespace_openings",opens(au),opens(src));
  apps.push(application("actual.parent24",cb,oldMod.slice(oldMod.lastIndexOf(".")+1)+"."+oldName,ps,expectedNames));
  has("proof.same_parent_base",cb,"refine ⟨hParent.1,?_⟩");
  has("proof.same_eight_tuple",cb,"refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,\n    hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,?_⟩");
  has("proof.same_stop",cb,"refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,\n    hNine,hRoomF,hSelected,?_⟩");
  has("proof.keep_whole_existing",cb,"have hExisting := hCut hPal\n  refine ⟨hExisting,?_⟩");
  has("proof.no_reselection",cb,"exact ⟨hFour,hOlder⟩");
  function defNorm(s){s=s.replace(/\((columnSum\s+[a-z]\s+[A-Z])\)/g,"$1");for(let j=0;j<4;j++)s=s.replace(/\((\d+)\s*\+\s*(\d+)\)/g,(_,a,b)=>String(+a + +b));return norm(s);}
  function dsame(id,a,b){eq(id,defNorm(a),defNorm(b));}
  function proj(id,s,path,expected){const x=X.project(s,path);if(expected!==undefined)dsame(id,x,expected);projections.push({id,path,projected_type:x});return x;}
  const width=implications(proj("parent.width_entry",pc.pal.result,[1,2]),1);same("parent.width_guard",width.guards[0],"columnSum f U 7=17");
  proj("parent.width16",width.result,[1],"16≤N");
  const high=implications(proj("parent.high_entry",pc.pal.result,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2]),1);
  proj("parent.high_F8",high.result,[1],"columnSum f U 8=0");
  const nine=implications(proj("parent.nine_entry",pc.pal.result,[1,1,1,1,1,1,1,2]),3);
  same("parent.nine_guards",nine.guards.join(" → "),"columnSum f U 7=17 → columnSum f U 9=0 → columnSum f U 11=9");
  const kCase=proj("parent.K11_case",nine.result,[2,1]),kDis=X.split(kCase,"∨");
  dsame("parent.K11_left",kDis[0],"columnSum k K 11=10");
  const bad13=proj("parent.K11_eleven_F13",kDis[1],[2,2,2,2,2,2,1],"columnSum f U 13=2 ∨ columnSum f U 13=3");
  const seven=implications(proj("parent.seven_entry",pc.pal.result,[1,1,1,1,1,2]),4),sevenFields=seq(seven.result,4);
  dsame("parent.M_low14",sevenFields[0],"carry (columnSum m N) 14=backCarry (columnSum m N) N 13");
  dsame("parent.M_match13",sevenFields[1],"columnSum m N 13+5=columnSum k K 13+9*backCarry (columnSum m N) N 13");
  const groups=X.split(sevenFields[3],"∨"),fourteen=seq(groups[0],3),fifteen=seq(groups[1],3);
  dsame("parent.group14_guard",fourteen[0],"columnSum f U 12=14");dsame("parent.group15_guard",fifteen[0],"columnSum f U 12=15");
  dsame("parent.group15_low",fifteen[1],"carry (columnSum k K) 14=0 ∧ carry (columnSum j J) 14=1 ∧ carry (columnSum c C) 14=1 ∧ carry (columnSum b B) 14=0");
  const rowsA=X.split(fifteen[2],"∨"),rowsB=X.split(rowsA[1],"∨"),rowA=rowsA[0],rowB=rowsB[0],rowC=rowsB[1];
  proj("parent.group15_A_F13",rowA,[2,2,2,2,1],"columnSum f U 13=2+backCarry (columnSum b B) (N+1) 14");
  proj("parent.group15_B_F13",rowB,[2,2,2,2,1],"columnSum f U 13=11");
  const selected13=seq(rowC,9),expected13=[
    "columnSum k K 13=7","columnSum j J 13=16","columnSum c C 13=13","columnSum b B 13=6","columnSum f U 13=12",
    "backCarry (columnSum k K) (N+1) 14=1","backCarry (columnSum j J) (N+1) 14=1","backCarry (columnSum c C) (N+1) 14=0","backCarry (columnSum b B) (N+1) 14=0"
  ];selected13.forEach((s,j)=>dsame("parent.selected13."+j,s,expected13[j]));
  const savedTop=implications(proj("parent.saved_entry",pc.pal.result,[2]),1);
  const saved=implications(X.project(savedTop.result,[1]),4);
  same("parent.saved_guards",saved.guards.join(" → "),"columnSum f U 9=0 → columnSum f U 11=9 → columnSum f U 12=15 → columnSum f U 13=12");
  const oldOlder=proj("parent.saved_older",saved.result,[1,1]),oldFuture=proj("parent.saved_future",saved.result,[1,2]),oldReturn=proj("parent.saved_return",saved.result,[2,1]),
    choice=proj("parent.saved_choice",saved.result,[2,2],"columnSum f U 14=4 ∨ columnSum f U 14=5");
  const olderFields=seq(oldOlder,10),olderExpected=[
    "columnSum k K 14=9","columnSum j J 14=9","columnSum c C 14=0","columnSum b B 14=1+backCarry (columnSum c C) (N+1) 15",
    "columnSum f U 14=2*columnSum b B 14+backCarry (columnSum b B) (N+1) 15","2≤columnSum f U 14","columnSum f U 14≤5",
    "carry (columnSum k K) 15=0 ∧ carry (columnSum j J) 15=1 ∧ carry (columnSum c C) 15=0 ∧ carry (columnSum b B) 15=0",
    "backCarry (columnSum k K) (N+1) 15=1","backCarry (columnSum j J) (N+1) 15=1"
  ];olderFields.forEach((s,j)=>dsame("parent.older14."+j,s,olderExpected[j]));
  const fLet=peelLets(oldFuture),rLet=peelLets(oldReturn),alias={fifteenF:"ff",fifteenA:"aa",fifteenE:"ee",fifteenD:"dd",fifteenU:"uu",fifteenR:"rr",fifteenQ:"qq",fifteenS:"ss",fifteenV:"vv"};
  const expectedLets=["let ff := columnSum f U","let aa := nextColumns ff U","let ee := nextColumns aa (U+1)","let dd := nextColumns ee (U+2)","let uu := nextColumns dd (U+3)","let rr := nextColumns uu (U+3)","let qq := nextColumns rr (U+3)","let ss := nextColumns qq (U+3)","let vv := nextColumns ss ((U+3)+1)"];
  fLet.lets.forEach((s,j)=>same("parent.future_alias."+j,X.subst(s,alias),expectedLets[j]));eq("parent.future_alias_count",fLet.lets.length,4);
  rLet.lets.forEach((s,j)=>same("parent.return_alias."+j,X.subst(s,alias),expectedLets[j]));eq("parent.return_alias_count",rLet.lets.length,9);
  expectedLets.forEach((s,j)=>has("proof.same_future_alias."+j,cb,s));
  const futureFields=seq(X.subst(fLet.rest,alias),12),futureExpected=[
    "aa 14=ff 14+3","ee 14=ff 14+12","dd 14=ff 14+8","10≤dd 14","dd 14≤13",
    "backCarry ff U 14=0","backCarry aa (U+1) 14=0","backCarry ee (U+2) 14=1","carry ff 15=0","carry aa 15=0","carry ee 15=1",
    "(dd 14=12 ∨ dd 14=13) → ff 14=4 ∨ ff 14=5"
  ];futureFields.forEach((s,j)=>dsame("parent.future14."+j,s,futureExpected[j]));
  const returnFields=seq(X.subst(rLet.rest,alias),10),returnExpected=["ss 14=9","vv 14=9","backCarry ss ((U+3)+1) 15=0","backCarry vv ((U+3)+1) 15=0","carry dd 15=1","carry uu 15=0","carry rr 15=1","carry ss 15=1","carry vv 15=1"];
  returnExpected.forEach((s,j)=>dsame("parent.return14."+j,returnFields[j],s));
  const modes=X.split(returnFields[9],"∨"),twelve=seq(modes[0],9),thirteen=seq(modes[1],9);
  dsame("parent.return_twelve_D",twelve[0],"dd 14=12");
  ["dd 14=13","uu 14=8","rr 14=16","qq 14=12","backCarry dd (U+3) 15=1","backCarry uu (U+3) 15=0","backCarry rr (U+3) 15=0","backCarry qq (U+3) 14=1","carry qq 15=1"].forEach((s,j)=>dsame("parent.return_thirteen."+j,thirteen[j],s));
  const canonical=span(cb,"  obtain ⟨z,Z,hz,_hLower,hUpper⟩ :=","\n  have hStopLower");
  has("canonical.frame_literal_parent",pb,canonical);
  eq("canonical.five_previous_edges",(canonical.match(/same_actual_previous_step t /g)||[]).length,5);
  for(const[shift,p,q,wp,wq]of[[8,"m","k","N","K"],[7,"k","j","K","J"],[6,"j","c","J","C"],[5,"c","b","C","B"],[4,"b","f","B","U"]]){
    has("canonical.time."+shift,canonical,"same_actual_previous_step t "+shift+" (by decide) (by omega)");
    has("canonical.map."+shift,canonical,"same_canonical_next_columns (orbit 196 (t-"+shift+"))\n    "+p+" "+q+" "+wp+" "+wq);
    has("canonical.width."+shift,canonical,"same_canonical_next_width (orbit 196 (t-"+shift+"))\n      "+p+" "+q+" "+wp+" "+wq);
  }
  same("stop.lower",X.project(pc.stopFields[0],[1,1]),"7≤matchedStop");
  same("stop.F_admissible",pc.stopFields[2],"Admissible U (columnSum f U)");
  same("stop.prefix_six",pc.stopFields[3],"[columnSum f U 0,columnSum f U 1,columnSum f U 2,columnSum f U 3,columnSum f U 4,columnSum f U 5]=[18,16,13,5,17,6]");
  has("stop.F6_exact",cb,"have hF6Nine : columnSum f U 6=9 := hNine 6 (by decide) (by omega)");
  has("stop.prefix7_constructor",cb,"exact hp.trans hr");
  apps.push(application("actual.offset14",cb,"GrowingMatchedOffset.physical_matched_growing_offset",offsetSig,["(columnSum m N)","N","14","2","7","(carry (columnSum m N) 14)","hmA","⟨by decide,by omega⟩","hMGrow","hPreviousM","rfl","hBackPreviousM","hMK14","⟨by decide,by decide⟩"]));
  apps.push(application("actual.older28",cb,"HighSeventeenFourFiveOlderFollowing.matched_seven_four_five_following",oldSig,["(columnSum m N)","(columnSum k K)","(columnSum j J)","(columnSum c C)","(columnSum b B)","(columnSum f U)","N","14","hmA","hkA","hjA","hcA","hbA","(by omega)","hMGrow","hKNG","hJNG","hCNG","hBNG","(fun r hr => hMK r (by omega))","(hKJ 15 (by omega))","(hJC 15 (by omega))","(hCB 15 (by omega))","(hBF 15 (by omega))","hMatched14","hLow15","⟨hKB15,hJB15,hCB15⟩","hCurrent"]));
  apps.push(application("actual.frame7",cb,"HighSeventeenZeroForwardGuard.high_seventeen_zero_full_frame",frameSig,["ff","U","hAdmF","(by omega)","hPrefix7","hF17","hF8"]));
  apps.push(application("actual.growing20",cb,"HighSeventeenFiveNineNext.three_growing_five_nine_large_next",growSig,["ff","aa","ee","dd","U","14","hAdmF","hAA","hEA","(by omega)","hFG","hAG","hEG","rfl","rfl","rfl","⟨hFCurrent,hFRef,hFLow⟩","⟨hA14Eight,hE14Seventeen,hARef,hERef⟩","⟨hALow,hELow⟩","hFNext"]));
  apps.push(application("actual.nongrowing18",cb,"HighSeventeenFiveNineNext.nongrowing_one_zero_zero_backs_upper",ngSig,["dd","uu","rr","(U+3)","15","hDA","hUA","hRA","(by omega)","hDNG","hUNG","rfl","rfl","hDL15","hUL15","hDB15","hUB15","hRB15"]));
  const frameLets=peelLets(frameSig.result),frame=seq(frameLets.rest,19);
  const fsMap={N:"(U+3)",f:"ff",L:"U",a:"aa",e:"ee",d:"dd",u:"uu",r:"rr",q:"qq",s:"ss",v:"vv"};
  ["carry ff U=1","carry aa (U+1)=1","carry ee (U+2)=1","carry dd (U+3)=0","carry uu (U+3)=0"].forEach((s,j)=>same("frame.clock_"+j,X.subst(frame[j+1],fsMap),s));
  ["Admissible (U+1) aa","Admissible (U+2) ee","Admissible (U+3) dd","Admissible (U+3) uu","Admissible (U+3) rr"].forEach((s,j)=>same("frame.admissible_"+j,X.subst(frame[j+8],fsMap),s));
  has("proof.derived_room_return",cb,"obtain ⟨_hRoom16,_hM14,_hM15,_hML15,_hML16,_hMB14,");
  has("proof.lower_projection",cb,"have hD15Lower : 12≤dd 15 := hLarge.2.2.2.1");
  has("proof.upper_projection",cb,"have hD15Upper : dd 15≤11 := hSmall.1");
  has("proof.same_D_alias",cb,"have hDValue : dd 14=ff 14+8 := hD14");
  ck("proof.no_guard15",!/DoubleLowGuard|guard15|hGuard15/.test(cb));
  eq("scope.parent_peer_unpromoted",I.dependency_qualification.parent.independent_receipt_held,false);
  eq("scope.parent_pair_unpromoted",I.dependency_qualification.preceding_pair.independent_receipt_held,false);
  eq("reuse.generic66_checks",I.reuse.generic66.checks,594);eq("reuse.frame7_checks",I.reuse.frame7.checks,237);
function gcdInt(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){const r=a%b;a=b;b=r;}return a;}
  function floorDiv(a,b){if(b<=0n)throw Error("nonpositive divisor");return a>=0n?a/b:-((-a+b-1n)/b);}
  function addPoly(a,b){return a.map((v,i)=>v+b[i]);}
  function scalePoly(a,k){return a.map(v=>v*k);}
  function subPoly(a,b){return addPoly(a,scalePoly(b,-1n));}
  function constantPoly(vars,c){return [...vars.map(()=>0n),BigInt(c)];}
  function arith(raw,vars){
    const s=raw.replace(/\s+/g,""),tokens=s.match(/[A-Za-z_][A-Za-z0-9_]*|\d+|[()+*]/g)||[];
    if(tokens.join("")!==s)throw Error("Scalar arithmetic token "+raw);
    let at=0;
    function atom(){const t=tokens[at++];if(t==="("){const p=sum();if(tokens[at++]!==")")throw Error("arithmetic close");return p;}if(/^\d+$/.test(t||""))return constantPoly(vars,t);const j=vars.indexOf(t);if(j<0)throw Error("Unknown scalar variable "+t);const p=constantPoly(vars,0);p[j]=1n;return p;}
    function prod(){let p=atom();while(tokens[at]==="*"){at++;const q=atom(),pc=p.slice(0,-1).every(v=>v===0n),qc=q.slice(0,-1).every(v=>v===0n);if(!pc&&!qc)throw Error("Nonlinear scalar expression");p=pc?scalePoly(q,p[p.length-1]):scalePoly(p,q[q.length-1]);}return p;}
    function sum(){let p=prod();while(tokens[at]==="+"){at++;p=addPoly(p,prod());}return p;}
    const p=sum();if(at!==tokens.length)throw Error("Unused scalar tokens");return p;
  }
  function splitMaybe(s,op){try{return X.split(s,op);}catch(e){if(String(e).includes("Missing top-level"))return null;throw e;}}
  function formula(s,vars){
    s=X.strip(s);for(const op of["∨","∧"]){const p=splitMaybe(s,op);if(p)return{op,left:formula(p[0],vars),right:formula(p[1],vars)};}
    let depth=0;for(let i=0;i<s.length;i++){if(s[i]==="(")depth++;else if(s[i]===")")depth--;else if(depth===0&&["=","≤","<"].includes(s[i]))return{op:s[i],left:arith(s.slice(0,i),vars),right:arith(s.slice(i+1),vars),text:s};}
    throw Error("Unknown scalar proposition "+s);
  }
  function dnfJoin(a,b){const o=[];for(const x of a)for(const y of b)o.push([...x,...y]);return o;}
  function asDNF(p,truth){
    if(p.op==="∧"||p.op==="∨"){const and=truth?p.op==="∧":p.op==="∨";const a=asDNF(p.left,truth),b=asDNF(p.right,truth);return and?dnfJoin(a,b):[...a,...b];}
    const d=subPoly(p.right,p.left),one=constantPoly(p.left.slice(0,-1),-1);
    if(p.op==="=")return truth?[[d,scalePoly(d,-1n)]]:[[addPoly(d,one)],[addPoly(scalePoly(d,-1n),one)]];
    if(p.op==="≤")return truth?[[d]]:[[addPoly(scalePoly(d,-1n),one)]];
    if(p.op==="<")return truth?[[addPoly(d,one)]]:[[scalePoly(d,-1n)]];
    throw Error("Unknown relation");
  }
  function showPoly(p,vars){return{coefficients:Object.fromEntries(vars.map((v,i)=>[v,p[i].toString()]).filter(([,c])=>c!=="0")),constant:p[p.length-1].toString(),relation:">=0"};}
  function roundPoly(p){let g=0n;for(const c of p.slice(0,-1))g=gcdInt(g,c);return g>1n?[...p.slice(0,-1).map(c=>c/g),floorDiv(p[p.length-1],g)]:p;}
  function canonicalPolys(list){
    const m=new Map();
    for(const raw of list){
      const p=roundPoly(raw),allzero=p.slice(0,-1).every(c=>c===0n);
      if(allzero&&p[p.length-1]>=0n)continue;
      const key=p.slice(0,-1).join(","),old=m.get(key);
      if(!old||p[p.length-1]<old[old.length-1])m.set(key,p);
    }
    return [...m.entries()].sort((a,b)=>(a[0]<b[0]?-1:a[0]>b[0]?1:0)).map(x=>x[1]);
  }
  function proveInfeasible(raw,vars){
    let ps=canonicalPolys(raw),active=vars.map((_,i)=>i);const steps=[];
    for(;;){
      const contradiction=ps.find(p=>p.slice(0,-1).every(v=>v===0n)&&p[p.length-1]<0n);
      if(contradiction)return{proved:true,contradiction:showPoly(contradiction,vars),steps};
      if(active.length===0)return{proved:false,residual:ps.map(p=>showPoly(p,vars)),steps};
      const choices=active.map(i=>{
        const unary=ps.filter(p=>p.slice(0,-1).every((v,j)=>j===i||v===0n));
        const lows=unary.filter(p=>p[i]>0n).map(p=>-floorDiv(p[p.length-1],p[i]));
        const highs=unary.filter(p=>p[i]<0n).map(p=>floorDiv(p[p.length-1],-p[i]));
        const low=lows.length?lows.reduce((a,b)=>a>b?a:b):null,high=highs.length?highs.reduce((a,b)=>a<b?a:b):null;
        return{i,positive:ps.filter(p=>p[i]>0n).length,negative:ps.filter(p=>p[i]<0n).length,constant:low!==null&&high!==null&&low>=high};
      }).sort((a,b)=>Number(b.constant)-Number(a.constant)||a.i-b.i);
      const c=choices[0],pos=ps.filter(p=>p[c.i]>0n),neg=ps.filter(p=>p[c.i]<0n),zero=ps.filter(p=>p[c.i]===0n),next=zero.slice();
      for(const a of pos)for(const b of neg)next.push(addPoly(scalePoly(a,-b[c.i]),scalePoly(b,a[c.i])));
      const before=ps.length;ps=canonicalPolys(next);active=active.filter(i=>i!==c.i);
      steps.push({variable:vars[c.i],input_count:before,positive_count:pos.length,negative_count:neg.length,nonnegative_combinations:pos.length*neg.length,rounded_remaining:ps.map(p=>showPoly(p,vars))});
      if(ps.length>4000)throw Error("Independent elimination size limit");
    }
  }

  
  function abs(s){return norm(s);}
  function prove(id,positive,target,bits=[]){
    const es=[...positive,target].map(abs),vars=[...new Set(es.flatMap(s=>s.match(/[A-Za-z_][A-Za-z0-9_]*/g)||[]))].sort();
    let clauses=[[]];for(const h of positive)clauses=dnfJoin(clauses,asDNF(formula(abs(h),vars),true));clauses=dnfJoin(clauses,asDNF(formula(abs(target),vars),false));
    const actualBits=bits.map(abs);for(const b of actualBits)ck("math."+id+".binary_bound_"+b,positive.some(h=>abs(h)===b+"≤1"),{variable:b});
    let cases=[{}];for(const b of actualBits)cases=cases.flatMap(c=>[{...c,[b]:0},{...c,[b]:1}]);
    const naturals=vars.map((_,i)=>{const p=constantPoly(vars,0);p[i]=1n;return p;}),runs=[];
    for(const choice of cases)for(let ci=0;ci<clauses.length;ci++){
      const raw=[...naturals,...clauses[ci]].map(p=>{const r=p.slice();for(const[v,val]of Object.entries(choice)){const j=vars.indexOf(v);r[r.length-1]+=r[j]*BigInt(val);r[j]=0n;}return r;}),proof=proveInfeasible(raw,vars);
      ck("math."+id+"."+runs.length,proof.proved,{binary_case:choice,counterexample_clause:ci,contradiction:proof.contradiction,steps:proof.steps.length});
      runs.push({binary_case:choice,counterexample_clause:ci,initial:canonicalPolys(raw).map(p=>showPoly(p,vars)),...proof});
    }
    mathChecks.push({id,positive,target,complete_binary_partition:actualBits,variables:vars,runs});return target;
  }

  const bl="B14=1+CB15",fv="F14=2*B14+BB15",fb="F14=4 ∨ F14=5",cbb="CB15≤1",bbb="BB15≤1";
  prove("B14_two",[bl,fv,fb,cbb,bbb],"B14=2");
  prove("C_back15_one",[bl,"B14=2"],"CB15=1");
  prove("current_F14",[fv,"B14=2"],"F14=4+BB15");
  prove("K11_branch_elimination",["F13=12","F13=2 ∨ F13=3"],"0=1");
  prove("F12_group14_elimination",["F12=15","F12=14"],"0=1");
  prove("F13_first15_row_elimination",["F13=12","F13=2+BB14","BB14≤1"],"0=1");
  prove("F13_second15_row_elimination",["F13=12","F13=11"],"0=1");
  prove("M13_offset_base",["M13+5=K13+9*BM13","K13=7","LM14=BM13"],"M13=2+9*LM14 ∧ BM13=LM14");
  prove("older_room_from_parent",["16≤N"],"15<N ∧ 14<N ∧ 0<14");
  prove("future_room_same_U",["16≤N","U=N+1"],"15<U ∧ 15<U+3 ∧ 9≤U");
  prove("derived_strict_room_numeric",["14+2<N"],"16<N");
  prove("time_from_reused_width_bound",["16≤N","L=N+4","2*L≤t+7"],"8≤t");
  prove("F6_room_from_same_stop",["7≤matchedStop"],"6<matchedStop");
  prove("same_branch_A_E_D_values",["F14=5","A14=F14+3","E14=F14+12","D14=F14+8"],"A14=8 ∧ E14=17 ∧ D14=13");
  prove("old_D12_mode_elimination",["D14=13","D14=12"],"0=1");
  prove("same_D15_contradiction",["12≤D15","D15≤11"],"0=1");
  prove("only_F14_four_left",["F14=4 ∨ F14=5","F14<5 ∨ 5<F14"],"F14=4");
  const typedFacts=[
    ["hB14Two","columnSum b B 14=2"],["hCB15","backCarry (columnSum c C) (N+1) 15=1"],
    ["hCurrent","columnSum f U 14=4+backCarry (columnSum b B) (N+1) 15"],
    ["hPreviousM","columnSum m N 13=2+9*carry (columnSum m N) 14"],
    ["hBackPreviousM","backCarry (columnSum m N) N 13=carry (columnSum m N) 14"],
    ["hA14Eight","aa 14=8"],["hE14Seventeen","ee 14=17"],["hD14Thirteen","dd 14=13"],
    ["hFour","columnSum f U 14=4"]
  ];
  for(const[n,t]of typedFacts){const m=new RegExp("\\bhave "+n+"\\s*:\\s*([\\s\\S]*?)\\s*:=\\s*by\\b").exec(cb);ck("proof.typed."+n+".exists",!!m);same("proof.typed."+n+".type",m[1],t);}
  const olderFieldsNew=seq(oldSig.result,13),fiveNew=implications(olderFieldsNew[11],1);
  same("supplier28.F15_projection",X.project(fiveNew.result,[2,2,1]),"f (i+1)=9");
  same("supplier20.D15_lower_projection",X.project(growSig.result,[2,2,2,1]),"12≤d (i+1)");
  same("supplier18.D15_upper_projection",X.project(ngSig.result,[1]),"d i≤11");
  same("supplier28.strict_room",olderFieldsNew[0],"i+2<N");
  findings.push(
    {id:"scope",text:"Only the new406c full24 actual composition and its exact fully expanded audit are reviewed. Current generic66 and frame7 receipts are reused without replay."},
    {id:"domain",text:"All24 original explicit callers and their types are literal. No future guard, width or selected-frame premise was added to the public domain."},
    {id:"parent",text:"The entire source return type and expanded imported audit invert exactly to fefaa/6e169 after removing the single new palindrome-side conjunct."},
    {id:"witnesses",text:"The SAME j/k/m/w and J/K/N/Q witnesses are returned, with every canonical row/width equation preserved."},
    {id:"stop",text:"The SAME matchedStop and all seven pre-palindrome fields, including the rich exit and midpoint data, are retained literally."},
    {id:"guards",text:"The new implication stays under existing r6/D5=14/Hthird/M1=11/Wgroup/F5=6/Palindrome, then F7=17/F9=0/F11=9/F12=15/F13=12."},
    {id:"projection",text:"All long parent projection paths and branch-specific row selections are checked against the complete literal parent type; F13=12 selects the correct K13=7 row."},
    {id:"canonical",text:"Five canonical adjacent maps and width transports are an exact parent proof block; M grows and K/J/C/B do not grow at the SAME supplied widths."},
    {id:"phase",text:"M13+5=K13+9*backM13 and K13=7 give the actual base2 matched-offset inlet; full14 supplies M14 phase7 without an external carry assumption."},
    {id:"width",text:"Parent16≤N supplies the full28 input room at14. Its output derives16<N internally; the stronger room is retained in the actual result."},
    {id:"future_rows",text:"All ff/aa/ee/dd/uu/rr/qq/ss/vv aliases match the saved parent let-chain and the independently reviewed full7 frame exactly."},
    {id:"five_lower",text:"Assuming F14=5, older28 forces F15=9. Growing20 then yields12≤the SAME D15 from A14=8/E14=17 and actual carry ports."},
    {id:"five_upper",text:"The parent D14=13 return mode supplies D/U/R reflected15 bits1/0/0 and lowD/U15 bits1/0. NG18 yields the SAME D15≤11."},
    {id:"no_guard15",text:"The contradiction uses two exact linear suppliers and the existing column14 return frame; no column15 double guard is introduced or consumed."},
    {id:"four_retained",text:"The F14=4 branch remains, together with the whole older28 result, including both following alternatives."},
    {id:"audit",text:"The universal imported example retains every expanded parent field and explicitly introduces/applies all24 arguments to the fully qualified current theorem."},
    {id:"dependency_qualification",text:I.dependency_qualification.meaning,parent_source:I.dependency_qualification.parent.source,parent_author_reproduction:I.dependency_qualification.parent.author_reproduction,parent_pair_author_reproduction:I.dependency_qualification.preceding_pair.author_reproduction},
    {id:"status",text:"PASS_SOURCE_ONLY_UNCOMPILED for this exact delta. No native compilation, kernel replay, provider acquisition, admission or full transitive parent review is claimed."}
  );
  return{schema:"p196-independent-nine-arm-actual24-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",scope:"EXACT_NEW_DELTA_ONLY_WITH_PARENT_COVERAGE_QUALIFICATION",
    check_count:checks.length,finding_count:findings.length,counts:{public_endpoints:1,explicit_arguments:24,complete_calls:apps.length,exact_parent_projections:projections.length,universal_implications:mathChecks.length,counterexample_clauses:mathChecks.reduce((n,x)=>n+x.runs.length,0)},
    selected:{source:U.pin(src),audit:U.pin(au),parentSource:U.pin(old),parentAudit:U.pin(oldAu)},checks,applications:apps,parent_projections:projections,mathematical_certificates:mathChecks,findings,reused_scopes:I.reuse,dependency_qualification:I.dependency_qualification,reviewer_history:I.reviewer_history,execution:I.execution};
}
