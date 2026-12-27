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

return function buildZeroNineFrontier(i){
 const gName="residual_third_zero_nine_frontier",gMod="P196.Direct196Nongrowth.ResidualThirdZeroNineFrontier";
 const aName="actual196_older_third_zero_nine_frontier",aMod="P196.Direct196Nongrowth.ActualElevenOlderThirdZeroNineFrontier";
 const oldG=X.signature(i.generic_parent,"residual_third_column_seven"),oldA=X.signature(i.actual_parent,"actual196_older_third_column_seven");
 const oldGA=X.signature(i.generic_parent_audit,"",true),oldAA=X.signature(i.actual_parent_audit,"",true);
 const gd=U.declarations(i.generic_parent),ad=U.declarations(i.actual_parent),defs=U.declarations(i.definitions);
 const count=(s,t)=>s.split(t).length-1,replace=(s,a,b)=>{if(count(s,a)!==1)throw Error("Unique replacement failed: "+a.slice(0,80));return s.replace(a,b);};
 const gBinders=oldG.binders;
 const tail="(m 6 = 0 → m 8 ≤ 4 ∧\n      ∃ n : Nat, 8+2*n < P ∧ ExitRows x w v s m P Q (8+2*n) ∧\n        ∀ k : Nat, k < n → NinePair x w v s m P Q (8+2*k))";
 const gResult="("+oldG.result+") ∧\n    "+tail;
 function nineStep(index,a){return "("+X.subst(defs.NineStep.body.trim(),{i:index,a})+")";}
 const exitAt="("+X.subst(defs.ExitRows.body.trim(),{i:"(8+2*n)"})+")";
 const pairAt="("+nineStep("(8+2*k)","2")+" ∧\n"+nineStep("((8+2*k)+1)","7")+")";
 let gAuditResult=replace(gResult,"ExitRows x w v s m P Q (8+2*n)",exitAt);
 gAuditResult=replace(gAuditResult,"NinePair x w v s m P Q (8+2*k)",pairAt);
 const gOpen="open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization CarryHistory\nopen DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate\nopen P196.Direct196Nongrowth\n";
 const opts="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n";
 const copies=["ng_emission","low_bounds","back_bounds","ng_relation"].map(n=>gd[n].text).join("\n");
 const gSource="import P196.Direct196Nongrowth.ResidualThirdColumnSeven\n\n/-!\nSOURCE_ONLY_UNCOMPILED. The retained M6=0 case yields an alternating\nnine corridor with three possible exit frames. Finite actual width forces\nan exit before the SAME X boundary; this is not a contradiction or a whole\nbranch exclusion. No new inverse graph, forward M-to-K-to-J port, or\nexternal carry assumption is used.\n-/\nnamespace "+gMod+"\n"+gOpen+opts+"\n"+i.definitions+"\n"+copies+"\n"+i.new_helpers+"\n"+i.phase_seven+"\n"+i.phase_two+"\n"+i.finite+"\ntheorem "+gName+gBinders+":\n    "+gResult+" := by\n"+i.public_proof+"\n#print axioms "+gName+"\nend "+gMod+"\n";
 const gArgs=U.args(X.signature(gSource,gName).header,gName);
 const gAudit="import "+gMod+"\n\n"+gOpen+"open "+gMod+"\nset_option autoImplicit false\nset_option maxRecDepth 100000\n\n#check @"+gMod+"."+gName+"\n#print "+gMod+"."+gName+"\n#print axioms "+gMod+"."+gName+"\n\nexample"+gBinders+":\n    "+gAuditResult+" :=\n  "+gMod+"."+gName+" "+gArgs.join(" ")+"\n";
 const actualMap={x:"(columnSum x T)",w:"(columnSum w Q)",v:"(columnSum v R)",s:"(columnSum s P)",m:"(columnSum m N)",P:"T",Q:"Q",n:"zeroCount",k:"zeroPair"};
 const oldLeaf=X.subst(oldG.result,actualMap),oldAuditLeaf=X.subst(oldGA.result,actualMap);
 const newLeaf=X.subst(gResult,actualMap).replace(/\bExitRows\b/g,"ResidualThirdZeroNineFrontier.ExitRows").replace(/\bNinePair\b/g,"ResidualThirdZeroNineFrontier.NinePair");
 const newAuditLeaf=X.subst(gAuditResult,actualMap);
 const extra=replace(X.project(oldA.result,[2]),oldLeaf,"("+newLeaf+")");
 const extraAudit=replace(X.project(oldAA.result,[2]),oldAuditLeaf,"("+newAuditLeaf+")");
 const actualResult="("+oldA.result+") ∧\n    ("+extra+")";
 const actualAuditResult="("+oldAA.result+") ∧\n    ("+extraAudit+")";
 let aProof=ad.actual196_older_third_column_seven.body;
 aProof=replace(aProof,"ActualElevenOlderThirdSeventhExclusion.actual196_older_third_seventh_exclusion","ActualElevenOlderThirdColumnSeven.actual196_older_third_column_seven");
 aProof=replace(aProof,"hPairs, hXGrow, hQT, hClocks, hNT, hLT, hForbidden, hSurvives⟩ := hExtra hM11","hPairs, hXGrow, hQT, hClocks, hNT, hLT, hForbidden, hSurvives, _hColumnSeven⟩ := hExtra hM11");
 aProof=replace(aProof,"exact ResidualThirdColumnSeven.residual_third_column_seven","exact ResidualThirdZeroNineFrontier.residual_third_zero_nine_frontier");
 const prefixEnd=i.actual_parent.indexOf("private theorem");
 if(prefixEnd<0)throw Error("Actual private helper header");
 let aPrefix=i.actual_parent.slice(0,prefixEnd);
 const nsPos=aPrefix.indexOf("namespace ");
 aPrefix="import P196.Direct196Nongrowth.ActualElevenOlderThirdColumnSeven\nimport "+gMod+"\n\n/-! SOURCE_ONLY_UNCOMPILED. Retain the complete actual24 parent and SAME X/W/V/S/M witnesses; append a conditional finite nine frontier without new caller premises. -/\n"+aPrefix.slice(nsPos);
 aPrefix=aPrefix.replace("namespace P196.Direct196Nongrowth.ActualElevenOlderThirdColumnSeven","namespace "+aMod);
 const aCopies=["fourth_quadruple","fourth_x_last"].map(n=>ad[n].text).join("\n");
 const aSource=aPrefix+aCopies+"\ntheorem "+aName+oldA.binders+":\n    "+actualResult+" :="+aProof.trimEnd()+"\n\n#print axioms "+aName+"\nend "+aMod+"\n";
 const aArgs=U.args(X.signature(aSource,aName).header,aName);
 const oldAuditPrefix=i.actual_parent_audit.slice(0,i.actual_parent_audit.indexOf("#check @"));
 const aAuditPrefix=oldAuditPrefix.replaceAll("P196.Direct196Nongrowth.ActualElevenOlderThirdColumnSeven",aMod);
 const aAudit=aAuditPrefix+"#check @"+aMod+"."+aName+"\n#print "+aMod+"."+aName+"\n#print axioms "+aMod+"."+aName+"\n\nexample"+oldA.binders+":\n    "+actualAuditResult+" :=\n  "+aMod+"."+aName+" "+aArgs.join(" ")+"\n";
 return{generic_source:gSource,generic_audit:gAudit,actual_source:aSource,actual_audit:aAudit,metadata:JSON.stringify({schema:"p196-zero-nine-frontier-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",modules:[{module:gMod,endpoint:gName,arguments:gArgs,source:U.pin(gSource),audit:U.pin(gAudit),complete_public_header:X.signature(gSource,gName).header,complete_literal_audit:X.signature(gAudit,"",true).header},{module:aMod,endpoint:aName,arguments:aArgs,source:U.pin(aSource),audit:U.pin(aAudit),complete_public_header:X.signature(aSource,aName).header,complete_literal_audit:X.signature(aAudit,"",true).header}],generic_room:"Original7<P retained; under M6=0,8<P follows from the actual W reflected carry at8 and carryW1=0.",actual_parent_unchanged:U.pin(i.actual_parent),actual_domain_unchanged:true,new_native:0},null,2)+"\n"};
};