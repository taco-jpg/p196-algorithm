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
const build=function(input){
function need(v,n){if(!v)throw Error(n);}
const B=input.bodies,T=input.templates,pins=input.pins;
for(const[n,v]of Object.entries(B))need(U.pin(v).git_blob===pins[n],"Input pin "+n);
function body(src,n){const found=new RegExp("^private theorem "+n+"\\b","m").exec(src),a=found?found.index:-1;need(a>=0,"Helper "+n);const tail=src.slice(a+1),m=/\n(?:private )?theorem /.exec(tail),end=m?a+1+m.index+1:src.indexOf("\n#print axioms",a);return src.slice(a,end).trim()+"\n\n";}
const copies=input.copies.map(n=>({name:n,body:body(B.common,n),origin:U.pin(B.common)}));
const options="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory DecimalZeroGap\nopen P196.Direct196Nongrowth\n";
const gm=input.generic_module,ge=input.generic_endpoint,cm=input.consumer_module,ce=input.consumer_endpoint;
let proof=T.proofStart;
const chain=[["k","K","j","J","hKJ","ng_nine_one_low_zero_back"],["j","J","c","C","hJC","ng_nine_zero_low"],["c","C","b","B","hCB","ng_nine_one_low_zero_back"],["b","B","f","F","hBF","ng_nine_zero_low"]];
for(const[q,Q,n,N,map,helper]of chain)proof+="  have h"+Q+" := "+helper+" "+q+" (N+1) 6 h"+q+" h6 h"+Q+"Zero h"+Q+"6 h"+Q+"Low6 h"+Q+"Back6\n  simp only [Nat.reduceAdd] at h"+Q+"\n  have h"+N+"6 : "+n+" 6=9 := ("+map+" 6 h6).symm.trans h"+Q+".1\n";
for(const[q,Q]of [["k","K"],["j","J"],["c","C"]]){
proof+="  have h"+Q+"L := low_bounds "+q+" 7\n  have h"+Q+"B := back_bounds "+q+" (N+1) 7 h"+q+" h7\n  simp only [Nat.reduceAdd] at h"+Q+"L h"+Q+"B\n  rw [h"+Q+".2.1] at h"+Q+"L\n  rw [h"+Q+".2.2] at h"+Q+"B\n  have h"+Q+"Bit := back_bit "+q+" (N+1) 8 h"+q+"\n";
}
proof+="  have hBB := back_bounds b (N+1) 7 hb h7\n  simp only [Nat.reduceAdd] at hBB\n  rw [hB.2.2] at hBB\n  have hBBit := back_bit b (N+1) 8 hb\n";
for(const[q,Q,n,N,map]of chain.slice(0,3))proof+="  have h"+Q+"E := ng_relation "+q+" (N+1) 7 h"+q+" h7 h"+Q+"Zero\n  simp only [Nat.reduceAdd] at h"+Q+"E\n  rw ["+map+" 7 h7,h"+Q+".2.1,h"+Q+".2.2] at h"+Q+"E\n";
proof+=T.proofWindow;
for(const[q,Q,n,N,map,helper]of chain)proof+="    have hR"+Q+" := "+helper+" "+q+" (N+1) 7 h"+q+" h7 h"+Q+"Zero "+(Q==="K"?"hNine":"h"+Q+"7")+" h"+Q+".2.1 h"+Q+".2.2\n    simp only [Nat.reduceAdd] at hR"+Q+"\n    have h"+N+"7 : "+n+" 7=9 := ("+map+" 7 h7).symm.trans hR"+Q+".1\n";
proof+="    exact ⟨hMForm,hJ7,hC7,hB7,hF7,\n      hRK.2.1,hRJ.2.1,hRC.2.1,hRB.2.1,\n      hRK.2.2,hRJ.2.2,hRC.2.2,hRB.2.2⟩\n";
proof=proof.replace("  have hCB := back_bounds","  have hCBackBounds := back_bounds").replace("at hCL hCB\n","at hCL hCBackBounds\n").replace("at hCB\n","at hCBackBounds\n");
const generic="import P196.Direct196Nongrowth.OlderThirdZeroDepartureNineBlock\n\n/-!\nSOURCE_ONLY_UNCOMPILED.\nUniform seventh-column consequences of the exact M6=3/12 physical carry frame.\nThe whole K/J/C/B6=9 lower/reflected frame is returned. Both g values remain.\nNo F/A/E scalar premise, width census, or infinite recurrence is added.\n-/\n"+options+"\nnamespace "+gm+"\n\n"+copies.map(x=>x.body).join("")+T.newHelpers+"theorem "+ge+"\n"+T.genericBinders+" :\n"+T.genericResult+" := by\n"+proof+"\n#print axioms "+ge+"\nend "+gm+"\n";
const gs=X.signature(generic,ge);need(U.args(gs.header,ge).length===35,"Generic35 arity");
const auditHead=module=>"import "+module+"\n\n"+options+"\n";
const ga=auditHead(gm)+"example"+gs.binders+":\n"+gs.result+" := by\n  exact "+gm+"."+ge+" "+U.args(gs.header,ge).join(" ")+"\n\n#print axioms "+gm+"."+ge+"\n";

const oldName="residual_third_f6_three_twelve",ps=X.signature(B.root66,oldName),pa=X.signature(B.root66audit,"example",true);
const newResult=X.subst(gs.result,{N:"Q"});
const args=["m","k","j","c","b","f","Q","1","hm","hk","hj","hc","hb","(by omega)","hMGrow","hKZero","hJZero","hCZero","hBZero","hMK","hKJ","hJC","hCB","hBF","hM5Form","hMLow6","hKLow6","hJLow6","hCLow6","hBLow6","hKBack6","hJBack6","hCBack6","hBBack6","hOld.2"];
need(args.length===35,"Exact35 supplier arguments");
const consumer="import P196.Direct196Nongrowth.ResidualThirdForwardZeroExclusion\nimport "+gm+"\n\n/-!\nSOURCE_ONLY_UNCOMPILED.\nThe entire original66 physical caller and whole result are retained.\nOnly conclusion-side column7 consequences are appended on the SAME witnesses.\nThe parent66 and common30 supplier remain source-only until separate native admission.\n-/\n"+options+"open P196.Direct196Nongrowth.ResidualThirdZeroNineFrontier\n\nnamespace "+cm+"\n\ntheorem "+ce+ps.binders+":\n    ("+ps.result+") ∧\n    ("+newResult+") := by\n  have hOld := ResidualThirdForwardZeroExclusion."+oldName+"\n    "+U.args(ps.header,oldName).join(" ")+"\n  have hM5Form : m 5=6+9*1 := by omega\n  have hMLow6 : carry m 6=1 := by\n    have heq := column_equation m 5\n    have hout := output_bounded m 5\n    have hbit := carry_bounded m Q hm.2.2.1 5 (by omega)\n    simp only [Nat.reduceAdd] at heq\n    rw [hm5] at heq\n    omega\n  have hStep := ResidualThirdThreeTwelveColumnSeven."+ge+"\n    "+args.join(" ")+"\n  exact ⟨hOld,hStep⟩\n\n#print axioms "+ce+"\nend "+cm+"\n";
const cs=X.signature(consumer,ce);need(U.args(cs.header,ce).length===66,"Consumer66 arity");need(cs.binders===ps.binders,"Whole66 caller literal");
const ca=auditHead(cm)+"open P196.Direct196Nongrowth.ResidualThirdZeroNineFrontier\n\nexample"+pa.binders+":\n    ("+pa.result+") ∧\n    ("+newResult+") := by\n  exact "+cm+"."+ce+" "+U.args(cs.header,ce).join(" ")+"\n\n#print axioms "+cm+"."+ce+"\n";
const outputs={"ResidualThirdThreeTwelveColumnSeven.lean.txt":generic,"GenericImportedAudit.lean.txt":ga,"ResidualThirdThreeTwelveContinuation.lean.txt":consumer,"ContinuationImportedAudit.lean.txt":ca};
const endpoint={schema:"p196-group3-m3-m12-column7-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",endpoints:[{module:gm,name:ge,arity:35,domain:gs.binders,conclusion:gs.result,source:U.pin(generic),audit:U.pin(ga)},{module:cm,name:ce,arity:66,domain:cs.binders,conclusion:cs.result,complete_expanded_audit:X.signature(ca,"example",true).header,source:U.pin(consumer),audit:U.pin(ca)}],additional_actual24_wrapper:false};
outputs["ENDPOINTS.json"]=JSON.stringify(endpoint,null,2)+"\n";
outputs["COPIED_HELPERS.json"]=JSON.stringify({schema:"p196-literal-helper-custody-v1",origin:U.pin(B.common),copies:copies.map(c=>({name:c.name,body:c.body,pin:U.pin(c.body)})),independent_parent_review:U.pin(B.common_review),new_analytic_helpers:["ng_nine_one_low_zero_back","three_twelve_next_window"],no_new_scalar_census:true},null,2)+"\n";
outputs["PARENT_INVERSE.json"]=JSON.stringify({schema:"p196-whole66-parent-type-retention-v1",source_parent:U.pin(B.root66),audit_parent:U.pin(B.root66audit),parent_review:U.pin(B.root66review),same_domain:cs.binders,source_first_conjunct:ps.result,literal_audit_first_conjunct:pa.result,added_generic_result:newResult,supplier_arguments:args,source_only:true},null,2)+"\n";
outputs["PROOF.md"]=input.proof_text;
return{schema:"p196-group3-m3-m12-column7-build-v1",outputs,pins:Object.fromEntries(Object.entries(outputs).map(([n,v])=>[n,U.pin(v)])),arity:[35,66],copies:copies.length};
};
return build(input);
