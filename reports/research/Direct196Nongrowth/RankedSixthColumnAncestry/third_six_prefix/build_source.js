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


return function build(input){
 const code=w=>w.reduce((a,d)=>19*a+d,1), key=w=>w.join(",");
 const rows=input.rank_nodes.slice().sort((a,b)=>code(a.word)-code(b.word));
 const ids=new Map(rows.map((x,i)=>[key(x.word),i]));
 function tree(a,indent="  "){if(!a.length)return"RankTree.empty";const m=Math.floor(a.length/2),r=a[m];return"(RankTree.node "+code(r.word)+" "+JSON.stringify(r.word)+" "+r.rank+"\n"+indent+tree(a.slice(0,m),indent+"  ")+"\n"+indent+tree(a.slice(m+1),indent+"  ")+")";}
 function proof(a){if(!a.length)return"True.intro";const m=Math.floor(a.length/2),r=a[m];return"⟨"+proof(a.slice(0,m))+", checked_node_"+ids.get(key(r.word))+", "+proof(a.slice(m+1))+"⟩";}
 const pairLiteral="["+input.joint_pairs.map(([m,s])=>"("+JSON.stringify(m)+","+JSON.stringify(s)+")").join(",")+"]";
 const oldTime=U.decl(input.accepted_api_sources["P196.Direct196Nongrowth.EarlierFiveAncestryCuts"].text,"numeric_time_le_rank");
 let time=oldTime.replace("theorem numeric_time_le_rank","private theorem numeric_six_time_le_rank").replaceAll("shortWidthConflict","sixWidthConflict").replace(/\b5\b/g,"6");
 time=U.one(time,"nextColumns q W 3, nextColumns q W 4] =","nextColumns q W 3, nextColumns q W 4, nextColumns q W 5] =","six output prefix");
 time=U.one(time,"columnSum d L 3, columnSum d L 4]","columnSum d L 3, columnSum d L 4, columnSum d L 5]","six target prefix");
 time=U.one(time,"hagree 3 (by omega), hagree 4 (by omega)]","hagree 3 (by omega), hagree 4 (by omega), hagree 5 (by omega)]","six projection");
 const nodeProofs=rows.map((r,i)=>`private theorem checked_node_${i} :
    checkRow rankTree SevenColumn.prefixPredecessors ${JSON.stringify(r.word)} ${r.rank} = true := by
  decide
`).join("\n");
 const gm=input.generic.module,ge=input.generic.endpoint;
 const gs=`import P196.Direct196Nongrowth.EarlierFiveAncestryCuts

/-!
SOURCE_ONLY_UNCOMPILED.
A complete six-prefix predecessor certificate. Every checked row uses the
entire accepted executable inverse, including growth and silent-nine cases.
The width transport uses actual canonical rows and excludes width6 by symmetry.
No full-word realization or global orbit classification is asserted.
-/
namespace ${gm}
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def rankTree : RankTree :=
  ${tree(rows)}

def cutRoots : List Word := ${JSON.stringify(input.cut_roots)}

private def sixWidthConflict (w : Word) : Bool := decide
  (w[0]! ≠ w[5]! ∨ w[1]! ≠ w[4]! ∨ w[2]! ≠ w[3]!)

${nodeProofs}
private theorem checked_rows :
    CheckedRows rankTree SevenColumn.prefixPredecessors := by
  unfold CheckedRows rankTree
  exact ${proof(rows)}

private theorem checked_widths :
    rankTree.All (fun w _r => w.length = 6 ∧ sixWidthConflict w = true) := by
  decide

private theorem checked_initials :
    cutRoots.all (checkInitial rankTree 6) = true := by
  decide

${input.generic.width_proof}
${time}
theorem ${ge}
    (n t : Nat) (hn : 0 < n) (ht : 7 ≤ t)
    (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L) :
    wordPrefix (columnSum d L) 6 ∉ cutRoots := by
  intro hBad
  have hInitial := (List.all_eq_true.mp checked_initials)
    (wordPrefix (columnSum d L) 6) hBad
  obtain ⟨r, hRank, hBound⟩ := checkInitial_sound hInitial
  have hTime := numeric_six_time_le_rank
    rankTree checked_rows checked_widths n hn t d L r hd hL hRank
  omega

#print axioms ${ge}
end ${gm}
`;
 const gsig=U.signature(gs,ge);
 const ga="import "+gm+"\n\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\nopen DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate\n\nexample"+gsig.binderText+":\n    wordPrefix (columnSum d L) 6 ∉ "+JSON.stringify(input.cut_roots)+" :=\n  "+gm+"."+ge+" "+gsig.names.join(" ")+"\n\n#print axioms "+gm+"."+ge+"\n";
 function append(extra,pairName){
  const marker="          ∃ (s : Nat → Nat) (P : Nat),\n";
  const i=extra.indexOf(marker);if(U.count(extra,marker)!==1||!extra.endsWith(")"))throw Error("S record marker");
  const old=extra.slice(i+marker.length,-1);U.balanced(old);
  const fresh=extra.slice(0,i)+marker+"            ("+old.trim()+") ∧\n"+
  "            (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6) ∈ "+pairName+" ∧\n            "+input.actual.clock_conclusion+")";
  U.balanced(fresh);return{old,fresh};
 }
 const sx=append(input.parent_extra,"sixPairs"),ax=append(input.parent_audit_extra,pairLiteral);
 const ps=U.signature(input.parent_source,"actual196_older_third_earlier_history");
 const tmp=input.parent_audit.replace(/^example\b/m,"theorem inherited_audit");
 const pas=U.signature(tmp.slice(0,tmp.lastIndexOf(":="))+" := by\n skip\n","inherited_audit");
 const helpers=`def sixPairs : List (Word × Word) := ${pairLiteral}

private theorem remaining_pairs :
    OldestFiveIncomingFork.forkSources.all (fun w =>
      ([6,15] : List Nat).all (fun x =>
        (SevenColumn.prefixPredecessors (w ++ [x])).all (fun s => decide
          ((w ++ [x]) ∉ OlderThirdSixPrefixHistoryCuts.cutRoots →
            s ∉ OlderThirdSixPrefixHistoryCuts.cutRoots →
            (w ++ [x], s) ∈ sixPairs)))) = true := by
  decide

private theorem checked_pair_clocks :
    sixPairs.all (fun p => decide
      ((p.1[1]! = 2 ∧ p.1[5]! = 15 ∧ p.2[0]! = 9 ∧
        (p.2[5]! = 9 ∨ p.2[5]! = 18)) ∨
       (p.1[1]! = 11 ∧ p.2[0]! = 5))) = true := by
  decide

`;
 const src=input.actual.preamble+helpers+"theorem "+input.actual.endpoint+ps.binderText+":\n    ("+ps.returnType+") ∧\n"+sx.fresh+" := by\n"+input.actual.proof+"\n#print axioms "+input.actual.endpoint+"\nend "+input.actual.module+"\n";
 const sig=U.signature(src,input.actual.endpoint);
 const audit="import "+input.actual.module+"\n\nopen DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization CarryHistory\nopen DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate\nopen P196.Direct196Nongrowth\n\nexample"+sig.binderText+":\n    ("+pas.returnType+") ∧\n"+ax.fresh+" :=\n  "+input.actual.module+"."+input.actual.endpoint+" "+sig.names.join(" ")+"\n\n#print axioms "+input.actual.module+"."+input.actual.endpoint+"\n";
 const outputs={genericSource:gs,genericAudit:ga,actualSource:src,actualAudit:audit};
 for(const[k,v]of Object.entries(outputs))U.exactPin(v,input.expected[k],k);
 function metadata(kind,source,audit,s){
  const cfg=input[kind];
  return{schema:"p196-full-public-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:cfg.module,source_path:kind+"/"+cfg.module.split(".").at(-1)+".lean.txt",audit_path:kind+"/ImportedAudit.lean.txt",source:H.textPin(source),audit:H.textPin(audit),full_endpoint_count:1,public_argument_counts:[s.names.length],literal_imports:[...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),endpoints:[{name:cfg.endpoint,fully_qualified_name:cfg.module+"."+cfg.endpoint,argument_count:s.names.length,argument_names:s.names,complete_public_header:s.header,source_type:s.source_type,definition_expanded_imported_example:audit.slice(audit.indexOf("example"),audit.indexOf("\n#print")).trimEnd()+"\n"}],source_authorities:input.authorities,scope:input.scope};
 }
 const gmd=metadata("generic",gs,ga,gsig),amd=metadata("actual",src,audit,sig);
 return{...outputs,genericMetadata:gmd,actualMetadata:amd,genericMetadataRaw:U.json(gmd),actualMetadataRaw:U.json(amd),extra:sx.fresh,auditExtra:ax.fresh,retained_S_record:sx.old,retained_S_audit_record:ax.old,timeProof:time};
};
