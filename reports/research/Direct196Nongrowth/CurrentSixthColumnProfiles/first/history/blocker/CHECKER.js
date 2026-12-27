function inspectActualFirstBranchExtraction(input){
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
return {declarations,pin,args};})(),checks=[];
const check=(name,predicate,evidence=null)=>{if(!predicate)throw Error("Blocker reproduction mismatch: "+name);checks.push({name,passed:true,evidence});};
const pin={bytes:546630,sha256:"69eee5e397089e80cc31d059aef45bbe8f693a307807140a7f1dcd90b0cc9424",git_blob:"56ffb0b52380819380cb33a227552dfc017adba8"};
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
check("Exact immutable56ff packet",same(U.pin(input.packet_raw),pin),pin);
const P=JSON.parse(input.packet_raw),F=Array.isArray(P.files)?Object.fromEntries(P.files.map(f=>[f.path,f])):P.files;
for(const[path,f]of Object.entries(F))check("Raw member "+path,["bytes","sha256","git_blob"].every(k=>U.pin(f.content)[k]===f[k]),U.pin(f.content));
const I=JSON.parse(F["INPUTS.json"].content),s=F["ActualElevenFirstOlderSixthColumn.lean.txt"].content,a=F["ImportedAudit.lean.txt"].content;
check("Frozen construction source/audit are exact input bodies",I.source===s&&I.audit===a);
const parent=I.context["P196/Direct196Nongrowth/ActualElevenOlderIncomingForks.lean"].text;
check("Exact accepted parent source",U.pin(parent).git_blob==="d067bee0694afb3281454df90e9d1fd12998c798");
const header=U.declarations(parent).actual196_older_incoming_forks.header;
check("Frozen original parent type is complete exact accepted declaration",header===I.construction.original_parent_type.trimEnd());
function strip(x){x=x.trim();while(x.startsWith("(")){let d=0,end=-1;for(let i=0;i<x.length;i++){if(x[i]==="(")d++;if(x[i]===")"&&--d===0){end=i;break;}}if(end!==x.length-1)break;x=x.slice(1,-1).trim();}return x;}
function split(x,op){x=strip(x);const stack=[],end={")":"(","]":"[","}":"{"};for(let i=0;i<x.length;i++){const c=x[i];if(!stack.length&&x.startsWith(op,i))return[x.slice(0,i).trim(),x.slice(i+op.length).trim()];if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==end[c])throw Error("Accepted parent delimiter");}throw Error("No "+op);}
const parentConclusion=I.construction.original_parent_conclusion;
check("Parent conclusion is exact suffix of accepted header",header.endsWith(parentConclusion.trim()));
const existential=split(split(parentConclusion,"∧")[1],"∧")[1];
const afterBinder=split(existential,",")[1],branches=split(afterBinder,"∧")[1];
const expected=strip(split(branches,"∨")[0]),frozen=I.construction.same_first_branch_record;
check("Correct branch is selected below the SAME original existential",expected.startsWith("columnSum f U 1 = 7 ∧ columnSum f U 2 = 4 ∧")&&expected.endsWith("= [1,0,0,1,1,1]")&&!expected.includes("∃"));
check("Frozen antecedent includes extra prefix before the exact correct branch",frozen.endsWith(expected)&&frozen!==expected);
const extra=frozen.slice(0,frozen.length-expected.length);
check("Extraneous prefix is precisely213 bytes",U.pin(extra).bytes===213,extra);
check("Extraneous prefix captures the earlier F-pair disjunction and a new existential",extra.includes("(columnSum f U 1 = 16 ∧ columnSum f U 2 = 13)))")&&extra.includes("13 ≤ L")&&extra.includes("∃ (j : Nat → Nat) (J : Nat),"));
function scan(raw,kind){
const start=kind==="source"?raw.indexOf("theorem actual196_first_older_sixth_refinement"):raw.indexOf("\nexample")+1;
const limit=raw.indexOf(":= by",start),end=limit>=0?limit:raw.lastIndexOf(":="),t=raw.slice(start,end),stack=[],close={")":"(","]":"[","}":"{"};
for(let i=0;i<t.length;i++){const c=t[i];if("([{".includes(c))stack.push({char:c,index:i});else if(")]}".includes(c)){const top=stack.pop();if(!top||top.char!==close[c])return{kind,status:"UNMATCHED_CLOSING_DELIMITER",line:raw.slice(0,start+i).split("\n").length,character:c,header_offset_utf16:i,file_offset_utf16:start+i,excerpt:t.slice(Math.max(0,i-130),i+180)};}}
return{kind,status:stack.length?"UNCLOSED_DELIMITER":"BALANCED",remaining:stack.length};
}
const sourceIssue=scan(s,"source"),auditIssue=scan(a,"audit");
check("Source reproduces concrete unmatched closing at120",sourceIssue.status==="UNMATCHED_CLOSING_DELIMITER"&&sourceIssue.line===120,sourceIssue);
check("Audit reproduces concrete unmatched closing at90",auditIssue.status==="UNMATCHED_CLOSING_DELIMITER"&&auditIssue.line===90,auditIssue);
const expanded=I.parent_expanded_conclusion;
check("The intended original parent was not the malformed portion",s.includes(I.construction.original_parent_conclusion)&&a.includes(expanded));
check("Proof expects universal SAME witness and one complete record",I.construction.proof.includes("intro hrSix hD5 j J hj hFirst")&&I.construction.proof.includes("obtain ⟨_hF1, _hF2, hCP, hJ9, hCJ, _hLJ, hJP, hJG, _hJClock⟩ := hFirst"));
const HASH=new Function(F["BYTE_HASH.js"].content+"\nreturn {utf8,sha256,gitBlob};")();
const author=new Function("INPUT","HASH",F["AUTHOR_DATA.js"].content)(I,HASH);
check("Original author89 report reproduces despite this missing structural check",author.checks===89&&JSON.stringify(author,null,2)+"\n"===F["AUTHOR_DATA_REPORT.json"].content);
check("No source/native status promoted",P.status==="SOURCE_ONLY_UNCOMPILED"&&P.native===0&&P.host===0&&P.provider_originals===0&&P.refs===0);
return{schema:"p196-actual-first-branch-extraction-independent-blocker-v1",status:"BLOCKED_SOURCE_AND_AUDIT_BRANCH_EXTRACTION",reviewer:"/root/verification_route",source_packet:pin,source:U.pin(s),audit:U.pin(a),reproduction_checks:checks.length,checks,
blocking_findings:[sourceIssue,auditIssue],
root_cause:"The same_first_branch_record substring begins in the earlier F-pair disjunction rather than in the first branch beneath the accepted existential j/J. It captures213 extra bytes, including unmatched delimiters and another existential j/J.",
expected_same_first_branch_record:expected,expected_record_pin:U.pin(expected),frozen_record:frozen,frozen_record_pin:U.pin(frozen),extraneous_prefix:extra,extraneous_prefix_pin:U.pin(extra),
required_author_successor:"Preserve the exact56ff packet. Regenerate the antecedent from the correctly parsed original existential branch, then regenerate source, expanded audit, endpoint metadata, inputs and construction checks. Check complete header balance and SAME bound-variable scope. No native failure is asserted.",
unchanged_proof_review_status:"Canonical supplier application review is in progress; no full composition approval is issued for this frozen malformed statement.",
scope:{source_mutations:0,host:0,native:0,provider_original:0,refs:0}};
}
