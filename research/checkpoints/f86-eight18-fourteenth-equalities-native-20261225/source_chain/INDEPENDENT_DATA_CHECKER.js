"use strict";
// Pure DATA checker. Supply complete immutable UTF8 packet bodies as an object.
// This file performs no network, filesystem, subprocess, Lean, model, or original-provider operation.

function utf8(s){const a=[];for(const c of s){const x=c.codePointAt(0);if(x<128)a.push(x);else if(x<2048)a.push(192|(x>>6),128|(x&63));else if(x<65536)a.push(224|(x>>12),128|((x>>6)&63),128|(x&63));else a.push(240|(x>>18),128|((x>>12)&63),128|((x>>6)&63),128|(x&63));}return a;}
function pad(b){const a=Array.from(b),n=a.length;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(let i=3;i>=0;i--)a.push((hi>>>(i*8))&255);for(let i=3;i>=0;i--)a.push((lo>>>(i*8))&255);return a;}
function hex(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let off=0;off<a.length;off+=64){const w=Array(80);for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3]);for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[A,B,C,D,E]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rol(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rol(B,30);B=A;A=t;}h[0]=(h[0]+A)|0;h[1]=(h[1]+B)|0;h[2]=(h[2]+C)|0;h[3]=(h[3]+D)|0;h[4]=(h[4]+E)|0;}return hex(h);}
function sha256(b){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],a=pad(b),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let off=0;off<a.length;off+=64){const w=Array(64);for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3]);for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=R(x,7)^R(x,18)^(x>>>3),s1=R(y,17)^R(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)|0;}let[A,B,C,D,E,F,G,H]=h;for(let i=0;i<64;i++){const S1=R(E,6)^R(E,11)^R(E,25),ch=(E&F)^(~E&G),t1=(H+S1+ch+K[i]+w[i])|0,S0=R(A,2)^R(A,13)^R(A,22),maj=(A&B)^(A&C)^(B&C),t2=(S0+maj)|0;H=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}const v=[A,B,C,D,E,F,G,H];for(let i=0;i<8;i++)h[i]=(h[i]+v[i])|0;}return hex(h);}
function pins(s){const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob_sha1:sha1(utf8("blob "+b.length+"\0").concat(b))};}

function canon(v){if(Array.isArray(v))return "["+v.map(canon).join(",")+"]";if(v&&typeof v==="object")return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";return JSON.stringify(v);}
function crc32(bytes){let c=0xffffffff;for(const b of bytes){c^=b;for(let i=0;i<8;i++)c=(c>>>1)^((c&1)?0xedb88320:0);}return((c^0xffffffff)>>>0).toString(16).padStart(8,"0");}
function from64(s){if(s.length%4||!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s))throw Error("noncanonical base64");const chars="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];for(let i=0;i<s.length;i+=4){const n=(chars.indexOf(s[i])<<18)|(chars.indexOf(s[i+1])<<12)|((s[i+2]==="="?0:chars.indexOf(s[i+2]))<<6)|(s[i+3]==="="?0:chars.indexOf(s[i+3]));a.push((n>>>16)&255);if(s[i+2]!=="=")a.push((n>>>8)&255);if(s[i+3]!=="=")a.push(n&255);}if(to64(a)!==s)throw Error("noncanonical base64 bits");return a;}
function to64(a){const c="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";let s="";for(let i=0;i<a.length;i+=3){const n=(a[i]<<16)|((a[i+1]??0)<<8)|(a[i+2]??0);s+=c[n>>>18]+c[(n>>>12)&63]+(i+1<a.length?c[(n>>>6)&63]:"=")+(i+2<a.length?c[n&63]:"=");}return s;}
function bytePin(a){return{bytes:a.length,sha256:sha256(a),git_blob_sha1:sha1(utf8("blob "+a.length+"\0").concat(a)),crc32:crc32(a)};}

function gitTreeHash(entries) {
 const sorted=[...entries].sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
 const data=[];for(const e of sorted){data.push(...utf8(e.mode.replace(/^0(?=40000$)/,"")+" "+e.path+"\0"));for(let i=0;i<40;i+=2)data.push(parseInt(e.sha.slice(i,i+2),16));}
 return sha1([...utf8("tree "+data.length+"\0"),...data]);
}
function treeFromFiles(rows) {
 const node={};for(const r of rows){let p=node;const segs=r.path.split("/");for(const s of segs.slice(0,-1))p=p[s]??(p[s]={});p[segs.at(-1)]={_blob:r};}
 const trees={};function build(n,prefix){const entries=Object.entries(n).map(([path,x])=>x._blob?{path,mode:x._blob.mode,type:"blob",sha:x._blob.git_blob_sha1,size:x._blob.bytes}:{path,mode:"040000",type:"tree",sha:build(x,prefix?prefix+"/"+path:path)});const sha=gitTreeHash(entries);trees[prefix]={sha,tree:entries};return sha;}
 return {sha:build(node,""),trees};
}
function decodeCanonicalBase64(text){
 const alpha="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 if(text.length%4!==0)throw Error("Base64 length");
 const raw=[];
 for(let i=0;i<text.length;i+=4){
  const a=alpha.indexOf(text[i]),b=alpha.indexOf(text[i+1]),c=alpha.indexOf(text[i+2]),d=alpha.indexOf(text[i+3]);
  if(a<0||b<0)throw Error("Base64 leading alphabet");
  if(text[i+2]==="="){
   if(i+4!==text.length||text[i+3]!=="="||(b&15)!==0)throw Error("Base64 one-byte padding");
   raw.push((a<<2)|(b>>>4));
  }else if(text[i+3]==="="){
   if(i+4!==text.length||c<0||(c&3)!==0)throw Error("Base64 two-byte padding");
   raw.push((a<<2)|(b>>>4),((b&15)<<4)|(c>>>2));
  }else{
   if(c<0||d<0)throw Error("Base64 alphabet");
   raw.push((a<<2)|(b>>>4),((b&15)<<4)|(c>>>2),((c&3)<<6)|d);
  }
 }
 return raw;
}





function verifyFourteenthJointIndependent(input) {
  const {files,actualTree,rawCommit,bodyReads,originReads,newOriginReads,exclusionReviewText,exclusionBindingsText,exclusionRaw,authorReproduction,actualDelta,ancestorTrees,authorReadback}=input;
  const checks=[], ck=(name,passed,detail)=>checks.push({name,passed:!!passed,...(detail===undefined?{}:{detail})});
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b), j=p=>JSON.parse(files[p]);
  const memo=new Map(),fp=b=>{if(!memo.has(b))memo.set(b,pins(b));return memo.get(b);};
  const compact=x=>x.replace(/\s+/g," ").trim();
  const candidate="8026b068a4a68a2d3eb06a44c601d8a66fbb4b92";
  const root="research/checkpoints/f86-eight18-fourteenth-joint-support-source-20261225";
  const packet="c8071925a14c28ef8bccde86df0dda9597e36f40";
  const sourceFile="draft/OuterElevenTenEightEighteenFourteenthSupport.lean.txt",auditFile="draft/FullTypeAudit.lean.txt";
  const source=files[sourceFile],audit=files[auditFile],types=j("PUBLIC_TYPES.json"),oldTypes=j("reference/fourteenth_exclusion/PUBLIC_TYPES.json");
  const closure=j("EXACT_SOURCE_CLOSURE.json"),spec=j("INPUT_BINDINGS.json"),pending=j("PENDING_DEPENDENCIES.json").pending;
  const blobs=actualTree.tree.filter(r=>r.type==="blob"),byPath=new Map(blobs.map(r=>[r.path,r])),paths=blobs.map(r=>r.path).sort(),rows=[];
  ck("exact current raw commit",rawCommit.sha===candidate);
  ck("exact current whole tree",rawCommit.tree.sha==="b1477030b45eb0e818a57e91d871b8a92e823a34");
  ck("exact sole early source parent",rawCommit.parents.length===1&&rawCommit.parents[0].sha==="e64389d5154246bedf6e1d0a76f86b4b2527ae49");
  ck("exact complete packet tree",actualTree.sha===packet&&actualTree.truncated===false);
  ck("exact120 complete candidate bodies",blobs.length===120&&same(Object.keys(files).sort(),paths));
  for(const path of paths){
    const row=byPath.get(path),body=files[path];
    ck("whole current body: "+path,typeof body==="string");
    const got=fp(body),read=bodyReads.find(r=>r.path===path);
    ck("actual Git size: "+path,got.bytes===row.size);
    ck("actual Git blob: "+path,got.git_blob_sha1===row.sha);
    ck("actual regular Git mode: "+path,row.mode==="100644");
    ck("fresh complete current retrieval: "+path,!!read&&read.passed===true&&read.bytes===got.bytes&&read.sha256===got.sha256&&read.returned_git_blob_sha1===row.sha);
    rows.push({path,mode:row.mode,...got});
  }
  ck("independently reconstructed packet",treeFromFiles(rows).sha===packet);
  ck("exact115 metadata additions",actualDelta.files.length===115&&actualDelta.files.every(r=>r.status==="added"&&r.filename.startsWith(root+"/")));
  ck("five early bodies untouched",["ACTUAL_TASK_CLAIM_ISSUANCE.json","ROOT_SCOPE.json","PUBLIC_TYPES.json",sourceFile,auditFile].every(p=>!actualDelta.files.some(r=>r.filename===root+"/"+p)));
  for(const [label,obj,exclusions] of [
    ["manifest",j("SOURCE_MANIFEST.json"),["SOURCE_MANIFEST.json"]],
    ["body map",j("BODY_BINDINGS.json"),["SOURCE_MANIFEST.json","BODY_BINDINGS.json"]]]){
    ck(label+" exact count",obj.count===obj.rows.length);
    ck(label+" unique exact path set",new Set(obj.rows.map(r=>r.path)).size===obj.rows.length&&same(obj.rows.map(r=>r.path).sort(),paths.filter(p=>!exclusions.includes(p))));
    ck(label+" total bytes",obj.total_bytes===obj.rows.reduce((n,r)=>n+r.bytes,0));
    for(const r of obj.rows){
      const got=fp(files[r.path]);
      for(const k of ["bytes","sha256","git_blob_sha1"])ck(label+" "+k+": "+r.path,got[k]===r[k]);
      ck(label+" mode: "+r.path,r.mode===byPath.get(r.path).mode);
    }
  }
  ck("exact source identity",fp(source).bytes===76781&&fp(source).sha256==="f144b34fc43bc9b2d4a2ccf4be8a0cbc4cf391b2c3bfce6a4af2c6201a6d55fd");
  ck("exact literal audit identity",fp(audit).bytes===8441&&fp(audit).sha256==="fe9e41f472f8b608ff4074d6d61aad2a512fe9d32c2aef21455dfe10b7fa6fe9");
  const name=types.endpoint.split(".").at(-1),marker="theorem "+name,si=source.indexOf(marker)+marker.length;
  const sourceType=source.slice(si,source.indexOf(" := by",si));
  const ai=audit.indexOf("\nexample")+"\nexample".length,auditType=audit.slice(ai,audit.indexOf(" := by",ai));
  ck("one complete public theorem",(source.match(/^theorem /gm)||[]).length===1);
  ck("one complete audit example",(audit.match(/^example(?:\s|$)/gm)||[]).length===1);
  ck("complete source type exact",sourceType===types.complete_source_type);
  ck("complete literal audit type exact",auditType===types.complete_literal_audit_type);
  ck("one leading LF in both types",[sourceType,auditType].every(s=>s.startsWith("\n")&&!s.startsWith("\n\n")));
  ck("original telescope byte exact",types.public_telescope===oldTypes.public_telescope);
  ck("seventeen original binders",(types.public_telescope.match(/\([A-Za-z0-9_]+\s*:/g)||[]).length===17&&types.original_binders===17);
  ck("fourteen original premises",(types.public_telescope.match(/\(h[A-Za-z0-9_]*\s*:/g)||[]).length===14&&types.original_premises===14);
  ck("five implications and no new premise",types.conclusion_implications===5&&types.new_premises===0);
  const arrow="columnSum d L 9 = 18 →",cut=x=>x.indexOf(arrow)+arrow.length;
  function outerAnd(s){s=s.trim();if(s[0]!=="(")return null;let d=0;for(let n=0;n<s.length;n++){if(s[n]==="(")d++;else if(s[n]===")"&&--d===0){const rest=s.slice(n+1).trim();return rest.startsWith("∧")?{left:s.slice(1,n).trim(),right:rest.slice(1).trim()}:null;}}return null;}
  for(const [label,now,prior,cond] of [["source",sourceType,oldTypes.complete_source_type,types.new_conditional],["literal",auditType,oldTypes.complete_literal_audit_type,types.literal_new_conditional]]){
    ck(label+" five original implications exact",now.slice(0,cut(now))===prior.slice(0,cut(prior)));
    const x=outerAnd(now.slice(cut(now)));
    ck(label+" entire prior conclusion retained",!!x&&x.left===prior.slice(cut(prior)).trim());
    ck(label+" sole precise new conditional",!!x&&x.right===cond.trim());
  }
  ck("new conditional has original four trigger equations",compact(types.new_conditional).startsWith("(columnSum d L 10 = 9 → Q (columnSum d L) L 9 = 5 → Q (columnSum d L) L 10 = 9 → carry (Q (columnSum d L) L) (L - 10) = 0 →"));
  ck("no original support tuple removed",types.original_support_tuple_exclusions===0);
  ck("audit exact full endpoint application",audit.includes("exact "+types.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
  ck("audit no redundant binder intro",!audit.includes("intro t ht d L")&&!audit.includes("example :"));
  ck("audit expands all public support predicates",!audit.includes("EighteenTenthSupport")&&!audit.includes("ThirtyOneSupport")&&!audit.includes("FourteenthJointSupport"));
  const lists=b=>[...b.matchAll(/\[\s*(?:\(\d+,\s*\d+,\s*\d+,\s*\d+\),?\s*)+\]/g)].map(m=>m[0].replace(/\s+/g,""));
  const tenth=files["reference/accepted_sources/P196/Actual196NongrowthAdjacency/OuterElevenTenEightEighteenTenthSupport.lean"];
  const qfive=files["reference/accepted_sources/P196/Actual196NongrowthAdjacency/OuterElevenTenEightEighteenQFiveSixSupport.lean"],literal=lists(audit);
  ck("both earlier literal support lists",literal.length===2);
  ck("exact original33 list",literal[0]===lists(tenth.slice(tenth.indexOf("def tenthRows")))[0]);
  ck("exact original31 list",literal[1]===lists(qfive.slice(qfive.indexOf("def thirtyOneRows")))[0]);
  ck("exact33 and31 counts",(literal[0].match(/\(/g)||[]).length===33&&(literal[1].match(/\(/g)||[]).length===31);
  const declarations=[...source.matchAll(/^(private )?(theorem|def|abbrev|structure)\s+([A-Za-z0-9_']+)/gm)],declared=j("DECLARATION_BINDINGS.json").declarations,blocks={};
  ck("77 unique complete declarations",declarations.length===77&&declared.length===77&&new Set(declarations.map(m=>m[3])).size===77);
  for(let n=0;n<declarations.length;n++){
    const m=declarations[n],next=declarations[n+1]?.index??source.length,print=source.indexOf("\n#print axioms",m.index),end=print>=0&&print<next?print:next;
    const body=source.slice(m.index,end),head=body.slice(0,body.indexOf(":=")),r=declared[n];blocks[m[3]]=body;
    ck("declaration identity: "+m[3],r.name===m[3]&&r.kind===m[2]&&r.private===!!m[1]);
    ck("declaration exact header: "+m[3],r.header===head&&r.header_identity.sha256===fp(head).sha256&&r.header_identity.bytes===fp(head).bytes);
    ck("declaration exact body: "+m[3],r.body_identity.sha256===fp(body).sha256&&r.body_identity.git_blob_sha1===fp(body).git_blob_sha1&&r.body_identity.bytes===fp(body).bytes);
    ck("declaration complete byte offset: "+m[3],r.character_offset===m.index&&r.utf8_byte_offset===utf8(source.slice(0,m.index)).length);
  }
  const composition=j("SOURCE_COMPOSITION.json"),sourceBytes=utf8(source);
  ck("29 exact copied source spans",composition.private_exact_copies.length===29);
  for(const r of composition.private_exact_copies){
    const prior=utf8(files[r.provider.file]),a=sourceBytes.slice(r.current_utf8_offset,r.current_utf8_offset+r.current.bytes),b=prior.slice(r.provider.utf8_offset,r.provider.utf8_offset+r.provider.bytes);
    ck("exact copied span: "+r.name,same(a,b)&&a.length===r.current.bytes&&a.length===r.provider.bytes);
    ck("copy complete span SHA: "+r.name,sha256(a)===r.current.sha256&&sha256(b)===r.provider.sha256);
    ck("copy complete span Git: "+r.name,sha1(utf8("blob "+a.length+"\0").concat(a))===r.current.git_blob_sha1&&r.current.git_blob_sha1===r.provider.git_blob_sha1);
    ck("copy current declaration begins at span: "+r.name,utf8(blocks[r.name]).slice(0,r.current.bytes).every((x,i)=>x===a[i]));
  }
  ck("exact copied and new declarations partition",composition.new_declarations.length===48&&new Set([...composition.private_exact_copies.map(r=>r.name),...composition.new_declarations]).size===77&&composition.new_declarations.every(n=>blocks[n]));
  ck("three exact ancestor adaptations",composition.adaptations.length===3);
  for(const r of composition.adaptations){
    let after=r.before;for(const [a,b] of r.substitutions)after=after.split(a).join(b);
    let before=r.after;for(const [a,b] of r.substitutions.slice().reverse())before=before.split(b).join(a);
    ck("adaptation exact forward: "+r.name,after===r.after&&source.includes(after));
    ck("adaptation exact inverse: "+r.name,before===r.before&&files[r.provider_file].includes(before));
    ck("adaptation before identity: "+r.name,fp(before).sha256===r.before_identity.sha256&&fp(before).bytes===r.before_identity.bytes&&fp(before).git_blob_sha1===r.before_identity.git_blob_sha1);
    ck("adaptation after identity: "+r.name,fp(after).sha256===r.after_identity.sha256&&fp(after).bytes===r.after_identity.bytes&&fp(after).git_blob_sha1===r.after_identity.git_blob_sha1);
  }

  const jointRows=[[17,14,9,0,2,0,1,1,0],[17,15,12,5,11,1,0,0,1],[18,16,14,10,2,1,1,1,0],[18,17,16,14,9,1,1,0,0],[18,18,17,15,11,0,0,0,1]];
  const firstRows=[[14,9,0,2,0,1,1,0],[15,11,3,7,0,0,0,0],[15,12,5,11,1,0,0,1],[16,13,7,16,0,0,1,1]];
  const secondRows=[[16,14,10,2,1,1,1,0],[17,16,13,7,1,0,0,0],[17,16,14,9,1,1,0,0],[18,17,15,11,0,0,0,1],[18,18,17,16,1,0,1,1]];
  function declaredRows(block,vars){
    const rhs=block.slice(block.indexOf(":=")+2);
    return [...rhs.matchAll(/\(((?:[a-z]+ = \d+)(?: ∧ [a-z]+ = \d+)*)\)/g)].map(m=>{
      const entries=m[1].split(" ∧ ").map(x=>x.split(" = "));return entries.length===vars.length&&entries.every((e,i)=>e[0]===vars[i])?entries.map(e=>Number(e[1])):null;
    });
  }
  ck("exact raw first four rows",same(declaredRows(blocks.RawFirstFourteen,["u","t","r","q","a","b","c","k"]),firstRows));
  ck("exact raw second five rows",same(declaredRows(blocks.RawSecondFourteen,["u","t","r","q","a","b","c","k"]),secondRows));
  ck("exact final five rows from actual public predicate",same(declaredRows(blocks.FourteenthJointSupport,["x","u","t","r","q","a","b","c","k"]),jointRows));
  ck("exact final five rows in metadata",same(types.joint_rows,jointRows));
  const rawRows=firstRows.map(r=>[17,...r]).concat(secondRows.map(r=>[18,...r]));
  const removed=rawRows.filter(r=>(r[0]===17&&r[1]===15&&r[4]===7)||(r[0]===17&&r[1]===16)||(r[0]===18&&r[1]===17&&r[4]===7)||(r[0]===18&&r[1]===18&&r[4]===16));
  ck("four exact raw-row exclusions",removed.length===4&&same(rawRows.filter(r=>!removed.includes(r)),jointRows));
  ck("three new conditional exclusions are not original tuple deletion",same(types.new_conditional_exclusions,[{U13:17,U14:15,Q14:7},{U13:18,U14:17,Q14:7},{U13:18,U14:18,Q14:16}])&&same(types.retained_conditional_exclusion,{U13:17,U14:16}));
  const terms=["columnSum d L 13","columnSum d L 14","T (columnSum d L) L 14","R (columnSum d L) L 14","Q (columnSum d L) L 14","carry (columnSum d L) (L - 15)","carry (T (columnSum d L) L) (L - 15)","carry (R (columnSum d L) L) (L - 15)","carry (Q (columnSum d L) L) (L - 14)"];
  for(let n=0;n<jointRows.length;n++)ck("complete literal correlated row "+n,compact(types.literal_new_conditional).includes("("+jointRows[n].map((v,i)=>terms[i]+" = "+v).join(" ∧ ")+")"));
  const application="FourteenthJointSupport (columnSum d L 13) (columnSum d L 14) (T (columnSum d L) L 14) (R (columnSum d L) L 14) (Q (columnSum d L) L 14) (carry (columnSum d L) (L - 15)) (carry (T (columnSum d L) L) (L - 15)) (carry (R (columnSum d L) L) (L - 15)) (carry (Q (columnSum d L) L) (L - 14))";
  const expansion="("+jointRows.map(r=>"("+r.map((v,i)=>terms[i]+" = "+v).join(" ∧ ")+")").join(" ∨ ")+")";
  ck("whole new literal type is exact predicate expansion",compact(types.new_conditional).replace(application,expansion)===compact(types.literal_new_conditional));
  ck("no source proof escape",!/\b(?:sorry|admit|axiom|native_decide|unsafe|partial)\b/.test(source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
  ck("no unused huge recursion allowance",same(source.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 1024","set_option maxHeartbeats 8000000"]));
  ck("no finite table or whole-goal decision computation",!source.includes("by decide +kernel")&&!source.includes("native_decide")&&!source.includes("simp_all")&&!source.includes("Fin ")); 
  ck("raw scalar proofs split only three actual cuts",["raw_first_fourteen_scalar","raw_second_fourteen_scalar"].every(n=>["have ha01 : a = 0 ∨ a = 1","have hb01 : b = 0 ∨ b = 1","have hc01 : c = 0 ∨ c = 1","all_goals omega"].every(t=>blocks[n].includes(t))));
  ck("new ancestor scalar proofs normalize reflected quotient before omega",["a13_after_eight_cases","a14_after_eight_cases","a14_after_nine_second_cases"].every(n=>blocks[n].includes("have hq : (x + b) / 10 = 0 ∨ (x + b) / 10 = 1")&&blocks[n].includes("rw [hlo, hq] at h")));
  const publicBody=blocks[name];
  const proofTextChecks=[
    ["one actual canonical predecessor choice",()=> (publicBody.match(/have hEarlier :=/g)||[]).length===1],
    ["exact accepted Eighteen witness provider",()=>publicBody.includes("OuterElevenTenEightFourNineEighteen.actual196_0001000_ten_eight_four_nine_eighteen")],
    ["same A P U in physical join",()=>publicBody.includes("(columnSum a V) (columnSum p W) (columnSum d L) V W L")],
    ["canonical predecessor times exact",()=>publicBody.includes("(orbit 196 (t - 2)) a V ha")&&publicBody.includes("(orbit 196 (t - 1)) p W hp")],
    ["current canonical U exact",()=>publicBody.includes("(orbit 196 t) d L hcan")],
    ["entire parent conclusion retained",()=>publicBody.includes("refine ⟨hPrior, ?_⟩")],
    ["correct prior conjunction paths",()=>["hPrior.1.1.1.1.2","hPrior.1.1.2","hPrior.1.2","hPrior.2 hUten hQnine hQten hk"].every(t=>publicBody.includes(t))],
    ["width internally derived from original hypotheses",()=>publicBody.includes("ancestor_width_room V W L (actual_width_room t d L hcan hpal) hWV hLW")],
    ["no public extra width premise",()=>!types.public_telescope.includes("27 ≤")&&!types.public_telescope.includes("16 ≤")],
    ["numeric bound uses canonical same width",()=>blocks.actual_width_room.includes("have ht : 94 ≤ t")&&blocks.actual_width_room.includes("DecimalWidthGrowth.numeric196_width_bounds t")&&blocks.actual_width_room.includes("DecimalQuantitativeMass.decimalLength_of_canonical")],
    ["actual B width from Q growth",()=>publicBody.includes("[nextWidth, hg, Nat.one_ne_zero, if_false]")],
    ["actual C width from B nongrowth",()=>publicBody.includes("[nextWidth, h0, if_true]")],
    ["actual canonical D14 small bound",()=>publicBody.includes("(hActualFuture.2 14 (indexB L 14 hLseventeen (by decide)))")],
    ["no separate free-bit witnesses",()=>!composition.new_independent_cut_parameters&&composition.no_cross_witness_join===true],
    ["future scalar zero quotient assumptions",()=>["(hbq : b + sb ≤ 9)","(hcq : c + sc ≤ 9)","(hDsmall : d ≤ 9)"].every(t=>blocks.future_fourteen_scalar.includes(t))],
    ["same B and C zero reflected cuts at14",()=>blocks.actual_future_fourteen.includes("(hBHigh14 : carry (FutureB U L) (L + 1 - 14) = 0)")&&blocks.actual_future_fourteen.includes("(hCHigh14 : carry (T (FutureB U L) (L + 1)) (L + 1 - 14) = 0)")],
    ["future B lower bound from Q13",()=>blocks.actual_future_fourteen.includes("have hBLower : 1 ≤ FutureB U L 14")&&blocks.actual_future_fourteen.includes("rcases hQ13 with hq | hq")],
    ["first actual Q growth carries low0 and Q13=2",()=>blocks.actual_raw_first_fourteen.includes("(hQ13 : Q U L 13 = 2)")&&blocks.actual_raw_first_fourteen.includes("have hQLow14 : carry (Q U L) 14 = 0")],
    ["second actual Q growth carries low1 and Q13=11",()=>blocks.actual_raw_second_fourteen.includes("(hQ13 : Q U L 13 = 11)")&&blocks.actual_raw_second_fourteen.includes("have hQLow14 : carry (Q U L) 14 = 1")],
    ["both reflected actual R states differ honestly",()=>blocks.raw_first_fourteen_scalar.includes("(hR : 0 = (r + c) / 10)")&&blocks.raw_second_fourteen_scalar.includes("(hR : 1 = (r + c) / 10)")],
    ["SAME incoming prefix derived once",()=>blocks.actual_fourteenth_joint.includes("incoming_thirteen_prefix A P U V W L hV hW hLW hA hP hU")],
    ["P12 and A12 agree through both actual growths",()=>blocks.incoming_thirteen_prefix.includes("ancestor_twelve_nine A P V hV15 hA hGrowA hAP hA11 hP12")&&blocks.incoming_thirteen_prefix.includes("zero_twelfth_predecessor")],
    ["first incoming joins derive U15=9",()=>blocks.incoming_first_fifteen_nine.includes("first_u15_nine_scalar _ _ _ _ _ hP15Bounds.1 hPBit15 hHigh15 hUHigh he15")],
    ["second incoming joins bind P15 both ways",()=>blocks.incoming_second_fourteenth_data.includes("5 ≤ P 15 ∧ P 15 ≤ 16")&&blocks.incoming_second_fourteenth_data.includes("U 14 = 17 + carry P (W - 15)")],
    ["P own reflected width retained",()=>["incoming_first_fifteen_nine","actual_fourteenth_joint"].every(n=>blocks[n].includes("carry P (W - 15) = (P 15 + carry P (W - 16)) / 10"))],
    ["U own reflected width retained",()=>["incoming_first_fifteen_nine","actual_fourteenth_joint"].every(n=>blocks[n].includes("carry U (L - 15) = (U 15 + carry U (L - 16)) / 10"))],
    ["B own grown reflected width retained",()=>blocks.qseven_zero_b_fifteen_impossible.includes("carry (FutureB U L) (L + 1 - 15)")&&blocks.qseven_zero_b_fifteen_impossible.includes("carry (FutureB U L) (L + 1 - 16)")],
    ["first new exclusion derives Q15=18 then explicit False elimination",()=>blocks.actual_fourteenth_joint.includes("have hQ15 : Q U L 15 = 18")&&blocks.actual_fourteenth_joint.includes("hq (Or.inr hQ15) (hSevenCut hq hk)")],
    ["second new exclusion derives Q15=9 then explicit False elimination",()=>blocks.actual_fourteenth_joint.includes("have hQ15 : Q U L 15 = 9 := second_seven_fifteen_nine")&&blocks.actual_fourteenth_joint.includes("hq (Or.inl hQ15) (hSevenCut hq hk)")],
    ["third new exclusion retains same R quotient contradiction",()=>blocks.third_fifteen_nine_impossible.includes("have hR15 : R U L 15 ≤ 2")&&blocks.third_fifteen_nine_impossible.includes("rw [hRHigh15] at hRH")],
    ["third contradiction explicitly eliminated into support",()=>blocks.actual_fourteenth_joint.includes("exact False.elim (third_fifteen_nine_impossible U L hL hU hT hR")],
    ["prior seventeen-sixteen contradiction explicitly eliminated",()=>blocks.actual_fourteenth_joint.includes("exact False.elim (hExcluded hU13 hu)")],
    ["Q14=9 versus other Q14 future correlations exact",()=>blocks.joint_future_details.includes("(q ≠ 9 → bf = 4 ∧ cf = 9 ∧ sb = 0 ∧ sc = 0)")&&blocks.joint_future_details.includes("(q = 9 → bf = 1 ∧ (cf = 3 ∨ cf = 4))")],
    ["same actual growth emission supplies future correlation",()=>publicBody.includes("hRows hState hBstep hFuture")],
    ["no model or proof evaluation claimed",()=>composition.model_evaluations===0&&composition.proof_execution===0]
  ];
  for(const [label,test] of proofTextChecks)ck("mathematical-reading anchor: "+label,test());
  const apis=j("API_BINDINGS.json").bindings;
  ck("19 complete retained primary API headers",apis.length===19);
  for(const r of apis){
    const body=files[r.provider_file],head=body.slice(r.character_offset,r.character_offset+r.header.length);
    ck("API complete provider: "+r.name,fp(body).bytes===r.provider.bytes&&fp(body).sha256===r.provider.sha256&&fp(body).git_blob_sha1===r.provider.git_blob_sha1);
    ck("API actual complete header: "+r.name,head===r.header);
    ck("API exact declaration name: "+r.name,new RegExp("^(?:private )?(?:theorem|def|abbrev) "+r.name+"(?:\\s|\\()").test(head));
    ck("API header byte offset: "+r.name,utf8(body.slice(0,r.character_offset)).length===r.utf8_byte_offset);
    ck("API exact header identities: "+r.name,fp(head).bytes===r.header_identity.bytes&&fp(head).sha256===r.header_identity.sha256&&fp(head).git_blob_sha1===r.header_identity.git_blob_sha1);
  }

  const oldSpec=j("reference/fourteenth_exclusion/INPUT_BINDINGS.json"),oldClosure=j("reference/fourteenth_exclusion/EXACT_SOURCE_CLOSURE.json"),old45=j("authority/ORIGINAL_INPUT_SPEC45.json");
  ck("46 accepted unique records",spec.accepted_records.length===46&&new Set(spec.accepted_records.map(r=>r.module)).size===46);
  ck("entire accepted record vectors unchanged",same(spec.accepted_records,oldSpec.accepted_records));
  ck("original45 authority exact",same(spec.accepted_records.slice(0,45),old45.imports));
  ck("all accepted provider maps exact",same(spec.accepted_provider_maps,oldSpec.accepted_provider_maps)&&same(spec.accepted_provider_maps,old45.providers));
  ck("all accepted source bindings exact",same(closure.accepted_source_bindings,oldClosure.accepted_source_bindings));
  for(let n=0;n<46;n++){
    const now=spec.accepted_records[n],old=oldSpec.accepted_records[n],bind=closure.accepted_source_bindings[now.module],copy=fp(files[bind.file]);
    ck("source provider exact historical fields: "+now.module,same(now.source,old.source));
    ck("object provider exact historical fields: "+now.module,same(now.object,old.object));
    ck("acceptance trace key null and mode history exact: "+now.module,same(now.original_acceptance,old.original_acceptance));
    ck("complete accepted source matches provider: "+now.module,copy.bytes===now.source.bytes&&copy.sha256===now.source.sha256);
    ck("historical provider representation unchanged: "+now.module,same(bind.original_provider,oldClosure.accepted_source_bindings[now.module].original_provider));
    if(now.module==="P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenTenthSupport"){
      const {git_blob_sha1,...rest}=bind.original_provider;
      ck("only retained Tenth Git-key spelling alias",git_blob_sha1===now.source.git_blob&&!("git_blob" in bind.original_provider)&&!("git_blob_sha1" in now.source)&&Object.keys(rest).length===Object.keys(now.source).length-1&&Object.entries(rest).every(([k,v])=>same(v,now.source[k])));
    }else ck("source provider identity agreement: "+now.module,same(bind.original_provider,now.source));
  }
  const qAccept=j("authority/QFIVESIX_ROOT_ACCEPTANCE.json"),qRec=spec.accepted_records.at(-1);
  ck("QFiveSix genuine original acceptance",qRec.module===qAccept.module&&qAccept.status==="ACCEPTED_ORIGINAL_COMPILE_REPLAY_AND_FULL_TYPE_AUDIT");
  ck("QFiveSix exact original source and object",same(qRec.source,qAccept.source)&&same(qRec.object,qAccept.object));
  ck("QFiveSix original three stages passed",qAccept.stages.length===3&&qAccept.stages.every(r=>r.status==="passed"&&r.returncode===0));
  ck("QFiveSix null trace and replay key remain null",qAccept.trace_sha256===null&&qAccept.canonical_replay_key===null);
  ck("46 accepted five pending one target manifest counts",spec.accepted_inputs===46&&closure.accepted_inputs===46&&pending.length===5&&spec.pending_inputs===5&&closure.pending_inputs===5&&spec.new_modules===1&&closure.new_modules===1);
  ck("all five pending records exact across metadata",same(pending,spec.pending_dependencies)&&same(pending,closure.pending_source_bindings));
  const bodies={};
  for(const [m,r] of Object.entries(closure.accepted_source_bindings))bodies[m]={path:r.file,body:files[r.file],classification:"accepted"};
  for(const p of pending)bodies[p.module]={path:p.source.file,body:files[p.source.file],classification:"pending"};
  bodies[types.module]={path:sourceFile,body:source,classification:"new_target"};
  const imports=b=>[...b.replace(/\/-[\s\S]*?-\//g,"").matchAll(/^\s*import[ \t]+([^\r\n]+)$/gm)].map(m=>m[1].trim());
  const graph={},edges=[];
  for(const m of Object.keys(bodies).sort()){
    graph[m]=imports(bodies[m].body);
    ck("actual complete source import graph: "+m,same(graph[m],closure.graph[m]));
    for(const to of graph[m])edges.push({from:m,to,kind:to.startsWith("P196.")?"project":"standard"});
  }
  const edgeKey=r=>r.from+" -> "+r.to+" ["+r.kind+"]";
  ck("exact52 actual source nodes",Object.keys(bodies).length===52&&closure.nodes===52&&Object.keys(closure.graph).length===52);
  ck("all project imports resolved to supplied source",edges.filter(r=>r.kind==="project").every(r=>bodies[r.to]));
  ck("all standard imports honestly classified",edges.filter(r=>r.kind==="standard").every(r=>r.to==="Std"||r.to.startsWith("Std.")));
  ck("exact88 actual project edges",edges.filter(r=>r.kind==="project").length===88&&closure.project_edges===88);
  ck("exact5 actual standard edges",edges.filter(r=>r.kind==="standard").length===5&&closure.standard_edges===5);
  ck("entire actual source edge set exact",same(edges.map(edgeKey).sort(),closure.edges.map(edgeKey).sort()));
  const visited=new Set(),active=new Set();let cycle=false;
  function visit(m){if(active.has(m)){cycle=true;return;}if(visited.has(m))return;visited.add(m);active.add(m);for(const n of graph[m]||[])if(n.startsWith("P196."))visit(n);active.delete(m);}
  visit(types.module);
  ck("all52 nodes reachable and acyclic",!cycle&&visited.size===52&&same([...visited].sort(),closure.reachable_nodes.slice().sort()));
  ck("sole exact pending direct import",same(graph[types.module],[oldTypes.module]));
  const reviews=["d61326eeeebfc5ec8096f73d2da4f1c04c0e0a19","18d875d80d1a5a546ad17a8ee8caa6a71cc6bb91","bd766291a787344f06a066ce37013f4b637f80c0","d3fd2f1bee39169fdf1f7e44ebb40e1fe0701f97"];
  for(let n=0;n<5;n++){
    const p=pending[n],body=files[p.source.file],aud=files[p.audit.file];
    ck("pending complete source identity: "+p.module,fp(body).bytes===p.source.bytes&&fp(body).sha256===p.source.sha256&&fp(body).git_blob_sha1===p.source.git_blob_sha1);
    ck("pending complete audit identity: "+p.module,fp(aud).bytes===p.audit.bytes&&fp(aud).sha256===p.audit.sha256&&fp(aud).git_blob_sha1===p.audit.git_blob_sha1);
    ck("no pending object or native acceptance invented: "+p.module,p.object===null&&p.native_receipt===null&&p.admission===null);
    ck("source output contract exact: "+p.module,same(body.match(/^#print axioms .+$/gm)||[],p.compile_print_axioms));
    ck("audit output contract exact: "+p.module,same(aud.match(/^#print axioms .+$/gm)||[],p.audit_print_axioms));
    if(n<4){
      const rev=j(p.independent_source_review.file);
      ck("genuine source review commit: "+p.module,p.independent_source_review.commit===reviews[n]);
      ck("source-only review actual candidate: "+p.module,rev.schema===1&&rev.status==="PASS_UNCOMPILED"&&rev.candidate.commit===p.candidate);
      ck("source-only review exact source and audit: "+p.module,rev.source.sha256===p.source.sha256&&rev.audit.sha256===p.audit.sha256);
      ck("source-only review complete body identity: "+p.module,fp(files[p.independent_source_review.file]).sha256===p.independent_source_review.sha256);
    }else ck("FourteenthExclusion historical pending label unchanged",p.independent_source_review===null&&p.status==="SOURCE_ONLY_UNCOMPILED_INDEPENDENT_REVIEW_PENDING");
  }
  const depReview=JSON.parse(exclusionReviewText),depBindings=JSON.parse(exclusionBindingsText),dep=pending[4];
  ck("later genuine FourteenthExclusion review raw commit",exclusionRaw.sha==="d145e540704fd38ca8ec6e13fe9fe57fafef4151"&&exclusionRaw.parents.length===1&&exclusionRaw.parents[0].sha===dep.candidate);
  ck("later genuine FourteenthExclusion exact report",fp(exclusionReviewText).bytes===31799&&fp(exclusionReviewText).sha256==="be0c3c9c9c78b1a96d5360a1a4fdc21f12fca5fa381253ef9efd2ac241d33e8c");
  ck("later genuine FourteenthExclusion exact companion",fp(exclusionBindingsText).bytes===162744&&fp(exclusionBindingsText).sha256==="1b004d307383bc0730aed21c5bae47d53fa86c33b4d0e354b1634ae0b734c570");
  ck("later review binds exact current dependency bytes",depReview.schema===1&&depReview.status==="PASS_UNCOMPILED"&&depReview.candidate.commit===dep.candidate&&depReview.source.sha256===dep.source.sha256&&depReview.audit.sha256===dep.audit.sha256);
  ck("later review is not dependency native admission",depReview.native_acceptance===null);
  ck("later review retains exact original telescope",depReview.public_telescope===oldTypes.public_telescope&&depReview.complete_source_type===oldTypes.complete_source_type&&depReview.complete_literal_audit_type===oldTypes.complete_literal_audit_type);
  const oldZ=files["reference/zero_tail/ORIGINAL_FAILED_SOURCE.lean.txt"],newZ=files["reference/zero_tail/Source.lean.txt"],zDelta=j("reference/zero_tail/EXACT_SOURCE_DELTA.json"),g=zDelta.groups[0];
  ck("ZeroTail one-term correction exact inverse",zDelta.groups.length===1&&oldZ.split(g.before).length===2&&newZ.split(g.after).length===2&&oldZ.replace(g.before,g.after)===newZ&&newZ.replace(g.after,g.before)===oldZ);
  const headers=b=>[...b.matchAll(/^(?:private )?(?:theorem|def|abbrev|structure)\s+[A-Za-z0-9_']+[\s\S]*?(?=:=)/gm)].map(m=>m[0]);
  ck("ZeroTail every original header unchanged",same(headers(oldZ),headers(newZ)));
  const sel=j("DEPENDENCY_SELECTION_COMPATIBILITY.json"),priorSel=j("reference/fourteenth_exclusion/DEPENDENCY_SELECTION_COMPATIBILITY.json");
  ck("corrected ZeroTail explicitly selected",sel.selected_zero_tail.candidate===pending[0].candidate&&sel.selected_zero_tail.review===reviews[0]&&priorSel.current_zero_tail===pending[0].candidate);
  ck("selected ZeroTail not promoted to native",sel.native_admission===false&&priorSel.native_admission===false);
  ck("FourteenthExclusion frozen selection remains historical",sel.fourteenth_dependency.independent_review===null&&sel.fourteenth_dependency.object===null);
  const failure=j("reference/zero_tail/ROOT_NATIVE_FAILURE.json");
  ck("actual ZeroTail failure exact old source",failure.source.sha256===fp(oldZ).sha256);
  ck("actual failed proof remains rejected",failure.accepted_new_modules===0&&failure.sorryAx_accepted===false);
  ck("original ZeroTail compile diagnostic retained",files["reference/zero_tail/ORIGINAL_COMPILE.log"].includes("376:6")&&files["reference/zero_tail/ORIGINAL_COMPILE.log"].includes("False"));
  ck("18 fresh earlier origin comparisons passed",originReads.length===18&&originReads.every(r=>r.passed===true));
  for(const r of originReads){const p=fp(files[r.current_copy]);ck("fresh whole immutable origin: "+r.current_copy+" @ "+r.commit,p.bytes===r.bytes&&p.sha256===r.sha256&&p.git_blob_sha1===r.git_blob_sha1&&r.returned_git_blob_sha1===r.git_blob_sha1);}
  ck("four fresh parent dependency comparisons passed",newOriginReads.length===4&&newOriginReads.every(r=>r.passed===true));
  for(const r of newOriginReads){
    const body=r.current_copy?files[r.current_copy]:(r.key==="exclusion_review"?exclusionReviewText:exclusionBindingsText),p=fp(body);
    ck("fresh current dependency origin: "+r.key,p.bytes===r.bytes&&p.sha256===r.sha256&&p.git_blob_sha1===r.git_blob_sha1&&r.returned_git_blob_sha1===r.git_blob_sha1);
  }
  ck("all1405 author predicates reproduced",authorReproduction.check_count===1405&&authorReproduction.passed===1405&&authorReproduction.failed.length===0);
  ck("entire author DATA report exact",same(authorReproduction,j("AUTHOR_DATA_CHECKS.json")));
  const ready=j("READINESS.json"),status=j("FINAL_STATUS.json");
  ck("new source and all five dependencies remain source-only",ready.current_target_object===null&&ready.current_target_native_receipt===null&&ready.all_pending_objects_null===true&&status.independent_source_review===null&&status.native_compilation===null&&status.native_object===null);
  ck("author execution counters zero",ready.native_processes===0&&ready.provider_acquisitions===0&&ready.ref_changes===0&&status.models_executed===0&&status.original_endpoints_requested===0&&status.refs_changed===0);
  const readback=JSON.parse(authorReadback);
  ck("author complete readback exact candidate",readback.candidate.commit===candidate&&readback.candidate.tree===rawCommit.tree.sha&&readback.candidate.packet_tree===packet);
  ck("author current120 binding map exact",readback.full_current_map.length===120&&readback.full_current_map.every(r=>{const x=byPath.get(r.path),p=fp(files[r.path]);return !!x&&r.mode===x.mode&&r.bytes===p.bytes&&r.sha256===p.sha256&&r.git_blob_sha1===p.git_blob_sha1;}));
  for(const [label,current,prior,child] of [
    ["root",ancestorTrees.root,ancestorTrees.earlyRoot,"research"],
    ["research",ancestorTrees.research,ancestorTrees.earlyResearch,"checkpoints"],
    ["checkpoints",ancestorTrees.checkpoints,ancestorTrees.earlyCheckpoints,root.split("/").at(-1)]]){
    ck("actual "+label+" tree hash",gitTreeHash(current.tree)===current.sha&&gitTreeHash(prior.tree)===prior.sha);
    const project=v=>v.tree.filter(r=>r.path!==child).map(r=>({path:r.path,mode:r.mode,type:r.type,sha:r.sha}));
    ck("all outside "+label+" entries unchanged",same(project(current),project(prior)));
  }
  ck("actual early five-body packet preserved",ancestorTrees.earlyPacket.truncated===false&&ancestorTrees.earlyPacket.tree.filter(r=>r.type==="blob").length===5&&ancestorTrees.earlyPacket.tree.filter(r=>r.type==="blob").every(r=>{const now=byPath.get(r.path);return !!now&&now.sha===r.sha&&now.mode===r.mode&&now.size===r.size;}));
  return {schema:1,status:checks.every(r=>r.passed)?"PASS_INDEPENDENT_DATA_SOURCE_REVIEW_UNCOMPILED":"FAIL_INDEPENDENT_DATA_SOURCE_REVIEW",candidate,check_count:checks.length,passed:checks.filter(r=>r.passed).length,failed:checks.filter(r=>!r.passed),checks,coverage:{fresh_whole_current_bodies:120,fresh_whole_current_bytes:rows.reduce((n,r)=>n+r.bytes,0),fresh_origin_comparisons:22,accepted_inputs:46,pending_source_dependencies:5,source_nodes:52,project_edges:88,standard_edges:5,exact_copied_spans:29,ancestor_adaptations:3,exact_primary_API_headers:19,public_joint_rows:5},execution:{Lean:0,models:0,controllers:0,helpers:0,original_endpoints:0,ref_mutations:0},qualification:"Pure DATA verification of complete saved text, exact types, provenance and dependency structure. All proof bodies were separately read mathematically; no elaboration, kernel acceptance or finite model evaluation is implied."};
}
