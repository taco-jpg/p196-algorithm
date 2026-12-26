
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


function reviewEight83(files,authority){
 const checks=[];const check=(name,pass,detail=null)=>checks.push({name,pass:!!pass,...(detail===null?{}:{detail})});
 const J=p=>JSON.parse(files[p]), same=(a,b)=>canon(a)===canon(b), hashes={};
 const hp=p=>hashes[p]??(hashes[p]=pins(files[p]));
 const matches=(p,h)=>["bytes","sha256","git_blob_sha1"].every(k=>h[k]===undefined||hp(p)[k]===h[k]);
 const norm=s=>s.replace(/\s+/g,"");
 const sfile="draft/OuterElevenTenEightSixteenEightyThreeSupport.lean.txt",afile="draft/FullTypeAudit.lean.txt";
 const s=files[sfile],a=files[afile],old=files["reference/eight84/Source.lean.txt"],oa=files["reference/eight84/FullTypeAudit.lean.txt"];
 const T=J("PUBLIC_TYPES.json"),D=J("TYPE_DELTA.json"),A=J("API_BINDINGS.json"),L=J("LITERAL_TYPE_EXPANSION.json"),S=J("SOURCE_COMPOSITION.json"),I=J("INPUT_BINDINGS.json"),C=J("EXACT_SOURCE_CLOSURE.json"),AC=J("authority/ACCEPTED_INPUTS43.json"),SD=J("SUPPORT_DELTA.json");
 const namedHeader=(body,name)=>{const mark="theorem "+name,i=body.indexOf(mark),end=body.indexOf(" := by",i);if(i<0||end<0)throw Error("public header missing "+name);return body.slice(i,end);};
 check("standard SHA256 empty vector",sha256(utf8(""))==="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
 check("SHA256 exact abc",sha256(utf8("abc"))==="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
 check("SHA1 exact abc",sha1(utf8("abc"))==="a9993e364706816aba3e25717850c26c9cd0d89d");
 check("complete96 actual source bodies",Object.keys(files).length===96&&authority.rows.length===96);
 for(const row of authority.rows){check("actual Git bytes/mode/blob "+row.path,files[row.path]!==undefined&&hp(row.path).git_blob_sha1===row.sha&&hp(row.path).bytes===row.size&&row.mode==="100644");}
 const localRows=authority.rows.map(x=>({path:x.path,mode:x.mode,bytes:x.size,git_blob_sha1:x.sha})),trees=treeFromFiles(localRows);
 check("actual exact packet root",trees.sha===authority.cfg.packet_tree&&trees.sha===authority.packet_tree.sha);
 for(const [p,t] of Object.entries(trees.trees)){const actual=p===""?authority.packet_tree:authority.packet_tree.tree.find(x=>x.path===p&&x.type==="tree");check("recursive subtree "+(p||"/"),actual?.sha===t.sha);}
 check("actual raw commit tree parent",authority.commit.sha===authority.cfg.commit&&authority.commit.tree.sha===authority.cfg.tree&&authority.commit.parents.length===1&&authority.commit.parents[0].sha===authority.cfg.parent);
 check("exact91 metadata additions",authority.compare.files.length===91&&authority.compare.files.every(x=>x.status==="added"&&x.filename.startsWith(authority.cfg.root+"/")&&hp(x.filename.slice(authority.cfg.root.length+1)).git_blob_sha1===x.sha));
 for(const x of authority.tree_path)check("actual hierarchical parent "+x.segment,x.child?.type==="tree"&&!!x.child.sha);
 check("actual hierarchy ends exact packet",authority.tree_path.at(-1).child.sha===authority.cfg.packet_tree);
 for(const m of ["SOURCE_MANIFEST.json","BODY_BINDINGS.json"]){const j=J(m);for(const r of j.files)check(m+" exact row "+r.path,matches(r.path,r)&&r.mode==="100644");}
 check("manifest excludes only itself",J("SOURCE_MANIFEST.json").files.length===95&&!J("SOURCE_MANIFEST.json").files.some(x=>x.path==="SOURCE_MANIFEST.json"));
 check("body bindings excludes exact two maps",J("BODY_BINDINGS.json").files.length===94&&same(J("BODY_BINDINGS.json").excluded_self_referential_files,["BODY_BINDINGS.json","SOURCE_MANIFEST.json"]));
 check("frozen source pin",hp(sfile).bytes===41744&&hp(sfile).sha256==="eb52df4d723111645ec973af39cc21b6fb97e0f912ec201161f4da5d6c65ecb6");
 check("frozen literal audit pin",hp(afile).bytes===19501&&hp(afile).sha256==="344047e61040d4ec94164ef4231a2a35145f968c27daf05f8d27a6fe99fe7404");
 const pubName=T.endpoint.split(".").at(-1),header=namedHeader(s,pubName),literal=header.slice(("theorem "+pubName).length);
 check("complete exact public header",header===T.full_source_header&&header===D.source_header_after);
 check("complete exact source type",literal===T.full_source_type&&literal===L.source_type);
 const oldHead=namedHeader(old,D.old_endpoint),oldType=oldHead.slice(("theorem "+D.old_endpoint).length);
 check("old full source header actual",oldHead===D.source_header_before);
 const tel=literal.slice(0,literal.indexOf(" :\n")+2),oldTel=oldType.slice(0,oldType.indexOf(" :\n")+2);
 check("same exact original telescope",tel===oldTel);
 const names=[...tel.matchAll(/\(([A-Za-z][A-Za-z0-9_]*)\s*:/g)].map(x=>x[1]);
 check("original17 binders",same(names,["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]));
 check("original14 premises",names.filter(x=>x.startsWith("h")).length===14&&T.original_binders===17&&T.original_premises===14);
 const branch="    columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 16 →";
 check("same five branch implications",literal.includes(branch)&&oldType.includes(branch)&&T.conclusion_implications===5&&D.new_hypotheses===0);
 let typeForward=oldHead.replace(D.old_endpoint,()=>D.new_endpoint),typeInverse=header.replace(D.new_endpoint,()=>D.old_endpoint);
 for(const [n,e] of D.source_insertions.entries()){check("source insertion unique "+n,typeForward.split(e.before).length===2);typeForward=typeForward.replace(e.before,()=>e.after);}
 for(const [n,e] of [...D.source_insertions].reverse().entries()){check("source inverse unique "+n,typeInverse.split(e.after).length===2);typeInverse=typeInverse.replace(e.after,()=>e.before);}
 check("both exact additive source changes",D.source_insertions.length===2&&typeForward===header&&typeInverse===oldHead);
 let auditForward=oa.replaceAll(D.old_module,D.new_module).replaceAll(D.old_endpoint,D.new_endpoint);
 let auditInverse=a.replaceAll(D.new_module,D.old_module).replaceAll(D.new_endpoint,D.old_endpoint);
 for(const [n,e] of D.audit_insertions.entries()){check("audit insertion unique "+n,auditForward.split(e.before).length===2);auditForward=auditForward.replace(e.before,()=>e.after);}
 for(const [n,e] of [...D.audit_insertions].reverse().entries()){check("audit inverse unique "+n,auditInverse.split(e.after).length===2);auditInverse=auditInverse.replace(e.after,()=>e.before);}
 check("exact complete old audit recovered",D.audit_insertions.length===2&&auditForward===a&&auditInverse===oa);
 const ai=a.indexOf("example")+7,ae=a.indexOf(" := by",ai),al=a.slice(ai,ae);
 check("complete literal type exact",al===T.full_literal_audit_type&&al===L.literal_type&&a===T.full_audit_text);
 check("literal/source leading LF",al.startsWith("\n")&&literal.startsWith("\n"));
 check("full direct audit endpoint",a.includes("exact "+T.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
 const imports=b=>[...b.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]);
 check("one pending direct import",same(imports(s),[D.old_module])&&same(imports(a),[T.module]));
 check("source options exact",same([...s.matchAll(/^set_option .+$/gm)].map(x=>x[0]),S.source_option_and_imports.options)&&same([...old.matchAll(/^set_option .+$/gm)].map(x=>x[0]),S.source_option_and_imports.options));
 const sc=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 check("no sorry/admit/axiom/native tactic",!/\b(sorry|admit|axiom|native_decide|run_tac|run_cmd|unsafe|noncomputable)\b/.test(sc));
 check("no previous failing whole-context simp",!/\bsimp_all\b|\bby_contra\b|Eq\.(?:le|ge)\b/.test(sc));
 check("sole public theorem",same([...s.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]),[pubName]));
 function definition(body,name){const i=body.indexOf("def "+name),colon=body.indexOf(":=",i);if(i<0||colon<0)throw Error("definition missing "+name);const tail=body.slice(colon+2),m=/\n\n(?=(?:private |theorem |def |instance |\/--|\/-!|#|end ))/.exec(tail);return{header:body.slice(i,colon),body:(m?tail.slice(0,m.index):tail).trim(),offset:i};}
 for(const [n,d] of L.definitions.entries()){
   const api=A.predicate_definitions.find(x=>x.name===d.name),df=definition(files[api.current_packet_source.path],d.name);
   check("literal predicate "+n+" actual full definition",df.header===d.exact_header&&df.body===d.exact_body&&df.header===api.exact_header&&df.body===api.exact_body);
   check("literal predicate "+n+" provider pin",matches(api.current_packet_source.path,api.current_packet_source));
 }
 const newDef=definition(s,"SixteenEleventhEightyThreeSupport"),oldDef=definition(old,"SixteenEleventhEightyFourSupport");
 function supportRows(body){const groups=[...body.matchAll(/\(w = (\d+) ∧ q = (\d+) ∧/g)],out=[];for(let i=0;i<groups.length;i++){const g=groups[i],part=body.slice(g.index,(groups[i+1]?.index??body.length));for(const z of part.matchAll(/\(z = (\d+) ∧ s = (\d+)\)/g))out.push([Number(g[1]),Number(g[2]),Number(z[1]),Number(z[2])]);}return{groups:groups.length,rows:out};}
 const nr=supportRows(newDef.body),orr=supportRows(oldDef.body),newSet=new Set(nr.rows.map(canon)),oldSet=new Set(orr.rows.map(canon));
 check("twelve literal support groups",nr.groups===12&&orr.groups===12);
 check("exact83 unique rows",nr.rows.length===83&&newSet.size===83&&same(nr.rows,T.support_rows)&&same(nr.rows,SD.new_rows));
 check("exact84 original rows",orr.rows.length===84&&oldSet.size===84&&same(orr.rows,SD.old_rows));
 check("exact singleton deletion",same(orr.rows.filter(x=>!newSet.has(canon(x))),[[17,16,18,9]])&&nr.rows.every(x=>oldSet.has(canon(x)))&&same(SD.removed_rows,[[17,16,18,9]])&&SD.added_rows.length===0);
 const group=SD.one_group_inverse;
 check("exact support one group forward",oldDef.body.replace(group.before.trimStart(),()=>group.after.trimStart())===newDef.body);
 check("exact support one group inverse",newDef.body.replace(group.after.trimStart(),()=>group.before.trimStart())===oldDef.body);
 const termMap={w:"(columnSum d L 10)",q:"(Q (columnSum d L) L 9)",z:"(columnSum d L 11)",s:"(Q (columnSum d L) L 10)"};
 const expanded="("+newDef.body.replace(/\b(w|q|z|s)\b/g,x=>termMap[x])+")";
 const firstAudit=D.audit_insertions[0],newInsert=firstAudit.after.slice(0,-firstAudit.before.length).trim();
 check("independently expanded new predicate literal",norm(newInsert)===norm(expanded+" ∧"));
 check("retained old full audit independently reviewed",J("reference/eight84/INDEPENDENT_SOURCE_REVIEW.json").status==="PASS_UNCOMPILED"&&matches("reference/eight84/FullTypeAudit.lean.txt",J("reference/eight84/INDEPENDENT_SOURCE_REVIEW.json").audit));
 check("seventeen branch now only z16 or17",same(nr.rows.filter(x=>x[0]===17),[[17,16,16,9],[17,16,17,9]]));
 check("same original A/P existential and all old conclusions",D.source_insertions.every(x=>x.after.endsWith(x.before))&&typeInverse===oldHead&&literal.includes("(∃ (a p : Nat → Nat) (V W : Nat)")&&literal.includes("Canonical (orbit 196 (t - 2)) a V ∧ Canonical (orbit 196 (t - 1)) p W"));
 for(const r of S.copied_private_declarations){
   const b=files[r.source_path],i=b.indexOf(r.exact_text),k=s.indexOf(r.exact_text);
   check("copied private full bytes "+r.name,i>=0&&k>=0&&pins(r.exact_text).sha256===r.sha256&&pins(r.exact_text).git_blob_sha1===r.git_blob_sha1&&pins(r.exact_text).bytes===r.bytes);
   check("copied private exact offsets "+r.name,utf8(b.slice(0,i)).length===r.source_start_utf8_byte&&utf8(s.slice(0,k)).length===r.target_start_utf8_byte);
 }
 check("exact19 copied declarations",S.copied_private_declarations.length===19);
 const declarations=[...s.matchAll(/^(private )?(def|theorem) ([A-Za-z0-9_]+)/gm)];
 check("all43 declaration identities enumerated",declarations.length===43&&S.all_declarations.length===43);
 function textBytesAt(i,bytes){let end=i,used=0;while(end<s.length&&used<bytes){const cp=s.codePointAt(end),w=cp>65535?2:1;used+=cp<128?1:cp<2048?2:cp<65536?3:4;end+=w;}if(used!==bytes)throw Error("byte boundary");return s.slice(i,end);}
 for(const r of S.all_declarations){const d=declarations.find(x=>x[3]===r.name);check("whole declaration hash "+r.name,!!d&&pins(textBytesAt(d.index,r.bytes)).sha256===r.sha256&&pins(textBytesAt(d.index,r.bytes)).git_blob_sha1===r.git_blob_sha1);}
 for(const [n,r] of A.headers.entries()){
   const b=files[r.current_packet_source.path],i=b.indexOf(r.exact_header);
   check("API provider "+n+" "+r.name,matches(r.current_packet_source.path,r.current_packet_source));
   check("API exact named header "+n+" "+r.name,i>=0&&r.exact_header.includes("theorem "+r.name)&&pins(r.exact_header).sha256===r.header_pin.sha256);
   check("API exact byte offset "+n+" "+r.name,utf8(b.slice(0,i)).length===r.start_utf8_byte);
 }
 check("fifteen complete API headers",A.headers.length===15);
 check("43 complete accepted rows untouched",I.inputs.length===43&&same(I.inputs,AC.imports));
 check("43 providers and authority untouched",same(I.providers,AC.providers)&&same(I.authority,AC.authority));
 check("accepted manifest pins exact",matches("authority/ACCEPTED_INPUTS43.json",I.accepted_manifest)&&matches("authority/ACCEPTED_INPUTS43.json",C.accepted_authority));
 for(const [i,r] of I.inputs.entries()){for(const k of Object.keys(r))check("accepted"+i+" field "+k,same(r[k],AC.imports[i][k]));const p="reference/accepted_sources/"+r.module.replaceAll(".","/")+".lean.txt";check("accepted"+i+" full source pin",matches(p,r.source));check("accepted"+i+" actual imports",same(imports(files[p]),r.imports));}
 const sourceMap={
 "P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSixteen":["reference/pending16/OriginalSource.lean.txt","reference/pending16/INDEPENDENT_SOURCE_REVIEW.json","reference/pending16/FullTypeAudit.lean.txt"],
 "P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSixteenEleventh":["reference/pending87/Source.lean.txt","reference/pending87/INDEPENDENT_SOURCE_REVIEW.json","reference/pending87/FullTypeAudit.lean.txt"],
 "P196.Actual196NongrowthAdjacency.OuterElevenTenEightSixteenEightyFiveSupport":["reference/pending85/Source.lean.txt","reference/pending85/INDEPENDENT_SOURCE_REVIEW.json","reference/pending85/FullTypeAudit.lean.txt"],
 "P196.Actual196NongrowthAdjacency.OuterElevenTenEightSixteenEightyFourSupport":["reference/eight84/Source.lean.txt","reference/eight84/INDEPENDENT_SOURCE_REVIEW.json","reference/eight84/FullTypeAudit.lean.txt"]};
 check("exact4 pending dependencies",I.pending_inputs.length===4&&C.pending_inputs===4);
 for(const r of I.pending_inputs){const [sp,rp,ap]=sourceMap[r.module],rv=J(rp);check("pending source "+r.module,matches(sp,r.source)&&matches(sp,rv.source));check("pending exact imports "+r.module,same(imports(files[sp]),r.imports));check("pending genuine review "+r.module,rv.schema===1&&rv.status==="PASS_UNCOMPILED"&&rv.module===r.module&&same(rv.exact_source_scope,{new_modules:1,endpoints:1})&&matches(ap,rv.audit));check("pending no admitted object "+r.module,r.native_acceptance===null&&!r.object);}
 const nodes=C.nodes,by=new Map(nodes.map(x=>[x.module,x]));
 check("exact48 graph nodes",nodes.length===48&&by.size===48&&C.counts.nodes===48);
 const pe=[],se=[];for(const n of nodes)for(const d of n.imports)(d==="Std"?se:pe).push({from:n.module,to:d});
 check("exact84 project and5 Std edges",pe.length===84&&se.length===5&&same(pe,C.project_edges)&&same(se,C.standard_edges));
 for(const r of I.inputs){const n=by.get(r.module);check("graph accepted authority "+r.module,!!n&&Object.keys(r).every(k=>same(n[k],r[k])));}
 for(const r of I.pending_inputs)check("graph pending exact "+r.module,same(by.get(r.module),r));
 check("graph target exact",same(by.get(T.module),I.new_target)&&C.target===T.module);
 const pos=new Map(C.topological_order.map((n,i)=>[n,i]));check("topological exact set",pos.size===48&&nodes.every(x=>pos.has(x.module)));
 for(const e of pe)check("topological edge "+e.from+" -> "+e.to,pos.has(e.to)&&pos.get(e.to)<pos.get(e.from));
 const seen=new Set();function visit(m){if(m==="Std"||seen.has(m))return;seen.add(m);for(const d of by.get(m)?.imports||[])visit(d);}visit(T.module);check("actual full reachable closure",seen.size===48&&nodes.every(x=>seen.has(x.module)));
 const B=J("CURRENT_PENDING_REPAIR_COMPATIBILITY.json"),cr=J("reference/current_pending_repair2/INDEPENDENT_SOURCE_REVIEW.json"),os=files["reference/pending16/OriginalSource.lean.txt"],cs=files["reference/current_pending_repair2/Source.lean.txt"];
 check("current pending implementation exact",matches("reference/current_pending_repair2/Source.lean.txt",B.current_source)&&matches("reference/current_pending_repair2/Source.lean.txt",cr.source)&&matches("reference/current_pending_repair2/INDEPENDENT_SOURCE_REVIEW.json",B.current_genuine_review));
 const ep=cr.endpoint.split(".").at(-1);check("historical/current implementation full header exact",namedHeader(os,ep)===namedHeader(cs,ep));
 check("historical/current full audit exact",files["reference/pending16/FullTypeAudit.lean.txt"]===files["reference/current_pending_repair2/FullTypeAudit.lean.txt"]);
 check("historical/current support definition exact",same(definition(os,"SixteenTenthSupport").body,definition(cs,"SixteenTenthSupport").body));
 check("current implementation admission stays absent",B.current_native_acceptance===null&&cr.status==="PASS_UNCOMPILED");
 check("old source and replay counters zero",I.old_source_compilations===0&&I.old_replays===0&&I.original_artifact_acquisitions===0);
 for(const r of J("SOURCE_ORIGINS.json").records)check("complete historical source alias "+r.packet_path,matches(r.packet_path,r.current_identity)&&["bytes","sha256","git_blob_sha1"].every(k=>r.origin[k]===undefined||r.origin[k]===hp(r.packet_path)[k]));
 for(const r of authority.origin_reads.filter(x=>x.pass))check("fresh complete origin comparison "+r.alias,r.pass);
 check("all nine targeted authority comparisons resolved",new Set(authority.origin_reads.filter(x=>x.pass).map(x=>x.alias)).size===9);
 check("all96 actual complete independent reads",authority.reads.length===96&&authority.reads.every(x=>x.pass));
 check("same witness saved and reused",s.includes("have hHistorySaved := hHistory")&&s.includes("hU10eq hU11eq hw hz")&&s.includes("hSeventeenBound,hEighteenExcluded,hCuts,hHistorySaved"));
 check("single current prior endpoint application",(s.match(/OuterElevenTenEightSixteenEightyFourSupport\.actual196_0001000_ten_eight_four_nine_sixteen_eighty_four/g)||[]).length===1);
 check("same actual cut explicit contradiction",s.includes("(hCutZero.symm.trans hCutOne)")&&s.includes("carry (columnSum d L) (L - 12) = 0")&&s.includes("carry U (L - 12) = 1"));
 const failures=checks.filter(x=>!x.pass);
 return {schema:1,status:failures.length?"INDEPENDENT_DATA_CHECKS_HAVE_FAILURES":"PASS_INDEPENDENT_SOURCE_DATA_CHECKS_UNCOMPILED",checks:checks.length,all_pass:failures.length===0,failed:failures.length,results:checks,source:hp(sfile),audit:hp(afile),support:{old:orr.rows,new:nr.rows,removed:[[17,16,18,9]],new_predicate_expansion:expanded},complete_source_type:literal,complete_literal_audit_type:al,public_telescope:tel,graph:{nodes:48,project_edges:84,standard_edges:5},execution:{Lean:0,model:0,controller:0,helper:0,original_provider:0,refs:0},qualification:"DATA checks validate exact bodies, declarations, type expansion and authority. Mathematical proof review is documented separately; source remains uncompiled."};
}
