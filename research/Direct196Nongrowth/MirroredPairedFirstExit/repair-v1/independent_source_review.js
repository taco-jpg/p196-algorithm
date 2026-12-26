
function utf8(s){let n=0;for(const c of s){const v=c.codePointAt(0);n+=v<128?1:v<2048?2:v<65536?3:4;}const a=new Uint8Array(n);let i=0;for(const c of s){const v=c.codePointAt(0);if(v<128)a[i++]=v;else if(v<2048){a[i++]=192|(v>>6);a[i++]=128|(v&63);}else if(v<65536){a[i++]=224|(v>>12);a[i++]=128|((v>>6)&63);a[i++]=128|(v&63);}else{a[i++]=240|(v>>18);a[i++]=128|((v>>12)&63);a[i++]=128|((v>>6)&63);a[i++]=128|(v&63);}}return a;}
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

function pinText(s){const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)}}


function withoutComments(s) {
 let out="",depth=0,i=0;
 while(i<s.length){if(s.slice(i,i+2)==="/-"){depth++;i+=2;}else if(depth&&s.slice(i,i+2)==="-/"){depth--;i+=2;}else if(depth){out+=s[i]==="\n"?"\n":" ";i++;}else if(s.slice(i,i+2)==="--"){let e=s.indexOf("\n",i);i=e<0?s.length:e;}else out+=s[i++];}
 if(depth)throw Error("Unclosed block comment");return out;
}
function declarations(source){
 const clean=withoutComments(source),matches=[...clean.matchAll(/^(?:(private)\s+)?(def|theorem)\s+([A-Za-z_][A-Za-z_0-9']*)\b/gm)],out={};
 for(let i=0;i<matches.length;i++){const m=matches[i];let body=clean.slice(m.index+m[0].length,i+1<matches.length?matches[i+1].index:clean.length);const stop=/^#print axioms |^end /m.exec(body);if(stop)body=body.slice(0,stop.index);let header,proof;
 if(m[2]==="def"){const at=body.indexOf(":=");if(at<0)throw Error("Missing definition");header=body.slice(0,at);proof=body.slice(at+2);}
 else{const at=/\s:=\s*by\b/.exec(body);if(!at)throw Error("Missing theorem proof "+m[3]);header=body.slice(0,at.index);proof="by"+body.slice(at.index+at[0].length);}
 out[m[3]]={private:!!m[1],kind:m[2],header:header.trim(),body:proof.trim(),raw:(m[0]+body.trimEnd())};}
 return out;
}
function rawDeclaration(source,name){
 const ms=[...source.matchAll(/^(?:private\s+)?(?:def|theorem)\s+([A-Za-z_][A-Za-z_0-9']*)\b/gm)],i=ms.findIndex(m=>m[1]===name);if(i<0)throw Error("Missing declaration "+name);
 let raw=source.slice(ms[i].index,i+1<ms.length?ms[i+1].index:source.length);const stop=/^#print axioms |^end /m.exec(raw);if(stop)raw=raw.slice(0,stop.index);return raw.trimEnd();
}
function splitHeader(header){
 const binders=[];let i=0;
 while(i<header.length){while(/\s/.test(header[i]||"")&&i<header.length)i++;if(header[i]===":")return{binders,goal:header.slice(i+1).trim()};
 if(header[i]!=="(")throw Error("Explicit binder expected "+header.slice(i,i+70));let start=++i,depth=1;while(i<header.length&&depth){depth+=(header[i]==="(")-(header[i]===")");i++;}if(depth)throw Error("Unclosed binder");const group=header.slice(start,i-1),colon=group.indexOf(":");if(colon<0)throw Error("Binder colon");for(const name of group.slice(0,colon).trim().split(/\s+/))binders.push([name,group.slice(colon+1).trim()]);}
 throw Error("Missing result colon");
}
const PRECEDENCE={"→":10,"∨":20,"∧":25,"=":40,"≠":40,"≤":40,"≥":40,"<":40,">":40,"+":60,"-":60,"*":70,"/":70,"%":70};
const RIGHT_ASSOC=new Set(["→","∨","∧"]);
function lexExpression(source){
 source=source.replace(/(\blet\s+[A-Za-z_]\w*\s*:=[^\n]*)(\n|$)/g,"$1;$2");
 const re=/\s+|[A-Za-z_][A-Za-z_0-9'.]*|[0-9]+|:=|[(){}\[\],;:→∀∃∧∨¬=≠≤≥<>+*/%\-]/g,t=[];let pos=0,m;
 while((m=re.exec(source))){if(m.index!==pos)throw Error("Unsupported expression syntax "+JSON.stringify(source.slice(pos,m.index)));pos=re.lastIndex;if(!/^\s+$/.test(m[0]))t.push(m[0]);}
 if(pos!==source.length)throw Error("Unparsed expression suffix "+source.slice(pos));return t;
}
class ExprParser{
 constructor(s){this.tokens=lexExpression(s);this.i=0;}
 peek(){return this.tokens[this.i]??null;}
 take(expected){const t=this.peek();if(expected!==undefined&&t!==expected)throw Error("Expected "+expected+" got "+t+" near "+this.tokens.slice(Math.max(0,this.i-5),this.i+10));this.i++;return t;}
 atomStart(){const t=this.peek();return t==="("||(t!==null&&/^(?:[A-Za-z_][A-Za-z_0-9'.]*|[0-9]+)$/.test(t)&&t!=="let"&&t!=="in");}
 parse(minimum=0){let t=this.take(),left;
 if(t==="("){left=this.parse();this.take(")");}
 else if(t==="∀"||t==="∃"){const names=[];while(this.peek()!==","){const n=this.take();if(!n||!/^[A-Za-z_]\w*$/.test(n))throw Error("Untyped quantifier expected");names.push(n);}this.take(",");left=this.parse();for(const n of names.reverse())left=[t,n,left];}
 else if(t==="let"){const n=this.take();this.take(":=");const v=this.parse();this.take(";");left=["let",n,v,this.parse()];}
 else if(t==="¬")left=["not",this.parse(31)];
 else if(t!==null&&/^(?:[A-Za-z_][A-Za-z_0-9'.]*|[0-9]+)$/.test(t))left=["id",t];
 else throw Error("Expression atom expected "+t);
 while(this.peek()!==null){if(this.atomStart()&&90>=minimum){left=["app",left,this.parse(91)];continue;}const op=this.peek(),prec=PRECEDENCE[op]??-1;if(prec<minimum)break;this.take();left=[op,left,this.parse(RIGHT_ASSOC.has(op)?prec:prec+1)];}
 return left;}
 whole(){const e=this.parse();if(this.i!==this.tokens.length)throw Error("Trailing tokens "+this.tokens.slice(this.i));return e;}
}
function parseExpr(s){return new ExprParser(s).whole();}
function flattenApplication(e){const a=[];while(e[0]==="app"){a.push(e[2]);e=e[1];}return[e,a.reverse()];}
function normalize(e,defs,env={},depth=0,counter={n:0}){
 if(depth>1500)throw Error("Unexpected recursive expansion");
 if(e[0]==="id")return Object.hasOwn(env,e[1])?env[e[1]]:e;
 if(e[0]==="let"){const next={...env,[e[1]]:normalize(e[2],defs,env,depth+1,counter)};return normalize(e[3],defs,next,depth+1,counter);}
 if(e[0]==="∀"||e[0]==="∃"){const unique="$q"+counter.n++;return[e[0],unique,normalize(e[2],defs,{...env,[e[1]]:["id",unique]},depth+1,counter)];}
 if(e[0]==="app"){let[head,args]=flattenApplication(e);args=args.map(a=>normalize(a,defs,env,depth+1,counter));if(head[0]==="id"&&Object.hasOwn(defs,head[1])){const[names,body]=defs[head[1]];if(args.length>=names.length){const local=Object.fromEntries(names.map((n,i)=>[n,args[i]]));let out=normalize(body,defs,local,depth+1,counter);for(const a of args.slice(names.length))out=["app",out,a];return out;}}
 let out=normalize(head,defs,env,depth+1,counter);for(const a of args)out=["app",out,a];return out;}
 return[e[0],...e.slice(1).map(x=>normalize(x,defs,env,depth+1,counter))];
}
function alpha(e,bound=[]){if(e[0]==="id"){const i=[...bound].reverse().indexOf(e[1]);return i<0?e:["bound",i];}if(e[0]==="∀"||e[0]==="∃")return[e[0],alpha(e[2],[...bound,e[1]])];return[e[0],...e.slice(1).map(x=>alpha(x,bound))];}
function normal(s,defs={}){return alpha(normalize(parseExpr(s),defs));}
function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function definitionMap(entries){const out={};for(const {source,namespace}of entries){for(const[name,d]of Object.entries(declarations(source))){if(d.kind!=="def")continue;const bind=splitHeader(d.header).binders.map(x=>x[0]);const v=[bind,parseExpr(d.body)];out[name]=v;if(namespace){out[namespace+"."+name]=v;out[namespace.split(".").pop()+"."+name]=v;}}}return out;}
function publicParts(source){const d=declarations(source),out={};for(const[n,v]of Object.entries(d))if(v.kind==="theorem"&&!v.private){const raw=rawDeclaration(source,n),m=new RegExp("^theorem "+n+"\\n").exec(raw);if(!m)throw Error("Public format");const at=raw.indexOf(" := by\n",m[0].length),header=raw.slice(m[0].length,at);let depth=0,colon=-1;for(let i=0;i<header.length;i++){depth+=(header[i]==="(")-(header[i]===")");if(header[i]===":"&&depth===0){colon=i;break;}}if(colon<0)throw Error("Public colon");out[n]={name:n,header,arguments:header.slice(0,colon).trimEnd(),goal:header.slice(colon+2),proof:raw.slice(at+" := by\n".length),...splitHeader(header)};}return out;}
function auditParts(example){const s=example.replace(/^example\n/,""),at=s.indexOf(" := by\n");if(at<0)throw Error("Audit proof");const header=s.slice(0,at),x=splitHeader(header);return{header,...x,proof:s.slice(at+" := by\n".length)};}
function wrappedConjunction(goal){const s=goal.trim();let depth=0,end=-1;if(s[0]!=="(")throw Error("Expected wrapped conjunction");for(let i=0;i<s.length;i++){depth+=(s[i]==="(")-(s[i]===")");if(depth===0){end=i;break;}}const tail=s.slice(end+1).trim();if(!tail.startsWith("∧ (")||!tail.endsWith(")"))throw Error("Expected second conjunct");return[s.slice(1,end).trim(),tail.slice(3,-1).trim()];}
function splitOp(e,op){return e[0]===op?[e[1],...splitOp(e[2],op)]:[e];}


function reviewPairedFirstExitRepair(I, programPin) {
 const results=[]; const ck=(name,passed,evidence)=>{results.push({name,passed:!!passed,...(evidence===undefined?{}:{evidence})});if(!passed)throw Error(name);};
 const cp=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const P=JSON.parse(I.packet),F=P.files,O=JSON.parse(F["history/ORIGINAL_SOURCE_PACKET.json"].content),OF=O.files,R=JSON.parse(F["REPAIR.json"].content),M=JSON.parse(F["ENDPOINTS.json"].content),OM=JSON.parse(OF["ENDPOINTS.json"].content),prior=JSON.parse(I.prior_review);
 const source=F["ElevenFiveFourMirroredPairedFirstExit.lean.txt"].content,old=F["history/OriginalPairedFirstExit.lean.txt"].content,audit=F["ImportedAudit.lean.txt"].content;
 ck("exact current packet",eq(pinText(I.packet),{bytes:757048,sha256:"e8a424760e03ba47d5368e140736ae9a0a7b6540925d2346d7eea971fb0f9555",git_blob:"3599425065f6e3dd800906564569e9830c2bf404"}));
 ck("repair source-only schema",P.schema==="p196-complete-source-repair-packet-v1"&&P.status==="SOURCE_REPAIR_R1_NATIVE_PENDING");
 ck("all20 final repair files",Object.keys(F).length===20);
 for(const[n,f]of Object.entries(F))ck("current file "+n,eq(pinText(f.content),cp(f)),cp(f));
 ck("full original packet retained",eq(pinText(F["history/ORIGINAL_SOURCE_PACKET.json"].content),cp(R.original_packet))&&R.original_packet.git_blob==="eca72f176ffb3403ccc0304a75ca315cc77fd342");
 for(const[n,f]of Object.entries(OF))ck("original retained file "+n,eq(pinText(f.content),cp(f)),cp(f));
 ck("original source duplicated exactly",old===OF["ElevenFiveFourMirroredPairedFirstExit.lean.txt"].content&&eq(pinText(old),R.original_source));
 ck("current source pin",eq(pinText(source),R.source)&&R.source.bytes===12276&&R.source.sha256==="b26ed88f6e74e797771b58c1bdaf33b33b26f0beb03860ab40862f05e59daae0");
 const replacements=[["    induction d using Nat.strong_induction_on with\n","    induction d using Nat.strongRecOn with\n"],["    | h d ih =>\n","    | ind d ih =>\n"]];
 ck("exact two recorded replacements",eq(R.replacements,replacements.map(([before,after])=>({before,after}))));
 let made=old;for(let i=0;i<2;i++){const[a,b]=replacements[i];ck("unique forward "+i,made.split(a).length===2);made=made.replace(a,b);}
 ck("whole forward source exact",made===source);for(let i=1;i>=0;i--){const[a,b]=replacements[i];ck("unique inverse "+i,made.split(b).length===2);made=made.replace(b,a);}
 ck("whole inverse source exact",made===old);
 ck("six-byte reduction",pinText(source).bytes-pinText(old).bytes===-6&&R.source_byte_delta===-6);
 ck("audit whole identity",audit===OF["ImportedAudit.lean.txt"].content&&eq(pinText(audit),R.audit)&&R.audit.bytes===6714);
 ck("metadata current source and audit",eq(M.source,R.source)&&eq(M.audit,R.audit));
 for(const key of ["module","imports","endpoints","full_endpoints","argument_counts","audit_layout","audit_header","type_examples"])ck("metadata retained "+key,eq(M[key],OM[key]));
 const ds=declarations(source),od=declarations(old);ck("declaration names unchanged",eq(Object.keys(ds),Object.keys(od)));
 const publicTypes=[];
 for(const[name,d]of Object.entries(ds)){const q=od[name];ck("declaration header "+name,d.kind===q.kind&&d.private===q.private&&d.header===q.header);
  if(name!=="mirrored_paired_first_non_nine")ck("whole unchanged declaration "+name,rawDeclaration(source,name)===rawDeclaration(old,name));
  if(d.kind==="theorem"&&!d.private){const h=splitHeader(d.header);publicTypes.push({name,arguments:h.binders,complete_header:d.header});}
 }
 ck("two endpoints12/20",eq(publicTypes.map(x=>x.arguments.length),[12,20])&&P.full_endpoints===2&&eq(P.arguments,[12,20]));
 ck("first room theorem unchanged",rawDeclaration(source,"mirrored_pair_frontier_room")===rawDeclaration(old,"mirrored_pair_frontier_room"));
 ck("no unsafe source declaration",!/\bsorry\b|\badmit\b|^axiom\s|native_decide|unsafe\s/m.test(withoutComments(source)));
 ck("Std recursor actually used",source.includes("induction d using Nat.strongRecOn with\n    | ind d ih =>")&&!source.includes("Nat.strong_induction_on"));
 const foundation=OF["context/Foundation.lean.txt"].content,E=JSON.parse(F["CORE_API_EVIDENCE.json"].content);ck("accepted Foundation exact",eq(pinText(foundation),E.source)&&E.source.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
 ck("six existing Core contexts",E.excerpts.length===6);
 for(const e of E.excerpts){ck("literal Foundation context line"+e.line,eq(foundation.split("\n").slice(e.line-1,e.line-1+e.lines.length),e.lines));ck("Core recursor and constructor line"+e.line,e.lines[0].includes("Nat.strongRecOn")&&e.lines[1].includes("| ind "));}
 const theorem=ds.mirrored_paired_first_non_nine.body;
 ck("same universally quantified motive",theorem.includes("have hgo : ∀ d b, selected-(b+1)=d →")&&theorem.includes("intro d\n    induction d using Nat.strongRecOn with\n    | ind d ih =>\n      intro b hSize hAt hCursor hFrom"));
 ck("same strict decreasing IH call",theorem.includes("have hDrop : selected-((b+2)+1)<d :=")&&theorem.includes("ih (selected-((b+2)+1)) hDrop (b+2) rfl hNextFrame\n            hNextBefore (advance_start start b hFrom)"));
 ck("same terminal and selected witness",theorem.includes("exact ⟨hSelected,hgo (selected-(k+1)) k rfl hFrame hBefore hStart⟩")&&ds.MirroredPairedStop.body===od.MirroredPairedStop.body&&ds.MirroredSelectedExit.body===od.MirroredSelectedExit.body);
 const C=JSON.parse(F["CONSTRUCTION.json"].content),B=new Function(F["build_source.mjs"].content.replace("export function build","function build")+";return build;")(),built=B(C);
 ck("source builder exact",built.source===source);ck("both audit renderers exact",built.audit===audit&&audit===M.audit_header+M.type_examples.join("\n")+"\n"+M.endpoints.map(x=>"#print axioms "+x).join("\n")+"\n");
 const defs=definitionMap([{source,namespace:M.module}]),pub=publicParts(source);
 for(let i=0;i<2;i++){const a=auditParts(M.type_examples[i]),d=pub[M.endpoints[i].split(".").pop()];ck("full audit binder names"+i,eq(a.binders.map(x=>x[0]),d.binders.map(x=>x[0])));
  for(let j=0;j<d.binders.length;j++)ck("full audit binder type"+i+"/"+j,same(normal(a.binders[j][1],defs),normal(d.binders[j][1],defs)));
  ck("full expanded audit conclusion"+i,same(normal(a.goal,defs),normal(d.goal,defs)));
 }
 ck("prior independent225 review exact",eq(pinText(I.prior_review),{bytes:44080,sha256:"96b46d005a828ec0c13a11a70c4f0554722c2422437e884132ab2d234b38f85b",git_blob:"b14423bf8640f1cdb340a8721f2eb190334818c9"}));
 ck("prior authority original bytes",prior.checks===225&&prior.findings_count===22&&eq(prior.source,R.original_source)&&eq(prior.audit,R.audit)&&prior.packet.git_blob===R.original_packet.git_blob);

 const failure=JSON.parse(F["ORIGINAL_FAILURE.json"].content),root=JSON.parse(F["failure/ROOT_FAILURE_REPORT.json"].content);
 ck("whole original saved Git log exact",eq(pinText(I.original_whole_log),failure.original_whole_log));
 const marker="P196_R91_MIRRORED_PAIRED_TERMINAL_BYTES_V1 ";const frames=I.original_whole_log.split("\n").filter(l=>l.includes(marker)).map(l=>{const a=l.slice(l.indexOf(marker)+marker.length),at=a.indexOf(" ");return{kind:a.slice(0,at),data:JSON.parse(a.slice(at+1))};});
 const prefix="r91-mirrored-paired-terminal-run/modules/00-ElevenFiveFourMirroredPairedFirstExit/evidence/";
 const decode=s=>{const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",clean=s.replace(/=+$/,"");let n=0,bits=0,out="";for(const c of clean){const v=alphabet.indexOf(c);if(v<0)throw Error("Bad base64");n=(n<<6)|v;bits+=6;if(bits>=8){bits-=8;out+=String.fromCharCode((n>>bits)&255);}}return out;};
 for(const name of ["compile.log","compile.json"]){const path=prefix+name,related=frames.filter(f=>f.data.path===path),begin=related.filter(f=>f.kind==="FILE_BEGIN"),end=related.filter(f=>f.kind==="FILE_END"),chunks=related.filter(f=>f.kind==="CHUNK").sort((a,b)=>a.data.index-b.data.index);
  ck("original frame envelope "+name,begin.length===1&&end.length===1&&begin[0].data.status==="EXACT"&&end[0].data.status==="EXACT"&&chunks.length===begin[0].data.chunks);
  for(let k=0;k<chunks.length;k++){const c=chunks[k].data;ck("original chunk "+name+"/"+k,c.index===k&&pinText(decode(c.data_base64)).bytes===c.bytes&&pinText(decode(c.data_base64)).sha256===c.sha256);}
  const decoded=chunks.map(c=>decode(c.data.data_base64)).join("");ck("original exact decoded "+name,decoded===F["failure/"+name].content&&pinText(decoded).bytes===begin[0].data.bytes&&pinText(decoded).sha256===begin[0].data.sha256&&end[0].data.sha256===begin[0].data.sha256);
 }
 const receipt=JSON.parse(F["failure/compile.json"].content),log=F["failure/compile.log"].content;
 ck("actual observed unavailable constant",log.includes(".lean:221:22: error: unknown constant 'Nat.strong_induction_on'")&&old.split("\n")[220].includes("Nat.strong_induction_on"));
 ck("failed generated sorryAx preserved",log.includes("sorryAx")&&!/\bsorry\b|\badmit\b/.test(withoutComments(source)));
 ck("actual failed source and audit",receipt.source_sha256===R.original_source.sha256&&receipt.audit_source_sha256===R.audit.sha256&&receipt.log_sha256===pinText(log).sha256&&receipt.exit_code===1&&receipt.status==="FAIL");
 ck("actual limits and commands retained",receipt.LEAN_NUM_THREADS==="1"&&receipt.limits.memory_bytes===8589934592&&receipt.limits.cpu_seconds===1200&&receipt.limits.wall_seconds===1200&&receipt.command.includes("-j1")&&receipt.command.includes("-DwarningAsError=true"));
 const absentObjects=frames.filter(f=>f.kind==="FILE_STATUS"&&f.data.path.endsWith(".olean"));
 ck("all three new objects explicitly absent",absentObjects.length===3&&absentObjects.every(f=>f.data.status==="ABSENT"));
 ck("Root failure report exact",eq(pinText(F["failure/ROOT_FAILURE_REPORT.json"].content),cp(failure.root_report))&&failure.root_report.git_blob==="6d3773d7848b3ae41bfb8031d94214b5b4882925");
 ck("root failed prefix not acceptance",root.new_accepted_modules===0&&root.no_object_no_replay_no_full_audit===true&&root.unattempted_modules===2&&failure.custody_commit==="4ed1cab7714d45afd5f2557396f05ce4595de724"&&failure.original_collection.LOG===1&&failure.original_collection.ZIP===0);
 ck("root original log and receipt values",root.failed_compile_log===log&&eq(root.failed_compile,receipt));
 const provisional=JSON.parse(F["history/PROVISIONAL_REPAIR_PACKET.json"].content);
 ck("genuine provisional history retained",provisional.packet.git_blob==="9c01eee378b5605b489750103968cc0da5d1eb12"&&provisional.blob_created===true&&provisional.full_readback===true&&provisional.source_unchanged===true&&provisional.audit_unchanged===true);
 const findings=[
 "The immutable original log independently decodes to the exact468-byte unavailable-constant diagnostic and1162-byte failed compilation receipt. No provider endpoint was acquired.",
 "The repair changes exactly Nat.strong_induction_on to Nat.strongRecOn and branch h to ind; the inverse reproduces every original source byte.",
 "The accepted Foundation text already contains the same Core recursor and ind branch at six pinned locations.",
 "The motive remains universally quantified over the current base. The smaller-rank hypothesis is applied to the same selected-distance expression and the same next paired frame.",
 "Both public types and their12/20 arguments are unchanged. Every private declaration and predicate is exact; the entire first endpoint is exact.",
 "The complete6714-byte full2 audit is unchanged. Both audit renderers and independently normalized full binder/conclusion expressions agree.",
 "The original selected certificate and existential pair witness are retained without a new carry, room, bound or predecessor premise.",
 "Historical225+22 review remains bound to the old source. The present report is an independent narrow observed-error repair review.",
 "All three new objects were explicitly absent in the failed original. The generated sorryAx belongs only to failed elaboration and is not admitted.",
 "Current source/audit metadata and the source builder agree with final359942 packet; provisional9c01 and full eca72 original remain identified.",
 "No Lean, checker, native gate, proof replay, provider-original request, ref, candidate or acceptance action occurred during this review.",
 "Compilation, same-object replay and full2 audit of the corrected source remain pending; no performance or successful-native result is inferred."
 ];
 return{schema:"p196-independent-paired-first-exit-r1-delta-review-v1",status:"PASS_SOURCE_API_DELTA_ONLY_NATIVE_PENDING",reviewer:"/root/verification_route",author:"/root/direct196_frontier",delegation:{owner:"/root",scope:"Two-literal observed-error repair; existing225+22 retained"},packet:pinText(I.packet),module:P.module,source:pinText(source),audit:pinText(audit),full_endpoints:2,endpoints:M.endpoints,argument_counts:[12,20],checks:results.length,results,findings_count:findings.length,findings,complete_public_types:publicTypes,full_type_examples:M.type_examples,prior_independent_source_review:pinText(I.prior_review),actual_original:{whole_log:pinText(I.original_whole_log),compile_log:pinText(log),compile_receipt:pinText(F["failure/compile.json"].content),custody_commit:failure.custody_commit,run_id:failure.run_id,job_id:failure.job_id,accepted_prefix:0,new_objects_absent:3},file_inventory:Object.fromEntries(Object.entries(F).map(([n,f])=>[n,cp(f)])),exact_two_replacements:replacements.map(([before,after])=>({before,after})),correction_required:false,native_acceptance:false,execution:{pure_javascript:true,native:0,provider_original_acquisitions:0,ref_changes:0},executed_program:programPin};
}

