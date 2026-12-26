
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

const U13_PINS={"generic_packet":{"bytes":379032,"sha256":"f7ed78167309af81ae178f694b86dd9c6da4d2081071cd39ecd24aa07c6f2b52","git_blob":"39d5181b7a32b67527a20081a6a6eccdf9d5162f"},"actual_packet":{"bytes":2822773,"sha256":"ae8816459226fc4a6b150140767ede24c12bc8803505f273795006943bbfe0cc","git_blob":"6e6a9046ec2ae2cacbb15e84fa9a1c71ee86ce55"},"u12_generic_review":{"bytes":112490,"sha256":"2484bd1cd02e96b87f515b98d3db66bc2be73a63a98bed065827eee4c9fac26c","git_blob":"c0e783706e4a6f2cce8d9688a677f2390cdf07fa"},"u12_actual_review":{"bytes":615763,"sha256":"3f7f7fa3f13cee3e9011057c6650a2dae288bb23bcc6aeb58f9ebecfdd8a84fe","git_blob":"bbb596cf3a93c851240a8be611cd0904dc144125"},"terminal_generic_review":{"bytes":51962,"sha256":"8052a0cdb56b355f0ff8b1eaa55cb9b385e455a07e54ae93417ca23c426e7e89","git_blob":"9f9784113d73ca7f06417703a085c63507422bb1"},"p13_acceptance":{"bytes":81662,"sha256":"7e772cfe7bac7a61f6f8d1e8fb9c06ac81e66dbe4b11fe9e28d1294498cbf8f2","git_blob":"59517667f8a62c16aa9486ac7023b0c05c0d1ca0"},"p13_source_review":{"bytes":29950,"sha256":"91c3d51905cf1c668dcdf3313866a64a7d40a0e0657829d0249ab438238393aa","git_blob":"81bcba404a6998b9a26768c93a21e5c47d77f3ee"},"u12_checker":{"bytes":59897,"sha256":"881f8f7d05a037506ebfa4c5e2fae1eae4bcf98675b5468d9ddd72f50a9e52b3","git_blob":"e1b00b629c6fd62662aab1bcfbf95e95f1b7d523"}};
const U13_NS='P196.Direct196Nongrowth.';
const U13_MODULES={"generic":"P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedThirteenAdvance","actual":"P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourMirroredPairedThirteenAdvance"};
const U13_NAMES={"generic":["physical_mirrored_thirteen_e_only_advance","paired_first_non_nine_thirteen_advance"],"actual":["actual196_q_sixteen_five_nine_swapped_r_five_four_mirrored_paired_thirteen_advance"]};
const U13_SOURCE={"generic":{"bytes":24806,"sha256":"a5de1178d222e70e305cb2730ed73002cc83cf2cd2ba0e7ed4d55e458566d474","git_blob":"c47fdb31aa391131e4b512e8b1a58179b2b60f7c"},"actual":{"bytes":87227,"sha256":"d3fde40ec71f51cfc7ba81bb177f2fb20eea00e9ef1cf16fd53d4de323b6002b","git_blob":"83ab2253ada8928372e23eebfd7f341ecea3c3c1"}};
const U13_AUDIT={"generic":{"bytes":22941,"sha256":"7ed7e6babf168d925d2a96ffc000cba1d101e50406442c6837f86f521602e6ab","git_blob":"52f1cd1ef09d81dc8b01fecc14ee84857cb58a5f"},"actual":{"bytes":479813,"sha256":"063212b4b698faa6c384d7e6b7af9c2a8562410fe6aa9f42f8ddc00a43565399","git_blob":"010f6d10dc8a8b1190089903b3fcce460e7742e0"}};
class Review{
 constructor(label){this.label=label;this.results=[];this.findings=[];}
 check(name,ok,details){const x={name,passed:!!ok};if(details!==undefined)x.details=details;this.results.push(x);if(!ok)throw Error(JSON.stringify({scope:this.label,...x}));}
 finding(title,evidence){this.findings.push({title,evidence});}
}
function occurrences(text,part){if(!part)throw Error("Empty search");return text.split(part).length-1;}
function oneReplace(raw,from,to){if(occurrences(raw,from)!==1)throw Error("Replacement is not unique: "+from.slice(0,100));return raw.replace(from,to);}
function renderGeneric(c){
 const defs=Object.values(c.definitions).map(x=>x.trimEnd()).join("\n\n")+"\n\n";
 const copies=Object.values(c.copied_helpers).map(x=>x.trimEnd()).join("\n\n")+"\n\n";
 const d=c.declarations.map(x=>"theorem "+x.name+"\n"+x.arguments+" :\n"+x.goal+" := by\n"+x.proof).join("\n");
 return{source:c.header+defs+copies+c.private_arithmetic+c.seed_helper+c.terminal_field_helper+d+"\n"+c.declarations.map(x=>"#print axioms "+x.name).join("\n")+"\n\nend "+c.module+"\n",audit:c.audit_header+c.type_examples.join("\n")+"\n"+c.endpoints.map(x=>"#print axioms "+x).join("\n")+"\n",examples:c.type_examples};
}
function renderActual(c){
 const added=oneReplace(c.current_added_conclusion,c.previous_consequence,"("+c.previous_consequence+") ∧\n            ("+c.new_consequence+")");
 const expandedAdded=oneReplace(c.current_expanded_added_conclusion,c.previous_expanded_consequence,"("+c.previous_expanded_consequence+") ∧\n            ("+c.expanded_new_consequence+")");
 const goal="    (\n"+c.retained_parent_goal+"\n    ) ∧ (\n"+added+"\n    )",expandedGoal="    (\n"+c.retained_expanded_parent_goal+"\n    ) ∧ (\n"+expandedAdded+"\n    )";
 const example="example\n"+c.original_public_arguments+" :\n"+expandedGoal+" := by\n  exact "+c.endpoint+" t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n";
 return{source:c.header+c.copied_helpers+"theorem "+c.theorem+"\n"+c.original_public_arguments+" :\n"+goal+" := by\n"+c.proof+"\n#print axioms "+c.theorem+"\n\nend "+c.module+"\n",audit:c.audit_header+example+"\n#print axioms "+c.endpoint+"\n",examples:[example],goal,expandedGoal,added,expandedAdded};
}
function commonReview(r,label,raw){
 const p=JSON.parse(raw),files=Object.fromEntries(Object.entries(p.files).map(([n,d])=>[n,d.content])),source=files[U13_MODULES[label].split(".").pop()+".lean.txt"],audit=files["ImportedAudit.lean.txt"],counts=label==="generic"?[23,20]:[13];
 const c=JSON.parse(files["CONSTRUCTION.json"]),meta=JSON.parse(files["ENDPOINTS.json"]),prov=JSON.parse(files["PROVENANCE.json"]),built=label==="generic"?renderGeneric(c):renderActual(c),pub=publicParts(source),decs=declarations(source);
 r.check("exact immutable "+label+" packet",same(pinText(raw),U13_PINS[label+"_packet"]));
 r.check("source-only packet status",p.status==="SOURCE_ONLY_UNCOMPILED");
 r.check("module identity",p.module===U13_MODULES[label]);
 r.check("complete endpoint and argument cardinalities",p.full_endpoints===counts.length&&(label==="generic"?same(p.argument_counts,counts):p.original_public_arguments===13));
 r.check("complete bounded inventory",Object.keys(files).length===(label==="generic"?35:27));
 r.check("safe relative file paths",Object.keys(files).every(n=>!n.startsWith("/")&&!n.split("/").includes("..")&&!n.includes("\0")));
 for(const[n,d]of Object.entries(p.files)){const q=pinText(d.content);for(const k of ["bytes","sha256","git_blob"])r.check("file "+k+": "+n,q[k]===d[k]);}
 r.check("independently pinned current source",same(pinText(source),U13_SOURCE[label]));
 r.check("independently pinned full audit",same(pinText(audit),U13_AUDIT[label]));
 r.check("complete source independently reconstructed",built.source===source);
 r.check("complete full audit independently reconstructed",built.audit===audit);
 const expected=U13_NAMES[label].map(n=>U13_MODULES[label]+"."+n);
 for(const[m,title]of (label==="generic"?[[meta,"endpoint metadata"]]:[[c,"construction"],[meta,"endpoint metadata"]])){r.check(title+" source pin",same(m.source,pinText(source)));r.check(title+" audit pin",same(m.audit,pinText(audit)));}
 r.check("exact qualified endpoint order",same(meta.endpoints,expected));
 r.check("literal module imports",same([...source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),meta.imports));
 r.check("metadata full endpoint counts",meta.full_endpoints===counts.length&&same(meta.argument_counts,counts)&&meta.audit_layout==="batched");
 r.check("metadata full literal examples",same(meta.type_examples,built.examples));
 r.check("metadata audit header",meta.audit_header===c.audit_header);
 r.check("native full-audit renderer exact",meta.audit_header+meta.type_examples.join("\n")+"\n"+meta.endpoints.map(n=>"#print axioms "+n).join("\n")+"\n"===audit);
 r.check("trimmed full-audit renderer exact",meta.audit_header+meta.type_examples.map(x=>x.trimEnd()).join("\n\n")+"\n\n"+meta.endpoints.map(n=>"#print axioms "+n).join("\n")+"\n"===audit);
 r.check("only intended public theorems",same(Object.keys(pub),U13_NAMES[label]));
 r.check("full audit example count",[...audit.matchAll(/^example$/gm)].length===counts.length);
 r.check("full audit qualified axiom requests",same([...audit.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),expected));
 r.check("source axiom requests",same([...source.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),U13_NAMES[label]));
 for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])r.check("unchanged source/audit option "+opt,occurrences(source,"set_option "+opt)===1&&occurrences(audit,"set_option "+opt)===1);
 const clean=withoutComments(source);for(const pat of [/\bsorry\b/,/\badmit\b/,/^\s*axiom\s/m,/\bunsafe\b/,/\bimplemented_by\b/,/\bextern\b/,/\bnative_decide\b/,/\bby_contra\b/,/#eval/,/#reduce/])r.check("no proof escape "+pat,!pat.test(clean));
 r.check("no authored native/provider/ref/main",same(prov.execution,{native:0,provider_original:0,ref:0,main:0}));
 const author=JSON.parse(files["AUTHOR_CHECKS.json"]);r.check("preserved author static report cardinality",author.checks_passed===author.checks.length&&author.checks.every(x=>x.pass===true)&&author.native_runs===0);
 for(let i=0;i<U13_NAMES[label].length;i++){const name=U13_NAMES[label][i],d=pub[name],ex=auditParts(meta.type_examples[i]);r.check(name+" explicit argument count",d.binders.length===counts[i]);r.check(name+" audit binder names/order",same(d.binders.map(x=>x[0]),ex.binders.map(x=>x[0])));r.check(name+" complete qualified audit application",ex.proof.trim()==="exact "+expected[i]+" "+d.binders.map(x=>x[0]).join(" "));}
 return{p,files,source,audit,c,meta,prov,built,pub,decs};
}
function completeReport(r,b,programPin,inputPins,extra={}){
 return{schema:"p196-independent-u13-source-api-review-v1",status:"PASS_SOURCE_API_FULL_TYPE_STATIC_ONLY",reviewer:"verification_route",source_author:"direct196_frontier",delegation:"Root explicitly assigned independent source/API/mathematics review; no source/controller authorship is claimed by this reviewer for these modules.",module:b.p.module,packet:U13_PINS[r.label+"_packet"],source:pinText(b.source),audit:pinText(b.audit),full_endpoints:b.meta.full_endpoints,endpoints:b.meta.endpoints,argument_counts:b.meta.argument_counts,checks:r.results.length,all_checks_pass:r.results.every(x=>x.passed),results:r.results,findings_count:r.findings.length,findings:r.findings,complete_public_declarations:b.pub,complete_literal_audit_examples:b.meta.type_examples,file_inventory:Object.fromEntries(Object.entries(b.p.files).map(([n,d])=>[n,{bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob}])),input_pins:inputPins,executed_program:programPin,execution:{pure_javascript_data_checks:true,host_python:false,lean_compile:0,native_replay:0,provider_original:0,ref:0,main:0},limits:["This is an independent source/API/mathematics review, not Lean kernel validation or native acceptance.","The host was offline. No author program, proof module, native engine or provider-original acquisition was executed.","Previously reviewed parents are reused at their exact source/audit/report pins. Their source-only status is not promoted by this review.","The parser compares the complete new generic types and literal tail expansions, with capture-avoiding let/definition expansion and quantifier alpha-normalization; unchanged large parent statements are retained byte-exact."],...extra};
}


function reviewGenericU13(r,b,I){
 const {files:f,c,prov:p,source:s,pub,decs}=b;
 const u12=JSON.parse(I.u12_generic_review),terminal=JSON.parse(I.terminal_generic_review),acceptance=JSON.parse(I.p13_acceptance),oldReview=JSON.parse(I.p13_source_review);
 const accepted=acceptance.accepted.five_four_mirrored_thirteen_advance2;
 r.check("genuine existing P13 Root acceptance",acceptance.status==="PASS_EXACT_ORIGINAL_FULL5_EIGHT_ENDPOINTS"&&acceptance.check_count===264&&acceptance.checks.length===264);
 r.check("genuine accepted P13 full2 entry",accepted.status==="ACCEPTED_ORIGINAL_COMPILE_REPLAY_FULL_TYPE_AUDIT"&&accepted.module===U13_NS+"ElevenFiveFourMirroredThirteenAdvance"&&accepted.original_index===4&&accepted.run===51901177548&&accepted.job===160464767267&&accepted.attempt===1);
 r.check("accepted source and full2 audit literal",same(pinText(f["context/AcceptedThirteenAdvance.lean.txt"]),accepted.source)&&same(pinText(f["context/AcceptedThirteenAdvance.ImportedAudit.lean.txt"]),accepted.audit));
 r.check("accepted original source authority exact",accepted.source.git_blob==="0f30c374a1d8664fc46a95a9c0b6745120cc8ad9"&&accepted.source.sha256==="24d60839c6896b33855dd2187c75b5d5a01d7e187ff9d4523f5bbca9d9e06d25");
 r.check("accepted original same-object stages",same(accepted.records.map(x=>x.stage),["compile","replay","audit"])&&accepted.records.every(x=>x.status==="PASS"&&x.exit_code===0&&x.object_sha256===accepted.object.sha256)&&accepted.records.slice(1).every(x=>x.input_object_sha256===accepted.object.sha256));
 r.check("accepted full2 literal audit contracts",accepted.full_types.length===2&&same(accepted.full_types,oldReview.full_imported_examples));
 r.check("existing P13 independent98+22 authority",oldReview.status==="PASS_SOURCE_API_FULL2_NO_NATIVE"&&oldReview.check_count===98&&oldReview.checks.every(x=>x.pass)&&oldReview.mathematical_finding_count===22);
 r.check("existing review and acceptance source/audit agree",same(oldReview.source,accepted.source)&&same(oldReview.audit,accepted.audit));
 r.check("accepted suppliers not rerun by review",accepted.native_reruns===0&&accepted.proof_reruns===0&&acceptance.native_processes_executed_by_review===0&&acceptance.proof_reruns===0);
 r.check("provenance existing P13 authority",same(p.accepted_p13.source,accepted.source)&&p.accepted_p13.original_run===accepted.run&&p.accepted_p13.original_job===accepted.job&&p.accepted_p13.source_review===U13_PINS.p13_source_review.git_blob);
 r.check("current U12 independent357+19 parent authority",u12.checks===357&&u12.findings_count===19&&u12.all_checks_pass&&u12.results.every(x=>x.passed));
 r.check("current U12 source/audit exact",same(pinText(f["context/PairedTwelveExit.lean.txt"]),u12.source)&&same(pinText(f["context/PairedTwelveExit.ImportedAudit.lean.txt"]),u12.audit));
 r.check("whole U12 provenance exact",p.whole_prior_parent.packet===u12.packet.git_blob&&same(p.whole_prior_parent.source,u12.source)&&same(p.whole_prior_parent.audit,u12.audit)&&p.whole_prior_parent.arguments===18&&p.whole_prior_parent.whole_conclusion_preserved===true);
 for(const path of ["CONSTRUCTION.json","PROVENANCE.json"]){const local="context/PairedTwelveExit."+path;r.check("literal reviewed U12 context "+path,same(pinText(f[local]),u12.file_inventory[path]));}
 r.check("prior terminal236+18 authority",terminal.checks===236&&terminal.findings_count===18&&terminal.all_checks_pass&&terminal.results.every(x=>x.passed));
 r.check("literal complete prior terminal source",same(pinText(f["context/PairedTerminal.lean.txt"]),terminal.source));
 r.check("literal reviewed pair definitions",same(pinText(f["context/PairedFirstExit.definitions.json"]),terminal.file_inventory["context/PairedFirstExit.definitions.json"]));
 const names=["back_equation","growth_identity","zero_cut_upper","zero_cut_nine_bit","one_cut_nine_bit","one_cut_lower","incoming_a_base","thirteen_seed_scalar","zero_after_one","zero_low_nine_scalar","physical_zero_low_nine_impossible"],oldSource=f["context/AcceptedThirteenAdvance.lean.txt"];
 r.check("exact eleven accepted private copies",same(Object.keys(c.copied_helpers),names));
 for(const name of names){
   const raw=f["copied/"+name+".lean.txt"],old=rawDeclaration(oldSource,name),now=rawDeclaration(s,name);
   r.check("accepted private helper body "+name,raw.trimEnd()===old);
   r.check("current private helper literal "+name,now===old&&c.copied_helpers[name].trimEnd()===old);
   r.check("copied helper exact provenance "+name,same(pinText(raw),p.literal_private_copies[name]));
 }
 const oldPublic=publicParts(oldSource),oldMain=oldPublic.physical_mirrored_thirteen_advance.proof,start=oldMain.indexOf("  have hTNG"),end=oldMain.indexOf("  have hAlpha");
 r.check("accepted seed-prefix boundaries",start>=0&&end>start);
 const seed=oldMain.slice(start,end);
 r.check("literal accepted1947-byte seed prefix",seed===f["copied/physical_seed_prefix.lean.txt"]&&same(pinText(seed),p.seed_prefix)&&pinText(seed).bytes===1947);
 r.check("same prefix used exactly once in current helper",occurrences(c.seed_helper,seed)===1);
 r.check("accepted15-argument lower-two endpoint unchanged",oldPublic.physical_low_zero_one_one_lower_two.binders.length===15&&accepted.endpoints[0]===U13_NS+"ElevenFiveFourMirroredThirteenAdvance.physical_low_zero_one_one_lower_two");
 r.check("one exact accepted lower-two call",occurrences(c.declarations[0].proof,"ElevenFiveFourMirroredThirteenAdvance.physical_low_zero_one_one_lower_two")===1&&c.declarations[0].proof.includes("u L r hu hrL hU0 hT0 hR0 hULR hUBR hTLR hTBR hRLR hRBR hLowerR"));
 const vars=["x","t","r","q","eta","theta","phi","ul","tl","rl"],rawRows=terminal.exact_row_table.map(row=>"("+row.map((v,i)=>vars[i]+"="+v).join(" ∧ ")+")");
 const firstDefs=JSON.parse(f["context/PairedFirstExit.definitions.json"]),u12c=JSON.parse(f["context/PairedTwelveExit.CONSTRUCTION.json"]);
 const defs=definitionMap([
   {source:Object.values(firstDefs).join("\n"),namespace:U13_NS+"ElevenFiveFourMirroredPairedFirstExit"},
   {source:f["context/PairedTerminal.lean.txt"],namespace:U13_NS+"ElevenFiveFourMirroredPairedTerminal"},
   {source:"def MirroredSeventeenRows (x t r q eta theta phi ul tl rl : Nat) : Prop :=\n"+rawRows.join(" ∨\n")+"\n",namespace:U13_NS+"ElevenFiveFourMirroredSeventeenNineIncoming"},
   {source:Object.values(u12c.definitions).join("\n"),namespace:u12c.module},
   {source:Object.values(c.definitions).join("\n"),namespace:c.module}
 ]);
 r.check("exact two complete new profile definitions",same(Object.keys(c.definitions),["MirroredThirteenAdvanceProfile","MirroredPairedThirteenAdvanceProfile"]));
 const fields=[
 "e p=5+9*carry e (E-p)","carry e q=carry e (E-p)",
 "((e p=5 ∧ carry e (E-p)=0 ∧ carry e q=0) ∨ (e p=14 ∧ carry e (E-p)=1 ∧ carry e q=1))",
 "u q=8","T q=17","R q=14","Q q=9",
 "carry u (L-r)=0","carry T (L-r)=0","carry R (L-r)=0",
 "carry u r=0","carry T r=1","carry R r=1",
 "u r=4","T r=9","R r=9","Q r=9",
 "carry u (L-s)=1","carry T (L-s)=0","carry R (L-s)=0",
 "carry u s=0","carry T s=1","carry R s=1",
 "e q=3+9*carry e (E-q)","carry e r=carry e (E-q)",
 "((e q=3 ∧ carry e (E-q)=0 ∧ carry e r=0) ∨ (e q=12 ∧ carry e (E-q)=1 ∧ carry e r=1))",
 "e r=1+9*carry e (E-r)","carry e s=carry e (E-r)",
 "((e r=1 ∧ carry e (E-r)=0 ∧ carry e s=0) ∨ (e r=10 ∧ carry e (E-r)=1 ∧ carry e s=1))"
 ];
 const lets="let q := p+1\nlet r := q+1\nlet s := r+1\nlet T := nextColumns u L\nlet R := nextColumns T L\nlet Q := nextColumns R L\n";
 const expectedAdvance=lets+fields.join(" ∧\n");
 r.check("complete29-field two-column physical profile",same(normal(decs.MirroredThirteenAdvanceProfile.body),normal(expectedAdvance)));
 const normalizedFields=splitOp(normal(decs.MirroredThirteenAdvanceProfile.body),"∧");
 r.check("physical profile has29 non-lossy top-level conjuncts",normalizedFields.length===29);
 for(let i=0;i<fields.length;i++)r.check("actual correlated physical field "+i,same(normalizedFields[i],normal(lets+fields[i])));
 const expectedPaired="p+3<E ∧ p<selected ∧ e p=5+9*carry e (E-p) ∧ carry e (p+1)=carry e (E-p) ∧ ((e p=5 ∧ carry e (E-p)=0 ∧ carry e (p+1)=0) ∨ (e p=14 ∧ carry e (E-p)=1 ∧ carry e (p+1)=1)) ∧ (selected=p+1 ∨ (p+2<selected ∧ MirroredThirteenAdvanceProfile e u E L p))";
 r.check("precise guarded strict13 paired profile",same(normal(decs.MirroredPairedThirteenAdvanceProfile.body,defs),normal(expectedPaired,defs)));
 const types=[];
 for(let i=0;i<c.declarations.length;i++){
   const d=c.declarations[i],pd=pub[d.name],ex=auditParts(b.meta.type_examples[i]);
   r.check(d.name+" entire public header",pd.header===d.arguments+" :\n"+d.goal);
   r.check(d.name+" entire public proof",pd.proof===d.proof.trimEnd());
   for(let j=0;j<pd.binders.length;j++)r.check(d.name+" independently expanded parameter "+pd.binders[j][0],same(normal(pd.binders[j][1],defs),normal(ex.binders[j][1],defs)));
   r.check(d.name+" independently expanded whole result",same(normal(pd.goal,defs),normal(ex.goal,defs)));
   r.check(d.name+" full audit has no hidden profile shorthand",!/\b(?:Mirrored[A-Z][A-Za-z0-9_]*|PairedTerminalProfile)\b/.test(ex.header));
   types.push({endpoint:b.meta.endpoints[i],argument_names:pd.binders.map(x=>x[0]),public_type_normalized_pin:pinText(JSON.stringify(normal(pd.goal,defs))),audit_type_normalized_pin:pinText(JSON.stringify(normal(ex.goal,defs)))});
 }
 const currentPair=pub.paired_first_non_nine_thirteen_advance,oldPair=publicParts(f["context/PairedTwelveExit.lean.txt"]).paired_first_non_nine_twelve_bound;
 const expectedNames=["e","u","E","L","start","k","selected","he","hu","hEL","heg","heu","hU0","hT0","hR0","hTTwo","hPrefixTwo","hPrefixThree","hStart","hOriginal"];
 r.check("paired exact20 argument names",same(currentPair.binders.map(x=>x[0]),expectedNames));
 r.check("paired keeps18 old premises in exact order",same(currentPair.binders.filter(x=>!["hPrefixTwo","hPrefixThree"].includes(x[0])),oldPair.binders));
 r.check("two explicit actual-prefix premises only",same(currentPair.binders.filter(x=>["hPrefixTwo","hPrefixThree"].includes(x[0])),[["hPrefixTwo","u 2=15"],["hPrefixThree","u 3=11"]]));
 const parentGoal=splitOp(normal(currentPair.goal,defs),"∧")[0];
 r.check("entire prior U12/terminal/paired result retained",same(parentGoal,normal(oldPair.goal,defs)));
 r.check("physical source has no A row or predecessor/base assumption",same(pub.physical_mirrored_thirteen_e_only_advance.binders.map(x=>x[0]),["e","u","E","L","p","he","hu","hEL","heg","heu","hU0","hT0","hR0","hRoom","hEP","hELQ","hUL","hUB","hTL","hTB","hRL","hRB","hQQ"]));


 const physical=pub.physical_mirrored_thirteen_e_only_advance.proof,paired=currentPair.proof;
 r.check("exact twelve new short helper declarations",same(Object.keys(declarations(c.private_arithmetic)),["matched_frame_balance","matched_e_step","matched_aliases","terminal_prefix_room","three_column_rooms","three_twelve_lower","three_growth_not_two","twelve_two_zero","nine_growth_lower","paired_start_before_stop","selected_after_next","selected_nine_strict"]));
 r.check("new arithmetic introduces no scalar census",!/\b(?:interval_cases|fin_cases|native_decide|of_decide_eq_true)\b/.test(c.private_arithmetic));
 const balance=decs.matched_frame_balance;
 r.check("matched-frame exact cancellation equation",balance.header.includes("(hValue : value=base+c)")&&balance.header.includes("(hGrowth : value+10*alpha=digit+(base+9*alpha)+beta)")&&balance.header.includes("(hColumn : digit+10*low=x+alpha)")&&balance.header.trimEnd().endsWith("x+beta=c+10*low"));
 const value={value:1,base:-1,c:-1},growth={value:1,alpha:1,digit:-1,base:-1,beta:-1},column={digit:1,low:10,x:-1,alpha:-1},derived={};
 for(const [v,coef]of Object.entries(growth))derived[v]=(derived[v]??0)-coef;
 for(const [v,coef]of Object.entries(value))derived[v]=(derived[v]??0)+coef;
 for(const [v,coef]of Object.entries(column))derived[v]=(derived[v]??0)-coef;
 r.check("independent linear cancellation certificate",same(Object.fromEntries(Object.entries(derived).filter(([,v])=>v).sort()),{beta:1,c:-1,low:-10,x:1}));
 const matched=rawDeclaration(s,"matched_e_step");
 for(const fragment of ["carry e (E-(i-1))≤1","carry e (E-(i+1))≤1","growth_identity e E i he heg hi0 hi","rw [hNext,hPrevious] at hGrowth","have hColumn := column_equation e i","rw [hLow] at hColumn","have hBack := back_equation e E i he hi","carry e (i+1)=(e i+carry e (E-(i-1)))/10","exact incoming_a_base (e i) (carry e (E-(i-1)))","(carry e (E-(i+1))) (carry e (E-i)) (carry e (i+1)) c","(he.2.2.1 i hi) hAlpha hDelta hc0 hc8 hBack hLowEquation hBalance"])r.check("matched E-step actual recurrence "+fragment,matched.includes(fragment));
 const room=rawDeclaration(s,"terminal_prefix_room");
 for(const fragment of ["(hRoom : p+1<E)","(hLower : 12≤u p)","(hUpper : u p≤14)","(hTwo : u 2=15)","(hThree : u 3=11)","hu.2.2.2.1 p hpL","p+2=E ∨ p+3=E","L-1-p=2","L-1-p=3","rw [hIndex,hTwo] at hMirror","rw [hIndex,hThree] at hMirror"])r.check("actual prefix/reflection room step "+fragment,room.includes(fragment));
 r.check("U13 room does not misuse T-low2",!/\b(?:T|hTTwo|carry)\b/.test(room));
 r.check("three-column room derives every E/L interior index",decs.three_column_rooms.header.includes("p<E ∧ p<L ∧ p+1<E ∧ p+1<L")&&decs.three_column_rooms.header.includes("((p+1)+1)+1<E ∧ ((p+1)+1)+1<L"));
 r.check("U13 terminal strict row exact prior table",same(terminal.exact_row_table[2],[13,6,14,9,0,1,1,1,0,1]));
 for(const fragment of ["hTerminal.2.2.2","hTwelve | hThirteenRow | hFourteen","⟨_hU,_hT,_hR,_hQ,hUB,hTB,hRB,hUL,hTL,hRL⟩","⟨hUB,hTB,hRB,hUL,hTL,hRL⟩","(Nat.ne_of_lt hStrict) hEqual.1"])r.check("same terminal strict/equality projection "+fragment,c.terminal_field_helper.includes(fragment));
 for(const fragment of [
 "three_column_rooms E L p hEL hRoom","physical_thirteen_next_seed u L q hu hqL hU0 hT0 hR0","hUL hUB hTL hTB hRL hRB hQQ","matched_e_step e E q 5 3 he hq0 hqE heg","hPreviousQ hLowQ ((heu q hqL).trans hUQ)","growth_identity e E r he heg hr0 hrE","rw [hrPrevious,heu r hrL] at hEGrowthR","three_twelve_lower (e q) (carry e (E-q))","(u r) (output e r) (carry e (E-r)) hAliasBackQ hEGrowthR","change carry e (E-r)=(e r+carry e (E-s))/10 at hEBackR","rw [hTwo,hThree,hEBQ0] at hGrowth","three_growth_not_two (output e r) (carry e (E-r)) hGrowth","rw [hTwo,hTwelve,hEBQ1] at hGrowth","twelve_two_zero (output e r) (carry e (E-r)) hGrowth","change 0=(e r+carry e r)%10+carry e (E-r) at hZeroSum","rw [hELR1,hEBackR] at hZeroSum","zero_after_one (e r) (carry e (E-s)) hZeroDigit","growth_identity e E s he heg hs0 hsE","rw [hsPrevious,heu s hsL,hERNine,hEBR0] at hEGrowthS","nine_growth_lower (u s) (output e s) (carry e (E-s)) hEGrowthS","u L s hu hsL hU0 hULS hUBS0 hTBS hLowerS","matched_e_step e E r 3 1 he hr0 hrE heg","hPreviousR hLowR ((heu r hrL).trans hUR)"
 ])r.check("physical E-only inference "+fragment,physical.includes(fragment));
 r.check("complete actual physical result constructor retains29 fields",physical.includes("exact ⟨hEP,hELQ,hAliasesP,\n    hUQ,hTQ,hRQ,hQQAt,hUBR,hTBR,hRBR,hULR,hTLR,hRLR,\n    hUR,hTR,hRR,hQR,hUBS,hTBS,hRBS,hULS,hTLS,hRLS,\n    hEFrameQ.1,hEFrameQ.2,hAliasesQ,hEFrameR.1,hEFrameR.2,hAliasesR⟩"));
 r.check("lower-two derivation keeps E3/E12 cases",decs.three_twelve_lower.header.includes("(hCases : (x=3 ∧ back=0) ∨ (x=12 ∧ back=1))")&&decs.three_twelve_lower.header.includes("value+10*back=digit+x+inner")&&decs.three_twelve_lower.header.trimEnd().endsWith("2≤value"));
 r.check("E3/U2 branch nonnegative growth contradiction",decs.three_growth_not_two.header.includes("2+10*0=digit+3+inner"));
 r.check("E12/U2 exact zero incoming derivation",decs.twelve_two_zero.header.includes("2+10*1=digit+12+inner")&&decs.twelve_two_zero.header.trimEnd().endsWith("0=digit+inner ∧ inner=0"));
 r.check("E9/back0 next-U lower nine",decs.nine_growth_lower.header.includes("value+10*0=digit+9+inner")&&decs.nine_growth_lower.header.trimEnd().endsWith("9≤value"));
 for(const fragment of [
 "ElevenFiveFourMirroredPairedTwelveExit.paired_first_non_nine_twelve_bound\n    e u E L start k selected he hu hEL heg heu hU0 hT0 hR0 hTTwo hStart hOriginal",
 "refine ⟨hWhole,?_⟩","intro n hStop hThirteen hStrict","let previous := k+2*n","let p := previous+1","(hWhole.2 n hStop).1","⟨hFrame,_hBefore,hRoom,_hNotNine,_hPairs,_hEarlier,_hPosition⟩ := hStop",
 "terminal_prefix_room u L E p hu hEL hRoom\n    hPoint.1 hPoint.2.1 hPrefixTwo hPrefixThree",
 "matched_e_step e E p 8 5 he (Nat.zero_lt_succ previous)","((heu p hpL).trans hThirteenAt)",
 "by_cases hAtNext : selected=p+1","exact Or.inl hAtNext","selected_after_next p selected hStrictAt hAtNext","paired_start_before_stop start k n hStart",
 "hOriginal.1.2.2.2.2.2.2.2.2.2.2 (p+1)","(Nat.le_trans hStartStop (Nat.le_succ p)) hQStrict",
 "thirteen_terminal_fields u L p selected hPoint hThirteenAt hStrictAt","physical_mirrored_thirteen_e_only_advance e u E L p",
 "hULq hUBq hTLq hTBq hRLq hRBq hQAtNext","hRBefore : (p+1)+1≤selected := Nat.succ_le_of_lt hQStrict",
 "((p+1)+1) selected hRBefore hOriginal.1.2.2.1 hQR","exact Or.inr ⟨hRStrict,hAdvance⟩"
 ])r.check("same selected/paired-witness inference "+fragment,paired.includes(fragment));
 r.check("exact full profile Q_r projection",paired.includes("_hUr,_hTr,_hRr,hQR,_hRest⟩ := hAdvance")&&same(normalizedFields[16],normal(lets+"Q r=9")));
 const selectedFields=splitOp(normal(declarations(Object.values(firstDefs).join("\n")).MirroredSelectedExit.body),"∧");
 r.check("selected certificate retains11 complete fields",selectedFields.length===11);
 r.check("selected Q exit is original10/11/14",same(selectedFields[2],normal("MirroredThirdRow u L selected=10 ∨ MirroredThirdRow u L selected=11 ∨ MirroredThirdRow u L selected=14")));
 r.check("selected prefix covers actual start through strict selected",same(selectedFields[10],normal("∀ r, start≤r → r<selected → MirroredThirdRow u L r=9")));
 r.check("same n stop and selected untouched",!/\b(?:choose|Exists\.choose|Classical\.choose)\b/.test(paired)&&occurrences(paired,"intro n hStop hThirteen hStrict")===1);
 r.check("no new uniform upper bound or A propagation",!/\b(?:a|A|ha|hA)\b/.test(c.declarations[1].arguments)&&p.A_profile_requirement===false&&p.new_scalar_enumeration===false&&p.recurrence_claim===false);


 const findings=[
 ["Existing accepted P13 reuse","The existing Root acceptance of source30517/full2 and its three same-object original stages is independently read. Eleven private declarations and one1947-byte public-proof prefix are copied literally; no accepted proof is rerun."],
 ["Separate reviewed U12 parent","The exact96518 source23780/audit23508 binds the completed independent357+19 report. Historical review-pending metadata remains history; this review uses the genuine completed authority."],
 ["Full23/20 contracts","The physical endpoint has23 explicit parameters. The paired endpoint has20: the original18 plus explicit u2=15 andu3=11. Every parameter and complete result independently normalizes to the expanded imported audit."],
 ["Honest physical room","The physical helper explicitly requires p+3<E. The paired consumer derives it from existing stop room and original prefix/reflection facts; no new actual-orbit room premise is added."],
 ["Boundary derivation","From p+1<E, the missing strong-room cases are E=p+2 andE=p+3. Admissible reflection maps U_p toU2=15 orU3=11, contradicting the retained12≤U_p≤14."],
 ["T-low2 limitation respected","At the strictU13 stop, T-back is1; T-low2=1 alone cannot rule out E=p+2. Both actual prefix values are used instead."],
 ["Matched E arithmetic","Growth, column balance and reflected carry recurrence cancel to E_i+back=c+10*low. The literal accepted incoming-base helper yields E_i=c+9*back and next-low=back for c=5,3,1."],
 ["Actual indices and widths","Every E cut uses widthE and every U/T/R cut widthL. q=p+1,r=p+2,s=p+3 are literal, with each E/L interior fact derived before use."],
 ["Current E5/E14 retained","Previous matched E8/E17 and actual U_p13 give E_p=5+9*back and matched next-low. E5/back0/low0 andE14/back1/low1 both survive."],
 ["Accepted next-column seed","Under Q_q9 and actual low101/back011, the accepted seed prefix yields UTRQ_q=(8,17,14,9), outgoing low011/back000. No new scalar census replaces that proof."],
 ["E3/E12 next frame","At q, growth from matched E5/E14 and U_q8 gives E_q3/12 with correlated reflected carry and next-low; both arms remain."],
 ["Lower-two hypothesis derived","The E_q arms and actual growth at r imply U_r≥2. The genuine15-argument accepted low011/back000 endpoint first retains both U_r2 andU_r4."],
 ["U2 exclusion under E3","E_q3/back0 would require2=digit+3+inner, impossible by nonnegativity."],
 ["U2 exclusion under E12","E_q12/back1 andU_r2 force digit0 andE-back_r0. Matched low1 and reflected quotient force E_r9; growth at s gives U_s≥9, contradicting the exact accepted zero-low/back0/T-back0 obstruction."],
 ["Complete r profile","The surviving r branch is UTRQ=(4,9,9,9), outgoing low011/back100. E_r1/10 retains both actual-carry alternatives."],
 ["Same first Q exit","selected=p+1 is returned immediately. Otherwise original start≤k+1 supplies prefix coverage at q and therefore Q_q9; no new guard is assumed."],
 ["Distance2 exclusion","The full physical result gives Q_r9. Original selected hasQ10/11/14 and r≤selected, so selected≠r and p+2<selected."],
 ["Every original witness retained","The entire selected certificate, finite paired stop, prior records, terminal alternatives and U12 result are returned. The added theorem quantifies every same n/stop witness without replacement."],
 ["Precise strict scope","Only U_p13 with p<selected gains this profile. Equality-at-selected and U12/U14 remain in the parent. No fixed upper distance, global realization or A-state recurrence is claimed."],
 ["Full29-field output","All29 correlated fields remain, including three matched E alternatives and both complete U/T/R/Q columns. The literal audit expands all shorthand."],
 ["Source-only execution","The checker uses immutable text and existing receipts. No Lean/native step, old dependency rebuild, provider acquisition or ref/main action occurs."]
 ];
 findings.forEach(([t,e])=>r.finding(t,e));
 return{defs,fullTypes:types,acceptedP13:{approval:U13_PINS.p13_acceptance,entry:accepted,independent_source_review:U13_PINS.p13_source_review},priorU12:{report:U13_PINS.u12_generic_review,source:u12.source,audit:u12.audit,full_endpoints:2},complete_physical_fields:fields,physical_profile_normalized_pin:pinText(JSON.stringify(normal(decs.MirroredThirteenAdvanceProfile.body,defs)))};
}


function reviewActualU13(r,b,generic,reviewedGeneric,I){
 const{files:f,c,prov:p,source:s,pub,decs}=b,prior=JSON.parse(I.u12_actual_review),parent=f["context/CurrentActualParent.lean.txt"],parentAudit=f["context/CurrentActualParent.ImportedAudit.lean.txt"],parentPub=Object.values(publicParts(parent))[0],current=Object.values(pub)[0],parentAuditType=auditParts(prior.complete_literal_audit_examples[0]),audit=auditParts(b.meta.type_examples[0]),defs=reviewedGeneric.defs;
 r.check("genuine completed actual U12 238+17 authority",prior.checks===238&&prior.findings_count===17&&prior.all_checks_pass&&prior.results.every(x=>x.passed));
 r.check("entire parent source matches genuine review",same(pinText(parent),prior.source)&&same(p.actual_parent.source,prior.source));
 r.check("entire parent full audit matches genuine review",same(pinText(parentAudit),prior.audit)&&same(p.actual_parent.audit,prior.audit));
 r.check("exact parent packet/module identity",same(p.actual_parent.packet,prior.packet)&&p.actual_parent.module===prior.module);
 r.check("literal whole reviewed parent example",parentAudit.includes(prior.complete_literal_audit_examples[0])&&[...parentAudit.matchAll(/^example$/gm)].length===1);
 r.check("entire reviewed parent construction context",same(pinText(f["context/CurrentActualParent.CONSTRUCTION.json"]),prior.file_inventory["CONSTRUCTION.json"]));
 for(const[local,raw]of [["context/PairedThirteenAdvance.lean.txt",generic.source],["context/PairedThirteenAdvance.ImportedAudit.lean.txt",generic.audit],["context/PairedThirteenAdvance.ENDPOINTS.json",generic.files["ENDPOINTS.json"]],["context/PairedFirstExit.definitions.json",generic.files["context/PairedFirstExit.definitions.json"]],["expand_paired.mjs",generic.files["expand_paired.mjs"]],["expand_thirteen.mjs",generic.files["expand_thirteen.mjs"]]])r.check("exact current generic context "+local,f[local]===raw);
 r.check("generic source/audit/packet binding",same(p.generic_supplier.packet,U13_PINS.generic_packet)&&same(p.generic_supplier.source,U13_SOURCE.generic)&&same(p.generic_supplier.audit,U13_AUDIT.generic));
 r.check("exact generic endpoint20 authority",p.generic_supplier.endpoint===generic.meta.endpoints[1]&&p.generic_supplier.arguments===20&&p.generic_supplier.module===generic.p.module);
 r.check("new definitions exact generic construction",same(JSON.parse(f["context/ThirteenAdvance.definitions.json"]),generic.c.definitions));
 const oldc=JSON.parse(f["context/CurrentActualParent.CONSTRUCTION.json"]);
 r.check("literal complete helper block",f["copied/InitialLowTwoHelpers.lean.txt"]===c.copied_helpers&&c.copied_helpers===oldc.copied_helpers);
 for(const name of ["reflected_carry","nongrowth_equation","initial_successor_low_two"]){
   r.check("unchanged private helper declaration "+name,rawDeclaration(s,name)===rawDeclaration(parent,name));
   r.check("unchanged literal helper-file declaration "+name,rawDeclaration(c.copied_helpers,name)===rawDeclaration(parent,name));
 }
 r.check("only three inherited helpers and intended theorem",same(Object.keys(decs),["reflected_carry","nongrowth_equation","initial_successor_low_two",U13_NAMES.actual[0]]));
 r.check("original13 arguments remain byte-identical",current.arguments===parentPub.arguments&&current.arguments===c.original_public_arguments);
 r.check("original13 argument names and order",same(current.binders.map(x=>x[0]),"t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal".split(" ")));
 r.check("original13 expanded audit arguments unchanged",same(current.binders,audit.binders)&&same(audit.binders,parentAuditType.binders));
 r.check("saved original arguments exact",f["context/CurrentActualParent.PUBLIC_ARGUMENTS.txt"].trim()===current.arguments.trim());
 for(let i=0;i<13;i++)r.check("unchanged public parameter "+current.binders[i][0],same(current.binders[i],parentPub.binders[i]));
 const[whole,added]=wrappedConjunction(current.goal),[wholeAudit,addedAudit]=wrappedConjunction(audit.goal);
 r.check("whole prior compact parent first conjunct",whole===parentPub.goal.trim());
 r.check("whole prior literal expanded parent first conjunct",wholeAudit===parentAuditType.goal.trim());
 r.check("recorded complete compact parent",c.retained_parent_goal.trim()===parentPub.goal.trim());
 r.check("recorded complete expanded parent",c.retained_expanded_parent_goal.trim()===parentAuditType.goal.trim());
 r.check("original compact second conjunct reused whole",c.current_added_conclusion.trim()===wrappedConjunction(parentPub.goal)[1]);
 r.check("original expanded second conjunct reused whole",c.current_expanded_added_conclusion.trim()===wrappedConjunction(parentAuditType.goal)[1]);
 for(const[tag,old,newer,base,actual]of [["source",c.previous_consequence,c.new_consequence,c.current_added_conclusion,added],["audit",c.previous_expanded_consequence,c.expanded_new_consequence,c.current_expanded_added_conclusion,addedAudit]]){
   const replacement="("+old+") ∧\n            ("+newer+")";
   r.check(tag+" unique original consequence",occurrences(base,old)===1);
   r.check(tag+" exact append-only consequence",oneReplace(base,old,replacement).trim()===actual);
   r.check(tag+" complete inverse to old second conjunct",oneReplace(actual,replacement,old)===base.trim());
   r.check(tag+" unique new consequence",occurrences(actual,newer)===1);
 }
 r.check("old U12 consequence independently fully expanded",same(normal(c.previous_consequence,defs),normal(c.previous_expanded_consequence,defs)));
 r.check("new U13 consequence independently fully expanded",same(normal(c.new_consequence,defs),normal(c.expanded_new_consequence,defs)));
 const oldExpr=parseExpr(c.previous_consequence),newExpr=parseExpr(c.new_consequence);
 r.check("same original U5 conditional",oldExpr[0]==="→"&&newExpr[0]==="→"&&same(oldExpr[1],newExpr[1]));
 const tailOffset=c.new_consequence.indexOf("∀ pairs,"),oldOffset=c.previous_consequence.indexOf("∀ pairs,");
 r.check("same entire local index and selected-prefix conditions",tailOffset>=0&&oldOffset>=0&&c.new_consequence.slice(0,tailOffset)===c.previous_consequence.slice(0,oldOffset));
 const tail="∀ pairs, ElevenFiveFourMirroredPairedFirstExit.MirroredPairedStop (columnSum e E) u E L k selected pairs → u (k+2*pairs+1)=13 → k+2*pairs+1<selected → ElevenFiveFourMirroredPairedThirteenAdvance.MirroredPairedThirteenAdvanceProfile (columnSum e E) u E L (k+2*pairs+1) selected";
 r.check("exact SAME-pairs strict U13 tail",same(parseExpr(c.new_consequence.slice(tailOffset).trim().slice(0,-2)),parseExpr(tail)));
 r.check("exact parent and generic imports only",same(b.meta.imports,[prior.module,U13_MODULES.generic]));
 const opens=x=>[...x.matchAll(/^open (.+)$/gm)].map(m=>m[1]);
 r.check("all inherited source scopes preserved",same(opens(s),opens(parent)));
 r.check("all inherited audit scopes preserved",same(opens(b.audit),opens(parentAudit)));
 r.check("UniformNineRun full audit scope retained",b.audit.includes("open "+U13_NS+"ElevenSixFourteenUniformNineRun\n"));
 r.check("entire proof matches construction",current.proof===c.proof.trimEnd());
 r.check("entire original proof context exact",f["context/CurrentActualParent.PROOF.txt"].trimEnd()===parentPub.proof);
 const del=JSON.parse(f["PROOF_DELTAS.json"]);
 r.check("exact six proof edits declared",del.edits.length===6&&p.proof_edit_count===6&&del.inverse_exact===true);
 r.check("whole original proof pin exact",same(pinText(f["context/CurrentActualParent.PROOF.txt"]),del.original_proof_bytes));
 let forward=f["context/CurrentActualParent.PROOF.txt"];for(const[from,to]of del.edits)forward=oneReplace(forward,from,to);
 r.check("all six forward edits reproduce complete current proof",forward===c.proof);
 let inverse=c.proof;for(const[from,to]of [...del.edits].reverse())inverse=oneReplace(inverse,to,from);
 r.check("all six inverse edits restore complete original proof",inverse===f["context/CurrentActualParent.PROOF.txt"]);
 const delta=JSON.parse(f["CONSEQUENCE_DELTA.json"]);
 r.check("recorded tail substitution reproduces complete consequence",oneReplace(c.previous_consequence,delta.old,delta.new)===c.new_consequence);
 r.check("recorded tail inverse restores complete old consequence",oneReplace(c.new_consequence,delta.new,delta.old)===c.previous_consequence);
 r.check("recorded actual stop/profile fragments retained",occurrences(c.new_consequence,delta.compactStop)===1&&occurrences(c.new_consequence,delta.compactProfile)===1);
 const proof=current.proof;
 const required=[
 ["same original13 parent call","t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal"],
 ["same actual original column","let u := columnSum d L"],
 ["existing actual admissibility","NormalizationBridge.canonical_admissible (orbit 196 t) d L hd"],
 ["whole original result retained","refine ⟨hparent,?_⟩"],
 ["same original conditional call","hparent.2 h16 hU10 hQ11 f a e F A E hf ha he"],
 ["same original run","hRun hQNextNine hThirteen"],
 ["same selected pairing","have hOriginal := hPaired hFive hQFour hQNine selected hSelectedExit"],
 ["same growing E admissibility","NormalizationBridge.canonical_admissible (orbit 196 (t-1)) e E he"],
 ["exact20 generic argument application","(columnSum e E) u E L k k selected heAdm huAdm hLE heg heu\n    hcU hcT hcR hTTwo hPrefixTwo hPrefixThree (Nat.le_succ k) hOriginal"],
 ["same original index chain","let i := ((x+2)+n)\n  let j := (i+1)+1\n  let m := j+1\n  let k := m+1"],
 ["same S/Z width chain","let S := nextColumns Q L\n  let Z := nextColumns S (L+1)"],
 ["same universal supplied stop","intro pairs hStop hThirteenAt hStrict\n  exact hBound.2 pairs hStop hThirteenAt hStrict"],
 ["original full six-digit prefix","[u 0,u 1,u 2,u 3,u 4,u 5]=[1,7,15,11,6,14] := hp"],
 ["unchanged T-low2 helper application","initial_successor_low_two u L huAdm hL hcU hFirstPrefix.1 hSecondPrefix.1"],
 ["third prefix projection","have hThirdPrefix := List.cons.inj hSecondPrefix.2"],
 ["fourth prefix projection","have hFourthPrefix := List.cons.inj hThirdPrefix.2"],
 ["actual U2 equality derived","have hPrefixTwo : u 2=15 := hThirdPrefix.1"],
 ["actual U3 equality derived","have hPrefixThree : u 3=11 := hFourthPrefix.1"]
 ];for(const[title,text]of required)r.check(title,proof.includes(text));
 for(const[clock,row]of [["hcU","u"],["hcT","T"],["hcR","R"]])r.check("same definitional nongrowth clock "+clock,proof.includes("change carry "+row+" L=0 at "+clock));


 const outer="hL30 x r hxr hx13 hcenter hr hState hFour hBefore hProfiles hEA hLE hroomA hroomE hroomL hQPorts hQProfile hAfter hNo hNext hSecondGap hNoSecond hRun".split(" ");
 const inner="hEightSeed hPhaseFour hFA hfg hag heg hfa hae heu hFrame n hn hFrameN hExit hEarlier hPoints hTerminal hFiveFollowing hReturned hReturnedWidth hFourFollowing hMirrored hInlet hPaired hPairedTerminal hPairedTwelve".split(" ");
 const obtains=[...proof.matchAll(/obtain ⟨([^⟩]+)⟩\s*:=/g)].map(m=>m[1].trim().split(/\s*,\s*/)),constructs=[...proof.matchAll(/refine ⟨([^⟩]+)⟩/g)].map(m=>m[1].trim().split(/\s*,\s*/));
 r.check("same outer x/r witnesses fully projected",same(obtains[0],outer));
 r.check("same inner n/terminal/U12 witnesses fully projected",same(obtains[1],inner));
 r.check("same entire outer tuple reconstructed",same(constructs[1],[...outer.slice(0,-1),"?_"]));
 r.check("same entire inner tuple reconstructed",same(constructs[2],[...inner,"?_"]));
 r.check("no existential witness replacement",obtains.length===2&&constructs.length===3&&same(constructs[0],["hparent","?_"]));
 for(const name of ["hTerminal","hPairedTerminal","hPairedTwelve"])r.check("distinct retained result field "+name,inner.includes(name)&&occurrences(proof,name)===2);
 r.check("one exact20-argument generic application",occurrences(proof,"ElevenFiveFourMirroredPairedThirteenAdvance.paired_first_non_nine_thirteen_advance")===1);
 r.check("actual start=k bound derived internally",proof.includes("u E L k k selected")&&proof.includes("hPrefixTwo hPrefixThree (Nat.le_succ k) hOriginal"));
 r.check("original selected certificate introduced once",occurrences(proof,"intro hQFour hQNine selected hSelectedExit")===1);
 r.check("no new actual scalar search or witness choice",["omega","decide","choose","rcases","by_cases","interval_cases","fin_cases","sorry","admit"].every(x=>!new RegExp("\\b"+x+"\\b").test(proof)));
 for(const n of ["MirroredThirteenAdvanceProfile","MirroredPairedThirteenAdvanceProfile","MirroredPairedTwelveExitProfile","PairedTerminalProfile","MirroredSeventeenRows","MirroredStrictTerminalRows","MirroredSelectedTerminalRows","MirroredPairedStop","MirroredPairFrame","MirroredPairProfile","MirroredPairRecord","MirroredSelectedExit","MirroredThirdRow","MirroredNinePoint"])r.check("complete actual audit expands "+n,!new RegExp("\\b"+n+"\\b").test(audit.header));
 r.check("historical uncompiled parent qualification retained",p.actual_parent.status.includes("Source-only")&&p.generic_supplier.status.includes("Source-only"));
 const ap=reviewedGeneric.acceptedP13.entry;
 r.check("accepted arithmetic supplier literal source pin",same(p.accepted_arithmetic_source.source,ap.source));
 r.check("accepted arithmetic supplier actual run/job",p.accepted_arithmetic_source.original_run===ap.run&&p.accepted_arithmetic_source.original_job===ap.job);
 const findings=[
 ["Completed U12 authority","The entire d04f actual parent source and full418662-byte audit bind the genuine238+17 independent review. Historical source-only metadata is retained; no native acceptance is inferred."],
 ["Original13 arguments","All thirteen public hypotheses and their order remain byte-identical. The actual theorem adds no prefix, selected-exit, room, U13 or E-history premise."],
 ["Whole parent result","The whole prior compact conclusion is the first source conjunct, and its entire literal expanded conclusion is the first audit conjunct. Every U12 and earlier strict/equality branch remains."],
 ["Append-only strengthening","One precise old consequence gains a conjunction with the new strict-U13 consequence. The exact inverse restores both whole prior compact and expanded conclusions."],
 ["Same outer witnesses","The existing x and r, center and room facts, Q ports, profiles and complete run field are reconstructed unchanged."],
 ["Same inner witnesses","The same n, original frame/exit/history, hInlet, hPaired, hPairedTerminal and hPairedTwelve are retained. No new existential or paired witness is selected."],
 ["Actual prefix facts","Two added List.cons.inj projections derive U2=15 andU3=11 from the existing six-digit prefix. These supply the generic boundary exclusion without strengthening the original assumptions."],
 ["Actual T-low2","The three inherited private helpers and initial_successor_low_two call are literal copies of the reviewed U12 parent. They still derive T-low2=1 from actual U0/U1 and nongrowth."],
 ["Actual E/U rows","The original canonical predecessor gives E admissibility; existing hLE, heg and heu supply the actual width, growth and row agreement. No abstract free carry replaces the real row."],
 ["Exact generic20 application","One call applies the independently reviewed generic endpoint with the same E/U rows, E/L widths, start=k, k, selected, all clocks and the three derived prefix facts."],
 ["Internal start guard","Nat.le_succ k proves start≤k+1 because start is exactly k. The selected prefix is the original complete certificate."],
 ["Every same paired stop","The added consequence universally strengthens each supplied pair count and original MirroredPairedStop; it never replaces the same stop witness."],
 ["Strict U13 scope","Only Ustop13 with stop<selected gains the profile. All equality-at-selected and U12/U14 outcomes remain in the retained parent."],
 ["Exact next-column alternatives","The new output keeps current E5/14 and either selected=p+1 or p+2<selected with complete next two U/T/R/Q columns and E3/12, E1/10 aliases. It asserts no fixed later-exit bound or A recurrence."],
 ["Full literal audit","The479813-byte audit preserves the entire old expanded parent and independently expands the complete new U13 tail. Every paired/profile shorthand is absent from the audit type."],
 ["Namespace scope retained","All original source and audit open directives remain in order, including UniformNineRun. No previously repaired audit-scope gap is reintroduced."],
 ["Six exact proof changes","Applying all six recorded substitutions reconstructs the complete new proof; reversing them restores the entire3161-byte old proof. The actual proof contains no new scalar search."],
 ["Source-only review","Only pure JavaScript text/data checks execute. There are no Lean/native stages, old proof rebuilds, original-provider reads, or candidate/ref/main writes."]
 ];findings.forEach(([title,evidence])=>r.finding(title,evidence));
 return{whole_parent_source:pinText(parent),whole_parent_audit:pinText(parentAudit),original_public_arguments:current.arguments,old_consequence:c.previous_consequence,new_consequence:c.new_consequence,expanded_new_consequence:c.expanded_new_consequence,normalized_new_type_pin:pinText(JSON.stringify(normal(c.new_consequence,defs))),proof_inverse:{edits:6,original:del.original_proof_bytes,current:pinText(c.proof)}};
}
function reviewU13(I,programPin){
 const pins={};for(const[name,want]of Object.entries(U13_PINS)){if(typeof I[name]!=="string")throw Error("Missing input "+name);const p=pinText(I[name]);if(!same(p,want))throw Error("Input pin mismatch "+name);pins[name]=p;}
 const rg=new Review("generic"),ra=new Review("actual");
 for(const r of [rg,ra])for(const[name,p]of Object.entries(pins))r.check("immutable authority input "+name,same(p,U13_PINS[name]));
 const g=commonReview(rg,"generic",I.generic_packet),a=commonReview(ra,"actual",I.actual_packet),gd=reviewGenericU13(rg,g,I),ad=reviewActualU13(ra,a,g,gd,I);
 const{defs,...genericExtra}=gd;
 return{generic:completeReport(rg,g,programPin,pins,{mathematical_bindings:genericExtra}),actual:completeReport(ra,a,programPin,pins,{parent_and_new_consequence:ad})};
}
