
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


const U12_PINS={
 generic_packet:{bytes:368360,sha256:"751794a903f1f3cd486d9d7c1fb22871de43e4d78ca02ad79b3445fc20e5446f",git_blob:"96518b56da5de399f39d56850d85fd1d6440c4a5"},
 actual_packet:{bytes:2078929,sha256:"43e002c3b85ee19e573fb6fd7ce6209c4d6f53de1ecfb51a5f4b617d295b0d94",git_blob:"d04f05a0efc5a11078ac9d13a464a8c3c2ec5bfe"},
 terminal_generic_review:{bytes:51962,sha256:"8052a0cdb56b355f0ff8b1eaa55cb9b385e455a07e54ae93417ca23c426e7e89",git_blob:"9f9784113d73ca7f06417703a085c63507422bb1"},
 terminal_actual_review:{bytes:467423,sha256:"558425af68d8a65ce3c079217caa7b2e59bfd3f0a0cca39077464e028b542150",git_blob:"fc1fcb3f99d77a8332fdb82a2c339bbd3fd17c8d"},
 initial_actual_review:{bytes:370376,sha256:"6a002885241a0fb0a84ae1a636e5e4cb3926df10e6e900ed0a52f74eef514e01",git_blob:"a7c14cbb549cd46f0c26e21b04966f7a4ef867e9"},
 type_parser_authority:{bytes:32915,sha256:"027a0199801b6b21a95d585c1853270a0cc938631dd71950fbd7dd265b36f5a3",git_blob:"0947f67593574c1b60596e0ade2a2e56e8268e3b"},
 mirrored_next_source:{bytes:30715,sha256:"3ded7eee4fd5c81283ab9a10d9dfec8a47219ef06d415a725aca66ce96818f18",git_blob:"c3b01771ef0a47189a484f114bd6bc43ff78f507"},
 mirrored_next_admission:{bytes:20741,sha256:"cd327a4891bb6a750157f51413c0605be3398e898dc53fa186a3b2b44a380ce3",git_blob:"7a7546a5cc439f909b9339d7135aebafef64ac1f"},
 seven_five_review:{bytes:18361,sha256:"0b846413d3dd149e9eabfeb19093c2f2248f75b1bc24e50ff6f235af41de45c8",git_blob:"74d982f73aff915fd981cc79da0a6f58edbc9f98"},
 foundation:{bytes:218799,sha256:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",git_blob:"8a865176625283648a8a20dd2411ed77670eb0a2"}
};
const U12_NS="P196.Direct196Nongrowth.";
const U12_MODULES={generic:U12_NS+"ElevenFiveFourMirroredPairedTwelveExit",actual:U12_NS+"ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourMirroredPairedTwelveExit"};
const U12_NAMES={generic:["physical_eight_seventeen_twelve_exit","paired_first_non_nine_twelve_bound"],actual:["actual196_q_sixteen_five_nine_swapped_r_five_four_mirrored_paired_twelve_exit"]};
const U12_SOURCE={generic:{bytes:23780,sha256:"74266c92ff67e9460cdd0574a1f18d32b32c6c276cf99d794484b196ad2fd1ee",git_blob:"3671ef590a197ec91a4988b81296b898a36a8df1"},actual:{bytes:76483,sha256:"cd9c6929d43b9367b9e0ad91d63968469903ef2a27d01f6bf725617d3ec927fc",git_blob:"987e7983cf180056db2b074bea3e4ff1257eee69"}};
const U12_AUDIT={generic:{bytes:23508,sha256:"1361eb4433078ad534429fbd9f629242f06309f27207d0a904408823edaf9191",git_blob:"11fec2c67cd82b16248f36798e724e4f5a0ba118"},actual:{bytes:418662,sha256:"032ac151663851eb613238c7e151fc9cc3141a62dec0b435b28f2c12ef0b33ff",git_blob:"3924736f3c13dc6a480d50012aaebbc2d505bd44"}};
class Review{
 constructor(label){this.label=label;this.results=[];this.findings=[];}
 check(name,ok,details){const x={name,passed:!!ok};if(details!==undefined)x.details=details;this.results.push(x);if(!ok)throw Error(JSON.stringify({scope:this.label,...x}));}
 finding(title,evidence){this.findings.push({title,evidence});}
}
function occurrences(text,part){if(!part)throw Error("Empty search");return text.split(part).length-1;}
function oneReplace(raw,from,to){if(occurrences(raw,from)!==1)throw Error("Replacement is not unique: "+from.slice(0,100));return raw.replace(from,to);}
function renderGeneric(c){
 const definitions=Object.values(c.definitions).map(x=>x.trimEnd()).join("\n\n")+"\n\n";
 const copies=Object.values(c.copied_p_column).map(x=>x.trimEnd()).join("\n\n")+"\n\n"+c.copied_base.trimEnd()+"\n\n";
 const decs=c.declarations.map(d=>"theorem "+d.name+"\n"+d.arguments+" :\n"+d.goal+" := by\n"+d.proof).join("\n");
 return{source:c.header+definitions+copies+c.private_helpers+decs+"\n"+c.declarations.map(d=>"#print axioms "+d.name).join("\n")+"\n\nend "+c.module+"\n",audit:c.audit_header+c.type_examples.join("\n")+"\n"+c.endpoints.map(x=>"#print axioms "+x).join("\n")+"\n",examples:c.type_examples};
}
function renderActual(c){
 const added=oneReplace(c.current_added_conclusion,c.previous_consequence,"("+c.previous_consequence+") ∧\n            ("+c.new_consequence+")");
 const expandedAdded=oneReplace(c.current_expanded_added_conclusion,c.previous_expanded_consequence,"("+c.previous_expanded_consequence+") ∧\n            ("+c.expanded_new_consequence+")");
 const goal="    (\n"+c.retained_parent_goal+"\n    ) ∧ (\n"+added+"\n    )",expandedGoal="    (\n"+c.retained_expanded_parent_goal+"\n    ) ∧ (\n"+expandedAdded+"\n    )";
 const example="example\n"+c.original_public_arguments+" :\n"+expandedGoal+" := by\n  exact "+c.endpoint+" t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n";
 return{source:c.header+c.copied_helpers+"theorem "+c.theorem+"\n"+c.original_public_arguments+" :\n"+goal+" := by\n"+c.proof+"\n#print axioms "+c.theorem+"\n\nend "+c.module+"\n",audit:c.audit_header+example+"\n#print axioms "+c.endpoint+"\n",examples:[example],goal,expandedGoal,added,expandedAdded};
}
function commonReview(r,label,raw){
 const p=JSON.parse(raw),files=Object.fromEntries(Object.entries(p.files).map(([n,d])=>[n,d.content])),source=files[U12_MODULES[label].split(".").pop()+".lean.txt"],audit=files["ImportedAudit.lean.txt"],counts=label==="generic"?[22,18]:[13];
 const c=JSON.parse(files["CONSTRUCTION.json"]),meta=JSON.parse(files["ENDPOINTS.json"]),prov=JSON.parse(files["PROVENANCE.json"]),built=label==="generic"?renderGeneric(c):renderActual(c),pub=publicParts(source),decs=declarations(source);
 r.check("exact immutable "+label+" packet",same(pinText(raw),U12_PINS[label+"_packet"]));
 r.check("source-only packet status",p.status==="SOURCE_ONLY_UNCOMPILED");
 r.check("module identity",p.module===U12_MODULES[label]);
 r.check("complete endpoint and argument cardinalities",p.full_endpoints===counts.length&&same(p.argument_counts,counts));
 r.check("complete bounded inventory",Object.keys(files).length===(label==="generic"?36:24));
 r.check("safe relative file paths",Object.keys(files).every(n=>!n.startsWith("/")&&!n.split("/").includes("..")&&!n.includes("\0")));
 for(const[n,d]of Object.entries(p.files)){const q=pinText(d.content);for(const k of ["bytes","sha256","git_blob"])r.check("file "+k+": "+n,q[k]===d[k]);}
 r.check("independently pinned current source",same(pinText(source),U12_SOURCE[label]));
 r.check("independently pinned full audit",same(pinText(audit),U12_AUDIT[label]));
 r.check("complete source independently reconstructed",built.source===source);
 r.check("complete full audit independently reconstructed",built.audit===audit);
 const expected=U12_NAMES[label].map(n=>U12_MODULES[label]+"."+n);
 for(const[m,title]of [[c,"construction"],[meta,"endpoint metadata"]]){r.check(title+" source pin",same(m.source,pinText(source)));r.check(title+" audit pin",same(m.audit,pinText(audit)));}
 r.check("exact qualified endpoint order",same(meta.endpoints,expected));
 r.check("literal module imports",same([...source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),meta.imports));
 r.check("metadata full endpoint counts",meta.full_endpoints===counts.length&&same(meta.argument_counts,counts)&&meta.audit_layout==="batched");
 r.check("metadata full literal examples",same(meta.type_examples,built.examples));
 r.check("metadata audit header",meta.audit_header===c.audit_header);
 r.check("native full-audit renderer exact",meta.audit_header+meta.type_examples.join("\n")+"\n"+meta.endpoints.map(n=>"#print axioms "+n).join("\n")+"\n"===audit);
 r.check("trimmed full-audit renderer exact",meta.audit_header+meta.type_examples.map(x=>x.trimEnd()).join("\n\n")+"\n\n"+meta.endpoints.map(n=>"#print axioms "+n).join("\n")+"\n"===audit);
 r.check("only intended public theorems",same(Object.keys(pub),U12_NAMES[label]));
 r.check("full audit example count",[...audit.matchAll(/^example$/gm)].length===counts.length);
 r.check("full audit qualified axiom requests",same([...audit.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),expected));
 r.check("source axiom requests",same([...source.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),U12_NAMES[label]));
 for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])r.check("unchanged source/audit option "+opt,occurrences(source,"set_option "+opt)===1&&occurrences(audit,"set_option "+opt)===1);
 const clean=withoutComments(source);for(const pat of [/\bsorry\b/,/\badmit\b/,/^\s*axiom\s/m,/\bunsafe\b/,/\bimplemented_by\b/,/\bextern\b/,/\bnative_decide\b/,/\bby_contra\b/,/#eval/,/#reduce/])r.check("no proof escape "+pat,!pat.test(clean));
 r.check("no authored native/provider/ref/main",same(prov.execution,{native:0,provider_original:0,ref:0,main:0}));
 const author=JSON.parse(files["AUTHOR_CHECKS.json"]);r.check("preserved author static report cardinality",author.checks===author.results.length&&author.results.every(x=>x.pass===true)&&author.native_executions===0);
 for(let i=0;i<U12_NAMES[label].length;i++){const name=U12_NAMES[label][i],d=pub[name],ex=auditParts(meta.type_examples[i]);r.check(name+" explicit argument count",d.binders.length===counts[i]);r.check(name+" audit binder names/order",same(d.binders.map(x=>x[0]),ex.binders.map(x=>x[0])));r.check(name+" complete qualified audit application",ex.proof.trim()==="exact "+expected[i]+" "+d.binders.map(x=>x[0]).join(" "));}
 return{p,files,source,audit,c,meta,prov,built,pub,decs};
}
function completeReport(r,b,programPin,inputPins,extra={}){
 return{schema:"p196-independent-u12-source-api-review-v1",status:"PASS_SOURCE_API_FULL_TYPE_STATIC_ONLY",reviewer:"verification_route",source_author:"direct196_frontier",delegation:"Root explicitly assigned independent source/API/mathematics review; no source/controller authorship is claimed by this reviewer for these modules.",module:b.p.module,packet:U12_PINS[r.label+"_packet"],source:pinText(b.source),audit:pinText(b.audit),full_endpoints:b.meta.full_endpoints,endpoints:b.meta.endpoints,argument_counts:b.meta.argument_counts,checks:r.results.length,all_checks_pass:r.results.every(x=>x.passed),results:r.results,findings_count:r.findings.length,findings:r.findings,complete_public_declarations:b.pub,complete_literal_audit_examples:b.meta.type_examples,file_inventory:Object.fromEntries(Object.entries(b.p.files).map(([n,d])=>[n,{bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob}])),input_pins:inputPins,executed_program:programPin,execution:{pure_javascript_data_checks:true,host_python:false,lean_compile:0,native_replay:0,provider_original:0,ref:0,main:0},limits:["This is an independent source/API/mathematics review, not Lean kernel validation or native acceptance.","The host was offline. No author program, proof module, native engine or provider-original acquisition was executed.","Previously reviewed parents are reused at their exact source/audit/report pins. Their source-only status is not promoted by this review.","The parser compares the complete new generic types and literal tail expansions, with capture-avoiding let/definition expansion and quantifier alpha-normalization; unchanged large parent statements are retained byte-exact."],...extra};
}


function reviewGenericU12(r,b,I){
 const {files:f,c,prov:p,source:s,pub,decs}=b,prior=JSON.parse(I.terminal_generic_review),approval=JSON.parse(I.mirrored_next_admission),seven=JSON.parse(I.seven_five_review);
 r.check("completed prior terminal236+18 authority",prior.checks===236&&prior.findings_count===18&&prior.all_checks_pass&&prior.results.every(x=>x.passed));
 r.check("prior terminal source exact",same(pinText(f["context/PairedTerminal.lean.txt"]),prior.source)&&same(p.prior_terminal.source,prior.source));
 r.check("prior terminal full audit exact",same(pinText(f["context/PairedTerminal.ImportedAudit.lean.txt"]),prior.audit)&&same(p.prior_terminal.audit,prior.audit));
 r.check("prior terminal packet/report exact",same(p.prior_terminal.packet,prior.packet)&&p.prior_terminal.independent_review.report===U12_PINS.terminal_generic_review.git_blob);
 for(const[local,old]of [["context/PairedFirstExit.definitions.json","context/PairedFirstExit.definitions.json"],["context/TERMINAL_ROWS.json","TERMINAL_ROWS.json"],["expand_paired.mjs","expand_paired.mjs"],["expand_terminal.mjs","expand_terminal.mjs"]])r.check("literal inherited reviewed file "+local,same(pinText(f[local]),prior.file_inventory[old]));
 r.check("genuine accepted MirroredNext source byte-exact",f["context/MirroredNext.lean.txt"]===I.mirrored_next_source&&same(p.p_column.source,pinText(I.mirrored_next_source)));
 r.check("genuine Root admission raw byte-exact",f["context/MirroredNext.ROOT_ADMISSION.json"]===I.mirrored_next_admission);
 r.check("Root admission is original full2 success only",approval.status==="ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL_TYPE_AXIOM_AUDIT"&&approval.module===U12_NS+"ElevenFiveFourMirroredNext"&&approval.scope.accepted_new_modules===1&&approval.scope.accepted_full_endpoints===2&&approval.scope.successful_new_native_stages===3&&approval.scope.old_native_stages===0);
 r.check("accepted source pinned by Root admission",same(approval.source,pinText(I.mirrored_next_source))&&approval.source_authority.source_blob===U12_PINS.mirrored_next_source.git_blob);
 r.check("source-authority repair and acceptance distinct",approval.source_authority.review_blob==="c758d24409fbeaa2e6afbc26b502077d4d712782"&&p.p_column.acceptance.blob===U12_PINS.mirrored_next_admission.git_blob&&p.p_column.author_source.git_blob!==undefined);
 r.check("historical5ab source separately preserved",same(pinText(f["context/MirroredNext.HISTORICAL_5ab.lean.txt"]),p.p_column.author_source)&&p.p_column.author_source.git_blob!==approval.source.git_blob);
 const names=["nongrowth_equation","growth_equation","growth_digit_equation","reflected_carry","incoming_scalar_exclusion","next_low_exact","zero_low_to_fourteen","zero_back_one_low_output","zero_back_zero_low_seven","after_twelve_point","after_three_point"];
 r.check("exact eleven accepted helper names/order",same(Object.keys(c.copied_p_column),names));
 for(const name of names){const copied=f["copied/"+name+".lean.txt"],cur=rawDeclaration(s,name),old=rawDeclaration(I.mirrored_next_source,name),hist=rawDeclaration(f["context/MirroredNext.HISTORICAL_5ab.lean.txt"],name);
 r.check("literal accepted helper "+name,copied.trimEnd()===old);
 r.check("literal current helper "+name,cur===old&&c.copied_p_column[name].trimEnd()===old);
 r.check("historical helper unchanged "+name,hist===old);
 r.check("helper provenance pin "+name,same(pinText(copied),p.literal_private_copies[name]));}
 r.check("source-reviewed81c authority full99+19",seven.checks_passed===99&&seven.findings_count===19&&seven.checks.every(x=>x.passed)&&seven.packet.git_blob==="81c78fae3855c40cbd141819b39a0d65237beb1e");
 r.check("exact81c helper source pinned by independent authority",same(pinText(f["context/SevenFiveReturn.lean.txt"]),seven.source)&&same(p.base_scalar.source,seven.source));
 r.check("twelfth helper literal and correctly qualified",rawDeclaration(f["context/SevenFiveReturn.lean.txt"],"incoming_a_base")===c.copied_base.trimEnd()&&rawDeclaration(s,"incoming_a_base")===c.copied_base.trimEnd()&&f["copied/incoming_a_base.lean.txt"].trimEnd()===c.copied_base.trimEnd());
 r.check("twelfth helper provenance exact",same(pinText(f["copied/incoming_a_base.lean.txt"]),p.base_scalar.helper_pin)&&p.base_scalar.status.includes("Source-reviewed 99+19"));
 const rows=JSON.parse(f["context/TERMINAL_ROWS.json"]),vars=["x","t","r","q","eta","theta","phi","ul","tl","rl"],rawRows=prior.exact_row_table.map(row=>"("+row.map((v,i)=>vars[i]+"="+v).join(" ∧ ")+")");
 r.check("all seven terminal rows literal prior authority",same(rows.all,rawRows));
 r.check("strict rows exactly original1,2,6",same(rows.strict,[1,2,6].map(i=>rawRows[i])));
 r.check("equality rows exactly original3,4,5",same(rows.selected,[3,4,5].map(i=>rawRows[i])));
 const firstDefinitions=JSON.parse(f["context/PairedFirstExit.definitions.json"]),entries=[
 {source:Object.values(firstDefinitions).join("\n"),namespace:U12_NS+"ElevenFiveFourMirroredPairedFirstExit"},
 {source:f["context/PairedTerminal.lean.txt"],namespace:U12_NS+"ElevenFiveFourMirroredPairedTerminal"},
 {source:"def MirroredSeventeenRows (x t r q eta theta phi ul tl rl : Nat) : Prop :=\n"+rawRows.join(" ∨\n")+"\n",namespace:U12_NS+"ElevenFiveFourMirroredSeventeenNineIncoming"},
 {source:Object.values(c.definitions).join("\n"),namespace:c.module}];
 const defs=definitionMap(entries),types=[];
 r.check("new single complete profile definition",same(Object.keys(c.definitions),["MirroredPairedTwelveExitProfile"]));
 const expectedProfile="p+2<E ∧ p<selected ∧ selected≤p+2 ∧ ((e p=4 ∧ carry e (E-p)=0 ∧ carry e (p+1)=0 ∧ selected=p+1) ∨ (e p=13 ∧ carry e (E-p)=1 ∧ carry e (p+1)=1 ∧ (selected=p+1 ∨ selected=p+2)))";
 r.check("exact E4/E13 result with all actual carries",same(normal(decs.MirroredPairedTwelveExitProfile.body),normal(expectedProfile)));
 const examples=b.meta.type_examples;
 for(let i=0;i<c.declarations.length;i++){const d=c.declarations[i],publicD=pub[d.name],expanded=auditParts(examples[i]),prefix=d.name+" ";
 r.check(prefix+"exact construction public header",publicD.header===d.arguments+" :\n"+d.goal);
 r.check(prefix+"exact entire public proof",publicD.proof===d.proof.trimEnd());
 r.check(prefix+"exact call binder order",same(d.call_arguments.split(/\s+/),publicD.binders.map(x=>x[0])));
 for(let j=0;j<publicD.binders.length;j++){const[n,t]=publicD.binders[j];r.check(prefix+"independently expanded full parameter "+n,same(normal(t,defs),normal(expanded.binders[j][1],defs)));}
 const compact=normal(publicD.goal,defs),literal=normal(expanded.goal,defs);
 r.check(prefix+"independent complete expanded result",same(compact,literal));
 r.check(prefix+"literal example fully expands every new/inherited predicate",!/\b(?:PairedTerminalProfile|Mirrored[A-Z][A-Za-z0-9_]*)\b/.test(expanded.header));
 r.check(prefix+"no public broad arithmetic",!/\b(?:omega|decide|by_contra)\b/.test(publicD.proof));
 types.push({endpoint:b.meta.endpoints[i],argument_names:publicD.binders.map(x=>x[0]),normalized_result_pin:pinText(JSON.stringify(compact)),literal_example:examples[i]});}
 const physical=pub.physical_eight_seventeen_twelve_exit,paired=pub.paired_first_non_nine_twelve_bound;
 r.check("physical exact22 binder names",same(physical.binders.map(x=>x[0]),"e u E L p selected he hu hEL heg heu hU0 hT0 hR0 hTTwo hp0 hRoom hPrevious hELow hTerminal hUTwelve hNine".split(" ")));
 r.check("paired exact18 binder names",same(paired.binders.map(x=>x[0]),"e u E L start k selected he hu hEL heg heu hU0 hT0 hR0 hTTwo hStart hOriginal".split(" ")));
 const pt=Object.fromEntries(physical.binders),kt=Object.fromEntries(paired.binders);
 for(const[name,type]of Object.entries({hRoom:"p+1<E",hTTwo:"carry (nextColumns u L) 2=1",hPrevious:"e (p-1)=8+9*carry e (E-(p-1))",hELow:"carry e p=carry e (E-(p-1))",hUTwelve:"u p=12"}))r.check("physical exact actual premise "+name,same(normal(pt[name]),normal(type)));
 r.check("no added A/history/free-bit public inputs",!physical.binders.some(([n])=>["a","A","beta","back","low","theta","phi"].includes(n)));
 r.check("real paired start guard retained",same(normal(kt.hStart),normal("start≤k+1")));
 r.check("entire physical terminal result retained",same(parseExpr(physical.goal)[1],parseExpr(pt.hTerminal))&&physical.proof.includes("refine ⟨hTerminal,?_⟩"));
 r.check("entire original selected/finite result retained",same(parseExpr(paired.goal)[1],parseExpr(kt.hOriginal))&&paired.proof.includes("refine ⟨hOriginal,?_⟩"));
 const stopDefs=declarations(f["context/PairedTerminal.lean.txt"]),terminalConj=splitOp(normal(stopDefs.PairedTerminalProfile.body,defs),"∧");
 r.check("terminal strict/equality projection is last fourth conjunct",terminalConj.length===4&&terminalConj[3][0]==="∨"&&decs.twelve_terminal_fields.body.includes("rcases hTerminal.2.2.2 with hStrict | hEqual"));
 r.check("strict U12 is unique and equality has no U12",prior.strict_row_indices.filter(i=>prior.exact_row_table[i][0]===12).length===1&&prior.selected_row_indices.every(i=>prior.exact_row_table[i][0]!==12));
 const twelveRow=prior.exact_row_table[1];r.check("exact U12 actual inner and next-low cuts",same(twelveRow.slice(4),[0,0,1,1,0,0]));
 r.check("all six cuts projected after four row values",decs.twelve_terminal_fields.body.includes("exact ⟨hStrict.1,h12.2.2.2.2⟩"));
 r.check("all other strict/equality U12 contradictions exact",occurrences(decs.twelve_terminal_fields.body,"twelve_ne_thirteen")===3&&occurrences(decs.twelve_terminal_fields.body,"twelve_ne_fourteen")===2);
 for(const text of ["by_cases h : p+2<E","have hIndex : L-(p+1)=2 := by omega","rw [hIndex,hTTwo] at hInner"])r.check("derived room boundary "+text,decs.twelve_next_room.body.includes(text));
 r.check("room helper actual width and two observed carries",same(splitHeader(decs.twelve_next_room.header).binders.map(x=>x[0]),["T","E","L","p","hEL","hRoom","hTTwo","hInner"]));
 // Linear identities only; no digit assignment search or scalar enumeration.
 const growth=[0,1,-1,-1,0,4],column=[-1,-1,0,1,10,0],goal=[1,0,1,0,-10,-4];
 r.check("shifted balance is exact negative sum of two equations",growth.map((x,i)=>-x-column[i]).every((x,i)=>x===goal[i]));
 r.check("shifted balance exact two actual equations",decs.twelve_shifted_balance.header.includes("12+10*beta=out+(8+9*beta)+back")&&decs.twelve_shifted_balance.header.includes("out+10*low=x+beta")&&splitHeader(decs.twelve_shifted_balance.header).goal==="x+back=4+10*low");
 const alias=decs.twelve_e_aliases.body;
 for(const text of ["growth_digit_equation e E p he","rw [hU,hPrevious] at hGrowth","rw [hLow] at hColumn","reflected_carry e E p he hpE","incoming_a_base (e p) (carry e (E-(p-1)))","(carry e (E-(p+1))) (carry e (E-p)) (carry e (p+1)) 4","hRef hLowEquation hBalance"])r.check("actual E alias derivation "+text,alias.includes(text));
 r.check("all previous/inner/back carry bounds actual width E",["E-(p-1)","E-(p+1)","E-p"].every(x=>alias.includes("carry_bounded e E he.2.2.1 ("+x+") (Nat.sub_le _ _)")));
 r.check("actual next-low quotient uses same previous carry",alias.includes("change (e p+carry e p)/10=(e p+carry e (E-(p-1)))/10"));
 r.check("both current E4/0/0 and E13/1/1 aliases retained",splitHeader(decs.twelve_e_aliases.header).goal.includes("(e p=4 ∧ carry e (E-p)=0 ∧ carry e (p+1)=0) ∨")&&splitHeader(decs.twelve_e_aliases.header).goal.includes("(e p=13 ∧ carry e (E-p)=1 ∧ carry e (p+1)=1)"));
 const imp=decs.matched_twelve_three_three_impossible.body;
 for(const text of ["growth_digit_equation e E (p+1)","growth_digit_equation e E ((p+1)+1)","have hAtBound : e p≤13","have hLow1 : carry e (p+1)=e p/10","have hTwelve : 12=e p%10+8+carry e (E-p)","incoming_scalar_exclusion (e p) (e (p+1)) (carry e (p+1))","(output e ((p+1)+1)) hAtBound hE1 hBack0 hBack1 hLow1 hRef hTwelve h1 h2"])r.check("matched current facts and exact scalar reuse "+text,imp.includes(text));
 r.check("matched exclusion has no previous E8-only premise",!decs.matched_twelve_three_three_impossible.header.includes("hPrevious"));
 r.check("old E8-only public supplier not misapplied",!physical.proof.includes("physical_mirrored_twelve_exit_bound")&&!paired.proof.includes("physical_eight_one_twelve_exit"));
 const phy=physical.proof;
 for(const text of ["twelve_next_room T E L p hEL hRoom hTTwo hTBq","twelve_e_aliases e E p he hp0 hpE heg","((heu p hpL).trans hUTwelve)","rw [indexQ,heu q hqL] at hGrowQ","after_twelve_point u L q hu hqL hU0 hT0 hR0\n      hULq hUBq hTLq hTBq hRLq hRBq hQq","one_or_three_lower (u q) hNext.1 hULowerQ","after_three_point u L r hu hrL hU0 hT0 hR0\n        hULr hUBr hTLr hTBr hRLr hRBr hQr","hRoomStrong heg hAliases ((heu q hqL).trans hUq) ((heu r hrL).trans hUr)","four_growth_not_three (u q) (output e q)","hAtFour h4.1","twelve_two_positions p selected hBefore hBound"])r.check("physical exact supplier/witness transport "+text,phy.includes(text));
 r.check("no U3 assumption at next column",!physical.arguments.includes("u (p+1)=3")&&phy.includes("hAtQ : q<selected →"));
 r.check("no preassumed strict selected start",!physical.binders.some(([n])=>n==="hBefore")&&phy.includes("twelve_terminal_fields u L p selected hTerminal hUTwelve"));
 r.check("late two-column contradiction only under original Q prefix",phy.includes("hNine q (Nat.le_succ p) hqt")&&phy.includes("hNine r (Nat.le_trans (Nat.le_succ p) (Nat.le_succ (p+1))) hrt"));
 const selectedBody=splitOp(normal(declarations(firstDefinitions.MirroredSelectedExit).MirroredSelectedExit.body,defs),"∧");
 r.check("complete original selected certificate has11 clauses",selectedBody.length===11);
 r.check("paired source projects actual complete Q-nine prefix",paired.proof.includes("hOriginal.1"+".2".repeat(10)+" r (Nat.le_trans hStartStop hr) hBefore"));
 r.check("prior terminal generic exact12 argument call",paired.proof.includes("e u E L start k selected hu hU0 hT0 hR0 hOriginal"));
 r.check("same universal stop and complete terminal retained",paired.proof.includes("intro n hStop")&&paired.proof.includes("have hPoint := hTerminal.2 n hStop")&&paired.proof.includes("refine ⟨hPoint,?_⟩"));
 r.check("same paired frame previous index and low carry",paired.proof.includes("have hPreviousIndex : p-1=previous := Nat.add_sub_cancel previous 1")&&paired.proof.includes("exact hEPrevious")&&paired.proof.includes("exact hELow"));
 r.check("real start guard supplies later prefix room",paired.proof.includes("paired_start_before_stop start k n hStart"));
 r.check("physical22 call retains exact same rows/selected",paired.proof.includes("physical_eight_seventeen_twelve_exit e u E L p selected\n    he hu hEL heg heu hU0 hT0 hR0 hTTwo hP0 hRoom\n    hPreviousAt hLowAt hPointAt hTwelveAt hNine"));
 const del=JSON.parse(f["history/PUBLIC_PROOF_SCOPING.json"]),draft=f["history/PRE_FREEZE_DRAFT.lean.txt"],oldpub=publicParts(draft);
 r.check("prefreeze only ten+one public scoping edits",del.physical.length===10&&del.paired.length===1);
 let restored=s;for(const group of [del.paired,del.physical])for(const[from,to]of [...group].reverse())restored=oneReplace(restored,to,from);restored=oneReplace(restored,del.added_private_helpers,"");
 r.check("exact full prefreeze source inverse",restored===draft);
 r.check("nine small scoped helpers only",Object.keys(declarations(del.added_private_helpers)).length===9&&c.private_helpers.endsWith(del.added_private_helpers));
 for(const name of U12_NAMES.generic)r.check("prefreeze public type unchanged "+name,pub[name].header===oldpub[name].header);
 r.check("no reported native failure for prefreeze scoping",p.execution.native===0&&p.new_scalar_enumeration===false);
 for(const[name,count]of [["after_twelve_point",15],["after_three_point",15],["incoming_scalar_exclusion",16],["incoming_a_base",14]])r.check("exact reused helper arity "+name,splitHeader(decs[name].header).binders.length===count);
 const findingData=[
 ["Accepted helper provenance","All eleven copied MirroredNext private declarations are literal both in the original5ab source and the actually admitted R1 source c3b01771. Root7a754 binds the repaired full2 source; no old proof is rerun."],
 ["Separate source-only helper","The twelfth private helper incoming_a_base is literal from81c source b0cfc3c7, independently reviewed99+19. Its authority is source review, distinct from accepted MirroredNext."],
 ["Original terminal retained","The physical endpoint returns the complete PairedTerminalProfile unchanged. The paired endpoint returns the complete original selected certificate and finite-stop existence, then strengthens every supplied same stop."],
 ["Actual U12 terminal cuts","Only the strict U12 row survives. It gives actual inner carries U/T/R=0/0/1 and next-low carries1/0/0. No selected-equality row has U12."],
 ["Strong room derived internally","The input is only p+1<E. If p+2=E, L=E+1 makes the actual T reflected index L-(p+1) equal2, contradicting T-low2=1 and the terminal T-inner0. Hence p+2<E is derived."],
 ["Matched E8/E17 predecessor","The same previous reflected carry beta appears in e(p-1)=8+9*beta and current low carry=beta. Both previous E8 and E17 remain."],
 ["Actual shifted balance","Combining actual growth and column balance eliminates output and beta to give e(p)+Eback(p)=4+10*Elow(p+1). This was checked as a linear identity, without assignment enumeration."],
 ["Exact current E4/E13 aliases","The reflected and forward quotients at the actual E width feed the literal incoming_a_base with offset4. Both E4/back0/low0 and E13/back1/low1 remain correlated."],
 ["No E8-only API misuse","The older public twelve-exit wrapper assumes an E8 predecessor. The new proof instead reuses the literal private lemmas and derives their current-column premises from both matched E alternatives."],
 ["Next point from actual Q prefix","At q=p+1 strictly before the same selected exit, the copied after_twelve_point gives Uq1 or3. Actual E growth gives Uq≥3, hence Uq3 and all six outgoing carries."],
 ["Two-column contradiction bounded","If selected>p+2, the copied after_three_point forces the next U3. The two actual E growth equations and current aliases feed the unchanged accepted incoming_scalar_exclusion."],
 ["E4 exact next exit","If E(p)=4, actual first following growth gives Uq≥4, contradicting the strict-prefix Uq3. Therefore selected=p+1."],
 ["E13 retains both positions","The E13 arm preserves selected=p+1 or p+2, with actual reflected and forward carry1. It does not assert either alternative occurs."],
 ["Real prefix-start guard","The18-argument endpoint explicitly keeps start≤k+1. The same paired stop p=k+2*n+1 lies after start, so the original complete Q-nine prefix applies."],
 ["Same universal witness","No new pair count or selected index is chosen. The proof uses hTerminal.2 n hStop and the existing matched frame for every supplied n."],
 ["Exact full2 imported types","All22 and18 public parameter types and both complete results independently normalize to the literal examples. Every paired/terminal/new profile shorthand is expanded; both audit renderers are exact."],
 ["Actual source scopes","The source imports the prior paired-terminal module and genuinely accepted MirroredNext. The full audit imports only the current module and retains all required foundational opens."],
 ["Preventive proof scoping history","The complete22253-byte prefreeze draft is preserved. Exactly ten physical edits, one paired edit and nine small helper additions invert to it; both public types and the full audit are unchanged. No native failure is invented."],
 ["Bounded source-only verdict","All findings concern the complete frozen source, mathematics, API and audit. Compilation, resource behavior, original object acceptance and future A-base propagation remain unclaimed."]
 ];findingData.forEach(([t,e])=>r.finding(t,e));
 return{defs,fullTypes:types,acceptedMirroredNext:approval.source,sourceOnlyBase:seven.source,priorTerminal:prior.packet};
}


function reviewActualU12(r,b,generic,reviewedGeneric,I){
 const{files:f,c,prov:p,source:s,pub,decs}=b,prior=JSON.parse(I.terminal_actual_review),initial=JSON.parse(I.initial_actual_review),parent=f["context/CurrentActualParent.lean.txt"],parentAudit=f["context/CurrentActualParent.ImportedAudit.lean.txt"],parentPub=Object.values(publicParts(parent))[0],current=Object.values(pub)[0],parentMetaAudit=auditParts(prior.complete_literal_audit_example),audit=auditParts(b.meta.type_examples[0]),defs=reviewedGeneric.defs;
 r.check("prior actual195+19 completed source authority",prior.checks===195&&prior.findings_count===19&&prior.all_checks_pass&&prior.results.every(x=>x.passed));
 r.check("entire actual parent source pinned to prior authority",same(pinText(parent),prior.source)&&same(p.parent.source,prior.source));
 r.check("entire actual parent full audit pinned to prior authority",same(pinText(parentAudit),prior.audit)&&same(p.parent.audit,prior.audit));
 r.check("parent packet and report exact",same(p.parent.packet,prior.packet)&&p.parent.review.report===U12_PINS.terminal_actual_review.git_blob);
 r.check("exact recorded parent review locator",same(JSON.parse(f["context/CurrentActualParent.REVIEW_LOCATOR.json"]),p.parent.review));
 r.check("parent literal example present in entire audit",parentAudit.includes(prior.complete_literal_audit_example)&&[...parentAudit.matchAll(/^example$/gm)].length===1);
 for(const[local,raw]of [["context/PairedTwelveExit.lean.txt",generic.source],["context/PairedTwelveExit.ImportedAudit.lean.txt",generic.audit],["context/PairedTwelveExit.ENDPOINTS.json",generic.files["ENDPOINTS.json"]],["context/PairedFirstExit.definitions.json",generic.files["context/PairedFirstExit.definitions.json"]],["expand_paired.mjs",generic.files["expand_paired.mjs"]],["expand_twelve.mjs",generic.files["expand_twelve.mjs"]]])r.check("exact current generic context "+local,f[local]===raw);
 r.check("new generic source/audit/packet authority exact",same(p.generic.packet,U12_PINS.generic_packet)&&same(p.generic.source,U12_SOURCE.generic)&&same(p.generic.audit,U12_AUDIT.generic));
 r.check("generic endpoint and18 argument count exact",p.generic.endpoint===generic.meta.endpoints[1]&&p.generic.arguments===18);
 r.check("new profile literal generic definition",f["context/TwelveExitProfile.lean.txt"]===generic.c.definitions.MirroredPairedTwelveExitProfile);
 r.check("source-reviewed initial caller367+22 exact",initial.checks===367&&initial.findings_count===22&&initial.results.every(x=>x.passed)&&same(pinText(f["context/InitialLowTwoSource.lean.txt"]),initial.source));
 r.check("initial-low-two provenance exact authority",p.initial_low_two.review.report===U12_PINS.initial_actual_review.git_blob&&p.initial_low_two.packet==="1608173199c2c48a46204b6586b177c0ee1c50aa");
 r.check("literal complete three-helper block",f["copied/InitialLowTwoHelpers.lean.txt"]===c.copied_helpers);
 for(const name of ["reflected_carry","nongrowth_equation","initial_successor_low_two"]){r.check("exact current literal low-two helper "+name,rawDeclaration(s,name)===rawDeclaration(f["context/InitialLowTwoSource.lean.txt"],name));r.check("exact copied file low-two helper "+name,rawDeclaration(c.copied_helpers,name)===rawDeclaration(f["context/InitialLowTwoSource.lean.txt"],name));}
 r.check("only three copied private helpers and one public theorem",same(Object.keys(decs),["reflected_carry","nongrowth_equation","initial_successor_low_two",U12_NAMES.actual[0]]));
 r.check("original13 full arguments source bytes unchanged",current.arguments===parentPub.arguments&&current.arguments===c.original_public_arguments);
 r.check("original13 public names/order exact",same(current.binders.map(x=>x[0]),"t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal".split(" ")));
 r.check("original13 audit arguments unchanged",same(current.binders,audit.binders)&&same(audit.binders,parentMetaAudit.binders));
 r.check("saved public argument context exact",f["context/CurrentActualParent.PUBLIC_ARGUMENTS.txt"].trim()===current.arguments.trim());
 for(let i=0;i<13;i++)r.check("original public parameter unchanged "+current.binders[i][0],same(current.binders[i],parentPub.binders[i]));
 const[whole,added]=wrappedConjunction(current.goal),[wholeAudit,addedAudit]=wrappedConjunction(audit.goal);
 r.check("entire compact actual parent retained as first conjunct",whole===parentPub.goal.trim());
 r.check("entire literal expanded parent retained as first audit conjunct",wholeAudit===parentMetaAudit.goal.trim());
 r.check("recorded complete source parent",c.retained_parent_goal.trim()===parentPub.goal.trim());
 r.check("recorded complete audit parent",c.retained_expanded_parent_goal.trim()===parentMetaAudit.goal.trim());
 r.check("complete original second source conjunct reused",c.current_added_conclusion.trim()===wrappedConjunction(parentPub.goal)[1]);
 r.check("complete original second audit conjunct reused",c.current_expanded_added_conclusion.trim()===wrappedConjunction(parentMetaAudit.goal)[1]);
 for(const[tag,old,newer,base,actual]of [["source",c.previous_consequence,c.new_consequence,c.current_added_conclusion,added],["audit",c.previous_expanded_consequence,c.expanded_new_consequence,c.current_expanded_added_conclusion,addedAudit]]){
 const replacement="("+old+") ∧\n            ("+newer+")";
 r.check(tag+" single old consequent occurrence",occurrences(base,old)===1);
 r.check(tag+" exact append-only strengthening",oneReplace(base,old,replacement).trim()===actual);
 r.check(tag+" exact full inverse to parent",oneReplace(actual,replacement,old)===base.trim());
 r.check(tag+" one new consequent occurrence",occurrences(actual,newer)===1);
 }
 r.check("old whole selected/terminal consequence independently expands",same(normal(c.previous_consequence,defs),normal(c.previous_expanded_consequence,defs)));
 r.check("new whole U12 consequence independently expands",same(normal(c.new_consequence,defs),normal(c.expanded_new_consequence,defs)));
 const oldExpr=parseExpr(c.previous_consequence),newExpr=parseExpr(c.new_consequence);
 r.check("same original U5 condition",oldExpr[0]==="→"&&newExpr[0]==="→"&&same(oldExpr[1],newExpr[1]));
 const oldPrefix=c.previous_consequence.slice(0,c.previous_consequence.indexOf("∀ pairs,")),newPrefix=c.new_consequence.slice(0,c.new_consequence.indexOf("∀ pairs,"));
 r.check("all local indices and complete selected precondition retained",oldPrefix===newPrefix);
 const tail="∀ pairs, ElevenFiveFourMirroredPairedFirstExit.MirroredPairedStop (columnSum e E) u E L k selected pairs → u (k+2*pairs+1)=12 → ElevenFiveFourMirroredPairedTwelveExit.MirroredPairedTwelveExitProfile (columnSum e E) E (k+2*pairs+1) selected";
 r.check("exact SAME-pairs conditional new tail",same(parseExpr(c.new_consequence.slice(c.new_consequence.indexOf("∀ pairs,")).trim().slice(0,-2)),parseExpr(tail)));
 r.check("exact parent and new generic imports",same(b.meta.imports,[prior.module,U12_MODULES.generic]));
 const opens=x=>[...x.matchAll(/^open (.+)$/gm)].map(m=>m[1]);
 r.check("all inherited source opens exact",same(opens(s),opens(parent)));
 r.check("all inherited audit opens exact",same(opens(b.audit),opens(parentAudit)));
 r.check("UniformNineRun audit scope retained",b.audit.includes("open "+U12_NS+"ElevenSixFourteenUniformNineRun\n"));
 r.check("source proof complete construction exact",current.proof===c.proof.trimEnd());
 r.check("original parent proof context exact",f["context/CurrentActualParent.PROOF.txt"].trimEnd()===parentPub.proof);
 const del=JSON.parse(f["PROOF_DELTAS.json"]);r.check("recorded five narrow actual proof edits",del.edits.length===5);
 let inverse=c.proof;inverse=oneReplace(inverse,del.prefix,"");for(const[from,to]of [...del.edits].reverse())inverse=oneReplace(inverse,to,from);
 r.check("exact actual proof inverse recovers entire parent proof",inverse.trimEnd()===parentPub.proof);
 const proof=current.proof;
 const required=[
 ["same original13 parent call","t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal"],
 ["same original current row","let u := columnSum d L"],
 ["actual current canonical admissibility","NormalizationBridge.canonical_admissible (orbit 196 t) d L hd"],
 ["whole original parent retained","refine ⟨hparent,?_⟩"],
 ["same original conditional application","hparent.2 h16 hU10 hQ11 f a e F A E hf ha he"],
 ["same original run","hRun hQNextNine hThirteen"],
 ["same complete paired original","have hOriginal := hPaired hFive hQFour hQNine selected hSelectedExit"],
 ["same growing E canonical admissibility","NormalizationBridge.canonical_admissible (orbit 196 (t-1)) e E he"],
 ["same eighteen generic arguments","(columnSum e E) u E L k k selected heAdm huAdm hLE heg heu\n    hcU hcT hcR hTTwo (Nat.le_succ k) hOriginal"],
 ["same local k index chain","let i := ((x+2)+n)\n  let j := (i+1)+1\n  let m := j+1\n  let k := m+1"],
 ["same actual S/Z widths","let S := nextColumns Q L\n  let Z := nextColumns S (L+1)"],
 ["same universal supplied stop","intro pairs hStop hTwelve\n  exact (hBound.2 pairs hStop).2 hTwelve"],
 ["first two digits from whole original prefix","[u 0,u 1,u 2,u 3,u 4,u 5]=[1,7,15,11,6,14] := hp"],
 ["literal initial low-two application","initial_successor_low_two u L huAdm hL hcU hFirstPrefix.1 hSecondPrefix.1"]
 ];for(const[title,text]of required)r.check(title,proof.includes(text));
 r.check("Foundation canonical supplier exact","theorem canonical_admissible (n : Nat) (d : Nat → Nat) (L : Nat)\n    (hc : Canonical n d L) : Admissible L (columnSum d L)"&&I.foundation.includes("theorem canonical_admissible (n : Nat) (d : Nat → Nat) (L : Nat)\n    (hc : Canonical n d L) : Admissible L (columnSum d L)"));
 for(const[clock,row]of [["hcU","u"],["hcT","T"],["hcR","R"]])r.check("same definitional clock "+clock,proof.includes("change carry "+row+" L=0 at "+clock));
 r.check("actual initial U0/U1 derived through List.cons.inj",proof.includes("have hFirstPrefix := List.cons.inj hOriginalPrefix")&&proof.includes("have hSecondPrefix := List.cons.inj hFirstPrefix.2"));
 const outer="hL30 x r hxr hx13 hcenter hr hState hFour hBefore hProfiles hEA hLE hroomA hroomE hroomL hQPorts hQProfile hAfter hNo hNext hSecondGap hNoSecond hRun".split(" ");
 const inner="hEightSeed hPhaseFour hFA hfg hag heg hfa hae heu hFrame n hn hFrameN hExit hEarlier hPoints hTerminal hFiveFollowing hReturned hReturnedWidth hFourFollowing hMirrored hInlet hPaired hPairedTerminal".split(" ");
 const obtains=[...proof.matchAll(/obtain ⟨([^⟩]+)⟩\s*:=/g)].map(m=>m[1].trim().split(/\s*,\s*/)),constructs=[...proof.matchAll(/refine ⟨([^⟩]+)⟩/g)].map(m=>m[1].trim().split(/\s*,\s*/));
 r.check("same outer x/r witnesses fully destructured",same(obtains[0],outer));
 r.check("same inner n/terminal witnesses fully destructured",same(obtains[1],inner));
 r.check("same complete outer tuple reconstructed",same(constructs[1],[...outer.slice(0,-1),"?_"]));
 r.check("same complete inner tuple reconstructed",same(constructs[2],[...inner,"?_"]));
 r.check("no replacement existential witnesses",obtains.length===2&&constructs.length===3&&same(constructs[0],["hparent","?_"]));
 r.check("new local terminal binder avoids prior hTerminal collision",inner.includes("hTerminal")&&inner.includes("hPairedTerminal")&&occurrences(proof,"hPairedTerminal")===2);
 r.check("exact single18-argument generic call",occurrences(proof,"ElevenFiveFourMirroredPairedTwelveExit.paired_first_non_nine_twelve_bound")===1);
 r.check("actual start=k guard discharged internally",proof.includes("u E L k k selected")&&proof.includes("hTTwo (Nat.le_succ k) hOriginal"));
 r.check("selected certificate introduced once and unchanged",occurrences(proof,"intro hQFour hQNine selected hSelectedExit")===1);
 r.check("no actual scalar proof/search/new room assumptions",["omega","decide","choose","rcases","by_cases","interval_cases","fin_cases","sorry","admit"].every(x=>!new RegExp("\\b"+x+"\\b").test(proof)));
 for(const n of ["MirroredPairedTwelveExitProfile","PairedTerminalProfile","MirroredSeventeenRows","MirroredStrictTerminalRows","MirroredSelectedTerminalRows","MirroredPairedStop","MirroredPairFrame","MirroredPairProfile","MirroredPairRecord","MirroredSelectedExit","MirroredThirdRow","MirroredNinePoint"])r.check("full actual audit expands "+n,!new RegExp("\\b"+n+"\\b").test(audit.header));
 r.check("all source-only dependency qualification retained",p.parent.status==="SOURCE_REVIEWED_UNCOMPILED"&&p.generic.status.includes("SOURCE_ONLY_UNCOMPILED")&&p.initial_low_two.copy_policy.includes("source-only"));
 r.check("accepted helper authority references genuine original admission",p.accepted_local_supplier.source===U12_PINS.mirrored_next_source.git_blob&&p.accepted_local_supplier.root_admission===U12_PINS.mirrored_next_admission.git_blob);
 const findings=[
 ["Prior actual authority reused","The complete406893 terminal-parent source64514 and expanded audit364091 are bound to the genuine195+19 review. They are retained literally, not reclassified as native accepted."],
 ["Original13 public premises","Every original argument and type remains byte-identical: actual196 canonical orbit, length/prefix, original clocks and palindrome. No selected, room, U12 or E-history premise is added."],
 ["Whole parent retained","The entire compact parent is the first source conjunct and the entire literal expanded parent is the first audit conjunct."],
 ["Narrow append-only strengthening","One exact occurrence of the old terminal consequence receives an additional U12 implication. Removing that insertion recovers the complete old source and audit conclusion."],
 ["Same outer witnesses","The exact original x and r, room/center conditions, Q ports, profiles, no-return fields and run witness are reconstructed with no replacement."],
 ["Same inner witnesses","The same n and full earlier history, hMirrored, hInlet, hPaired and hPairedTerminal are returned. The local name hPairedTerminal avoids the unrelated existing hTerminal."],
 ["Actual T-low2 from old prefix","The literal three-helper block from the reviewed160817 caller derives T-low2=1 from original U0=1/U1=7, admissibility and U nongrowth. No new physical assumption is introduced."],
 ["Literal helper provenance","reflected_carry, nongrowth_equation and initial_successor_low_two are byte-identical to the independently reviewed367+22 actual source."],
 ["Actual E row retained","Admissibility for columnSum e E comes from the existing canonical predecessor e. The original hLE, heg and heu provide actual width, growth and row agreement."],
 ["Exact generic18 call","One call uses columnSum e E, original u, E/L, start=k, k and the same selected, all original clocks and derived T-low2."],
 ["Start guard derived","The generic start≤k+1 requirement is discharged by Nat.le_succ k for actual start=k. No missing prefix coverage is assumed."],
 ["Every supplied pair witness","The added conclusion universally quantifies the same pair count and original MirroredPairedStop. It strengthens only the U12 implication and preserves all other strict/equality rows in the parent."],
 ["Precise E-only result","At a U12 stop p, the new conclusion gives p+2<E and selected≤p+2; E4 gives selected=p+1, while E13 retains both one- and two-column positions. It makes no A-base propagation claim."],
 ["Full literal audit","The418662-byte audit retains the complete old expanded parent. Independent parsing normalizes the old and new tail consequences to their literal expansions, with every new profile and pair shorthand absent."],
 ["Inherited namespace scopes","Every source and audit open line remains in the same order, including UniformNineRun. The earlier audit-scope omission is not reintroduced."],
 ["Exact proof inverse","The five recorded substitutions plus insertion of the old-prefix/T-low2 derivation invert to the whole parent proof, preserving the exact intended composition."],
 ["Source-only execution scope","The checker runs pure JavaScript on frozen text. No Lean/native stage, old dependency rebuild, provider-original acquisition, candidate/ref or main write occurs."]
 ];findings.forEach(([t,e])=>r.finding(t,e));
 return{whole_parent_source:pinText(parent),whole_parent_audit:pinText(parentAudit),new_consequence:c.new_consequence,expanded_new_consequence:c.expanded_new_consequence,normalized_new_type_pin:pinText(JSON.stringify(normal(c.new_consequence,defs)))};
}
function reviewU12(I,programPin){
 const pins={};for(const[name,want]of Object.entries(U12_PINS)){if(typeof I[name]!=="string")throw Error("Missing input "+name);const p=pinText(I[name]);if(!same(p,want))throw Error("Input pin mismatch "+name);pins[name]=p;}
 const rg=new Review("generic"),ra=new Review("actual");
 for(const r of [rg,ra])for(const[name,p]of Object.entries(pins))r.check("immutable authority input "+name,same(p,U12_PINS[name]));
 const g=commonReview(rg,"generic",I.generic_packet),a=commonReview(ra,"actual",I.actual_packet);
 const gd=reviewGenericU12(rg,g,I),ad=reviewActualU12(ra,a,g,gd,I);
 return{generic:completeReport(rg,g,programPin,pins,{type_comparison:gd.fullTypes,accepted_mirrored_next:gd.acceptedMirroredNext,source_only_base_helper:gd.sourceOnlyBase,prior_terminal:gd.priorTerminal}),actual:completeReport(ra,a,programPin,pins,{parent_and_new_consequence:ad})};
}
