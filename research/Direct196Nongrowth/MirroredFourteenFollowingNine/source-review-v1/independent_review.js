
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

const U14N_PINS={"generic_packet":{"bytes":446686,"sha256":"0cf62b793d7f75ca76ee49e923acc64b6c40162ea1bed91a88b2e54e5afba126","git_blob":"a4693e35e4dc4c519f6111ba27b6f3cb5663c3d2"},"actual_packet":{"bytes":3666253,"sha256":"c771a35b9d061a0c1856bfb558bffc0ccc5eb347d90771b560ff896f9e24041e","git_blob":"31c9ded9b0d2054cd4a03ea9bfc3065a9f6afbea"},"frontier":{"bytes":10386,"sha256":"4a153fd4b385b559d0191e9cef1bea7797748b8fa0450a4138562dff3e9937ed","git_blob":"e74048485b04e4689c124eabc5fa31f4cf89170e"},"u14_generic_packet":{"bytes":459907,"sha256":"7a9b82f8eae306071ef88e6cdfbdc87757727a396ac83cb8b6674d1cb6ae9540","git_blob":"59dc5d5df068d112c6871856c3c0af01200eebad"},"u14_low_packet":{"bytes":133523,"sha256":"2130969a9aa129915a746d52f76e8446acc6f89e1943f45472d396ff83e035bb","git_blob":"673f1531eea40af95020e43cba8fb69d034150dd"},"u13_generic_packet":{"bytes":379032,"sha256":"f7ed78167309af81ae178f694b86dd9c6da4d2081071cd39ecd24aa07c6f2b52","git_blob":"39d5181b7a32b67527a20081a6a6eccdf9d5162f"},"u14_generic_review":{"bytes":90246,"sha256":"3d92f32d7facfaad27d1d8ba848b28a8c635e96d2f489766291ec908ea1e2147","git_blob":"850fca56127c54737fbd3dee7c6328c3e5bac886"},"u14_actual_review":{"bytes":799543,"sha256":"eb9d77e7a842f93343747fd49ad4b0821e06f7e168685c35923f600b5a888a0a","git_blob":"dd81ab0ab9d2587d393385bea55aa8d444d840ef"},"point_acceptance":{"bytes":81662,"sha256":"7e772cfe7bac7a61f6f8d1e8fb9c06ac81e66dbe4b11fe9e28d1294498cbf8f2","git_blob":"59517667f8a62c16aa9486ac7023b0c05c0d1ca0"},"point_source_review":{"bytes":25894,"sha256":"a4fc4baad148be5f5047011751fb0c90b3588269dad37ce8c713b8e363858345","git_blob":"6d4fc3b64ef83d712a363f5902553df20056fcc7"},"u14_checker":{"bytes":67454,"sha256":"5094dfd4ab17891add156469185523f84642d5bf5014314dc262dafb98a8fcf0","git_blob":"fa3998ea87c8206c9fab616b008ad1693601e3e7"}};
const NS="P196.Direct196Nongrowth.";
const MODS={generic:NS+"ElevenFiveFourMirroredPairedFourteenFollowingNine",actual:NS+"ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourMirroredPairedFourteenFollowingNine"};
const NAMES={generic:["physical_eight_seventeen_one_low_following_nine","paired_fourteen_following_nine"],actual:["actual196_q_sixteen_five_nine_swapped_r_five_four_mirrored_paired_fourteen_following_nine"]};
const COUNTS={generic:[22,20],actual:[13]},INVENTORY={generic:30,actual:27},AUTHOR_COUNTS={generic:75,actual:61};
class Review{constructor(label){this.label=label;this.results=[];this.findings=[];}check(name,passed,details){const x={name,passed:!!passed};if(details!==undefined)x.details=details;this.results.push(x);if(!passed)throw Error(JSON.stringify({scope:this.label,...x}));}finding(title,evidence){this.findings.push({title,evidence});}}
function occurrences(s,x){if(!x)throw Error("empty occurrence");return s.split(x).length-1;}
function oneReplace(s,a,b){if(occurrences(s,a)!==1)throw Error("nonunique replacement "+a.slice(0,100));return s.replace(a,b);}
function renderLow(c){
 const source=c.header+c.definition+"\n\n"+Object.values(c.copies).join("")+c.bounds+c.projections+c.adapter+c.declaration+"\nend "+c.module+"\n\n#print axioms "+c.module+"."+c.endpoint+"\n";
 const pub=Object.values(publicParts(c.declaration))[0],vars=["x","t","r","q","eta","theta","phi","ul","tl","rl"],body=c.definition.slice(c.definition.indexOf(":=\n")+3).trimEnd(),mp=Object.fromEntries(vars.map((n,i)=>[n,c.row_arguments[i]])),expanded=body.replace(/\b(x|t|r|q|eta|theta|phi|ul|tl|rl)\b/g,n=>"("+mp[n]+")");
 const call="MirroredOneLowRows (u k) (T k) (R k) (Q k)\n        (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1)))\n        (carry u (k+1)) (carry T (k+1)) (carry R (k+1))";
 const type=c.declaration.slice(0,c.declaration.indexOf(" := by")).replace("theorem "+c.endpoint,"example");
 const example=oneReplace(type,call,"(\n"+expanded+"\n)")+" := by\n  simpa only ["+c.module+".MirroredOneLowRows] using\n    "+c.module+"."+c.endpoint+" "+c.arguments.join(" ")+"\n";
 return{source,audit:c.audit_header+example+"\n#print axioms "+c.module+"."+c.endpoint+"\n",examples:[example]};
}
function renderGeneric(c){
 const source=c.header+Object.values(c.definitions).map(s=>s.trimEnd()).join("\n\n")+"\n\n"+Object.values(c.copied_helpers).map(s=>s.trimEnd()).join("\n\n")+"\n\n"+c.private_helpers+c.declarations.map(d=>"theorem "+d.name+"\n"+d.arguments+" :\n"+d.goal+" := by\n"+d.proof).join("\n")+"\n"+c.declarations.map(d=>"#print axioms "+d.name).join("\n")+"\n\nend "+c.module+"\n";
 return{source,audit:c.audit_header+c.type_examples.join("\n")+"\n"+c.endpoints.map(n=>"#print axioms "+n).join("\n")+"\n",examples:c.type_examples};
}
function renderActual(c){
 const added=oneReplace(c.current_added_conclusion,c.previous_consequence,"("+c.previous_consequence+") ∧\n            ("+c.new_consequence+")");
 const expandedAdded=oneReplace(c.current_expanded_added_conclusion,c.previous_expanded_consequence,"("+c.previous_expanded_consequence+") ∧\n            ("+c.expanded_new_consequence+")");
 const goal="    (\n"+c.retained_parent_goal+"\n    ) ∧ (\n"+added+"\n    )",expandedGoal="    (\n"+c.retained_expanded_parent_goal+"\n    ) ∧ (\n"+expandedAdded+"\n    )";
 const example="example\n"+c.original_public_arguments+" :\n"+expandedGoal+" := by\n  exact "+c.endpoint+" t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n";
 return{source:c.header+c.copied_helpers+"theorem "+c.theorem+"\n"+c.original_public_arguments+" :\n"+goal+" := by\n"+c.proof+"\n#print axioms "+c.theorem+"\n\nend "+c.module+"\n",audit:c.audit_header+example+"\n#print axioms "+c.endpoint+"\n",examples:[example],goal,expandedGoal,added,expandedAdded};
}
function common(r,label,raw){
 const p=JSON.parse(raw),f=Object.fromEntries(Object.entries(p.files).map(([n,d])=>[n,d.content])),s=f[MODS[label].split(".").pop()+".lean.txt"],a=f["ImportedAudit.lean.txt"],c=JSON.parse(f["CONSTRUCTION.json"]),m=JSON.parse(f["ENDPOINTS.json"]),v=JSON.parse(f["PROVENANCE.json"]),pub=publicParts(s),decl=declarations(s),built=label==="low"?renderLow(c):label==="generic"?renderGeneric(c):renderActual(c);
 r.check("immutable packet pin",same(pinText(raw),U14N_PINS[label+"_packet"]));
 r.check("exact module/source-only scope",p.module===MODS[label]&&p.status==="SOURCE_ONLY_UNCOMPILED");
 r.check("exact endpoint and argument counts",p.full_endpoints===COUNTS[label].length&&same(p.arguments,COUNTS[label]));
 r.check("complete file inventory",Object.keys(f).length===INVENTORY[label]);
 r.check("safe relative paths",Object.keys(f).every(n=>!n.startsWith("/")&&!n.split("/").includes("..")&&!n.includes("\0")));
 for(const[n,d]of Object.entries(p.files)){const x=pinText(d.content);for(const k of ["bytes","sha256","git_blob"])r.check("file "+k+": "+n,x[k]===d[k]);}
 r.check("whole source reconstructed independently",built.source===s);
 r.check("whole full audit reconstructed independently",built.audit===a);
 r.check("source/audit endpoint pins",same(pinText(s),m.source)&&same(pinText(a),m.audit)&&same(pinText(s),v.source)&&same(pinText(a),v.audit));
 r.check("exact public endpoints only",same(Object.keys(pub),NAMES[label]));
 r.check("qualified endpoint order",same(m.endpoints,NAMES[label].map(n=>MODS[label]+"."+n)));
 r.check("metadata full scope",m.full_endpoints===COUNTS[label].length&&same(m.argument_counts,COUNTS[label])&&m.audit_layout==="batched");
 r.check("literal source import list",same([...s.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),m.imports));
 r.check("literal complete imported examples",same(m.type_examples,built.examples)&&m.audit_header===c.audit_header);
 r.check("native full audit renderer exact",m.audit_header+m.type_examples.join("\n")+"\n"+m.endpoints.map(n=>"#print axioms "+n).join("\n")+"\n"===a);
 r.check("trimmed full audit renderer exact",m.audit_header+m.type_examples.map(x=>x.trimEnd()).join("\n\n")+"\n\n"+m.endpoints.map(n=>"#print axioms "+n).join("\n")+"\n"===a);
 r.check("full audit example and axiom counts",[...a.matchAll(/^example$/gm)].length===COUNTS[label].length&&same([...a.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),m.endpoints));
 r.check("source axiom requests complete",same([...s.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),label==="low"?m.endpoints:NAMES[label]));
 for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])r.check("unchanged strict source/audit "+opt,occurrences(s,"set_option "+opt)===1&&occurrences(a,"set_option "+opt)===1);
 for(const pat of [/\bsorry\b/,/\badmit\b/,/^\s*axiom\s/m,/\bunsafe\b/,/\bimplemented_by\b/,/\bextern\b/,/\bnative_decide\b/,/\bby_contra\b/,/#eval/,/#reduce/])r.check("no proof escape "+pat,!pat.test(withoutComments(s)));
 const author=JSON.parse(f["AUTHOR_CHECKS.json"]);r.check("actual author static report preserved",author.checks_passed===AUTHOR_COUNTS[label]&&author.checks.length===AUTHOR_COUNTS[label]&&author.checks.every(x=>x.pass)&&author.native_runs===0);
 for(let i=0;i<NAMES[label].length;i++){const d=pub[NAMES[label][i]],ex=auditParts(m.type_examples[i]);r.check("explicit argument count "+d.name,d.binders.length===COUNTS[label][i]);r.check("audit binder names/order "+d.name,same(d.binders.map(x=>x[0]),ex.binders.map(x=>x[0])));const args=d.binders.map(x=>x[0]).join(" ");r.check("literal full endpoint application "+d.name,ex.proof.trim()===(label==="low"?"simpa only ["+MODS.low+".MirroredOneLowRows] using\n    "+m.endpoints[i]+" "+args:"exact "+m.endpoints[i]+" "+args));}
 return{p,f,s,a,c,m,v,pub,decl,built};
}
function report(r,b,programPin,extra){
 return{schema:"p196-independent-u14-following-nine-source-review-v1",status:"PASS_SOURCE_API_FULL_TYPE_STATIC_ONLY",reviewer:"verification_route",source_author:"direct196_frontier",delegation:"Root assigned independent review only of the new conditional U14-to-U14 following-nine generic and actual sources.",module:b.p.module,packet:U14N_PINS[r.label+"_packet"],source:pinText(b.s),audit:pinText(b.a),full_endpoints:b.m.full_endpoints,endpoints:b.m.endpoints,argument_counts:b.m.argument_counts,checks:r.results.length,all_checks_pass:r.results.every(x=>x.passed),results:r.results,findings_count:r.findings.length,findings:r.findings,complete_public_declarations:b.pub,complete_literal_audit_examples:b.m.type_examples,file_inventory:Object.fromEntries(Object.entries(b.p.files).map(([n,d])=>[n,{bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob}])),input_pins:U14N_PINS,executed_program:programPin,execution:{pure_javascript_data_checks:true,host_python:false,lean:0,native:0,provider_original:0,ref:0,main:0,assignment_searches:0},limits:["Independent source/API review is not kernel/native verification.","Previously accepted proof bodies and existing approvals are reused without rebuilding any old dependency or reading provider originals.","The previously reviewed six-row U14 profile is retained. Only its U14 arm is projected, with no new assignment search.","The complete generic public types and new actual consequence are independently normalized; unchanged large prior actual statements remain byte-exact."],...extra};
}


function reviewGeneric(r,b,I) {
 const {f,c,s,m,v,pub,decl}=b;
 const priorP=JSON.parse(I.u14_generic_packet),pf=Object.fromEntries(Object.entries(priorP.files).map(([n,d])=>[n,d.content])),pc=JSON.parse(pf["CONSTRUCTION.json"]),prior=JSON.parse(I.u14_generic_review);
 r.check("genuine completed U14 generic282+18 authority",prior.checks===282&&prior.findings_count===18&&prior.all_checks_pass&&prior.results.every(x=>x.passed));
 r.check("full prior packet authority",same(prior.packet,U14N_PINS.u14_generic_packet)&&v.parent_packet===prior.packet.git_blob);
 for(const[n,raw]of [["context/PairedFourteen.CONSTRUCTION.json",pf["CONSTRUCTION.json"]],["context/PairedFourteen.lean.txt",pf["ElevenFiveFourMirroredPairedFourteenAdvance.lean.txt"]],["context/PairedFourteen.ImportedAudit.lean.txt",pf["ImportedAudit.lean.txt"]],["context/PairedFirstExit.definitions.json",pf["context/PairedFirstExit.definitions.json"]]])r.check("whole current parent context "+n,f[n]===raw);
 r.check("parent source/audit exact completed authority",same(pinText(f["context/PairedFourteen.lean.txt"]),prior.source)&&same(pinText(f["context/PairedFourteen.ImportedAudit.lean.txt"]),prior.audit));
 r.check("exact two literal source imports",same(m.imports,[prior.module,NS+"ElevenFiveFourMirroredFourteenAdvance"]));
 const pointRoot=JSON.parse(I.point_acceptance),point=pointRoot.accepted.five_four_mirrored_fourteen_advance2,pointReview=JSON.parse(I.point_source_review),pointSource=f["context/FourteenAdvance.lean.txt"];
 r.check("genuine existing point Root approval",pointRoot.schema==="p196-r129-generic-five-root-original-acceptance-v1"&&pointRoot.status==="PASS_EXACT_ORIGINAL_FULL5_EIGHT_ENDPOINTS"&&pointRoot.check_count===264&&pointRoot.checks.length===264&&pointRoot.checks.every(x=>typeof x==="string"&&x.length>0));
 r.check("actual accepted point source matches current reuse",point.module===m.imports[1]&&point.status==="ACCEPTED_ORIGINAL_COMPILE_REPLAY_FULL_TYPE_AUDIT"&&same(pinText(pointSource),point.source)&&same(v.point.source,point.source));
 r.check("existing original point stages retained without reintake",point.run===51901177548&&point.job===160464767267&&point.attempt===1&&point.original_index===2&&same(point.records.map(x=>x.stage),["compile","replay","audit"])&&point.records.every(x=>x.status==="PASS"&&x.exit_code===0&&x.source_sha256===point.source.sha256&&x.object_sha256===point.object.sha256));
 r.check("point full2 source review remains exact",pointReview.check_count===79&&pointReview.mathematical_finding_count===21&&pointReview.checks.every(x=>x.pass)&&same(pointReview.source,point.source)&&same(pointReview.audit,point.audit));
 const pointPub=publicParts(pointSource).physical_low_one_one_zero_lower_eight,pointExample=auditParts(point.full_types[0]);
 r.check("accepted15 point entire parameters and type",pointPub.binders.length===15&&same(pointPub.binders,pointExample.binders)&&same(normal(pointPub.goal),normal(pointExample.goal)));
 r.check("accepted point exact parameter ordering",same(pointPub.binders.map(x=>x[0]),"u L i hu hi hU0 hT0 hR0 hULow hUBack hTLow hTBack hRLow hRBack hLower".split(" ")));
 const pointGoal="let T := nextColumns u L\nlet R := nextColumns T L\nlet Q := nextColumns R L\nu i=9 ∧ T i=9 ∧ R i=9 ∧ Q i=9 ∧ carry u (L-(i+1))=0 ∧ carry T (L-(i+1))=0 ∧ carry R (L-(i+1))=1 ∧ carry u (i+1)=1 ∧ carry T (i+1)=1 ∧ carry R (i+1)=0";
 r.check("accepted point full all9 and six outgoing cuts",same(normal(pointPub.goal),normal(pointGoal)));
 r.check("accepted point only original logical axioms",same(point.axioms[point.endpoints[0]],["propext","Quot.sound"]));
 const helperReviewRaw=f["context/ReviewedFifteenFourteenFollowing.REVIEW.json"],helperReview=JSON.parse(helperReviewRaw),helperSource=f["context/ReviewedFifteenFourteenFollowing.lean.txt"],helperPin=pinText(helperSource);
 r.check("genuine completed lower-helper113+18 source review",pinText(helperReviewRaw).git_blob==="c9c519841d50af4ac89d2a3f58d2cd193c19d181"&&helperReview.checks_passed===113&&helperReview.findings.length===18&&helperReview.checks.every(x=>x.pass||x.passed));
 r.check("whole reviewed lower-helper source exact",helperPin.git_blob==="ea819769c1fede26c79cffe89f178a328b7ba9d4"&&["bytes","sha256","git_blob"].every(k=>helperReview.current_source[k]===helperPin[k])&&same(v.old_helpers.source,helperPin));
 r.check("copied helper provenance source review only",v.old_helpers.independent_review===pinText(helperReviewRaw).git_blob&&v.old_helpers.source_packet===helperReview.source_packet.git_blob&&helperReview.native_runs===0);
 const helpers=["back_equation","growth_identity","incoming_a_base","matched_frame_balance","matched_e_step","matched_aliases","selected_nine_strict","growth_lower_seven","lower_eight_from_seven"];
 r.check("exact nine copied helper names",same(Object.keys(c.copied_helpers),helpers));
 for(const n of helpers){const origin=["growth_lower_seven","lower_eight_from_seven"].includes(n)?helperSource:f["context/PairedFourteen.lean.txt"];r.check("literal helper source "+n,rawDeclaration(s,n)===rawDeclaration(origin,n));r.check("literal helper archive "+n,c.copied_helpers[n]===f["copied/"+n+".lean.txt"]&&c.copied_helpers[n].trimEnd()===rawDeclaration(origin,n));}
 const u13p=JSON.parse(I.u13_generic_packet),u13f=Object.fromEntries(Object.entries(u13p.files).map(([n,d])=>[n,d.content])),u13c=JSON.parse(u13f["CONSTRUCTION.json"]),u12c=JSON.parse(u13f["context/PairedTwelveExit.CONSTRUCTION.json"]),lowP=JSON.parse(I.u14_low_packet),lowf=Object.fromEntries(Object.entries(lowP.files).map(([n,d])=>[n,d.content])),lowc=JSON.parse(lowf["CONSTRUCTION.json"]);
 r.check("exact retained reviewed U13 source inside U14",pf["context/PairedThirteen.lean.txt"]===u13f["ElevenFiveFourMirroredPairedThirteenAdvance.lean.txt"]);
 r.check("exact retained six-row point definition",pf["context/MirroredOneLowRows.lean.txt"]===lowc.definition);
 const defs=definitionMap([
 {source:Object.values(JSON.parse(f["context/PairedFirstExit.definitions.json"])).join("\n"),namespace:NS+"ElevenFiveFourMirroredPairedFirstExit"},
 {source:u13f["context/PairedTerminal.lean.txt"],namespace:NS+"ElevenFiveFourMirroredPairedTerminal"},
 {source:lowf["context/AcceptedE17R3.lean.txt"],namespace:NS+"ElevenFiveFourMirroredSeventeenNineIncoming"},
 {source:Object.values(u12c.definitions).join("\n"),namespace:u12c.module},
 {source:Object.values(u13c.definitions).join("\n"),namespace:u13c.module},
 {source:lowc.definition,namespace:NS+"ElevenFiveFourMirroredOneLowTerminalRows"},
 {source:Object.values(pc.definitions).join("\n"),namespace:pc.module},
 {source:Object.values(c.definitions).join("\n"),namespace:c.module}
 ]);
 r.check("exact two new profile definitions",same(Object.keys(c.definitions),["OneLowNineFollowingProfile","PairedFourteenFollowingNineProfile"]));
 const expectedPhysical="let r := q+1\nlet T := nextColumns u L\nlet R := nextColumns T L\nlet Q := nextColumns R L\ne q=8+9*carry e (E-q) ∧ carry e r=carry e (E-q) ∧ ((e q=8 ∧ carry e (E-q)=0 ∧ carry e r=0) ∨ (e q=17 ∧ carry e (E-q)=1 ∧ carry e r=1)) ∧ u r=9 ∧ T r=9 ∧ R r=9 ∧ Q r=9 ∧ carry u (L-(r+1))=0 ∧ carry T (L-(r+1))=0 ∧ carry R (L-(r+1))=1 ∧ carry u (r+1)=1 ∧ carry T (r+1)=1 ∧ carry R (r+1)=0 ∧ e r=1+9*carry e (E-r) ∧ carry e (r+1)=carry e (E-r) ∧ ((e r=1 ∧ carry e (E-r)=0 ∧ carry e (r+1)=0) ∨ (e r=10 ∧ carry e (E-r)=1 ∧ carry e (r+1)=1))";
 r.check("complete all9 and matched E1/10 physical profile",same(normal(decl.OneLowNineFollowingProfile.body),normal(expectedPhysical)));
 r.check("precise derived interior and selected room",same(normal(decl.PairedFourteenFollowingNineProfile.body),normal("p+2<E ∧ p+2<selected ∧ OneLowNineFollowingProfile e u E L (p+1)")));
 const types=[];for(let i=0;i<2;i++){const d=c.declarations[i],pd=pub[d.name],ex=auditParts(m.type_examples[i]);r.check(d.name+" whole recorded header/proof",pd.header===d.arguments+" :\n"+d.goal&&pd.proof===d.proof.trimEnd());for(let j=0;j<pd.binders.length;j++)r.check(d.name+" full binder "+pd.binders[j][0],same(normal(pd.binders[j][1],defs),normal(ex.binders[j][1],defs)));r.check(d.name+" entire independent audit expansion",same(normal(pd.goal,defs),normal(ex.goal,defs)));r.check(d.name+" no unexpanded audit profiles",!/\b(Mirrored[A-Z][A-Za-z0-9_]*|PairedTerminalProfile|PairedFourteenFollowingNineProfile|OneLowNineFollowingProfile)\b/.test(ex.header));types.push({endpoint:m.endpoints[i],normal_type:pinText(JSON.stringify(normal(pd.goal,defs)))});}
 const oldPaired=publicParts(f["context/PairedFourteen.lean.txt"]).paired_first_non_nine_fourteen_advance,pair=pub[NAMES.generic[1]],phys=pub[NAMES.generic[0]];
 r.check("whole original twenty generic arguments exact",same(pair.binders,oldPaired.binders)&&c.declarations[1].arguments===pc.declarations[1].arguments);
 r.check("whole old U14/13/12/terminal/paired result retained",same(splitOp(normal(pair.goal,defs),"∧")[0],normal(oldPaired.goal,defs)));
 r.check("whole old expanded argument bytes exact",c.declarations[1].expanded_arguments===pc.declarations[1].expanded_arguments);
 r.check("whole old expanded conclusion exact first conjunct",c.declarations[1].expanded_goal.startsWith("    ("+pc.declarations[1].expanded_goal.trimStart()+") ∧\n"));
 r.check("physical22 exact actual hypotheses",same(phys.binders.map(x=>x[0]),"e u E L q he hu hEL heg heu hU0 hT0 hR0 hRoom hEQ hELR hUL hUB hTL hTB hRL hRB".split(" ")));
 const wantedPhys=[
 ["hRoom","q+1<E"],["hEQ","e q=8+9*carry e (E-q)"],["hELR","carry e (q+1)=carry e (E-q)"],
 ["hUL","carry u (q+1)=1"],["hUB","carry u (L-(q+1))=0"],["hTL","carry (nextColumns u L) (q+1)=1"],["hTB","carry (nextColumns u L) (L-(q+1))=0"],["hRL","carry (nextColumns (nextColumns u L) L) (q+1)=0"],["hRB","carry (nextColumns (nextColumns u L) L) (L-(q+1))=1"]];
 for(const[n,t]of wantedPhys)r.check("physical actual cut "+n,same(normal(phys.binders.find(x=>x[0]===n)[1]),normal(t)));
 r.check("physical bound and all9 internally derived",!phys.binders.some(x=>/Lower|Nine|Prefix|Selected|start/.test(x[0])));


 const expectedTail="∀ n, MirroredPairedStop e u E L k selected n → u (k+2*n+1)=14 → k+2*n+1<selected → u ((k+2*n+1)+1)=14 → PairedFourteenFollowingNineProfile e u E L (k+2*n+1) selected";
 r.check("only conditional SAME n new consequence",same(splitOp(normal(pair.goal,defs),"∧")[1],normal(expectedTail,defs)));
 const lower7=splitHeader(decl.growth_lower_seven.header),lower8=splitHeader(decl.lower_eight_from_seven.header);
 r.check("lower7 exact linear hypotheses",same(lower7.binders.map(x=>x[0]),"x out previous oldBack nextBack hPair hGrowth".split(" "))&&same(normal(lower7.binders[5][1]),normal("(previous=8 ∧ oldBack=0) ∨ (previous=17 ∧ oldBack=1)"))&&same(normal(lower7.binders[6][1]),normal("x+10*oldBack=out+previous+nextBack"))&&same(normal(lower7.goal),normal("7≤x")));
 r.check("both exact old matched offsets imply lower7",8-10*0===8&&17-10*1===7);
 r.check("lower8 exact actual quotient hypotheses",same(lower8.binders.map(x=>x[0]),"x y eta theta hLower hEta hTheta hBack hT".split(" "))&&same(normal(lower8.goal),normal("8≤x"))&&same(normal(lower8.binders[7][1]),normal("0=(y+theta)/10"))&&same(normal(lower8.binders[8][1]),normal("y=(x+1)%10+(x+eta)%10")));
 r.check("only x7 residual exposed",decl.lower_eight_from_seven.body.includes("have hSeven : x=7 := by omega")&&decl.lower_eight_from_seven.body.includes("change y=8+(7+eta)%10 at hT")&&decl.lower_eight_from_seven.body.includes("have hDiv : (y+theta)/10=1 := by omega"));
 r.check("residual arithmetic interval exact",8+7===15&&15+1+1===17&&Math.floor(15/10)===1&&Math.floor(17/10)===1);
 const projection=(x,path)=>{let z=x;for(const i of path){if(z[0]!=="∧")throw Error("bad conjunct projection");z=z[i];}return z;};
 const oldCurrent=normal("MirroredPairedFourteenAdvanceProfile e u E L p selected",defs);
 r.check("hCurrent.1 exact E room",same(projection(oldCurrent,[1]),normal("p+2<E")));
 r.check("hCurrent.2.1 exact strict selected",same(projection(oldCurrent,[2,1]),normal("p<selected")));
 const rowGoal="let q := p+1\nlet T := nextColumns u L\nlet R := nextColumns T L\nlet Q := nextColumns R L\nMirroredOneLowRows (u q) (T q) (R q) (Q q) (carry u (L-(q+1))) (carry T (L-(q+1))) (carry R (L-(q+1))) (carry u (q+1)) (carry T (q+1)) (carry R (q+1))";
 r.check("exact rows projection2.2.1.2.2.2.1",same(projection(oldCurrent,[2,2,1,2,2,2,1]),normal(rowGoal,defs)));
 r.check("exact incoming projection2.2.1.2.2.2.2",same(projection(oldCurrent,[2,2,1,2,2,2,2]),normal("MirroredOneLowIncoming e u E (p+1)",defs)));
 const sixRows=splitOp(normal(declarations(lowc.definition).MirroredOneLowRows.body),"∨"),vars=["x","t","r","q","eta","theta","phi","ul","tl","rl"],last=[14,9,9,9,0,0,1,1,1,0];
 r.check("retained entire six-row inventory",sixRows.length===6);
 r.check("exact last U14 row all ten fields",same(sixRows[5],normal(vars.map((x,i)=>x+"="+last[i]).join(" ∧ "))));
 const extractor=splitHeader(decl.one_low_fourteen_fields.header);
 r.check("seven exact extracted row fields",same(normal(extractor.goal),normal("q=9 ∧ eta=0 ∧ theta=0 ∧ phi=1 ∧ ul=1 ∧ tl=1 ∧ rl=0")));
 r.check("five other explicit row arms contradicted only by U14",decl.one_low_fourteen_fields.body.includes("rcases hRows with h11 | h12 | h13a | h13b | h13c | h14")&&occurrences(decl.one_low_fourteen_fields.body,"False.elim")===5&&decl.one_low_fourteen_fields.body.includes("exact ⟨hQ,hEta,hTheta,hPhi,hUL,hTL,hRL⟩"));
 const incoming=splitOp(normal(declarations(Object.values(pc.definitions).join("\n")).MirroredOneLowIncoming.body),"∨");
 r.check("complete fourth incoming row gives matched8/17",incoming.length===4&&same(incoming[3],normal("u q=14 ∧ e q=8+9*carry e (E-q) ∧ carry e (q+1)=carry e (E-q) ∧ ((e q=8 ∧ carry e (E-q)=0 ∧ carry e (q+1)=0) ∨ (e q=17 ∧ carry e (E-q)=1 ∧ carry e (q+1)=1))")));
 r.check("incoming exact projections and no new scalar classification",decl.one_low_incoming_fourteen.body.includes("rcases hIncoming with h11 | h12 | h13 | h14")&&occurrences(decl.one_low_incoming_fourteen.body,"False.elim")===3&&decl.one_low_incoming_fourteen.body.includes("exact ⟨h14.2.1,h14.2.2.1⟩"));
 const physicalCalls=[
 ["same next index","let r := q+1"],
 ["interior E bound from existing room","have hrE : r<E := hRoom"],
 ["L interior derived only from width equality","rw [hEL]\n    exact Nat.lt_trans hrE (Nat.lt_succ_self E)"],
 ["actual T admissibility from U nongrowth","simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu"],
 ["same E8/17 actual low/back aliases","matched_aliases (e q) (carry e (E-q))\n    (carry e r) 8 hQBackBound hEQ hELR"],
 ["actual E growth at r","growth_identity e E r he heg (Nat.zero_lt_succ q) hrE"],
 ["exact predecessor index","have hPreviousIndex : r-1=q := Nat.add_sub_cancel q 1"],
 ["same E to U agreement","rw [hPreviousIndex,heu r hrL] at hGrowth"],
 ["actual lower7 helper application","growth_lower_seven (u r) (output e r)\n    (e q) (carry e (E-q)) (carry e (E-r)) hPreviousPair hGrowth"],
 ["actual U-inner bound","carry_bounded u L hu.2.2.1 (L-(r+1)) (Nat.sub_le _ _)"],
 ["actual T-inner bound","carry_bounded T L hTAdm.2.2.1 (L-(r+1)) (Nat.sub_le _ _)"],
 ["same T reflected quotient","back_equation T L r hTAdm hrL"],
 ["actual T-back0 substituted","rw [hTBack] at hTBackEquation\n  change 0=(T r+theta)/10 at hTBackEquation"],
 ["actual U nongrowth emission","folded_emission_no_overflow u L r hrL hu.2.2.2.1 hU0"],
 ["exact actual emission low1","change T r=(u r+carry u r)%10+(u r+eta)%10 at hTEquation\n  rw [hUL] at hTEquation"],
 ["lower8 derived, not assumed","lower_eight_from_seven (u r) (T r) eta theta\n    hLowerSeven hEta hTheta hTBackEquation hTEquation"],
 ["complete accepted15 point application","ElevenFiveFourMirroredFourteenAdvance.physical_low_one_one_zero_lower_eight\n      u L r hu hrL hU0 hTNG hR0 hUL hUB hTL hTB hRL hRB hLowerEight"],
 ["matched E step base8 to1","matched_e_step e E r 8 1 he (Nat.zero_lt_succ q)\n    hrE heg (by decide) (by decide) hPreviousAt hLowAt\n    ((heu r hrL).trans hURNine)"],
 ["both current E1/10 aliases","matched_aliases (e r) (carry e (E-r))\n    (carry e (r+1)) 1 hBackBound hCurrent.1 hCurrent.2"],
 ["complete retained physical point tuple","obtain ⟨hUAt,hTAt,hRAt,hQAt,hUBNext,hTBNext,hRBNext,hULNext,hTLNext,hRLNext⟩ := hPoint"],
 ["all16 physical output fields returned","exact ⟨hEQ,hELR,hPreviousAliases,hUAt,hTAt,hRAt,hQAt,\n    hUBNext,hTBNext,hRBNext,hULNext,hTLNext,hRLNext,hCurrent.1,hCurrent.2,hAliases⟩"]
 ];for(const[n,t]of physicalCalls)r.check(n,phys.proof.includes(t));
 const genericCalls=[
 ["whole original20 call","ElevenFiveFourMirroredPairedFourteenAdvance.paired_first_non_nine_fourteen_advance\n    e u E L start k selected he hu hEL heg heu hU0 hT0 hR0 hTTwo\n    hPrefixTwo hPrefixThree hStart hOriginal"],
 ["whole parent returned without selecting a replacement witness","refine ⟨hWhole,?_⟩"],
 ["every same original stop and all three branch guards","intro n hStop hFourteen hStrict hNextFourteen"],
 ["same p,q,r","let p := k+2*n+1\n  let q := p+1\n  let r := q+1"],
 ["original conditional U14 profile","hWhole.2 n hStop hFourteen hStrict"],
 ["exact old row projection","hCurrent.2.2.1.2.2.2.1"],
 ["exact old incoming projection","hCurrent.2.2.1.2.2.2.2"],
 ["only actual U14 row projected","one_low_fourteen_fields\n    (u q) (T q) (R q) (Q q)\n    (carry u (L-r)) (carry T (L-r)) (carry R (L-r))\n    (carry u r) (carry T r) (carry R r) hRows hQFourteen"],
 ["matched E8/17 follows same row","one_low_incoming_fourteen e u E q hIncoming hQFourteen"],
 ["new full22 point called with existing room and exact ports","physical_eight_seventeen_one_low_following_nine e u E L q\n    he hu hEL heg heu hU0 hT0 hR0 hCurrent.1 hEMatched.1 hEMatched.2\n    hUL hUB hTL hTB hRL hRB"],
 ["same q before selected","have hQBefore : q≤selected := Nat.succ_le_of_lt hCurrent.2.1"],
 ["actual Qq9 strictly before same selected","selected_nine_strict Q q selected hQBefore hOriginal.1.2.2.1 hQq"],
 ["same r before selected","have hRBefore : r≤selected := Nat.succ_le_of_lt hQStrict"],
 ["actual Qr9 strictly before same selected","selected_nine_strict Q r selected hRBefore hOriginal.1.2.2.1 hQr"],
 ["only exact r room/strict/profile returned","exact ⟨hCurrent.1,hRStrict,hAdvance⟩"]
 ];for(const[n,t]of genericCalls)r.check(n,pair.proof.includes(t));
 const advance=normal("OneLowNineFollowingProfile e u E L q",defs);r.check("seventh returned field is actual following Q9",same(splitOp(advance,"∧")[6],normal("nextColumns (nextColumns (nextColumns u L) L) L (q+1)=9")));
 r.check("same selected exit Q alternatives projection",same(projection(normal("MirroredSelectedExit u L start selected",defs),[2,2,1]),normal("let Q := nextColumns (nextColumns (nextColumns u L) L) L\nQ selected=10 ∨ Q selected=11 ∨ Q selected=14")));
 r.check("no public scalar arithmetic fallthrough or selected search",![phys.proof,pair.proof].some(x=>/\b(omega|interval_cases|fin_cases|choose|by_contra)\b/.test(x)));
 r.check("no extra private classifier or physical producer",same(Object.keys(decl),["OneLowNineFollowingProfile","PairedFourteenFollowingNineProfile",...helpers,"one_low_fourteen_fields","one_low_incoming_fourteen","reflection_sub_index",...NAMES.generic]));
 const fourNine=publicParts(f["context/FourNineInlet.lean.txt"]).physical_one_ten_incoming_nine;
 r.check("literal FourNine context identity",pinText(f["context/FourNineInlet.lean.txt"]).git_blob==="fef41f62922c68ed036fb0c0283112c7a27aa85d"&&same(v.port_mismatch.lookup_source,pinText(f["context/FourNineInlet.lean.txt"])));
 for(const[n,t]of [["hULow","carry u i=0"],["hUBack","carry u (L-i)=1"]])r.check("different FourNine required port "+n,same(normal(fourNine.binders.find(x=>x[0]===n)[1]),normal(t)));
 r.check("FourNine supplier not called or directly imported",!s.includes("physical_one_ten_incoming_nine")&&!m.imports.some(x=>x.endsWith("FourNineInlet")));
 r.check("no extra s-index room or future U9 conclusion",!/\b(?:s|p\+3)\b/.test(c.definitions.PairedFourteenFollowingNineProfile)&&!c.definitions.PairedFourteenFollowingNineProfile.includes("MirroredPairFrame"));
 const frontier=JSON.parse(I.frontier);
 r.check("frontier points to exact current generic and actual",frontier.packetLinks.u14followingNine.git_blob===U14N_PINS.generic_packet.git_blob&&frontier.packetLinks.actualU14followingNine.git_blob===U14N_PINS.actual_packet.git_blob);
 r.check("frontier explicit unresolved next lower bound",frontier.currentBoundary.exactMissingHypothesis.includes("8<=U_s")&&frontier.currentBoundary.rejectedReuse.required===undefined&&frontier.currentBoundary.rejectedReuse.requires==="low010/back101"&&frontier.currentBoundary.rejectedReuse.available==="low110/back001");
 r.check("frontier no unproved next room",frontier.qAfterStrictP14.find(x=>x.UTRQ[0]===14).remaining.includes("s<E is not asserted"));
 r.check("source-only/no original or branch activity",v.native_runs===0&&v.provider_original_acquisitions===0&&v.ref_main_writes===0&&v.no_new_scalar_search===true);
 const findings=[
 ["Whole U14 parent retained","The exact completed282+18 source/audit and all20 public hypotheses remain. The complete paired/terminal/U12/U13/U14 conclusion is returned first."],
 ["Precise new condition","For every original paired stop p=k+2*n+1, the new consequence requires current U_p14, p<selected and actual U_(p+1)14. No old strict/equality alternative is deleted."],
 ["Same physical rows","The last of the six retained successor rows supplies actual Q_q9 and low110/back001 at r=q+1. Its E incoming arm gives matched E_q8/17 with actual low=back."],
 ["Internal room","The parent already proves p+2<E. With q=p+1 and r=q+1, this supplies the new physical point's q+1<E premise; no new actual room assumption is introduced."],
 ["Lower seven from growth","The exact copied growth identity gives U_r+10*b=output_e(r)+E_q+inner. The matched E_q8/b0 andE_q17/b1 cases yield U_r>=8 andU_r>=7 respectively."],
 ["Lower eight from actual T carry","If U_r7, actual U-low1 makes T_r15 or16. Actual T-back0 with inner<=1 would require quotient0, while that quotient is1. The existing exact lower_eight_from_seven helper excludes only this residual."],
 ["Accepted public lower-eight point","The genuine595176 Root original approval binds the17644-byte source and all15 public parameters. Its actual low110/back001 point receives the internally derived lower8 and yields all four9 values and all six outgoing cuts."],
 ["No old native work","Only the existing acceptance and source bytes are inspected. The accepted source/object stages are not rerun, and no original-provider or binary read occurs in this review."],
 ["E1/E10 matched frame","Using the same E growth and U_r9, matched_e_step at base8,c1 yields E_r1+9*back with next-low=back. Both E_r1/0/0 andE_r10/1/1 alternatives remain."],
 ["Same selected exit","The current U14 successor has Q_q9. Since q<=selected and the selected value is10/11/14, q<selected. The new Q_r9 similarly turns r<=selected into r<selected."],
 ["Full22 physical audit","Every22 physical parameter and complete16-field result independently normalizes to the expanded imported example."],
 ["Full20 generic audit","All20 prior parameters and the whole retained parent plus new conditional conclusion independently normalize to the literal full imported example."],
 ["Nine copied helpers exact","Seven helpers are copied from the completed U14 parent and two from the already-reviewed FifteenFourteen source, with whole declaration equality. No new scalar census is introduced."],
 ["Three small local helpers","Only direct projections of the retained six-row/four-family disjunctions and the natural-subtraction index identity are new local helper declarations."],
 ["Changed carry boundary explicit","The outgoing next-column ports remain low110/back001, whereas FourNine requires low010/back101. The source neither calls that supplier nor substitutes it based only on E1/E10."],
 ["No further U9 or iteration claim","The theorem asserts r<E and r<selected, not s=r+1<E orU_s9. It gives no A-base descent, recurring paired frame, fixed selected-distance bound or global realization."],
 ["Execution scope","All new checks are source/data-only JavaScript. No Lean/native proof verification, host execution, provider acquisition or ref/main mutation is claimed."]
 ];findings.forEach(([t,e])=>r.finding(t,e));
 return {defs,full_types:types,accepted_point:{approval:U14N_PINS.point_acceptance,source:point.source,audit:point.audit,recorded_object:point.object,endpoint:point.endpoints[0],complete_type:point.full_types[0]},copied_lower_helpers:{source:helperPin,review:pinText(helperReviewRaw),names:v.old_helpers.literal_names},new_physical_profile:expectedPhysical,following_boundary:{ports:"low110/back001",e:"1/10 matched",s_room:false,s_u9:false},frontier:U14N_PINS.frontier};
}


function reviewActual(r,b,generic,gd,I) {
 const {f,c,s,a,m,v,pub,decl}=b,prior=JSON.parse(I.u14_actual_review),parent=f["context/CurrentActualParent.lean.txt"],parentAudit=f["context/CurrentActualParent.ImportedAudit.lean.txt"],parentPub=Object.values(publicParts(parent))[0],current=Object.values(pub)[0],parentEx=auditParts(prior.complete_literal_audit_examples[0]),ex=auditParts(m.type_examples[0]),defs=gd.defs,oldc=JSON.parse(f["context/CurrentActualParent.CONSTRUCTION.json"]);
 r.check("genuine completed U14 actual249+15 authority",prior.checks===249&&prior.findings_count===15&&prior.all_checks_pass&&prior.results.every(x=>x.passed));
 r.check("whole prior source/audit exact",same(pinText(parent),prior.source)&&same(pinText(parentAudit),prior.audit)&&same(v.parent.source,prior.source)&&same(v.parent.audit,prior.audit));
 r.check("immutable actual parent packet exact",v.parent.packet===prior.packet.git_blob&&prior.packet.git_blob==="349dbed0b40dcbfb85d5006a6a20db55ec67caf8");
 r.check("whole prior construction unchanged",same(pinText(f["context/CurrentActualParent.CONSTRUCTION.json"]),prior.file_inventory["CONSTRUCTION.json"]));
 r.check("entire original literal audit example retained",parentAudit.includes(prior.complete_literal_audit_examples[0])&&[...parentAudit.matchAll(/^example$/gm)].length===1);
 const contexts=[["context/FollowingNine.lean.txt",generic.s],["context/FollowingNine.ImportedAudit.lean.txt",generic.a],["context/FollowingNine.ENDPOINTS.json",generic.f["ENDPOINTS.json"]],["context/PairedFirstExit.definitions.json",generic.f["context/PairedFirstExit.definitions.json"]],["expand_paired.mjs",generic.f["expand_paired.mjs"]],["expand_following_nine.mjs",generic.f["expand_following_nine.mjs"]],["context/FourNineInlet.lean.txt",generic.f["context/FourNineInlet.lean.txt"]]];
 for(const[n,raw]of contexts)r.check("literal new generic context "+n,f[n]===raw);
 r.check("new profile definitions exact",same(JSON.parse(f["context/FollowingNine.definitions.json"]),generic.c.definitions));
 r.check("current generic20 metadata binding",v.generic.packet===U14N_PINS.generic_packet.git_blob&&v.generic.endpoint===NAMES.generic[1]&&v.generic.arguments===20&&same(v.generic.source,pinText(generic.s))&&same(v.generic.audit,pinText(generic.a)));
 r.check("only inherited three helpers and intended theorem",same(Object.keys(decl),["reflected_carry","nongrowth_equation","initial_successor_low_two",NAMES.actual[0]]));
 r.check("whole inherited helper block unchanged",c.copied_helpers===oldc.copied_helpers&&c.copied_helpers===f["copied/InitialLowTwoHelpers.lean.txt"]);
 for(const n of ["reflected_carry","nongrowth_equation","initial_successor_low_two"])r.check("exact helper declaration "+n,rawDeclaration(s,n)===rawDeclaration(parent,n)&&rawDeclaration(c.copied_helpers,n)===rawDeclaration(parent,n));
 r.check("all original13 argument bytes unchanged",current.arguments===parentPub.arguments&&current.arguments===c.original_public_arguments);
 r.check("original13 argument names unchanged",same(current.binders.map(x=>x[0]),"t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal".split(" ")));
 r.check("all13 expanded audit arguments unchanged",same(current.binders,ex.binders)&&same(ex.binders,parentEx.binders));
 r.check("complete saved public argument context",f["context/CurrentActualParent.PUBLIC_ARGUMENTS.txt"].trim()===current.arguments.trim());
 for(let i=0;i<13;i++)r.check("original parameter "+current.binders[i][0],same(current.binders[i],parentPub.binders[i]));
 const [whole,added]=wrappedConjunction(current.goal),[wholeAudit,addedAudit]=wrappedConjunction(ex.goal);
 r.check("entire compact U14 parent retained first",whole===parentPub.goal.trim());
 r.check("entire expanded U14 parent retained first",wholeAudit===parentEx.goal.trim());
 r.check("whole recorded compact/expanded parent",c.retained_parent_goal.trim()===parentPub.goal.trim()&&c.retained_expanded_parent_goal.trim()===parentEx.goal.trim());
 r.check("previous whole second conclusions unchanged",c.current_added_conclusion.trim()===wrappedConjunction(parentPub.goal)[1]&&c.current_expanded_added_conclusion.trim()===wrappedConjunction(parentEx.goal)[1]);
 r.check("previous strict-U14 conclusion is exact prior new consequence",c.previous_consequence===oldc.new_consequence&&c.previous_expanded_consequence===oldc.expanded_new_consequence);
 for(const[tag,old,newer,base,now]of [["source",c.previous_consequence,c.new_consequence,c.current_added_conclusion,added],["audit",c.previous_expanded_consequence,c.expanded_new_consequence,c.current_expanded_added_conclusion,addedAudit]]) {
 const insert="("+old+") ∧\n            ("+newer+")";
 r.check(tag+" unique previous consequence",occurrences(base,old)===1);
 r.check(tag+" complete append-only strengthening",oneReplace(base,old,insert).trim()===now);
 r.check(tag+" exact full inverse",oneReplace(now,insert,old)===base.trim());
 r.check(tag+" new consequence occurs once",occurrences(now,newer)===1);
 }
 r.check("old U14 consequence fully expands independently",same(normal(c.previous_consequence,defs),normal(c.previous_expanded_consequence,defs)));
 r.check("new following-nine consequence fully expands independently",same(normal(c.new_consequence,defs),normal(c.expanded_new_consequence,defs)));
 const tailAt=c.new_consequence.indexOf("∀ pairs,"),oldAt=c.previous_consequence.indexOf("∀ pairs,");
 r.check("all earlier original indices and selected hypotheses unchanged",tailAt>=0&&oldAt>=0&&c.new_consequence.slice(0,tailAt)===c.previous_consequence.slice(0,oldAt));
 const tail="∀ pairs, ElevenFiveFourMirroredPairedFirstExit.MirroredPairedStop (columnSum e E) u E L k selected pairs → u (k+2*pairs+1)=14 → k+2*pairs+1<selected → u ((k+2*pairs+1)+1)=14 → ElevenFiveFourMirroredPairedFourteenFollowingNine.PairedFourteenFollowingNineProfile (columnSum e E) u E L (k+2*pairs+1) selected";
 r.check("exact SAME pair three-guard implication",same(parseExpr(c.new_consequence.slice(tailAt).trim().slice(0,-2)),parseExpr(tail)));
 const delta=JSON.parse(f["CONSEQUENCE_DELTA.json"]);
 r.check("literal whole old/new consequence records",delta.old===c.previous_consequence&&delta.new===c.new_consequence&&occurrences(c.new_consequence,delta.compactStop)===1&&occurrences(c.new_consequence,delta.compactProfile)===1);
 r.check("only current parent and new generic imports",same(m.imports,[prior.module,MODS.generic]));
 const opens=x=>[...x.matchAll(/^open (.+)$/gm)].map(z=>z[1]);
 r.check("all original source/audit open scopes exact",same(opens(s),opens(parent))&&same(opens(a),opens(parentAudit)));
 r.check("full UniformNineRun audit scope present",a.includes("open "+NS+"ElevenSixFourteenUniformNineRun\n"));
 r.check("actual full proof construction exact",current.proof===c.proof.trimEnd());
 r.check("complete recorded old proof exact",f["context/CurrentActualParent.PROOF.txt"].trimEnd()===parentPub.proof);
 const dp=JSON.parse(f["PROOF_DELTAS.json"]);
 r.check("six precise recorded proof edits",dp.edits.length===6&&dp.inverse_exact===true&&v.proof_delta.edits===6&&v.proof_delta.inverse_exact===true);
 r.check("whole original proof pin exact",same(pinText(f["context/CurrentActualParent.PROOF.txt"]),dp.original_proof));
 let forward=f["context/CurrentActualParent.PROOF.txt"];for(const[from,to]of dp.edits)forward=oneReplace(forward,from,to);
 r.check("all six forward edits reproduce complete new proof",forward===c.proof);
 let inverse=c.proof;for(const[from,to]of [...dp.edits].reverse())inverse=oneReplace(inverse,to,from);
 r.check("all six inverse edits restore complete old proof",inverse===f["context/CurrentActualParent.PROOF.txt"]);
 const proof=current.proof,required=[
 ["original13 exact call","t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal"],
 ["whole old result returned","refine ⟨hparent,?_⟩"],
 ["same outer parent conditional","hparent.2 h16 hU10 hQ11 f a e F A E hf ha he"],
 ["same inner original run","hRun hQNextNine hThirteen"],
 ["full actual six-digit prefix","[u 0,u 1,u 2,u 3,u 4,u 5]=[1,7,15,11,6,14] := hp"],
 ["U2 derived from actual prefix","have hPrefixTwo : u 2=15 := hThirdPrefix.1"],
 ["U3 derived from actual prefix","have hPrefixThree : u 3=11 := hFourthPrefix.1"],
 ["actual T-low2 helper reused","initial_successor_low_two u L huAdm hL hcU hFirstPrefix.1 hSecondPrefix.1"],
 ["same selected paired certificate","have hOriginal := hPaired hFive hQFour hQNine selected hSelectedExit"],
 ["same actual E admissibility","NormalizationBridge.canonical_admissible (orbit 196 (t-1)) e E he"],
 ["one full20 generic application","(columnSum e E) u E L k k selected heAdm huAdm hLE heg heu\n    hcU hcT hcR hTTwo hPrefixTwo hPrefixThree (Nat.le_succ k) hOriginal"],
 ["same actual index chain","let i := ((x+2)+n)\n  let j := (i+1)+1\n  let m := j+1\n  let k := m+1"],
 ["same grown S/Z widths","let S := nextColumns Q L\n  let Z := nextColumns S (L+1)"],
 ["same stop and all three conditional guards","intro pairs hStop hFourteenAt hStrict hNextFourteen\n  exact hBound.2 pairs hStop hFourteenAt hStrict hNextFourteen"]
 ];for(const[n,t]of required)r.check(n,proof.includes(t));
 const outer=["hL30","x","r","hxr","hx13","hcenter","hr","hState","hFour","hBefore","hProfiles","hEA","hLE","hroomA","hroomE","hroomL","hQPorts","hQProfile","hAfter","hNo","hNext","hSecondGap","hNoSecond","hRun"],inner=["hEightSeed","hPhaseFour","hFA","hfg","hag","heg","hfa","hae","heu","hFrame","n","hn","hFrameN","hExit","hEarlier","hPoints","hTerminal","hFiveFollowing","hReturned","hReturnedWidth","hFourFollowing","hMirrored","hInlet","hPaired","hPairedTerminal","hPairedTwelve","hPairedThirteen","hPairedFourteen"];
 const tuples=[...proof.matchAll(/(?:obtain|refine) ⟨([^⟩]+)⟩/g)].map(x=>x[1].split(",").map(z=>z.trim()));
 r.check("whole original outer tuple destructured",tuples.some(x=>same(x,outer)));
 r.check("whole original outer tuple returned",tuples.some(x=>same(x,[...outer.slice(0,-1),"?_"])));
 r.check("whole original inner tuple destructured",tuples.some(x=>same(x,inner)));
 r.check("whole original inner tuple retained plus one field",tuples.some(x=>same(x,[...inner,"?_"])));
 for(const name of ["hInlet","hPaired","hPairedTerminal","hPairedTwelve","hPairedThirteen","hPairedFourteen"])r.check("same retained field "+name,inner.includes(name)&&occurrences(proof,name)>=2);
 r.check("generic invoked exactly once",occurrences(proof,"ElevenFiveFourMirroredPairedFourteenFollowingNine.paired_fourteen_following_nine")===1);
 r.check("SAME hPaired certificate invoked once",occurrences(proof,"hPaired hFive hQFour hQNine selected hSelectedExit")===1);
 r.check("no new actual arithmetic or witness search",["omega","decide","choose","rcases","by_cases","interval_cases","fin_cases","sorry","admit"].every(x=>!new RegExp("\\b"+x+"\\b").test(proof)));
 for(const n of ["OneLowNineFollowingProfile","PairedFourteenFollowingNineProfile","MirroredOneLowIncoming","MirroredFourteenFollowingProfile","MirroredPairedFourteenAdvanceProfile","MirroredOneLowRows","MirroredThirteenAdvanceProfile","MirroredPairedThirteenAdvanceProfile","MirroredPairedTwelveExitProfile","PairedTerminalProfile","MirroredSeventeenRows","MirroredStrictTerminalRows","MirroredSelectedTerminalRows","MirroredPairedStop","MirroredPairFrame","MirroredPairProfile","MirroredPairRecord","MirroredSelectedExit","MirroredThirdRow","MirroredNinePoint"])r.check("literal audit completely expands "+n,!new RegExp("\\b"+n+"\\b").test(ex.header));
 r.check("no substituted FourNine call",!proof.includes("physical_one_ten_incoming_nine"));
 r.check("current/parent metadata source-only and no original action",v.parent.status==="SOURCE_ONLY_NATIVE_PENDING"&&v.generic.status==="SOURCE_ONLY_NATIVE_PENDING"&&v.native_runs===0&&v.provider_original_acquisitions===0&&v.ref_main_writes===0);
 const findings=[
 ["Whole current U14 parent","The98680-byte source and549290-byte audit bind the completed249+15 review. The entire original result is returned as the first conjunct."],
 ["All original13 hypotheses","Every original actual196 binder and its complete type remains byte-identical. There is no new actual room, bound, future U9, selected-exit or prefix premise."],
 ["Same original witnesses","The original x,r,n,selected and every paired-stop witness remain. The complete hInlet/hPaired/hPairedTerminal/hPairedTwelve/hPairedThirteen/hPairedFourteen fields are returned unchanged."],
 ["Append-only conditional conclusion","The prior strict-U14 consequence remains and gains only the new following-nine implication under actual next U14. Both compact and expanded insertions have exact inverses."],
 ["Actual prefixes unchanged","The same actual six-digit prefix derives U2=15,U3=11 and T-low2 through the unchanged three helper declarations."],
 ["Actual E/U rows unchanged","The generic20 call uses the original columnSum e E,u,E,L,growth,agreement,nongrowth and paired-selected certificate."],
 ["No new start guard","The caller uses start=k and discharges start<=k+1 internally with Nat.le_succ k."],
 ["Every original strict U14/U14 stop","The consequence quantifies the same pairs witness. It adds r=p+2<E, r<selected, the complete all-nine point and both matched E1/E10 alternatives."],
 ["Complete outgoing carries","The full literal audit retains low110/back001 at the next column; no opposite-carry FourNine producer is substituted."],
 ["Whole full1 imported audit","The624519-byte audit contains the whole prior expansion. The new conditional tail is independently normalized against its compact source, with no hidden profile shorthand."],
 ["Six reversible proof edits","The exact six forward/inverse substitutions reconstruct the entire new/old proof, preserving every unrelated local binding and inherited open scope."],
 ["No additional-column claim","There is no assertion that s=p+3 is interior or that U_s9. No paired recurrence, A-base descent, fixed selected-distance bound or complete-word realization is claimed."],
 ["Source-only review","Only source/static-data checks run; no Lean/native, accepted supplier rebuild, original-provider acquisition or branch/main mutation occurs."]
 ];findings.forEach(([t,e])=>r.finding(t,e));
 return {whole_parent_source:pinText(parent),whole_parent_audit:pinText(parentAudit),original_public_arguments:current.arguments,new_consequence:c.new_consequence,expanded_new_consequence:c.expanded_new_consequence,normalized_new_type:pinText(JSON.stringify(normal(c.new_consequence,defs))),proof_inverse:{edits:6,original:dp.original_proof,current:pinText(c.proof)}};
}
function reviewU14FollowingNine(I,programPin){
 const pins={};for(const[n,w]of Object.entries(U14N_PINS)){if(typeof I[n]!=="string")throw Error("missing input "+n);const p=pinText(I[n]);if(!same(p,w))throw Error("input pin mismatch "+n);pins[n]=p;}
 const rg=new Review("generic"),ra=new Review("actual");
 for(const r of [rg,ra])for(const[n,p]of Object.entries(pins))r.check("immutable authority "+n,same(p,U14N_PINS[n]));
 const gb=common(rg,"generic",I.generic_packet),ab=common(ra,"actual",I.actual_packet),gd=reviewGeneric(rg,gb,I),ad=reviewActual(ra,ab,gb,gd,I);
 const {defs,...gdata}=gd;
 return{generic:report(rg,gb,programPin,{mathematical_bindings:gdata}),actual:report(ra,ab,programPin,{parent_and_new_consequence:ad})};
}
