function utf8(s){const a=[];for(const ch of s){const c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>6),128|(c&63));else if(c<65536)a.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else a.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return new Uint8Array(a);}
function padHash(b){const n=Math.ceil((b.length+9)/64)*64,a=new Uint8Array(n);a.set(b);a[b.length]=128;const dv=new DataView(a.buffer);dv.setUint32(n-8,Math.floor(b.length/536870912));dv.setUint32(n-4,(b.length*8)>>>0);return a;}
function hexHash(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(b){const p=padHash(b),v=new DataView(p.buffer),w=new Uint32Array(80),rot=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0;let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];for(let off=0;off<p.length;off+=64){for(let i=0;i<16;i++)w[i]=v.getUint32(off+4*i);for(let i=16;i<80;i++)w[i]=rot(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(b&c)|(~b&d);k=0x5a827999;}else if(i<40){f=b^c^d;k=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}else{f=b^c^d;k=0xca62c1d6;}const t=(rot(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rot(b,30);b=a;a=t;}h=[(h[0]+a)>>>0,(h[1]+b)>>>0,(h[2]+c)>>>0,(h[3]+d)>>>0,(h[4]+e)>>>0];}return hexHash(h);}
function sha256(b){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],p=padHash(b),v=new DataView(p.buffer),w=new Uint32Array(64),r=(x,n)=>(x>>>n)|(x<<(32-n));let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];for(let off=0;off<p.length;off+=64){for(let i=0;i<16;i++)w[i]=v.getUint32(off+i*4);for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=r(x,7)^r(x,18)^(x>>>3),s1=r(y,17)^r(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)>>>0;}let[a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const S1=r(e,6)^r(e,11)^r(e,25),ch=(e&f)^(~e&g),t1=(h+S1+ch+K[i]+w[i])>>>0,S0=r(a,2)^r(a,13)^r(a,22),maj=(a&b)^(a&c)^(b&c),t2=(S0+maj)>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;}H=[a,b,c,d,e,f,g,h].map((x,i)=>(x+H[i])>>>0);}return hexHash(H);}
function textPin(s){const b=utf8(s),h=utf8("blob "+b.length+"\0"),g=new Uint8Array(h.length+b.length);g.set(h);g.set(b,h.length);return{git_blob:sha1(g),bytes:b.length,sha256:sha256(b)};}

function equal(a,b){if(a===b)return true;if(!a||!b||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((v,i)=>equal(v,b[i]));const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();return ak.length===bk.length&&ak.every((k,i)=>k===bk[i]&&equal(a[k],b[k]));}
function sha256Text(s){return sha256(utf8(s));}

function topLevelBodies(raw){
 const starts=[...raw.matchAll(/^(def|class) ([A-Za-z_][A-Za-z0-9_]*)[^\n]*\n/gm)];
 const rows=[];
 for(const match of starts){
  const begin=match.index;
  let pos=begin+match[0].length,end=raw.length;
  while(pos<raw.length){
   const next=raw.indexOf("\n",pos),stop=next<0?raw.length:next+1,line=raw.slice(pos,next<0?raw.length:next);
   if(line.trim()!==""&&!/^\s/.test(line)&&!line.startsWith("#")){end=pos;break;}
   pos=stop;
  }
  rows.push({kind:match[1],name:match[2],start:begin,end,body:raw.slice(begin,end).replace(/\s+$/,"")+"\n"});
 }
 return rows;
}
function runGuard19FreezePeer(rawBySha,refs){
 const checks=[],test=(name,p)=>checks.push({name,pass:p===true}),same=(n,a,b)=>test(n,equal(a,b)),raw=k=>rawBySha[refs[k]],j=k=>JSON.parse(raw(k)),pins={};
 for(const[k,sha]of Object.entries(refs)){pins[k]=textPin(raw(k));same("whole freeze input "+k,pins[k].git_blob,sha);}
 const inv=j("inverse"),it=j("interface"),a=j("authority"),fa=j("frozen_authority"),t=j("template"),ft=j("frozen_template");
 same("exact freeze schema",inv.schema,"P196_ROOT_GUARD19_EXACT_FIVE_FIELD_FREEZE_V1");
 same("exact component order",inv.changes.map(x=>x.component),["authority","controller","workflow"]);
 same("exact field count",inv.field_count,5);same("exact per-component field counts",inv.changes.map(x=>x.fields.length),[2,2,1]);
 const expected={
 authority:[{old:'"status": "DISABLED_PREPARATION"',new:'"status": "ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"'},{old:'"execution_authorized": false',new:'"execution_authorized": true'}],
 controller:[{old:'PLAN_STATUS="DISABLED_PREPARATION"',new:'PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"'},{old:"AUTHORITY_PIN="+JSON.stringify(pins.authority),new:"AUTHORITY_PIN="+JSON.stringify(pins.frozen_authority)}],
 workflow:[{old:"CONTROLLER_PIN="+JSON.stringify(pins.controller),new:"CONTROLLER_PIN="+JSON.stringify(pins.frozen_controller)}]
 };
 for(const ch of inv.changes){
  const key=ch.component,newKey="frozen_"+key;same("before pin "+key,ch.before,pins[key]);same("after pin "+key,ch.after,pins[newKey]);same("only prescribed fields "+key,ch.fields,expected[key]);
  let forward=raw(key);for(const[fieldIndex,field]of ch.fields.entries()){same("unique forward site "+key+" "+fieldIndex,forward.split(field.old).length-1,1);forward=forward.replace(field.old,field.new);}
  same("whole forward text "+key,forward,raw(newKey));
  let back=raw(newKey);for(const[fieldIndex,field]of [...ch.fields].reverse().entries()){same("unique reverse site "+key+" "+fieldIndex,back.split(field.new).length-1,1);back=back.replace(field.new,field.old);}
  same("whole inverse text "+key,back,raw(key));
 }
 const ordinary=Object.fromEntries(Object.entries(fa).map(([k,v])=>[k,k==="status"?a.status:k==="execution_authorized"?a.execution_authorized:v]));
 same("no other authority fields changed",ordinary,a);same("Root authority enabled fields",[fa.status,fa.execution_authorized],["ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE",true]);
 same("manifest unchanged",inv.unchanged.manifest,it.manifest);same("selection unchanged",inv.unchanged.selection,it.selection);same("counts unchanged",inv.unchanged.counts,it.counts);
 same("five source/driver rows unchanged",inv.unchanged.source_order,it.source_order.map(x=>({index:x.index,module:x.module,source:x.source,driver:x.driver})));
 const oldBodies=topLevelBodies(raw("controller")),newBodies=topLevelBodies(raw("frozen_controller"));
 same("same function/class order",newBodies.map(x=>x.name),oldBodies.map(x=>x.name));
 for(let i=0;i<oldBodies.length;i++)same("literal frozen function "+oldBodies[i].name,newBodies[i].body,oldBodies[i].body);
 same("literal frozen failure/emission tail",raw("frozen_controller").slice(newBodies.find(x=>x.name==="main").end),raw("controller").slice(oldBodies.find(x=>x.name==="main").end));
 same("template only current three pins",{...ft,controller:t.controller,authority:t.authority,workflow:t.workflow},t);
 same("template exact frozen pins",[ft.controller,ft.authority,ft.workflow],[pins.frozen_controller,pins.frozen_authority,pins.frozen_workflow]);
 same("template inert",[ft.status,ft.stage_commit,ft.automatic_retry_allowed],["DISABLED_TEMPLATE_NOT_AN_ACTIVATION",null,false]);
 same("no authority execution in freeze record",[inv.source_or_provider_execution,inv.original_endpoint_requests,inv.activation_written],[0,0,false]);
 return {schema:"P196_GUARD19_EXACT_FREEZE_INDEPENDENT_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,reviewed_code_execution:0};
}
