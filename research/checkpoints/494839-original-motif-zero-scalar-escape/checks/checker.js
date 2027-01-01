/* Pure result observer. No network, compiler, controller, subprocess, ref or ledger action. readMember reads already recovered original bytes only. */
function utf8(s){const a=[];for(const ch of s){const c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>6),128|(c&63));else if(c<65536)a.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else a.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return new Uint8Array(a);}
function padHash(b){const n=Math.ceil((b.length+9)/64)*64,a=new Uint8Array(n);a.set(b);a[b.length]=128;const dv=new DataView(a.buffer);dv.setUint32(n-8,Math.floor(b.length/536870912));dv.setUint32(n-4,(b.length*8)>>>0);return a;}
function hexHash(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(b){const p=padHash(b),v=new DataView(p.buffer),w=new Uint32Array(80),rot=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0;let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];for(let off=0;off<p.length;off+=64){for(let i=0;i<16;i++)w[i]=v.getUint32(off+4*i);for(let i=16;i<80;i++)w[i]=rot(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(b&c)|(~b&d);k=0x5a827999;}else if(i<40){f=b^c^d;k=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}else{f=b^c^d;k=0xca62c1d6;}const t=(rot(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rot(b,30);b=a;a=t;}h=[(h[0]+a)>>>0,(h[1]+b)>>>0,(h[2]+c)>>>0,(h[3]+d)>>>0,(h[4]+e)>>>0];}return hexHash(h);}
function sha256(b){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],p=padHash(b),v=new DataView(p.buffer),w=new Uint32Array(64),r=(x,n)=>(x>>>n)|(x<<(32-n));let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];for(let off=0;off<p.length;off+=64){for(let i=0;i<16;i++)w[i]=v.getUint32(off+i*4);for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=r(x,7)^r(x,18)^(x>>>3),s1=r(y,17)^r(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)>>>0;}let[a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const S1=r(e,6)^r(e,11)^r(e,25),ch=(e&f)^(~e&g),t1=(h+S1+ch+K[i]+w[i])>>>0,S0=r(a,2)^r(a,13)^r(a,22),maj=(a&b)^(a&c)^(b&c),t2=(S0+maj)>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;}H=[a,b,c,d,e,f,g,h].map((x,i)=>(x+H[i])>>>0);}return hexHash(H);}
function textPin(s){const b=utf8(s),h=utf8("blob "+b.length+"\0"),g=new Uint8Array(h.length+b.length);g.set(h);g.set(b,h.length);return{git_blob:sha1(g),bytes:b.length,sha256:sha256(b)};}

function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!==typeof b)return false;if(typeof a!=="object")return false;if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((x,i)=>equal(x,b[i]));const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();return equal(ak,bk)&&ak.every(k=>equal(a[k],b[k]));}

function canonical(v){if(v===null||typeof v!=="object")return JSON.stringify(v);if(Array.isArray(v))return"["+v.map(canonical).join(",")+"]";return"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";}

function bytesPin(a){if(!(a instanceof Uint8Array))throw Error("Expected original Uint8Array");const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return{git_blob:sha1(b),bytes:a.length,sha256:sha256(a)};}
function decodeUtf8Strict(a){const out=[];for(let i=0;i<a.length;){const x=a[i++];let n,c,min;if(x<128){out.push(String.fromCharCode(x));continue;}if(x>=194&&x<=223){n=1;c=x&31;min=128;}else if(x>=224&&x<=239){n=2;c=x&15;min=2048;}else if(x>=240&&x<=244){n=3;c=x&7;min=65536;}else throw Error("UTF8 lead");if(i+n>a.length)throw Error("UTF8 truncated");for(let j=0;j<n;j++){const y=a[i++];if((y&192)!==128)throw Error("UTF8 continuation");c=(c<<6)|(y&63);}if(c<min||c>1114111||(c>=55296&&c<=57343))throw Error("UTF8 scalar");out.push(String.fromCodePoint(c));}return out.join("");}


function parseLeanDeclarations(raw,module,namespace,pin,H){
 const comments=[];let i=0;
 while(i<raw.length){
  if(raw.slice(i,i+2)==="--"){let j=raw.indexOf("\n",i);if(j<0)j=raw.length;comments.push([i,j]);i=j;continue;}
  if(raw.slice(i,i+2)==="/-"){let depth=1,j=i+2;while(j<raw.length&&depth){if(raw.slice(j,j+2)==="/-"){depth++;j+=2;}else if(raw.slice(j,j+2)==="-/"){depth--;j+=2;}else j++;}comments.push([i,j]);i=j;continue;}
  i++;
 }
 const inside=p=>comments.some(([a,b])=>a<=p&&p<b);
 const matches=[...raw.matchAll(/^(private\s+)?(noncomputable\s+)?(theorem|def|abbrev|structure|inductive)\s+([A-Za-z0-9_'.]+)/gm)].filter(m=>!inside(m.index));
 const output=[];
 for(let n=0;n<matches.length;n++){
  const m=matches[n],start=m.index;let end=n+1<matches.length?matches[n+1].index:raw.length;
  for(const regex of [/^#print axioms /gm,/^end(?:\s|$)/gm]){regex.lastIndex=start+1;const z=regex.exec(raw);if(z&&z.index<end)end=z.index;}
  let changed=true;while(changed){changed=false;while(end>start&&/\s/.test(raw[end-1]))end--;const c=comments.find(([a,b])=>a>=start&&b===end);if(c){end=c[0];changed=true;}}
  const declaration=raw.slice(start,end),kind=m[3],name=m[4];let marker;
  if(kind==="theorem")marker=/:\=\s*by\b/.exec(declaration)?.index;
  else marker=declaration.indexOf(":=");
  if(marker==null||marker<0){const assignment=declaration.indexOf(":=");if(assignment>=0)marker=assignment;else{const p=declaration.indexOf("\n  |");marker=p>=0?p:declaration.indexOf(" where");if(marker<0)marker=declaration.length;}}
  const header=declaration.slice(0,marker).trimEnd();
  output.push({index:output.length,module,namespace,name,qualified_name:namespace+"."+name,kind,private:!!m[1],visibility:m[1]?"private":"public",source:pin,source_start_utf16:start,source_end_utf16:end,full_header:header,full_declaration:declaration,header_identity:H.textPin(header),declaration_identity:H.textPin(declaration),source_start_byte:H.textPin(raw.slice(0,start)).bytes,source_end_byte:H.textPin(raw.slice(0,end)).bytes});
 }
 return output;
}

function checkScalarEscape(D,H,parse){
 const ck=[],check=(label,ok)=>ck.push({label,ok:!!ok}),eq=H.equal,norm=s=>s.replace(/\s+/g," ").trim();
 const audits=s=>[...s.matchAll(/^#print axioms\s+([^\s]+)/gm)].map(x=>x[1]),imports=s=>[...s.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]);
 const {source,driver,declarations,types,contracts,SDK,closure,reuse,addition,providers}=D;
 check("source complete identity",eq(H.textPin(source.raw),source.pin));check("driver complete identity",eq(H.textPin(driver.raw),driver.pin));
 check("only qualified direct import",eq(imports(source.raw),["P196.OriginalMotifZeroDefectEntry"]));check("driver exact own import",eq(imports(driver.raw),["P196.OriginalMotifZeroScalarEscape"]));
 check("no forbidden admission or evaluation commands",!/\b(?:sorry|admit|native_decide)\b|^#eval\b/m.test(source.raw.replace(/\/-[\s\S]*?-\//g,"")+"\n"+driver.raw));
 const ds=parse(source.raw,"P196.OriginalMotifZeroScalarEscape","P196.OriginalMotifZeroScalarEscape",source.pin,H),pub=ds.filter(r=>!r.private);
 check("all ten declarations",ds.length===10);check("five public types",pub.length===5&&types.types.length===5);check("no structures",!ds.some(d=>d.kind==="structure"));
 check("five source audits",eq(audits(source.raw),pub.map(d=>d.qualified_name)));check("five complete driver audits",eq(audits(driver.raw),audits(source.raw)));
 for(let i=0;i<ds.length;i++)for(const k of ["name","private","full_header","full_declaration","source_start_utf16","source_end_utf16","source_start_byte","source_end_byte","header_identity","declaration_identity"])check("declaration "+i+" "+k,eq(ds[i][k],declarations.declarations[i][k]));
 for(const [i,t]of types.types.entries()){
  check("type "+i+" complete source header",t.complete_source_type===pub[i].full_header);
  check("type "+i+" full example extent",driver.raw.slice(t.driver_start_utf16,t.driver_end_utf16)===t.complete_imported_example);
  check("type "+i+" exact imported quantified type",norm(t.complete_imported_example.slice(0,t.complete_imported_example.lastIndexOf(":=")).replace(/^example\s*:/,""))===norm(t.complete_imported_type));
  check("type "+i+" exact fully applied declaration",norm(t.complete_imported_example.slice(t.complete_imported_example.lastIndexOf(":=")+2))==="@"+pub[i].qualified_name);
  check("type "+i+" type hash",eq(H.textPin(t.complete_imported_type),t.type_identity));check("type "+i+" example hash",eq(H.textPin(t.complete_imported_example),t.example_identity));
 }
 check("whole driver type document",types.whole_driver_utf8===driver.raw);
 for(const w of contracts.whole_sources){
  check("supplier "+w.module+" complete readback",D.raws[w.source.git_blob]===w.full_source_utf8&&eq(H.textPin(w.full_source_utf8),w.source));
  const p=providers.find(x=>x.module===w.module&&eq(x.source,w.source));check("supplier "+w.module+" adopted source",!!p);check("supplier "+w.module+" complete actual scope",eq(p,w.current_qualification.complete_original_scope));
 }
 for(const [i,r]of contracts.contracts.entries()){
  const w=contracts.whole_sources.find(w=>w.module===r.module),raw=w.full_source_utf8;
  check("contract "+i+" exact source owner",eq(w.source,r.source));
  check("contract "+i+" complete exact declaration",raw.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
  check("contract "+i+" complete header prefix",r.full_declaration.startsWith(r.full_header));
  check("contract "+i+" header digest",eq(H.textPin(r.full_header),r.header_identity));check("contract "+i+" declaration digest",eq(H.textPin(r.full_declaration),r.declaration_identity));
  check("contract "+i+" byte extents",H.textPin(raw.slice(0,r.source_start_utf16)).bytes===r.source_start_byte&&H.textPin(raw.slice(0,r.source_end_utf16)).bytes===r.source_end_byte);
  const p=providers[r.current_qualification.path[1]];check("contract "+i+" exact actual145 locator",p.module===r.module&&eq(p.source,r.source)&&eq(p.object,r.current_qualification.object));
  check("contract "+i+" public imported declaration",!r.private);
 }
 for(const w of SDK.whole_sources)check("SDK "+w.module+" complete readback",D.raws[w.source.git_blob]===w.full_source_utf8&&eq(H.textPin(w.full_source_utf8),w.source));
 for(const [i,r]of SDK.contracts.entries()){
  const w=SDK.whole_sources.find(w=>w.module===r.module),raw=w.full_source_utf8;
  check("SDK "+i+" whole declaration extent",raw.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
  check("SDK "+i+" whole header prefix",r.full_declaration.startsWith(r.full_header));
  check("SDK "+i+" header identity",eq(H.textPin(r.full_header),r.header_identity));check("SDK "+i+" declaration identity",eq(H.textPin(r.full_declaration),r.declaration_identity));
 }
 check("ordinary decide only",SDK.ordinary_kernel_decide===true&&SDK.native_evaluator===false);
 for(const [i,r]of reuse.adapters.entries()){
  let expected=r.donor_full_declaration;for(const [a,b]of r.substitutions)expected=expected.replace(new RegExp("\\b"+a+"\\b","g"),b);
  check("adapter "+i+" exact token-only transform",expected===r.current_full_declaration);
  check("adapter "+i+" exact own declaration",ds.find(d=>d.name===r.name).full_declaration===expected);
  check("adapter "+i+" complete donor extent",reuse.complete_donor_source_utf8.includes(r.donor_full_declaration));
  check("adapter "+i+" no imported private call",!source.raw.includes("P196.OriginalMotifZeroRightEdge."+r.name)&&r.compiled_dependency===false);
 }
 const mods=new Map(closure.nodes.map(n=>[n.module,n])),order=new Map(closure.topological_order.map((m,i)=>[m,i]));
 check("seventeen modules",mods.size===17&&closure.nodes.length===17);check("sixteen qualified plus own",closure.counts.qualified_imported===16&&closure.counts.pending_imported===0&&closure.counts.own_uncompiled===1);
 for(const n of closure.nodes){
  check("closure "+n.module+" exact full source",eq(H.textPin(n.full_source_utf8),n.source)&&D.raws[n.source.git_blob]===n.full_source_utf8);
  check("closure "+n.module+" exact imports",eq(imports(n.full_source_utf8),n.imports));
  if(n.module===closure.root)check("own uncompiled",n.object===null);else{const p=providers.find(p=>p.module===n.module&&eq(p.source,n.source));check("closure "+n.module+" adopted exact object",!!p&&eq(p.object,n.object));}
  for(const dep of n.imports.filter(m=>m.startsWith("P196.")))check("topology "+n.module+" -> "+dep,order.has(dep)&&order.get(dep)<order.get(n.module));
 }
 const expectedEdges=closure.nodes.flatMap(n=>n.imports.filter(m=>m.startsWith("P196.")).map(to=>({from:n.module,to})));check("complete import graph",eq(expectedEdges,closure.edges));
 check("whole source addition inverse",addition.before.source_utf8===""&&addition.after.source_utf8===source.raw);check("whole driver addition inverse",addition.before.driver_utf8===""&&addition.after.driver_utf8===driver.raw);
 const edge=ds.find(r=>r.name==="secondEdge").full_declaration;
 check("secondEdge complete original fields",["overflow","port","finish","outLeft","outMotif","outRight","bridge","added","leftAdded","rightAdded","added_split","start_valid","prefixPath","loop","suffix","terminal","left_layout","bridge_layout","right_layout","center_layout"].every(k=>new RegExp("\\n\\s+"+k+"\\s*:=").test(edge)));
 check("concrete closed transition facts remain ordinary decide",["h8","h9","h15","h4","hloop","e8","e9","e15","e4","eLoop"].every(k=>new RegExp("have "+k+" :[^\\n]+:= by decide").test(edge)));
 check("actual entry is reused once",ds.find(d=>d.name==="actual196_two_step_fixed_boundary_dead_end").full_declaration.includes(":= actual196_zero_defect_outgoing_edge"));
 return{schema:"P196_ZERO_SCALAR_ESCAPE_PURE_STATIC_CHECKS_V1",subject:{source:source.pin,driver:driver.pin},comparisons:ck.length,passed:ck.filter(x=>x.ok).length,findings:ck.filter(x=>!x.ok),checks:ck,native_invocations:0,source_invocations:0,imported_type_invocations:0,search_or_grid_evaluations:0};
}
