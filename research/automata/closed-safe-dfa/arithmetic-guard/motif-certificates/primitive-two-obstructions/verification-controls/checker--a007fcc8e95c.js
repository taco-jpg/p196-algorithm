
function utf8(s){const out=[];for(const ch of s){let c=ch.codePointAt(0);if(c>=0xD800&&c<=0xDFFF)c=0xFFFD;if(c<128)out.push(c);else if(c<2048)out.push(192|(c>>6),128|(c&63));else if(c<65536)out.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else out.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return out;}
function padded(a){const b=a.slice(),n=a.length;b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(n/536870912),lo=(n*8)>>>0;for(let i=3;i>=0;i--)b.push((hi>>>(8*i))&255);for(let i=3;i>=0;i--)b.push((lo>>>(8*i))&255);return b;}
function hex(words){return words.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(a){const p=padded(a),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let k=0;k<p.length;k+=64){const w=[];for(let i=0;i<16;i++)w[i]=(p[k+4*i]<<24)|(p[k+4*i+1]<<16)|(p[k+4*i+2]<<8)|p[k+4*i+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [a,b,c,d,e]=h;for(let i=0;i<80;i++){let f,q;if(i<20){f=(b&c)|(~b&d);q=0x5a827999;}else if(i<40){f=b^c^d;q=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);q=0x8f1bbcdc;}else{f=b^c^d;q=0xca62c1d6;}const t=(rol(a,5)+f+e+q+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}h[0]=(h[0]+a)|0;h[1]=(h[1]+b)|0;h[2]=(h[2]+c)|0;h[3]=(h[3]+d)|0;h[4]=(h[4]+e)|0;}return hex(h);}
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],p=padded(a),ro=(x,n)=>(x>>>n)|(x<<(32-n));for(let k=0;k<p.length;k+=64){const w=[];for(let i=0;i<16;i++)w[i]=(p[k+4*i]<<24)|(p[k+4*i+1]<<16)|(p[k+4*i+2]<<8)|p[k+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=((ro(x,7)^ro(x,18)^(x>>>3))+w[i-16]+(ro(y,17)^ro(y,19)^(y>>>10))+w[i-7])|0;}let [a,b,c,d,e,f,g,z]=h;for(let i=0;i<64;i++){const t1=(z+(ro(e,6)^ro(e,11)^ro(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((ro(a,2)^ro(a,13)^ro(a,22))+((a&b)^(a&c)^(b&c)))|0;z=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}const q=[a,b,c,d,e,f,g,z];for(let i=0;i<8;i++)h[i]=(h[i]+q[i])|0;}return hex(h);}
function textPin(raw){const b=utf8(raw);return{git_blob:sha1(utf8("blob "+b.length+"\0").concat(b)),bytes:b.length,sha256:sha256(b)};}
function canon(v){if(Array.isArray(v))return v.map(canon);if(v&&typeof v==="object"){const o={};for(const k of Object.keys(v).sort())o[k]=canon(v[k]);return o;}return v;}
function equal(a,b){return JSON.stringify(canon(a))===JSON.stringify(canon(b));}


function maskLean(raw){let a=raw.split(""),i=0,depth=0,str=false;while(i<raw.length){if(depth){if(raw.slice(i,i+2)==="/-"){a[i]=a[i+1]=" ";depth++;i+=2;}else if(raw.slice(i,i+2)==="-/"){a[i]=a[i+1]=" ";depth--;i+=2;}else{if(raw[i]!=="\n"&&raw[i]!=="\r")a[i]=" ";i++;}}else if(str){if(raw[i]==="\\"){i+=2;}else if(raw[i]==='"'){str=false;i++;}else i++;}else if(raw.slice(i,i+2)==="/-"){a[i]=a[i+1]=" ";depth=1;i+=2;}else if(raw.slice(i,i+2)==="--"){while(i<raw.length&&raw[i]!=="\n"){a[i]=" ";i++;}}else if(raw[i]==='"'){str=true;i++;}else i++;}if(depth)throw Error("unclosed comment");return a.join("");}

function contractDeclarations(raw) {
 const mask=maskLean(raw);
 const re=/^(?:(?:@\[[^\]]*\])[ \t]*(?:\r?\n[ \t]*)?)*(?:(?:private|noncomputable|protected|unsafe|partial)\s+)*(?:theorem|def|abbrev|structure)\s+([A-Za-z_][A-Za-z0-9_'.]*)/gm;
 const ms=[...mask.matchAll(re)];
 return ms.map((m,k)=>{
  let stop=k+1<ms.length?ms[k+1].index:mask.length;
  const tail=mask.slice(m.index,stop);
  const endCmd=tail.search(/^#(?:print|eval|check)|^end(?:\s|$)|^namespace\s|^open\s|^set_option\s|^attribute\s|^instance\b/gm);
  if(endCmd>=0)stop=m.index+endCmd;
  let end=stop;while(end>m.index&&/\s/.test(mask[end-1]))end--;
  let depth=0,headerEnd=-1;
  for(let j=m.index;j<end-1;j++){
   if("([{".includes(mask[j]))depth++;
   if(")]}".includes(mask[j]))depth--;
   if(depth===0&&(mask.slice(j,j+2)===":="||mask.slice(j,j+5)==="where")){headerEnd=j;break;}
   if(depth===0&&mask[j]==="\n"&&/^[ \t]*\|/.test(mask.slice(j+1))){headerEnd=j;break;}
  }
  if(headerEnd<0)throw Error("header delimiter: "+m[1]);
  while(headerEnd>m.index&&/\s/.test(raw[headerEnd-1]))headerEnd--;
  return {name:m[1],private:/\bprivate\s/.test(m[0]),source_start_utf16:m.index,source_end_utf16:end,full_header:raw.slice(m.index,headerEnd),full_declaration:raw.slice(m.index,end)};
 });
}

function typeFromHeader(h){const m=/^(?:theorem|def|abbrev)\s+[A-Za-z_][A-Za-z0-9_'.]*\s*/.exec(h);if(!m)throw Error(h);let rest=h.slice(m[0].length),d=0,at=-1;for(let i=0;i<rest.length;i++){if("([{".includes(rest[i]))d++;if(")]}".includes(rest[i]))d--;if(d===0&&rest[i]===":"){at=i;break;}}if(at<0)throw Error("colon "+h);const b=rest.slice(0,at).trim(),t=rest.slice(at+1).trim();return b?"∀ "+b+",\n    "+t:t;}



function checkPrimitive(I){
 const q=[],ok=(name,pass)=>q.push({name,pass:!!pass}),eq=(name,a,b)=>ok(name,equal(a,b)),pin=o=>textPin(JSON.stringify(o,null,2)+"\n");
 const {api,oldAPI,contracts,oldContracts,sdk,closure,decls,types,addition,inverse,providers,current,localAPI,body}=I;
 const source=api.subject.full_source_utf8,driver=api.subject.full_driver_utf8,rows=providers.providers;
 eq("source exact",textPin(source),api.subject.source);eq("driver exact",textPin(driver),api.subject.driver);
 eq("source unchanged",api.subject.source,oldAPI.subject.source);eq("driver unchanged",api.subject.driver,oldAPI.subject.driver);
 eq("body review source",body.subject.source,api.subject.source);eq("body review driver",body.subject.driver,api.subject.driver);ok("body review clear",body.findings.length===0);
 eq("current providers",api.current_authority.providers,I.providerPin);eq("current context",api.current_authority.current,I.currentPin);
 eq("current adoption",api.current_authority.adoption,localAPI.current_authority.adoption);eq("current ratification",api.current_authority.ratification,localAPI.current_authority.ratification);
 ok("159 provider rows",rows.length===159);ok("1075 consumed identities",current.excluded_source_ids.length===1075);ok("own fresh",!current.excluded_source_ids.includes(api.subject.source.git_blob));
 eq("complete declarations",api.own_declarations,decls.declarations);eq("complete types",api.public_types,types.types);
 eq("driver full projection",api.complete_public_type_driver.full_text,driver);eq("driver full owner",api.complete_public_type_driver.source,api.subject.driver);
 const docPairs=[["declarations",decls,api.complete_declarations.document],["types",types,api.full_type_packet.document],["contracts",contracts,api.used_defining_contracts.document],["SDK",sdk,api.standard_library_contracts.document],["closure",closure,api.dependency_closure.document],["addition",addition,api.whole_addition]];
 for(const [n,d,p]of docPairs)eq("complete document "+n,pin(d),p);
 eq("API exact current contracts",api.direct_defining_contracts,contracts.contracts);
 for(const[label,doc]of[["project",contracts],["SDK",sdk]]){
  const ss=new Map(doc.whole_sources.map(s=>[s.module,s]));
  for(const s of doc.whole_sources){eq(label+" source "+s.module,textPin(s.full_source_utf8),s.source);if(label==="SDK")ok("official version "+s.module,/leanprover\/lean4\/(?:blob\/)?v4\.19\.0\//.test(s.official_url));}
  for(const d of doc.contracts){
   const s=ss.get(d.module);ok(label+" owner "+d.qualified_name,!!s);if(!s)continue;
   eq(label+" exact owner "+d.qualified_name,d.source,s.source);eq(label+" exact declaration "+d.qualified_name,s.full_source_utf8.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);ok(label+" header prefix "+d.qualified_name,d.full_declaration.startsWith(d.full_header));
   eq(label+" header hash "+d.qualified_name,textPin(d.full_header),d.header_identity);eq(label+" declaration hash "+d.qualified_name,textPin(d.full_declaration),d.declaration_identity);
   eq(label+" byte start "+d.qualified_name,textPin(s.full_source_utf8.slice(0,d.source_start_utf16)).bytes,d.source_start_byte);eq(label+" byte end "+d.qualified_name,textPin(s.full_source_utf8.slice(0,d.source_end_utf16)).bytes,d.source_end_byte);
   if(label==="project"){
    ok("public defining contract "+d.qualified_name,d.private===false);const canon=contractDeclarations(s.full_source_utf8).find(x=>x.source_start_utf16===d.source_start_utf16);if(canon)eq("canonical header "+d.qualified_name,canon.full_header,d.full_header);
    if(d.module===localAPI.subject.module){eq("local pending source",d.source,localAPI.subject.source);eq("local pending whole source",s.full_source_utf8,localAPI.whole_source_utf8);const ld=localAPI.own_declarations.find(x=>x.qualified_name===d.qualified_name);eq("local complete header",d.full_header,ld.full_header);eq("local complete body",d.full_declaration,ld.full_declaration);}
    else{const ix=rows.findIndex(x=>x.module===d.module);ok("admitted project contract "+d.qualified_name,ix>=0);if(ix>=0){eq("qualified source "+d.qualified_name,d.source,rows[ix].source);eq("qualified module path "+d.qualified_name,d.current_qualification.path,["providers",ix]);eq("qualified authority "+d.qualified_name,d.current_qualification.authority,I.providerPin);}}
   }
  }
 }
 ok("17 project contracts",contracts.contracts.length===17);ok("13 SDK contracts",sdk.contracts.length===13);
 const imports=s=>[...maskLean(s).matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]);
 const modules=new Set(closure.nodes.map(n=>n.module)),edges=[],std=[];let qualified=0,pending=0,own=0;
 ok("42 distinct closure nodes",modules.size===42&&closure.nodes.length===42);
 for(const n of closure.nodes){
  eq("closure source "+n.module,textPin(n.full_source_utf8),n.source);eq("closure imports "+n.module,imports(n.full_source_utf8),n.imports);
  for(const d of n.imports){if(d.startsWith("P196.")){ok("closed import "+n.module+" -> "+d,modules.has(d));edges.push(n.module+" -> "+d);}else std.push(n.module+" -> "+d);}
  if(n.module===api.subject.module){own++;eq("own node source",n.source,api.subject.source);ok("own pending status",n.status==="OWN_SOURCE_ONLY_UNCOMPILED");ok("own no object",n.object==null);}
  else if(n.module===localAPI.subject.module){pending++;eq("local node source",n.source,localAPI.subject.source);eq("local node full source",n.full_source_utf8,localAPI.whole_source_utf8);ok("local remains uncompiled",/PENDING/.test(n.status)&&n.object==null);}
  else{const ix=rows.findIndex(x=>x.module===n.module);ok("qualified node "+n.module,ix>=0);if(ix<0)continue;qualified++;const r=rows[ix];eq("node provider source "+n.module,n.source,r.source);eq("node provider object "+n.module,n.object,r.object);eq("node complete original scope "+n.module,n.qualification.complete_original_scope,r);eq("node authority "+n.module,n.qualification.authority,I.providerPin);eq("node module path "+n.module,n.qualification.path,["providers",ix]);}
 }
 ok("40 qualified plus local and own",qualified===40&&pending===1&&own===1);
 eq("all project edges",closure.edges.map(e=>e.from+" -> "+e.to).sort(),edges.sort());eq("all SDK edges",closure.standard_edges.map(e=>e.from+" -> "+e.to).sort(),std.sort());eq("topological sequence",closure.topological_order,closure.nodes.map(x=>x.module));
 for(const e of closure.edges)ok("topological edge "+e.from+" -> "+e.to,closure.topological_order.indexOf(e.to)<closure.topological_order.indexOf(e.from));
 for(const a of addition.files){eq("addition before "+a.path,textPin(a.before_utf8),a.before);eq("addition after "+a.path,textPin(a.after_utf8),a.after);eq("addition inverse "+a.path,a.inverse_after_to_before,a.before_utf8);ok("empty predecessor "+a.path,a.before_utf8==="");eq("whole current addition "+a.path,a.after_utf8,a.after.git_blob===api.subject.source.git_blob?source:driver);}
 for(const d of inverse.documents){
  eq("metadata before hash "+d.role,textPin(d.before_utf8),d.before);eq("metadata after hash "+d.role,textPin(d.after_utf8),d.after);
  const b=JSON.parse(d.before_utf8),a=JSON.parse(d.after_utf8);eq("metadata old document "+d.role,b,d.role==="API"?oldAPI:oldContracts);eq("metadata current document "+d.role,a,d.role==="API"?api:contracts);
  let f=JSON.parse(d.before_utf8),r=JSON.parse(d.after_utf8);
  for(const e of d.edits){const p=e.path.slice(0,-1),k=e.path[e.path.length-1],ff=p.reduce((x,k)=>x[k],f),rr=p.reduce((x,k)=>x[k],r);eq("inverse old value "+d.role+"/"+e.path.join("."),ff[k],e.before);eq("inverse new value "+d.role+"/"+e.path.join("."),rr[k],e.after);ff[k]=e.after;rr[k]=e.before;}
  eq("forward reconstruction "+d.role,f,a);eq("reverse reconstruction "+d.role,r,b);
 }
 for(const p of api.parents){if(p.module===localAPI.subject.module){eq("pending parent source",p.source,localAPI.subject.source);eq("pending parent driver identity",p.driver.git_blob,localAPI.subject.driver.git_blob);}
  else{const r=rows.find(x=>x.module===p.module);ok("direct parent admitted "+p.module,!!r);if(r){eq("direct parent source "+p.module,p.source,r.source);eq("direct parent object "+p.module,p.object,r.object);eq("direct parent API "+p.module,p.API,r.source_API);eq("direct parent peer "+p.module,p.source_peer,r.source_peer);}}
 }
 ok("zero native or grid",api.native_invocations===0&&api.grid_evaluations===0&&api.original_endpoint_requests===0&&api.ref_mutations===0);
 return{schema:"P196_PRIMITIVE_TWO_DISTINCT_CURRENT_CHECKS_V2",comparisons:q.length,checks:q,findings:q.filter(x=>!x.pass),native_invocations:0};
}