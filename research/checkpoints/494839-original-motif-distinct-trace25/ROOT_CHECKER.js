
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



function checkRow25(I){
 const checks=[]; const add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const same=(name,a,b)=>add(name,equal(a,b));
 const d=I.declarations,t=I.types,c=I.contracts,sdk=I.SDK,cl=I.closure;
 const src=d.whole_source_utf8,drv=t.complete_driver_utf8,sub=d.subject;
 same("source full identity",textPin(src),sub.source);
 same("driver full identity",textPin(drv),sub.driver);
 same("literal external source",sub.source,I.owner_source);
 same("owner source checkpoint",I.owner_directory.find(r=>r.name==="OriginalMotifDistinctTrace25.lean.txt").sha,sub.source.git_blob);
 same("owner driver checkpoint",I.owner_directory.find(r=>r.name==="DistinctTrace25Driver.lean.txt").sha,I.driver_inverse.before.git_blob);
 same("driver inverse old",textPin(I.driver_inverse.before_utf8),I.driver_inverse.before);
 same("driver inverse current",textPin(I.driver_inverse.after_utf8),sub.driver);
 let forward=I.driver_inverse.before_utf8;
 for(const e of I.driver_inverse.edits){same("driver edit original fragment",forward.slice(e.start_utf16,e.start_utf16+e.before.length),e.before);forward=forward.slice(0,e.start_utf16)+e.after+forward.slice(e.start_utf16+e.before.length);}
 same("driver inverse forward",forward,drv);
 let backward=drv;
 for(const e of [...I.driver_inverse.edits].reverse()){same("driver edit current fragment",backward.slice(e.start_utf16,e.start_utf16+e.after.length),e.after);backward=backward.slice(0,e.start_utf16)+e.before+backward.slice(e.start_utf16+e.after.length);}
 same("driver inverse reverse",backward,I.driver_inverse.before_utf8);
 same("whole intake source before",I.intake.before_source_utf8,src);same("whole intake source after",I.intake.after_source_utf8,src);
 same("whole intake driver before",I.intake.before_driver_utf8,I.driver_inverse.before_utf8);same("whole intake driver after",I.intake.after_driver_utf8,drv);
 add("source freshness current1075",!I.current.excluded_source_ids.includes(sub.source.git_blob));
 same("current count",I.current.excluded_source_ids.length,1075);same("provider count",I.providers.providers.length,159);
 same("authority provider whole",textPin(I.providers_raw),cl.current_authority.providers);
 same("authority current whole",textPin(I.current_raw),cl.current_authority.context);
 add("raw source gate",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(src));
 add("raw driver gate",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(drv));
 const parsed=contractDeclarations(src);same("declaration count",parsed.length,15);
 same("private count",parsed.filter(x=>x.private).length,11);same("public count",parsed.filter(x=>!x.private).length,4);
 for(let i=0;i<d.declarations.length;i++){
  const r=d.declarations[i],p=parsed[i];
  same("own name "+i,r.name,p.name);same("own full declaration "+i,r.full_declaration,p.full_declaration);same("own full header "+i,r.full_header,p.full_header);
  same("own source span "+i,src.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
  same("own byte start "+i,textPin(src.slice(0,r.source_start_utf16)).bytes,r.source_start_byte);
  same("own byte end "+i,textPin(src.slice(0,r.source_end_utf16)).bytes,r.source_end_byte);
  same("own header identity "+i,textPin(r.full_header),r.header_identity);same("own body identity "+i,textPin(r.full_declaration),r.declaration_identity);
 }
 const pubs=d.declarations.filter(x=>!x.private);
 same("four complete imported examples",(maskLean(drv).match(/^example\b/gm)||[]).length,4);
 for(let i=0;i<t.types.length;i++){
  const r=t.types[i],p=pubs[i];
  same("type name "+i,r.qualified_name,p.qualified_name);same("type full source header "+i,r.full_source_header,p.full_header);
  same("type computed whole signature "+i,r.full_public_type,typeFromHeader(p.full_header));
  same("type identity "+i,textPin(r.full_public_type),r.type_identity);
  same("type exact example span "+i,drv.slice(r.driver_start_utf16,r.driver_end_utf16),r.full_imported_example);
  same("type example identity "+i,textPin(r.full_imported_example),r.example_identity);
  same("type source "+i,r.source,sub.source);same("type driver "+i,r.driver,sub.driver);
 }
 same("source type order",t.public_type_order,pubs.map(p=>p.qualified_name));
 const audits=x=>[...x.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 same("source theorem audit order",audits(src),t.ordered_audits);same("driver theorem audit order",audits(drv),t.ordered_audits);
 same("three audits",t.ordered_audits.length,3);same("futureWord has no theorem audit",t.types[2].audit_command,null);
 same("futureWord exact complete type",t.types[2].full_public_type,"Nat → Word → Word");
 add("original three theorem examples retained",I.driver_inverse.before_utf8.split("example").slice(1).every((part,i)=>{
   const stop=part.indexOf("#print axioms");const ex="example"+(stop<0?part:part.slice(0,stop)).trimEnd();
   return drv.includes(ex);
 }));
 const nodes=cl.nodes;const index=new Map(nodes.map(n=>[n.module,n.index]));
 same("closure total",nodes.length,18);same("closure own last",nodes[nodes.length-1].module,sub.module);
 const imports=x=>[...maskLean(x).matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
 const expectedEdges=[],expectedStd=[];
 for(let i=0;i<nodes.length;i++){
  const n=nodes[i];same("closure index "+n.module,n.index,i);same("closure source "+n.module,textPin(n.full_source_utf8),n.source);
  same("closure literal imports "+n.module,imports(n.full_source_utf8),n.imports);
  if(n.module!==sub.module){
   const pi=I.providers.providers.findIndex(p=>p.module===n.module),p=I.providers.providers[pi];
   add("qualified module "+n.module,pi>=0);same("qualified source "+n.module,n.source,p.source);same("qualified object "+n.module,n.object,p.object);
   same("qualified path "+n.module,n.qualification.path,["providers",pi]);same("qualified authority "+n.module,n.qualification.authority,cl.current_authority.providers);
   same("qualified complete original scope "+n.module,n.qualification.complete_original_scope,p);
  }else same("own pending scope",n.status,"OWN_SOURCE_ONLY_UNCOMPILED");
  for(const dep of n.imports){if(dep.startsWith("P196.")){add("dependency precedes "+n.module+" "+dep,index.has(dep)&&index.get(dep)<i);expectedEdges.push({from:n.module,to:dep});}else expectedStd.push({from:n.module,to:dep});}
 }
 const sort=x=>[...x].sort((a,b)=>JSON.stringify(a).localeCompare(JSON.stringify(b)));
 same("complete project edges",sort(cl.edges),sort(expectedEdges));same("complete standard edges",sort(cl.standard_edges),sort(expectedStd));
 same("topological module order",cl.topological_order,nodes.map(n=>n.module));
 add("historical private donor not imported",!nodes.some(n=>n.module==="P196.OriginalMotifEscapeTrace"));
 for(const w of c.whole_sources){
  same("project whole source "+w.module,textPin(w.full_source_utf8),w.source);
  same("project owner closure source "+w.module,w.source,nodes.find(n=>n.module===w.module).source);
 }
 for(const r of c.contracts){
  const w=c.whole_sources.find(w=>w.module===r.module),code=w.full_source_utf8,id=r.qualified_name;
  same("project full declaration "+id,code.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
  add("project header prefix "+id,r.full_declaration.startsWith(r.full_header));
  same("project header identity "+id,textPin(r.full_header),r.header_identity);same("project declaration identity "+id,textPin(r.full_declaration),r.declaration_identity);
  same("project source identity "+id,r.source,w.source);
  same("project current owner path "+id,r.current_qualification.path,["providers",I.providers.providers.findIndex(p=>p.module===r.module)]);
  same("project current owner authority "+id,r.current_qualification.authority,cl.current_authority.providers);
  add("project public "+id,!r.private&&!/\bprivate\b/.test(r.full_header));
  const parsedHeader=contractDeclarations(code).find(p=>p.source_start_utf16===r.source_start_utf16&&p.name===r.name);
  if(parsedHeader)same("project complete canonical header "+id,r.full_header,parsedHeader.full_header);
 }
 for(const w of sdk.whole_sources){same("SDK whole source "+w.module,textPin(w.full_source_utf8),w.source);add("SDK official release "+w.module,/leanprover\/lean4\/(?:blob\/)?v4\.19\.0\//.test(w.official_url));}
 for(const r of sdk.contracts){
  const w=sdk.whole_sources.find(w=>w.module===r.module),id=r.qualified_name;
  add("SDK owner "+id,!!w);same("SDK source "+id,r.source,w.source);
  same("SDK complete declaration "+id,w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
  add("SDK complete header "+id,/\b(def|theorem|abbrev|inductive|structure|opaque|instance)\b/.test(r.full_header)&&r.full_declaration.startsWith(r.full_header));
  same("SDK header identity "+id,textPin(r.full_header),r.header_identity);same("SDK declaration identity "+id,textPin(r.full_declaration),r.declaration_identity);
 }
 same("project contract count",c.contracts.length,40);same("whole project owner count",c.whole_sources.length,9);
 same("SDK count",sdk.contracts.length,22);same("whole SDK owner count",sdk.whole_sources.length,6);
 same("donor whole source",textPin(I.reuse.full_donor_source_utf8),I.reuse.donor_source);
 for(const r of I.reuse.copied_private_adapters){
  same("literal local donor adapter "+r.name,src.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
  same("literal external donor adapter "+r.name,I.reuse.full_donor_source_utf8.slice(r.donor_start_utf16,r.donor_end_utf16),r.full_declaration);
  same("literal adapter identity "+r.name,textPin(r.full_declaration),r.declaration_identity);
 }
 same("copied helper count",I.reuse.copied_private_adapters.length,4);
 add("finite decisions remain Lean source",src.includes("by decide")&&I.native_invocations===0&&I.grid_invocations===0);
 return {schema:"P196_DISTINCT_TRACE25_STATIC_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(c=>!c.pass),native_invocations:0,grid_invocations:0};
}

async function checkRootRow25(read) {
 const pins={"row25_source":{"git_blob":"4f0cafe32f7def1630d78e89a76d91d9431aa563","bytes":9439,"sha256":"8e6a5624619bea5ef945e0c2fe7563e5e95f8d052c2794d97f18d51ee64a4f63"},"row25_driver":{"git_blob":"728f77a6d3380fad81a0734b1868e89a191cc903","bytes":1486,"sha256":"9c6a5f52ba77a3c8fe6120b0718d12ec24c753601e2c03a1af901ac8721e15be"},"row25_api":{"git_blob":"cef50b9c6d291a93510cae5223e3312d9f939002","bytes":248364,"sha256":"ffd1c00a92838cf77bd33b17b0a98dee5afbc6208729b22a8936f5f1fab18958"},"row25_checker_inputs":{"git_blob":"14f204a397b3c4ce1a6b162c2006bfd11114e5c0","bytes":3397444,"sha256":"edb9c8e2c0b0dd0b61cd7ad40104271491c8be65051b2b0daf4488ef287d8124"},"row25_author_checks":{"git_blob":"16680a61375295363d68c99a467bce788ccf9dd2","bytes":89292,"sha256":"46b265f3965dc8bde395a62ff3b43cdcd27cf767d87e92ff4f45bdbe23aecb27"},"row25_current162":{"git_blob":"c50d633427be66d12da4250e07a0878fdc560d98","bytes":100943,"sha256":"83b8954af8175c979e93bae656e05e5f3997fd97409f1506b807f919dee18897"},"row25_driver_inverse":{"git_blob":"3d2ce6c161e031ea7b17c500785450608c65f24f","bytes":4179,"sha256":"024a3defe4a0d0044682beee35b24c0267f123f47c6086229fef137ed71c4662"},"actual162_providers":{"git_blob":"4a4e319c3c1ccea0af772915cc8e8740c4fe3c09","bytes":736787,"sha256":"8560bc01d697357a3919ee5893fb2242f7385f767e68984da6daed856a86ebfa"},"actual1078_current":{"git_blob":"21b5ff30d74492c0702e352b97f57afc1457d6f6","bytes":54124,"sha256":"56289b011b3784b0fab52ef777278a3028e9ebc42a6c4633fac0dc05e9b7c58d"},"native22_adoption":{"git_blob":"e106a3b767d560dba5c32f77930d79162eab1bf1","bytes":46766,"sha256":"cfb58cff955b0ddd74e02b4006f0f33b9440a5ea0fc809447c134a82e715ca9f"},"native22_ratification":{"git_blob":"ce506f15df7d2e8ca019f88652f61231b589356e","bytes":5402,"sha256":"2c417177fd5a4e5a75a415da357f187af41aa6cdbeebb312059f6c797dd74c7b"}};
 const root=[],docs={},add=(name,pass)=>root.push({name,pass:!!pass});
 const same=(name,a,b)=>add(name,equal(a,b));
 for(const [k,p] of Object.entries(pins)){
  const raw=await read(p);same("complete input identity "+k,textPin(raw),p);
  docs[k]={raw,data:k==="row25_source"||k==="row25_driver"?null:JSON.parse(raw)};
 }
 const I=docs.row25_checker_inputs.data,A=docs.row25_api.data,Q=docs.row25_current162.data;
 const P=docs.actual162_providers.data,C=docs.actual1078_current.data;
 const src=docs.row25_source.raw,drv=docs.row25_driver.raw,mask=maskLean(src),author=checkRow25(I);
 same("author checker complete result",author,docs.row25_author_checks.data);
 add("author findings empty",author.findings.length===0);
 same("API whole source",A.whole_source_utf8,src);
 same("API declarations",A.own_declarations,I.declarations.declarations);
 same("API source",A.subject.source,pins.row25_source);
 same("API driver",A.subject.driver,pins.row25_driver);
 same("API complete driver",A.complete_public_type_driver,drv);
 same("API complete public types",A.public_types,I.types.types);
 same("API original project contracts",A.direct_defining_contracts,I.contracts.contracts);
 same("API full contract document",A.contract_document,textPin(JSON.stringify(I.contracts,null,2)+"\n"));
 same("API full closure",A.complete_source_closure,textPin(JSON.stringify(I.closure,null,2)+"\n"));
 same("four public types",A.public_types.length,4);
 same("public type order",A.public_type_order,A.public_types.map(t=>t.qualified_name));
 same("three theorem audits",A.ordered_audits.length,3);
 same("source audit order",[...src.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),A.ordered_audits);
 same("driver audit order",[...drv.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),A.ordered_audits);
 same("original direct imports",[...mask.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),["P196.OriginalMotifCycleBudget","P196.OriginalMotifZeroDefectEntry","P196.OriginalMotifBaseSafety"]);
 add("no proof escape",!(/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(mask)));
 for(const t of A.public_types){add("full imported example "+t.qualified_name,drv.includes(t.full_imported_example));add("full source header "+t.qualified_name,src.includes(t.full_source_header));}
 const f=A.public_types.find(x=>x.qualified_name.endsWith(".futureWord"));
 same("futureWord full function type",f.full_public_type,"Nat → Word → Word");
 same("futureWord definition kind",f.kind,"def");same("futureWord audit absent",f.audit_command,null);
 same("futureWord full example",f.full_imported_example,"example : Nat → Word → Word :=\n  P196.OriginalMotifDistinctTrace25.futureWord");
 const inv=docs.row25_driver_inverse.data;
 same("prior driver identity",textPin(inv.before_utf8),inv.before);
 same("current driver identity",textPin(inv.after_utf8),pins.row25_driver);
 same("single insertion",inv.edits.length,1);
 const ed=inv.edits[0];same("empty replacement",ed.before,"");
 same("definition only insertion",ed.after,f.full_imported_example+"\n");
 same("whole driver reconstruction",inv.before_utf8.slice(0,ed.start_utf16)+ed.after+inv.before_utf8.slice(ed.start_utf16),drv);
 same("unchanged existing author source",pins.row25_source,I.owner_source);
 const anon=I.contracts.contracts.filter(x=>!x.qualified_name);same("three anonymous original instances",anon.length,3);
 for(const r of anon){same("original instance kind "+r.name,r.kind,"instance");add("original Decidable header "+r.name,/^instance \(.+ : Decidable \((Transition|Terminal|Ready) /.test(r.full_header));}
 same("actual provider count",P.providers.length,162);same("actual consumed count",C.count,1078);
 same("current providers pin",Q.current_authority.providers,pins.actual162_providers);
 same("current context pin",Q.current_authority.context,pins.actual1078_current);
 same("current adoption pin",Q.current_authority.adoption,pins.native22_adoption);
 same("current ratification pin",Q.current_authority.ratification,pins.native22_ratification);
 same("current source/driver/API",Q.subject,{...A.subject,API:pins.row25_api});
 same("current historical closure",Q.immutable_closure,A.complete_source_closure);
 same("all17 supplier joins",Q.supplier_joins.length,17);add("authority findings empty",Q.findings.length===0);
 const visit=(obj,path)=>path.reduce((x,k)=>x[k],obj);
 for(const q of Q.supplier_joins){const old=visit(I.providers,q.prior_path),now=visit(P,q.current_path);
  same("unchanged whole provider "+q.module,old,now);
  same("current complete scope "+q.module,q.complete_current_scope,now);
  same("current source "+q.module,q.source,now.source);
  same("current object "+q.module,q.object,now.object);
  same("current authority "+q.module,q.current_authority,pins.actual162_providers);
 }
 for(const p of A.current_parent_bindings){const r=visit(P,p.path);same("direct parent module "+p.module,p.module,r.module);same("direct parent source "+p.module,p.source,r.source);same("direct parent object "+p.module,p.object,r.object);}
 add("source not consumed",!C.excluded_source_ids.includes(pins.row25_source.git_blob));
 add("source not qualified",!P.providers.some(p=>p.source.git_blob===pins.row25_source.git_blob));
 const norm=x=>x.replace(/\s+/g," ").trim();
 const types=[
 "∀ (a b : Frame) (k : Nat) (hNonempty : a.motif ≠ []) (hWord : a.word k = (⟨[16,16,0,2,1,17], some 14⟩ : Word)), ¬ Nonempty (MotifEdge a b)",
 "∃ d : Nat → Nat, Canonical (Lychrel196.orbit 196 25) d 13 ∧ foldPrefix 13 (columnSum d 13) = (⟨[16,16,0,2,1,17], some 14⟩ : Word) ∧ V (⟨[16,16,0,2,1,17], some 14⟩ : Word) = Lychrel196.orbit 196 26 ∧ V (⟨[16,16,0,2,1,17], some 14⟩ : Word) = 17602285712176",
 "Nat → Word → Word",
 "∀ {p : Nat} (C : BaseSafeMotifCertificate p) (i : Fin p) (k n : Nat) (hNonempty : (C.frame i).motif ≠ []), futureWord n ((C.frame i).word k) ≠ (⟨[16,16,0,2,1,17], some 14⟩ : Word)"
 ];
 A.public_types.forEach((x,i)=>same("independent complete theorem statement "+i,norm(x.full_public_type),norm(types[i])));
 add("full five-field state retained",src.includes("| 0 => ⟨1,0,1,1,false⟩")&&src.includes("| _ => ⟨1,1,1,8,true⟩"));
 add("original accepting-state uniqueness",src.includes("accepting_state_eq_actual _ _ p ha hp")&&src.includes("accepting_state_eq_actual _ _ rowTrace ha row_trace_accepts"));
 add("nonempty separated cuts",src.includes("List.length_pos_iff.mpr hNonempty")&&src.includes("exact row_trace_no_collision l r hlt heq"));
 add("literal Word equality",src.includes("congrArg Word.pairs hWord")&&src.includes("congrArg Word.center hWord"));
 add("original forward closure",src.includes("rw [(motif_edge_sound (C.edge i) k).2]")&&src.includes("rw [edge_motif_length (C.edge i)]"));
 add("full terminal center",src.includes("exact e.terminal")&&src.includes("rw [hend, ← hcenter]"));
 return {schema:"P196_DISTINCT_TRACE25_ROOT_CHECKS_V1",subject:Q.subject,author_comparisons:author.comparisons,independent_comparisons:root.length,comparisons:author.comparisons+root.length,checks:root,findings:[...author.findings,...root.filter(x=>!x.pass)],compiler_invocations:0,native_invocations:0,scope:"Whole-source, full public-type, original contract, actual162 authority and mathematical-statement review. Native Lean qualification remains pending."};
}
