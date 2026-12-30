const sha256Text = function sha256Text(t){const s=unescape(encodeURIComponent(t)),a=Array.from(s,c=>c.charCodeAt(0)),n=a.length;a.push(128);while(a.length%64!==56)a.push(0);const L=n*8;for(let i=7;i>=0;i--)a.push(i>=4?Math.floor(L/2**(8*i))&255:(L>>>(8*i))&255);const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<a.length;o+=64){for(let j=0;j<16;j++)w[j]=(a[o+4*j]<<24)|(a[o+4*j+1]<<16)|(a[o+4*j+2]<<8)|a[o+4*j+3];for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");};
const sha1Text = function sha1Text(t){
 const s=unescape(encodeURIComponent(t)),a=Array.from(s,c=>c.charCodeAt(0)),n=a.length;
 a.push(128);while(a.length%64!==56)a.push(0);
 const bits=n*8;for(let i=7;i>=0;i--)a.push(Math.floor(bits/2**(8*i))&255);
 let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
 const rol=(x,n)=>(x<<n)|(x>>>(32-n));
 for(let off=0;off<a.length;off+=64){
  const w=new Array(80);for(let i=0;i<16;i++)w[i]=(a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3];
  for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
  let A=h0,B=h1,C=h2,D=h3,E=h4;
  for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const v=(rol(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rol(B,30);B=A;A=v;}
  h0=(h0+A)|0;h1=(h1+B)|0;h2=(h2+C)|0;h3=(h3+D)|0;h4=(h4+E)|0;
 }
 return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
};
const gitBlobText = raw=>sha1Text("blob "+unescape(encodeURIComponent(raw)).length+"\0"+raw);
const parseLeanText = function parseLeanText(raw,module,pin){
 const sha=sha256Text,git=gitBlobText;
 const starts=[...raw.matchAll(/^(?:(?:private|protected|noncomputable)\s+)*(?:def|abbrev|theorem|lemma|structure|instance)\s+[^\s(:]+/gm)];
 return starts.map((m,i)=>{
  const start=m.index,upper=i+1<starts.length?starts[i+1].index:raw.length;
  let block=raw.slice(start,upper);
  const stop=block.search(/^(?:#print\b|end\b|namespace\b|elab\b)/m);if(stop>=0)block=block.slice(0,stop);
  const full=block.trimEnd()+"\n";
  const head=full.match(/^(?:(private|protected|noncomputable)\s+)*(def|abbrev|theorem|lemma|structure|instance)\s+([^\s(:]+)/);
  const kind=head[2],name=head[3];
  const before=raw.slice(0,start),ns=[...before.matchAll(/^namespace\s+(\S+)/gm)].map(x=>x[1]).at(-1)||"";
  const type=kind==="structure"?full.trimEnd():full.slice(0,full.indexOf(":=")>=0?full.indexOf(":="):full.length).trimEnd();
  const identity={git_blob:git(full),bytes:unescape(encodeURIComponent(full)).length,sha256:sha(full),kind:"VIRTUAL_CONTENT_ID_FULL_BODY_EMBEDDED"};
  return {module,name,qualified_name:ns?ns+"."+name:name,kind,visibility:/^private\s/.test(full)?"private":"public",full_type:type,full_declaration:full,source:pin,declaration_identity:identity,source_start_utf16:start};
 });
};



function verifyNative59(input) {
const checks=[];const add=(id,ok,detail=null)=>checks.push({id,ok:!!ok,detail});
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const utf8=s=>unescape(encodeURIComponent(s)).length;
const pin=s=>({git_blob:sha1Text("blob "+utf8(s)+"\0"+s),bytes:utf8(s),sha256:sha256Text(s)});
function doc(k){const d=input.documents[k];add("document:"+k,same(pin(d.raw),d.pin));return JSON.parse(d.raw);}
const reg=doc("registry"),ledger=doc("ledger"),record=doc("record"),oldInv=doc("parent_inventory"),oldBundle=doc("parent_bundle"),bundle=doc("candidate_bundle");
const accepted=new Map(reg.map(x=>[x.module,x])),consumed=new Set(ledger.consumed_source_ids);
const oldSources=new Map(oldBundle.sources.map(x=>[x.module,x])),oldMeta=new Map(oldInv.subjects.map(x=>[x.module,x]));
add("baseline:1022",reg.length===1022&&accepted.size===1022);
add("baseline:683",ledger.count===683&&ledger.consumed_source_ids.length===683&&consumed.size===683);
add("original:73",record.dispositions.length===73&&oldBundle.sources.length===73&&oldInv.subjects.length===73);
add("original:16pass",record.dispositions.filter(x=>x.raw_status==="PASS").length===16);
add("original:10rejected",record.dispositions.filter(x=>x.raw_status==="REJECTED").length===10);
add("original:47uninvoked",record.dispositions.filter(x=>x.classification==="EXPLICIT_UNINVOKED").length===47);
for(const d of record.dispositions){
 const b=oldSources.get(d.module),m=oldMeta.get(d.module);
 add("old:binding:"+d.index,!!b&&!!m&&same(b.source,d.source)&&same(m.source,d.source));
 if(!b)continue;add("old:body:"+d.index,same(pin(b.full_source),d.source));
 if(d.classification==="CONSUMED_COMPLETE"){add("old:consumed:"+d.index,consumed.has(d.source.git_blob));add("old:receipt:"+d.index,!!d.receipt?.git_blob&&same(d.receipt,d.files["RECEIPT.json"]));}
 else add("old:unconsumed:"+d.index,!consumed.has(d.source.git_blob));
 if(d.raw_status==="PASS")add("old:accepted:"+d.index,accepted.get(d.module)?.source.git_blob===d.source.git_blob);
}
const sources=bundle.sources,current=new Map(sources.map(x=>[x.module,x])),counts={};
add("candidate:74",sources.length===74&&current.size===74&&new Set(sources.map(x=>x.source.git_blob)).size===74);
let audits=0,bytes=0;
for(const s of sources){
 counts[s.partition]=(counts[s.partition]||0)+1;audits+=s.audits.length;bytes+=s.source.bytes;
 add("source:identity:"+s.index,same(pin(s.full_source),s.source));
 add("source:unconsumed:"+s.index,!consumed.has(s.source.git_blob));
 add("source:not_accepted:"+s.index,!accepted.has(s.module));
 add("source:path:"+s.index,s.relative_source===s.module.replaceAll(".","/")+".lean");
 const imports=[...s.full_source.matchAll(/^import[ \t]+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 add("source:imports:"+s.index,same(imports,s.imports));
 const literal=[...s.full_source.matchAll(/^#print[ \t]+axioms[ \t]+(.+)$/gm)].map(m=>m[0]);
 add("source:literal_audits:"+s.index,same(literal,s.literal_ordered_audits));
 const decls=parseLeanText(s.full_source,s.module);
 const qualified=literal.map(line=>{const n=line.replace(/^#print\s+axioms\s+/,"").trim();const found=decls.filter(d=>d.name===n||d.qualified_name===n||d.qualified_name.endsWith("."+n));add("audit:binding:"+s.index+":"+n,found.length===1);return found[0]?.qualified_name||null;});
 add("source:qualified_audits:"+s.index,same(qualified,s.audits));
 if(s.original58_index!==null){
  const d=record.dispositions[s.original58_index];add("source:original:"+s.index,d?.module===s.module&&same(d.source,s.original_source));add("source:old_audits:"+s.index,same(oldMeta.get(s.module)?.audits,s.audits));
  if(s.partition==="UNCHANGED_ORIGINAL58_UNINVOKED")add("source:unchanged:"+s.index,d.classification==="EXPLICIT_UNINVOKED"&&s.source.git_blob===d.source.git_blob&&s.full_source===oldSources.get(s.module).full_source);
  else {const r=input.replacements.find(x=>x.original58_index===s.original58_index);add("source:replacement:"+s.index,!!r&&same(r.current_source,s.source)&&same(r.original_source,d.source)&&s.source.git_blob!==d.source.git_blob);add("source:replacement_peer:"+s.index,typeof r?.independent_peer==="string"&&r.independent_peer.length===40&&typeof r.inverse==="string"&&r.inverse.length===40);add("source:replacement_old_disposition:"+s.index,s.original58_index===68?d.classification==="EXPLICIT_UNINVOKED":d.raw_status==="REJECTED");}
 }
}

add("candidate:partitions",same(counts,{MEASURED_ORIGINAL58_REPAIR:10,UNCHANGED_ORIGINAL58_UNINVOKED:46,REVISED_ORIGINAL58_UNINVOKED:1,NEW_OUTSIDE_ORIGINAL58:16,NEW_REJECTED0409_COUNTEREXAMPLE:1}),counts);
add("candidate:audits",audits===414,audits);add("candidate:source_bytes",bytes===852974,bytes);
add("candidate:exact16",same(sources.filter(s=>s.partition==="NEW_OUTSIDE_ORIGINAL58").map(s=>s.source.git_blob).sort(),input.expected_new_source_ids.slice().sort()));
const ids=new Set(sources.map(s=>s.source.git_blob));
add("candidate:negative",ids.has("34b5b46e37cc5c05cbb1835c82b236b2a259afd9"));
for(const [old,now]of [["d907a9ccd2c0f7d670f33b33251198137988edb5","00cb7c7dcae183a68c406d42f5e50b150fec8504"],["0409b0c9ec81d5354785f993bee2b12bd199d83b","c073d8875fa37010b55ed7aa8f156f0184d28ed9"],["64ada411c5af5bc1155c6ba2ccf9516e3bf6030b","1552dc8b2eb1aa0d67b716acbaee63061100681e"]])add("candidate:exact_successor:"+old,!ids.has(old)&&ids.has(now));
const state=new Map(),order=[],edges=[],sdk=new Set(),missing=[],cycles=[];
function visit(m,path){if(!m.startsWith("P196.")){sdk.add(m);return;}if(state.get(m)===2)return;if(state.get(m)===1){cycles.push([...path,m]);return;}const s=current.get(m)||accepted.get(m);if(!s){missing.push({module:m,path});return;}state.set(m,1);for(const d of s.imports){edges.push({module:m,imports:d});visit(d,[...path,m]);}state.set(m,2);order.push(m);}
for(const s of sources)visit(s.module,[]);
const selected=order.filter(m=>current.has(m)),external=order.filter(m=>!current.has(m));
const actualOrder=sources.map(s=>s.module),position=new Map(actualOrder.map((m,i)=>[m,i]));
add("graph:missing",missing.length===0,missing);add("graph:cycles",cycles.length===0,cycles);
add("graph:counts",order.length===682&&external.length===608&&edges.length===1464,{all:order.length,external:external.length,edges:edges.length});
add("graph:sdk",same([...sdk].sort(),["Lean","Std"]));add("graph:order",same(selected,actualOrder));
for(const e of edges){add("graph:binding:"+e.module+"->"+e.imports,!e.imports.startsWith("P196.")||current.has(e.imports)||accepted.has(e.imports));if(current.has(e.module)&&current.has(e.imports))add("graph:prior_candidate:"+e.module+"->"+e.imports,position.get(e.imports)<position.get(e.module));}
for(const m of external){const a=accepted.get(m);add("provider:canonical:"+m,!!a.source?.git_blob&&a.source.git_blob.length===40&&!!a.object?.sha256&&a.object.sha256.length===64&&!!a.destination&&!!a.provider);}
const supplier=sources.find(s=>s.source.git_blob==="143afe145f16b6d909d9207346e556ab142c9128"),revised=sources.find(s=>s.original58_index===68);
add("correction:143afe_before68",supplier.index<revised.index&&revised.imports.includes(supplier.module));
add("correction:four_headers",same(input.mathematical_correction.four_explicitly_changed_pure_headers,["finite_eighth","eighth_values","finite_width_eight","source_width_eight_impossible"]));
const failures=checks.filter(x=>!x.ok);
return {schema:"P196_NATIVE59_STATIC_SOURCE_ASSEMBLY_CHECK_RESULT_V1",scope:"Text, hashes, recorded source dispositions, canonical accepted provider metadata and import ordering only; no Lean, finite classifier, provider, controller, native or ref actions.",checks:checks.length,failed:failures.length,failures,counts:{subjects:74,audits,source_bytes:bytes,accepted_external:external.length,closure:order.length,edges:edges.length},comparisons:checks};
}

