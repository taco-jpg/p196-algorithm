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






function checkNative61NewMath(I,H){
 const {subjects,graph,repairs,packets,registry,ledger,record,selection,sourcePool,historicalGraphs,diagnostic,diagnosticPeer}=I;
 const checks=[],findings=[],stable=v=>v===undefined?"undefined":v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(stable).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}";
 const C=(name,ok,detail)=>{const r={name,ok:!!ok};if(detail!==undefined)r.detail=detail;checks.push(r);if(!ok)findings.push(r);},E=(n,a,b)=>C(n,stable(a)===stable(b),stable(a)===stable(b)?undefined:{actual:a,expected:b});
 const pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),id=r=>({git_blob:H.gitBlobText(r),bytes:unescape(encodeURIComponent(r)).length,sha256:H.sha256Text(r)});
 const ls=(r,re)=>r.split("\n").filter(x=>re.test(x)).map(x=>x.trim()),im=r=>ls(r,/^import\s+/).flatMap(x=>x.slice(7).trim().split(/\s+/));
 const reg=new Map(registry.map(x=>[x.module,x])),con=new Set(ledger.consumed_source_ids),disps=new Map(record.dispositions.map(x=>[x.module,x])),sel=new Map(selection.subjects.map(x=>[x.module,x])),own=new Map(subjects.map(x=>[x.module,x])),nodes=new Map(graph.nodes.map(x=>[x.module,x])),rep=new Map(repairs.map(x=>[x.module,x])),pool=new Map(sourcePool.map(x=>[x.module,x]));
 E("subjects",subjects.length,19);E("unique_modules",own.size,19);E("unique_sources",new Set(subjects.map(x=>x.source.git_blob)).size,19);E("audits",subjects.reduce((n,x)=>n+x.audits.length,0),196);E("source_bytes",subjects.reduce((n,x)=>n+x.source.bytes,0),320718);
 E("accepted1053",registry.length,1053);E("consumed732",con.size,732);E("canonical732",ledger.count,732);E("canonical_unknown",record.counts.unknown,0);E("canonical_uninvoked",record.counts.uninvoked,50);E("canonical_rejected",record.counts.rejected,7);E("adopted",record.adoption_authorized,true);E("missing",graph.missing,[]);E("cycles",graph.cycles,[]);
 for(const [i,s]of subjects.entries()){
  const p="subject."+i+"."+s.module;E(p+".index",s.index,i);E(p+".identity",id(s.full_source),pin(s.source));E(p+".path",s.relative_source,s.module.replaceAll(".","/")+".lean");E(p+".imports",im(s.full_source),s.imports);E(p+".options",ls(s.full_source,/^set_option\s+/),s.options);E(p+".literal_audits",ls(s.full_source,/^#print axioms\s+/),s.literal_ordered_audits);
  const ns=[...s.full_source.matchAll(/^namespace\s+(\S+)/gm)].at(-1)?.[1];E(p+".qualified_audits",s.literal_ordered_audits.map(x=>{const n=x.replace(/^#print axioms\s+/,"");return n.startsWith("W20ScalarT240.")?n:ns+"."+n;}),s.audits);
  const names=new Set(H.parseLeanText(s.full_source,s.module,s.source).map(x=>x.qualified_name));for(const a of s.audits)C(p+".audit."+a,names.has(a));
  C(p+".not_accepted",!reg.has(s.module));C(p+".not_consumed",!con.has(s.source.git_blob));C(p+".not_original60",!sel.has(s.module));C(p+".source_only",s.status.startsWith("NEW_MATHEMATICAL_"));
  const n=nodes.get(s.module);C(p+".node",!!n);if(n){E(p+".node_source",pin(n.source),pin(s.source));E(p+".node_imports",n.imports,s.imports);}
  if(s.packet==="SixEighth7_OldClaimCounterexample"){E(p+".diagnostic_body",s.full_source,diagnostic.full_source);E(p+".diagnostic_pin",pin(s.source),pin(diagnostic.source));E(p+".std_only",s.imports,["Std"]);C(p+".diagnostic_peer",JSON.stringify(diagnosticPeer).includes("Old nine_middle counterexample"));}
  else{
   const a=packets.find(x=>x.name===s.packet);C(p+".packet",!!a);
   if(a){E(p+".index_pin",pin(s.source_packet),pin(a.index.pin));E(p+".api_pin",pin(s.complete_api),pin(a.index.object.api??a.index.object.complete_api));E(p+".peer_pin",pin(s.independent_peer),pin(a.peer.pin));C(p+".peer_closed",a.peer.object.status.startsWith("CLOSED"));
    const b=(a.peer.object.subjects??a.peer.review?.subjects??[]).find(x=>(!x.module||x.module===s.module)&&(x.source??x).git_blob===s.source.git_blob);C(p+".peer_subject",!!b);if(b)E(p+".peer_source",pin(b.source??b),pin(s.source));
    if(a.index.object.subjects){const b=a.index.object.subjects.find(x=>x.module===s.module);C(p+".author_subject",!!b);if(b)E(p+".author_source",pin(b.source),pin(s.source));}
    else{const b=a.index.object.files.find(x=>x.path.endsWith(s.module.split(".").at(-1)+".lean"));C(p+".author_file",!!b);if(b)E(p+".author_source",pin(b.pin??b),pin(s.source));}
   }
  }
  const b=pool.get(s.module);if(b){E(p+".retained_body",s.full_source,b.full_source);E(p+".retained_pin",pin(s.source),pin(b.source));}
 }
 E("graph_nodes",nodes.size,592);E("graph_order",graph.topological_modules.length,592);E("graph_order_unique",new Set(graph.topological_modules).size,592);
 const pos=new Map(graph.topological_modules.map((m,i)=>[m,i])),sp=new Map(subjects.map((x,i)=>[x.module,i])),edges=[],counts={};
 for(const n of graph.nodes){
  const p="node."+n.module;counts[n.status]=(counts[n.status]||0)+1;C(p+".ordered",pos.has(n.module));
  if(own.has(n.module)){E(p+".source",pin(n.source),pin(own.get(n.module).source));E(p+".imports",n.imports,own.get(n.module).imports);}
  else if(n.status==="ACCEPTED1053_RESTORE_ONLY"){const r=reg.get(n.module);C(p+".accepted",!!r);if(r){E(p+".source",pin(n.source),pin(r.source));E(p+".imports",n.imports,r.imports);E(p+".object",n.authority.object,r.object);E(p+".destination",n.authority.destination,r.destination);}}
  else if(n.status==="MEASURED_ORIGINAL60_REPAIR_UNINVOKED"){const r=rep.get(n.module),d=disps.get(n.module);C(p+".repair",!!r);if(r){E(p+".source",pin(n.source),pin(r.source));E(p+".imports",n.imports,r.imports);E(p+".original",pin(r.original_source),pin(d.source));E(p+".rejected",d.classification,"CONSUMED_COMPLETE_REJECTED");C(p+".old_consumed",con.has(r.original_source.git_blob));C(p+".fresh",!con.has(r.source.git_blob));}}
  else if(n.status==="ORIGINAL60_EXPLICIT_UNINVOKED_ELIGIBLE"){const d=disps.get(n.module),s=sel.get(n.module);C(p+".disposition",!!d);E(p+".classification",d.classification,"EXPLICIT_UNINVOKED");E(p+".selection_source",pin(n.source),pin(s.source));E(p+".disposition_source",pin(n.source),pin(d.source));E(p+".imports",n.imports,s.imports);C(p+".unconsumed",!con.has(n.source.git_blob));E(p+".full_disposition",n.authority.disposition,d);}
  else C(p+".known_status",false,n.status);
  for(const to of n.imports){const kind=to.startsWith("P196.")?"project":"sdk";edges.push({from:n.module,to,kind});if(kind==="project"){C(p+".supplier."+to,nodes.has(to));C(p+".order."+to,pos.get(to)<pos.get(n.module));if(own.has(n.module)&&own.has(to))C(p+".subject_order."+to,sp.get(to)<sp.get(n.module));}}
 }
 const se=xs=>xs.map(x=>x.from+"|"+x.to+"|"+x.kind).sort();E("edges_exact",se(graph.edges),se(edges));E("edge_count",graph.edges.length,1262);E("project_edges",graph.edges.filter(x=>x.kind==="project").length,1230);E("sdk_edges",graph.edges.filter(x=>x.kind==="sdk").length,32);
 E("node_counts",counts,{ACCEPTED1053_RESTORE_ONLY:535,MEASURED_ORIGINAL60_REPAIR_UNINVOKED:3,ORIGINAL60_EXPLICIT_UNINVOKED_ELIGIBLE:35,NEW_MATHEMATICAL_SOURCE_UNINVOKED:18,NEW_MATHEMATICAL_DIAGNOSTIC_UNINVOKED:1});
 const seen=new Set();function visit(m){if(seen.has(m))return;seen.add(m);for(const to of nodes.get(m).imports)if(to.startsWith("P196."))visit(to);}for(const s of subjects)visit(s.module);E("all_reachable",seen.size,nodes.size);
 E("repair_indices",repairs.map(x=>x.original60_index),[2,11,18,21,38,45,49]);
 for(const r of repairs){const p="repair."+r.original60_index,d=disps.get(r.module),s=sel.get(r.module);E(p+".identity",id(r.full_source),pin(r.source));E(p+".original",pin(r.original_source),pin(d.source));E(p+".imports",r.imports,s.imports);E(p+".body_imports",im(r.full_source),r.imports);E(p+".rejected",d.classification,"CONSUMED_COMPLETE_REJECTED");C(p+".old_consumed",con.has(r.original_source.git_blob));C(p+".new_unconsumed",!con.has(r.source.git_blob));C(p+".not_accepted",!reg.has(r.module));C(p+".peer_pin",/^[0-9a-f]{40}$/.test(r.independent_peer.git_blob));}
 const changes=[];for(const [i,g]of historicalGraphs.entries())for(const old of g.nodes){const n=nodes.get(old.module);if(!n)continue;if(old.source.git_blob!==n.source.git_blob){const r=rep.get(old.module);C("history."+i+"."+old.module+".reviewed_repair",!!r&&old.source.git_blob===r.original_source.git_blob&&n.source.git_blob===r.source.git_blob);changes.push({module:old.module,historical:old.source,current:n.source,authority:r?{inverse:r.inverse,peer:r.independent_peer}:null});}else E("history."+i+"."+old.module+".exact",pin(old.source),pin(n.source));}
 return{schema:"P196_NATIVE61_NEW_MATH_DEPENDENCY_TEXT_CHECKS_V1",counts:{checks:checks.length,findings:findings.length,new_sources:19,audits:196,source_bytes:320718,recursive_modules:592,accepted_external:535,external_original60_uninvoked:35,external_fresh_repairs:3},checks,findings,historical_source_replacements:changes,execution:"TEXT_HASH_IMPORT_AND_DISPOSITION_CHECKS_ONLY; NO SOURCE_OR_CERTIFICATE_EXECUTION"};
}

// This validator reads immutable source and metadata text only.
// It does not execute Lean, mathematical certificates, classifiers, providers, or controllers.
