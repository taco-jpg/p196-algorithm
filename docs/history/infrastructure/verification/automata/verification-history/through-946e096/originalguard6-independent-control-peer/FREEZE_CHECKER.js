(function(P){function sha256Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<total;o+=64){for(let j=0;j<16;j++)w[j]=(byte(o+4*j)<<24)|(byte(o+4*j+1)<<16)|(byte(o+4*j+2)<<8)|byte(o+4*j+3);for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,w=new Int32Array(80),rot=(x,k)=>(x<<k)|(x>>>(32-k));let h0=0x67452301,h1=0xefcdab89|0,h2=0x98badcfe|0,h3=0x10325476,h4=0xc3d2e1f0|0;const byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;for(let o=0;o<total;o+=64){for(let j=0;j<16;j++){const q=o+4*j;w[j]=(byte(q)<<24)|(byte(q+1)<<16)|(byte(q+2)<<8)|byte(q+3);}for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=h0,b=h1,c=h2,d=h3,e=h4;for(let j=0;j<80;j++){const f=j<20?(b&c)|(~b&d):j<40?b^c^d:j<60?(b&c)|(b&d)|(c&d):b^c^d,k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rot(b,30);b=a;a=t;}h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;}return[h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function textPin(raw){const b=unescape(encodeURIComponent(raw));return{git_blob:sha1Binary("blob "+b.length+"\0"+b),bytes:b.length,sha256:sha256Binary(b)};}
function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)!==Array.isArray(b))return false;const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&equal(a[k],b[k]));}

function sha256Text(raw){return sha256Binary(unescape(encodeURIComponent(raw)));}
;return (function guard6FreezePeer(P,H){
 const rows=[],ck=(check,pass)=>rows.push({check,pass:!!pass}),eq=H.equal,iv=JSON.parse(P.inverse.raw),ia=JSON.parse(P.intake.raw),m=JSON.parse(P.manifest.raw),s=JSON.parse(P.selection.raw);
 ck("exact freeze schema",iv.schema==="P196_ROOT_GUARD6_EXACT_FREEZE_INVERSE_V1");
 ck("author freeze records no execution",iv.execution===0&&ia.execution_performed===0);
 for(const k of ["authority","controller","workflow"]){
  const A=P.author[k],B=P.frozen[k],D=iv[k];
  ck(k+" author identity",eq(H.textPin(A.raw),A.pin));ck(k+" frozen identity",eq(H.textPin(B.raw),B.pin));
  ck(k+" declared whole before",D.complete_before===A.raw&&eq(D.before,A.pin));ck(k+" declared whole after",D.complete_after===B.raw&&eq(D.after,B.pin));
  if(k==="authority"){
   const a=JSON.parse(A.raw),b=JSON.parse(B.raw),changed=Object.keys({...a,...b}).filter(n=>!eq(a[n],b[n]));
   ck("only two authority fields",eq(changed.sort(),["execution_authorized","status"]));
   ck("exact declared two authority fields",eq([...D.fields].sort(),changed.sort()));
   ck("correct disabled authority",a.status==="DISABLED_PENDING_ROOT_FREEZE"&&a.execution_authorized===false);
   ck("correct frozen authority",b.status==="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"&&b.execution_authorized===true);
   a.status=b.status;a.execution_authorized=b.execution_authorized;ck("authority whole object forward",eq(a,b));
   b.status="DISABLED_PENDING_ROOT_FREEZE";b.execution_authorized=false;ck("authority whole object reverse",eq(b,JSON.parse(A.raw)));
   for(const key of Object.keys(a).filter(n=>!["execution_authorized","status"].includes(n)))ck("literal authority retained "+key,eq(JSON.parse(A.raw)[key],JSON.parse(B.raw)[key]));
  }else{
   ck(k+" exact replacement count",D.replacements.length===(k==="controller"?2:1));
   let w=A.raw;for(const [i,o]of D.replacements.entries()){ck(k+" unique forward region "+i,w.split(o.remove).length===2);w=w.replace(o.remove,o.insert);}ck(k+" whole forward bytes",w===B.raw);
   for(const [i,o]of [...D.replacements].reverse().entries()){ck(k+" unique reverse region "+i,w.split(o.insert).length===2);w=w.replace(o.insert,o.remove);}ck(k+" whole reverse bytes",w===A.raw);
  }
 }
 const before=P.author.controller.raw,after=P.frozen.controller.raw;
 const block=(raw,n)=>{const lines=raw.split("\n"),st=lines.findIndex(x=>x.startsWith("def "+n+"("));let e=st+1;while(e<lines.length&&(!lines[e]||/^\s|^#/.test(lines[e])))e++;return lines.slice(st,e).join("\n").trimEnd();};
 const names=[...before.matchAll(/^def (\w+)\(/gm)].map(x=>x[1]);
 ck("all27 function names retained",names.length===27&&eq(names,[...after.matchAll(/^def (\w+)\(/gm)].map(x=>x[1])));
 for(const n of names)ck("literal frozen function "+n,block(before,n)===block(after,n));
 const assign=(r,n)=>JSON.parse(r.match(new RegExp("^\\s*"+n+"=(.+)$","m"))[1]);
 ck("controller freeze exactly approved constants",eq(iv.controller.replacements.map(x=>x.remove.split("=")[0]),["PLAN_STATUS","AUTHORITY_PIN"]));
 ck("workflow freeze exactly controller pin",iv.workflow.replacements[0].remove.startsWith("CONTROLLER_PIN="));
 ck("frozen authority equals literal controller pin",eq(assign(after,"AUTHORITY_PIN"),P.frozen.authority.pin));
 ck("frozen manifest literal unchanged",eq(assign(after,"MANIFEST_PIN"),P.manifest.pin));
 ck("frozen workflow equals literal controller pin",eq(assign(P.frozen.workflow.raw,"CONTROLLER_PIN"),P.frozen.controller.pin));
 ck("frozen controller status",assign(after,"PLAN_STATUS")==="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE");
 const a=JSON.parse(P.frozen.authority.raw);
 ck("manifest authority whole selection",eq(a.manifest,P.manifest.pin)&&eq(a.selection,P.selection.pin));
 ck("counts4 sources42 audits60 types unchanged",a.counts.new_guard_sources===4&&a.counts.total_source_ordered_axioms===42&&a.counts.new_public_types===60&&eq(a.counts,m.counts)&&eq(m.counts,s.counts));
 ck("17 copied and1 quarantine object",a.counts.restored_fresh_objects===17&&a.counts.quarantined_original_objects===1);
 ck("27 quarantine types and123 prior retained",a.counts.quarantined_public_types===27&&a.counts.prior_imported_public_types===123);
 ck("same limits",eq(a.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1}));
 ck("no proof replay allowed by freeze",a.quarantined_proof_source_recompilations===0&&a.restored_provider_compiler_invocations===0&&a.prior_imported_type_audit_reexecutions===0);
 ck("Root intake binds exact freeze",eq(ia.freeze_inverse,P.inverse.pin));
 ck("Root intake binds same current scope",eq(ia.selection,P.selection.pin)&&eq(ia.manifest,P.manifest.pin)&&eq(ia.counts,m.counts));
 return {schema:"P196_FRONTIER_GUARD6_ROOT_FREEZE_CHECKS_V1",comparisons:rows.length,rows,failures:rows.filter(x=>!x.pass),source_or_controller_execution:0,claim:"Static exact five-field freeze qualification; no activation, runtime or source outcome asserted."};
})(P,{textPin,equal});})
