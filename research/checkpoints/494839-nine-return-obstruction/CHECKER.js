const H = (() => {
function sha256Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<total;o+=64){for(let j=0;j<16;j++)w[j]=(byte(o+4*j)<<24)|(byte(o+4*j+1)<<16)|(byte(o+4*j+2)<<8)|byte(o+4*j+3);for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,w=new Int32Array(80),rot=(x,k)=>(x<<k)|(x>>>(32-k));let h0=0x67452301,h1=0xefcdab89|0,h2=0x98badcfe|0,h3=0x10325476,h4=0xc3d2e1f0|0;const byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;for(let o=0;o<total;o+=64){for(let j=0;j<16;j++){const q=o+4*j;w[j]=(byte(q)<<24)|(byte(q+1)<<16)|(byte(q+2)<<8)|byte(q+3);}for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=h0,b=h1,c=h2,d=h3,e=h4;for(let j=0;j<80;j++){const f=j<20?(b&c)|(~b&d):j<40?b^c^d:j<60?(b&c)|(b&d)|(c&d):b^c^d,k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rot(b,30);b=a;a=t;}h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;}return[h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function textPin(raw){const b=unescape(encodeURIComponent(raw));return{git_blob:sha1Binary("blob "+b.length+"\0"+b),bytes:b.length,sha256:sha256Binary(b)};}
function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)!==Array.isArray(b))return false;const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&equal(a[k],b[k]));}

function sha256Text(raw){return sha256Binary(unescape(encodeURIComponent(raw)));}

return { textPin, equal };
})();
const run = function run(M,H){
 const checks=[];const ck=(id,p)=>checks.push({id,pass:!!p});const eq=(a,b)=>H.equal(a,b);const p=x=>x?({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}):null;const same=(a,b)=>eq(p(a),p(b));
 ck("whole-source",same(H.textPin(M.source),M.sourcePin));ck("whole-driver",same(H.textPin(M.driver),M.driverPin));
 ck("13-own-declarations",M.rows.length===13);ck("6-private-helpers",M.rows.filter(r=>r.private).length===6);ck("7-public-theorems",M.publicRows.length===7&&M.publicRows.every(r=>!r.private&&r.kind==="theorem"));
 for(const r of M.rows){ck(r.name+".extent",M.source.slice(r.start_utf16,r.end_utf16)===r.whole_declaration);ck(r.name+".header-hash",same(H.textPin(r.header),r.header_identity));ck(r.name+".declaration-hash",same(H.textPin(r.whole_declaration),r.declaration_identity));ck(r.name+".header-contained",r.whole_declaration.startsWith(r.header+" := by"));const full=r.binders?"∀ "+r.binders+",\n  "+r.result_type:r.result_type;ck(r.name+".complete-full-type",full===r.full_type);}
 ck("public-source-audit-order",eq([...M.source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),M.audits));ck("seven-audits",M.audits.length===7);
 ck("all-seven-driver-examples",[...M.driver.matchAll(/^example\b/gm)].length===7);
 for(const r of M.publicRows){ck(r.name+".driver-complete-example",M.driver.includes(r.example));ck(r.name+".driver-qualified-reference",r.example.includes(r.qualified_name));ck(r.name+".public-row-join",eq(M.rows.find(x=>x.name===r.name),r));}
 ck("driver-qualified-audits",eq([...M.driver.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),M.audits.map(x=>M.module+"."+x)));
 ck("driver-noncomputable-section",M.driver.includes("noncomputable section")&&[...M.driver.matchAll(/^end$/gm)].length===1&&M.driver.indexOf("\nend\n")>M.driver.lastIndexOf("\nexample"));
 ck("only-exact-parent-import",eq([...M.source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[M.parentModule]));
 ck("no-private-numeric-call",!M.source.includes("Numeric.width_foldPrefix")&&!M.source.includes("Numeric.full_fold")&&!M.source.includes("Numeric.columns_foldPrefix"));
 const C=M.closure;ck("18-whole-sources",C.nodes.length===18);ck("18-topological-names",eq(C.order,C.nodes.map(x=>x.module)));
 const nm=new Map(C.nodes.map(x=>[x.module,x])),ix=new Map(C.order.map((x,i)=>[x,i]));let edges=[],sdk=new Set();
 for(const n of C.nodes){ck(n.module+".source-identity",same(H.textPin(n.source_text),n.source));const imports=[...n.source_text.matchAll(/^import\s+([^\r\n]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/));ck(n.module+".literal-imports",eq(imports,n.imports));for(const d of imports){if(d.startsWith("P196.")){edges.push([n.module,d]);ck(n.module+"."+d+".topological-dependency",ix.has(d)&&ix.get(d)<ix.get(n.module));}else sdk.add(d);}}
 ck("whole-project-edges",eq(edges.map(x=>JSON.stringify(x)).sort(),C.edges.map(x=>JSON.stringify(x)).sort()));ck("20-project-edges",edges.length===20);ck("one-sdk-import",sdk.size===1&&sdk.has("Std"));
 ck("parent-entire-source-retained",nm.get(M.parentModule)?.source_text===M.parentSource);ck("own-source-in-closure",nm.get(M.module)?.source_text===M.source);
 const ar=[...M.cache.restored_rows,...M.cache.verified_new_guard_objects.map(x=>({module:x.module,...x.fresh}))];
 ck("59-current-qualified-cache-rows",ar.length===59);ck("16-relevant-actual-providers",M.authority.providers.length===16);
 for(const r of M.authority.providers){const matches=ar.filter(x=>x.module===r.module&&same(x.source,r.source));ck(r.module+".unique-current-source",matches.length===1);ck(r.module+".exact-current-object",matches.length===1&&same(matches[0].object,r.object));ck(r.module+".source-closure-join",same(nm.get(r.module)?.source,r.source));}
 ck("provider-total-bytes",M.authority.providers.reduce((s,r)=>s+r.object.bytes,0)===26621024);
 ck("pending-parent-no-admission",!ar.some(r=>r.source?.git_blob===M.parentPin.git_blob));ck("own-no-admission",!ar.some(r=>r.source?.git_blob===M.sourcePin.git_blob));
 ck("pending-parent-source-exact",same(M.authority.pending_parent.source,M.parentPin));ck("pending-parent-closed-peer-binding",M.authority.pending_parent.distinct_peer.git_blob==="dd9251a599a7325df39dd8e0a463930951d6e747");
 ck("19-direct-contracts",M.contracts.length===19);
 for(const r of M.contracts){const n=nm.get(r.module);ck(r.qualified_name+".defining-source",same(n?.source,r.source));ck(r.qualified_name+".full-extent",n?.source_text.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);ck(r.qualified_name+".header-hash",same(H.textPin(r.full_header),r.header_identity));ck(r.qualified_name+".declaration-hash",same(H.textPin(r.full_declaration),r.declaration_identity));ck(r.qualified_name+".public-parent",r.modifier!=="private");}
 ck("four-pending-parent-contracts",M.contracts.filter(x=>x.module===M.parentModule&&x.provider_object===null).length===4);
 ck("same-three-edge-identity",M.source.includes("rw [three_edge_positive] at hpath"));
 ck("same-closed-language-acceptance",M.source.includes("have hten := three_edge_accepted M hc n ha")&&M.source.includes("forwardChain_accepted M hc (tenthWord n)"));
 ck("positive-stock-reserve-result",M.publicRows.find(r=>r.name==="positive_return_reserve").result_type==="n + 2 ≤ m");
 ck("zero-stock-reserve-result",M.publicRows.find(r=>r.name==="zero_return_reserve").result_type==="1 ≤ m");
 ck("literal-width-stock-balance",M.publicRows.find(r=>r.name==="positive_return_width_balance").result_type==="width (seventhWord m) - width (tenthWord n) =\n      2 * (m - (n + 2)) + 1");
 ck("two-added-files",M.inverse.operations.length===2&&M.inverse.operations.every(x=>x.before===null));
 ck("added-source-whole",M.inverse.operations[0].after.utf8===M.source&&same(M.inverse.operations[0].after.identity,M.sourcePin));
 ck("added-driver-whole",M.inverse.operations[1].after.utf8===M.driver&&same(M.inverse.operations[1].after.identity,M.driverPin));
 ck("spelling-history-after-whole",M.spelling.after_text===M.source);
 return {schema:"P196_NINE_RETURN_OBSTRUCTION_STATIC_CHECKS_V1",comparisons:checks.length,open_findings:checks.filter(x=>!x.pass).length,checks,execution:{lean:0,provider:0,certificate:0,driver:0,trajectory:0}};
};
function check(material) { return run(material, H); }
