const H = (() => {
function sha256Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<total;o+=64){for(let j=0;j<16;j++)w[j]=(byte(o+4*j)<<24)|(byte(o+4*j+1)<<16)|(byte(o+4*j+2)<<8)|byte(o+4*j+3);for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,w=new Int32Array(80),rot=(x,k)=>(x<<k)|(x>>>(32-k));let h0=0x67452301,h1=0xefcdab89|0,h2=0x98badcfe|0,h3=0x10325476,h4=0xc3d2e1f0|0;const byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;for(let o=0;o<total;o+=64){for(let j=0;j<16;j++){const q=o+4*j;w[j]=(byte(q)<<24)|(byte(q+1)<<16)|(byte(q+2)<<8)|byte(q+3);}for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=h0,b=h1,c=h2,d=h3,e=h4;for(let j=0;j<80;j++){const f=j<20?(b&c)|(~b&d):j<40?b^c^d:j<60?(b&c)|(b&d)|(c&d):b^c^d,k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rot(b,30);b=a;a=t;}h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;}return[h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function textPin(raw){const b=unescape(encodeURIComponent(raw));return{git_blob:sha1Binary("blob "+b.length+"\0"+b),bytes:b.length,sha256:sha256Binary(b)};}
function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)!==Array.isArray(b))return false;const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&equal(a[k],b[k]));}

function sha256Text(raw){return sha256Binary(unescape(encodeURIComponent(raw)));}

return { textPin, equal };
})();
const run = function run(M,H){
  const checks=[];const ck=(id,p)=>checks.push({id,pass:!!p});
  const eq=(a,b)=>H.equal(a,b);
  const pin=p=>p?{git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}:null;
  const same=(a,b)=>eq(pin(a),pin(b));
  const A=M.api,C=M.closure,O=M.beforeApi,S=M.current,OLD=M.before,D=M.inverse;
  const sourceAudit=[...S.matchAll(/^#print axioms (.+)$/gm)].map(m=>A.subject.module+"."+m[1]);
  ck("current-source-identity",same(H.textPin(S),A.subject.source));
  ck("old-source-identity",same(H.textPin(OLD),O.subject.source));
  ck("api-current-source-whole",A.subject.source_text===S);
  ck("inverse-before-whole",D.before_full_source===OLD);ck("inverse-after-whole",D.after_full_source===S);
  ck("one-measured-edit",D.edits.length===1);
  let s=OLD;for(const e of D.edits){ck("unique-forward-region",s.split(e.before).length===2);s=s.replace(e.before,e.after);}ck("whole-forward-inverse",s===S);
  s=S;for(const e of [...D.edits].reverse()){ck("unique-backward-region",s.split(e.after).length===2);s=s.replace(e.after,e.before);}ck("whole-backward-inverse",s===OLD);
  for(const regex of [/^import .+$/gm,/^open .+$/gm,/^set_option .+$/gm,/^#print axioms .+$/gm,/^(?:namespace|end) .+$/gm])ck("retained-"+regex.source,eq([...S.matchAll(regex)].map(m=>m[0]),[...OLD.matchAll(regex)].map(m=>m[0])));
  ck("named-declaration-count",A.own_declarations.length===12&&O.own_declarations.length===12);
  ck("public-count",A.public_types.length===11&&A.counts.public_types===11);
  for(const r of A.own_declarations){
    const old=O.own_declarations.find(x=>x.qualified_name===r.qualified_name);
    ck(r.name+".header-retained",old?.full_header===r.full_header);
    ck(r.name+".full-type-retained",old?.full_type===r.full_type);
    ck(r.name+".kind-visibility-retained",old?.kind===r.kind&&old?.visibility===r.visibility);
    ck(r.name+".source-pin",same(r.source,A.subject.source));
    ck(r.name+".source-extent",S.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
    ck(r.name+".header-hash",same(H.textPin(r.full_header),r.header_identity));
    ck(r.name+".declaration-hash",same(H.textPin(r.full_declaration),r.declaration_identity));
    if(r.name!=="nine_loop")ck(r.name+".whole-retained",old?.full_declaration===r.full_declaration);
  }
  ck("source-audit-order",eq(sourceAudit,A.ordered_audits)&&A.ordered_audits.length===8);
  ck("old-audit-order",eq(O.ordered_audits,A.ordered_audits));
  ck("driver-whole-identity",same(H.textPin(M.driver),A.imported_type_driver.source));
  ck("driver-whole-embedded",M.driver===A.imported_type_driver.source_text);
  ck("driver-whole-retained",M.driver===O.imported_type_driver.source_text&&same(A.imported_type_driver.source,O.imported_type_driver.source));
  ck("driver-example-count",[...M.driver.matchAll(/^example\b/gm)].length===11);
  ck("driver-audit-order",eq([...M.driver.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),A.ordered_audits));
  for(const r of A.public_types){
    ck("public."+r.name+".own-exact",eq(r,A.own_declarations.find(x=>x.qualified_name===r.qualified_name)));
    const fullType=r.binders?("∀ "+r.binders+",\n  "+r.return_type):r.return_type;
    ck("public."+r.name+".complete-type",fullType===r.full_type);
    ck("public."+r.name+".driver-example",M.driver.includes("example : "+r.full_type+" :=\n  "+r.qualified_name));
  }
  const cm=new Map(C.modules.map(r=>[r.module,r]));
  const available=[...M.cache.restored_rows,...M.cache.verified_new_guard_objects.map(r=>({module:r.module,...r.fresh}))];
  ck("whole-closure-counts",C.modules.length===17&&C.counts.actual_providers===16&&C.counts.pending_parents===0);
  ck("exact-cache-size",available.length===59&&M.adoption.counts.total_providers===59);
  let edges=[];
  for(const r of C.modules){
    ck("closure."+r.module+".source-hash",same(H.textPin(r.source_text),r.source));
    const imports=[...r.source_text.matchAll(/^import\s+([^\r\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
    ck("closure."+r.module+".imports",eq(imports,r.imports));
    for(const imp of imports){edges.push({from:r.module,to:imp,kind:imp.startsWith("P196.")?"project":"sdk"});if(imp.startsWith("P196."))ck("closure.edge."+r.module+"."+imp,cm.has(imp));}
    if(r.module===A.subject.module){ck("closure.own-source",same(r.source,A.subject.source));ck("closure.own-unadmitted",!r.object&&r.current_status==="OWN_MEASURED_REPAIR_PENDING_NATIVE");}
    else {const rows=available.filter(p=>p.module===r.module&&same(p.source,r.source));ck("closure."+r.module+".unique-qualified-source",rows.length===1);ck("closure."+r.module+".exact-object",rows.length===1&&same(rows[0].object,r.object));}
  }
  const canonicalEdges=es=>es.map(e=>JSON.stringify(e)).sort();
  ck("whole-edge-set",eq(canonicalEdges(edges),canonicalEdges(C.edges)));
  ck("whole-project-sdk-count",edges.filter(e=>e.kind==="project").length===19&&edges.filter(e=>e.kind==="sdk").length===1);
  ck("direct-contract-count",A.direct_defining_contracts.length===26);
  for(const r of A.direct_defining_contracts){const n=cm.get(r.module);ck("contract."+r.qualified_name+".source-pin",same(r.source,n?.source));ck("contract."+r.qualified_name+".full-extent",n?.source_text.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);ck("contract."+r.qualified_name+".header-hash",same(H.textPin(r.full_header),r.header_identity));ck("contract."+r.qualified_name+".whole-hash",same(H.textPin(r.full_declaration),r.declaration_identity));ck("contract."+r.qualified_name+".provider-object",same(r.provider_object,n?.object));}
  ck("no-pending-parent",A.current_pending_parent===null);
  const P=A.current_qualified_parent,ad=M.adoption.accepted.find(r=>r.module===P.module);
  ck("parent-adopted-source",same(ad?.source,P.source));ck("parent-adopted-object",same(ad?.object,P.object));
  ck("parent-original-qualified-source",same(M.parentQualified.source,P.source));
  ck("parent-qualified-status",M.parentQualified.status==="PASS"&&M.parentQualified.usable_fresh_object===true);
  ck("parent-original-source-pass",M.parentQualified.original.status==="PASS"&&M.parentQualified.original.exit_code===0&&M.parentQualified.original.original_invocations===1);
  ck("parent-original-candidate-object",same(M.parentQualified.original.candidate_object,P.object));
  ck("parent-actual-type-receipt",eq(M.parentQualified.imported_type_audit,M.parentType));
  ck("parent-type-pass",M.parentType.status==="PASS"&&M.parentType.exit_code===0&&M.parentType.public_type_count===6&&M.parentType.printed_axioms.length===4);
  ck("parent-type-zero-replay",M.parentType.original_subject_proof_recompilations===0&&M.parentType.accepted_provider_source_invocations===0);
  ck("original-failure-source",same(M.originalReceipt.source,O.subject.source));
  ck("original-failure-status",M.originalReceipt.status==="REJECTED"&&M.originalReceipt.exit_code===1&&M.originalReceipt.original_invocations===1);
  ck("original-qualified-rejected",M.originalQualified.status==="REJECTED"&&M.originalQualified.usable_fresh_object===false&&eq(M.originalQualified.original,M.originalReceipt));
  ck("original-stdout-size-hash",M.originalReceipt.stdout.bytes===H.textPin(M.stdout).bytes&&M.originalReceipt.stdout.sha256===H.textPin(M.stdout).sha256);
  ck("original-measured-goal",M.stdout.includes("⊢ (9 * ↑(1 - high)).toNat = 9 * (1 - high)"));
  ck("original-no-provider-execution",M.originalReceipt.dependency_cache_compiler_invocations===0);
  ck("fresh-not-original-rejected",A.subject.source.git_blob!==O.subject.source.git_blob);
  ck("current-not-accepted",!available.some(r=>r.source?.git_blob===A.subject.source.git_blob));
  for(const [k,expected]of [["source",A.subject.source],["api",M.refs.api],["closure",M.refs.closure],["whole_inverse",M.refs.inverse],["driver",A.imported_type_driver.source]])ck("index."+k,same(M.index[k],expected));
  ck("map-size",M.map.entries.length===11);ck("map-no-activation",M.map.includes_activation===false);
  ck("map-unique-paths",new Set(M.map.entries.map(e=>e.path)).size===11);
  for(const e of M.map.entries){const w=M.readbacks[e.sha];ck("delivery."+e.path,!!w&&w.pin.git_blob===e.sha&&w.pin.bytes===e.bytes&&w.pin.sha256===e.sha256&&same(H.textPin(w.raw),w.pin));}
  return {schema:"P196_ORIGINAL_NINE_GUARD17_INDEPENDENT_CHECKS_V1",scope:"Exact measured source/inverse/API/driver/current-qualified-closure; no code or source execution",comparisons:checks.length,open_findings:checks.filter(x=>!x.pass).length,checks};
};
