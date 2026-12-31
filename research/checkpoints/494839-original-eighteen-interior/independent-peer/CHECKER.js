// Independent static source/API/type/custody comparisons; no Lean or provider execution.
function sha256Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<total;o+=64){for(let j=0;j<16;j++)w[j]=(byte(o+4*j)<<24)|(byte(o+4*j+1)<<16)|(byte(o+4*j+2)<<8)|byte(o+4*j+3);for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,w=new Int32Array(80),rot=(x,k)=>(x<<k)|(x>>>(32-k));let h0=0x67452301,h1=0xefcdab89|0,h2=0x98badcfe|0,h3=0x10325476,h4=0xc3d2e1f0|0;const byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;for(let o=0;o<total;o+=64){for(let j=0;j<16;j++){const q=o+4*j;w[j]=(byte(q)<<24)|(byte(q+1)<<16)|(byte(q+2)<<8)|byte(q+3);}for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=h0,b=h1,c=h2,d=h3,e=h4;for(let j=0;j<80;j++){const f=j<20?(b&c)|(~b&d):j<40?b^c^d:j<60?(b&c)|(b&d)|(c&d):b^c^d,k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rot(b,30);b=a;a=t;}h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;}return[h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function textPin(raw){const b=unescape(encodeURIComponent(raw));return{git_blob:sha1Binary("blob "+b.length+"\0"+b),bytes:b.length,sha256:sha256Binary(b)};}
function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)!==Array.isArray(b))return false;const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&equal(a[k],b[k]));}

function sha256Text(raw){return sha256Binary(unescape(encodeURIComponent(raw)));}

function checkOriginalEighteenInterior(I) {
const H={textPin,equal};

const out=[],c=(name,pass)=>out.push({name,pass:!!pass}),eq=H.equal,pin=H.textPin,phys=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}),T=p=>I.raw[p.git_blob],J=p=>JSON.parse(T(p)),norm=s=>s.replace(/\s+/g," ").trim();
const a=J(I.pins.api),src=T(I.pins.source),driver=T(I.pins.driver),cone=J(I.pins.closure),u=J(I.pins.authority),contracts=J(I.pins.contracts),ki=J(I.pins.current_cache),adoption=J(I.pins.current_adoption),reviewedGraph=J(I.pins.reviewed_graph),addition=J(I.pins.addition_inverse),draft=J(I.pins.draft_inverse),map=J(I.pins.map),index=J(I.pins.author_index),handoff=J(I.pins.author_handoff),driverPeer=J(I.pins.driver_peer_review);
for(const[k,q]of Object.entries(I.pins))c("exact full input "+k,eq(pin(T(q)),phys(q)));
const ownModule="P196.OriginalArithmeticGuard.OriginalEighteenInterior",expectedNames=["two_eighteen_state","actual_two_eighteen","ready_two_eighteen","inputWindow","outputWindow","actual_stock_insertion"];
c("exact current source bytes",a.subject.module===ownModule&&eq(a.subject.source,I.pins.source)&&a.subject.source_text===src);
c("six complete public declarations",eq(a.own_declarations.map(d=>d.name),expectedNames)&&a.own_declarations.length===6);
c("exact sole accepted supplier import",eq(a.subject.imports,["P196.OriginalArithmeticGuard.GrowingCollarEighteenTransfer"])&&eq(Array.from(src.matchAll(/^import\s+(\S+)\s*$/gm),x=>x[1]),a.subject.imports));
c("original conservative options",eq(Array.from(src.matchAll(/^set_option .+$/gm),x=>x[0]),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"]));
c("own source has no proof bypass",!/^\s*(?:axiom|#eval)\b|\b(?:sorry|admit|native_decide|unsafe)\b/m.test(src));
c("exact six source declarations",eq(Array.from(src.matchAll(/^(theorem|def)\s+(\w+)/gm),x=>x[2]),expectedNames));
for(const d of a.own_declarations){
 c("own exact module/source "+d.name,d.module===ownModule&&eq(d.source,I.pins.source)&&d.visibility==="public"&&d.qualified_name===ownModule+"."+d.name);
 c("own exact complete extent "+d.name,src.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
 c("own complete declaration hash "+d.name,eq(pin(d.full_declaration),d.declaration_identity));
 c("own complete header hash "+d.name,eq(pin(d.full_header),d.header_identity));
 c("own complete header/body join "+d.name,d.full_declaration.startsWith(d.full_header+" :="));
 const expectedType="∀ "+d.binders+",\n  "+d.return_type;
 c("own complete Pi type "+d.name,d.full_type===expectedType);
 const pt=a.public_types.find(x=>x.qualified_name===d.qualified_name);
 c("public API whole type "+d.name,pt&&pt.full_header===d.full_header&&pt.full_type===d.full_type);
}
const expectedAudits=expectedNames.filter(x=>!["inputWindow","outputWindow"].includes(x)).map(x=>ownModule+"."+x);
c("four exact source audit commands",eq(Array.from(src.matchAll(/^#print axioms\s+(.+)$/gm),x=>ownModule+"."+x[1]),expectedAudits)&&eq(a.ordered_audits,expectedAudits));
c("exact imported driver bytes and counts",eq(a.imported_type_driver.source,I.pins.driver)&&a.imported_type_driver.source_text===driver&&a.imported_type_driver.public_types===6&&a.imported_type_driver.ordered_audits===4);
c("delegated driver exact input identities",eq(driverPeer.source,I.pins.source)&&eq(driverPeer.api,I.pins.api)&&eq(driverPeer.driver,I.pins.driver));
c("delegated complete driver closed58",driverPeer.status==="BOUNDED_DRIVER_JOIN_CLOSED_UNCHANGED_NATIVE_PENDING"&&driverPeer.comparisons===58&&driverPeer.open_findings.length===0);
c("delegated driver no evaluation",driverPeer.source_execution===0&&driverPeer.driver_execution===0&&driverPeer.provider_execution===0&&driverPeer.original_endpoint_requests===0);
c("whole direct-contract catalogue exact",eq(contracts,a.direct_defining_contracts)&&contracts.length===29);
const byModule=Object.fromEntries(cone.modules.map(x=>[x.module,x])),byAuthority=Object.fromEntries(u.rows.map(x=>[x.module,x])),byGraph=Object.fromEntries(reviewedGraph.providers.map(x=>[x.module,x]));
c("16 whole modules with one own",cone.modules.length===16&&Object.keys(byModule).length===16&&u.rows.length===15);
for(const d of cone.modules){
 c("closure exact whole source "+d.module,eq(pin(d.source_text),phys(d.source)));
 c("closure literal imports "+d.module,eq(Array.from(d.source_text.matchAll(/^import\s+(\S+)\s*$/gm),x=>x[1]),d.imports));
 if(d.module===ownModule){c("own closure stays uncompiled",eq(d.source,I.pins.source)&&d.source_text===src&&d.current_status==="SOURCE_ONLY_UNCOMPILED"&&d.object===null);continue;}
 const r=byAuthority[d.module],g=byGraph[d.module];
 c("provider exact source/object closure "+d.module,r&&eq(d.source,r.source)&&eq(d.object,r.object));
 c("provider exact reviewed current pool "+d.module,g&&eq(phys(g.source),phys(r.source))&&eq(phys(g.object),phys(r.object)));
 const priorRow=ki.restored_rows.find(x=>x.module===d.module),newRow=adoption.accepted.find(x=>x.module===d.module);
 c("provider complete actual authority row "+d.module,eq(r,priorRow||newRow));
 c("provider not selected/current own "+d.module,!reviewedGraph.selected.some(x=>x.module===d.module));
}
const reconstructedEdges=cone.modules.flatMap(x=>x.imports.map(to=>({from:x.module,to,kind:to==="Std"?"sdk":"project"})));
c("all18 project plus1SDK imports exact",eq(reconstructedEdges,cone.edges)&&cone.edges.filter(x=>x.kind==="project").length===18&&cone.edges.filter(x=>x.kind==="sdk").length===1);
const reached=new Set(),active=new Set();let acyclic=true,missing=[];
function visit(k){if(active.has(k)){acyclic=false;return;}if(reached.has(k))return;const d=byModule[k];if(!d){missing.push(k);return;}active.add(k);for(const to of d.imports)if(to!=="Std")visit(to);active.delete(k);reached.add(k);}
visit(ownModule);
c("whole exact transitive cone",reached.size===16&&missing.length===0&&acyclic);
for(const d of contracts){
 const provider=byModule[d.module],authority=byAuthority[d.module];
 c("contract exact provider identity "+d.qualified_name,provider&&eq(d.source,provider.source)&&eq(d.provider_object,authority.object));
 c("contract complete source extent "+d.qualified_name,provider.source_text.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
 c("contract exact complete declaration "+d.qualified_name,eq(pin(d.full_declaration),d.declaration_identity));
 c("contract exact whole header "+d.qualified_name,eq(pin(d.full_header),d.header_identity)&&d.full_declaration.startsWith(d.full_header));
 c("contract public visibility "+d.qualified_name,d.visibility==="public");
}
c("actual current cache/adoption pins",eq(u.cache,I.pins.current_cache)&&eq(u.adoption,I.pins.current_adoption)&&eq(cone.current_cache,u.cache)&&eq(cone.current_adoption,u.adoption));
c("actual inherited cache unaffected",ki.restored_rows.length===43&&ki.verified_new_guard_objects.length===2&&ki.prior_passed_type_audit_reexecutions===0&&ki.restored_provider_compiler_invocations===0);
const stockActual=adoption.accepted.find(x=>x.module.endsWith(".GrowingCollarEighteenTransfer")),stockFresh=ki.verified_new_guard_objects.find(x=>x.module===stockActual.module);
c("shared stock exact actual13 object",stockActual.source.git_blob==="16296c084c88b7f66f8705cb9b22f68d6a585adc"&&stockActual.object.git_blob==="6bd9f37b3c761221fcf33e875962d1c9c80e9e00"&&eq(stockFresh.fresh.source,stockActual.source)&&eq(stockFresh.fresh.object,stockActual.object));
c("no pending parent promoted",u.rows.every(r=>r.status==="RESTORED_EXACT_PRIOR_FRESH_OBJECT"||r.status==="RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT"||r.status==="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS"));
c("fresh module addition exact",addition.before===null&&eq(addition.after,I.pins.source)&&addition.after_source===src&&addition.relative_source==="P196/OriginalArithmeticGuard/OriginalEighteenInterior.lean");
c("historical draft whole identities",eq(pin(draft.before_source),draft.before)&&eq(pin(draft.after_source),draft.after)&&eq(draft.after,I.pins.source)&&draft.after_source===src);
let forward=draft.before_source,reverse=draft.after_source;
for(const[i,o]of draft.operations.entries()){c("draft forward unique "+i,forward.split(o.before).length===2);forward=forward.replace(o.before,o.after);}
for(const[i,o]of draft.operations.slice().reverse().entries()){c("draft reverse unique "+i,reverse.split(o.after).length===2);reverse=reverse.replace(o.after,o.before);}
c("draft entire forward and inverse",forward===draft.after_source&&reverse===draft.before_source&&draft.operations.length===1);
c("draft only suffix rewrite scheduling",draft.operations[0].before.includes("hend, hstate")&&draft.operations[0].after.includes("rw [Nat.add_zero, hend, hstate] at h"));
c("map exact13 nonconflicting paths",map.entries.length===13&&new Set(map.entries.map(x=>x.path)).size===13);
for(const e of map.entries)c("map complete text identity "+e.path,eq(pin(T(e)),phys(e)));
for(const[k,r]of [["source","source"],["driver","driver"],["api","api"],["closure","closure"],["authority","authority"],["contracts","contracts"],["addition_inverse","addition_inverse"],["draft_inverse","draft_inverse"]])c("author INDEX exact "+k,eq(index[k],I.pins[r]));
c("author HANDOFF exact source/API/index",eq(handoff.source,I.pins.source)&&eq(handoff.driver,I.pins.driver)&&eq(handoff.api,I.pins.api)&&eq(handoff.index,I.pins.author_index));
c("status remains source-only",a.status==="SOURCE_ONLY_UNCOMPILED"&&index.status==="SOURCE_ONLY_UNCOMPILED"&&handoff.status==="SOURCE_ONLY_UNCOMPILED"&&u.own.status==="SOURCE_ONLY_UNCOMPILED");
return out;

}
