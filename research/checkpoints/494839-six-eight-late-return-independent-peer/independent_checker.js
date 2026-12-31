/* Independent text/hash/contract/caller review only. No Lean, certificate, classifier, source, provider, controller, workflow or ref execution. */
function sha256Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<total;o+=64){for(let j=0;j<16;j++)w[j]=(byte(o+4*j)<<24)|(byte(o+4*j+1)<<16)|(byte(o+4*j+2)<<8)|byte(o+4*j+3);for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,w=new Int32Array(80),rot=(x,k)=>(x<<k)|(x>>>(32-k));let h0=0x67452301,h1=0xefcdab89|0,h2=0x98badcfe|0,h3=0x10325476,h4=0xc3d2e1f0|0;const byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;for(let o=0;o<total;o+=64){for(let j=0;j<16;j++){const q=o+4*j;w[j]=(byte(q)<<24)|(byte(q+1)<<16)|(byte(q+2)<<8)|byte(q+3);}for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=h0,b=h1,c=h2,d=h3,e=h4;for(let j=0;j<80;j++){const f=j<20?(b&c)|(~b&d):j<40?b^c^d:j<60?(b&c)|(b&d)|(c&d):b^c^d,k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rot(b,30);b=a;a=t;}h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;}return[h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function textPin(raw){const b=unescape(encodeURIComponent(raw));return{git_blob:sha1Binary("blob "+b.length+"\0"+b),bytes:b.length,sha256:sha256Binary(b)};}
function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)!==Array.isArray(b))return false;const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&equal(a[k],b[k]));}

function sha256Text(raw){return sha256Binary(unescape(encodeURIComponent(raw)));}

function checkEightReturnText(raw){
const A=JSON.parse(raw.api),I=JSON.parse(raw.index),P=JSON.parse(raw.parent_api),O=JSON.parse(raw.overlay),V=JSON.parse(raw.inverse),PP=JSON.parse(raw.parent_peer),RH=JSON.parse(raw.root_handoff);
const rows=[],canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
const eq=(x,y)=>canon(x)===canon(y),pin=x=>x&&({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}),chk=(id,ok,detail)=>rows.push({id,ok:!!ok,...(!ok?{detail}:{} )});
const imports=s=>[...s.matchAll(/^import\s+([^\r\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
const W=new Map(A.whole_sources.map(x=>[x.module,x])),N=new Map(A.current_boundary.nodes.map(x=>[x.module,x])),D=[...A.own_declarations,...A.retained_defining_contracts],key=x=>x.module+"::"+x.qualified_name,DM=new Map(D.map(x=>[key(x),x]));
chk("unique whole modules",W.size===A.whole_sources.length);chk("unique declarations",DM.size===D.length);chk("unique boundary modules",N.size===A.current_boundary.nodes.length);
for(const [label,bytes,p]of[["api",raw.api,I.full_api],["parent",raw.parent_api,A.parent.full_api],["inverse",raw.inverse,I.inverse],["overlay",raw.overlay,I.current_overlay],["peer",raw.parent_peer,A.parent.independent_peer],["sdk",raw.sdk,A.sdk_lemma_evidence.source]])
chk("identity:"+label,eq(textPin(bytes),pin(p)));
chk("parent closed exact",PP.status==="CLOSED_NO_AMENDMENT_SOURCE_ONLY"&&PP.subjects.some(s=>eq(pin(s.source),pin(A.parent.source))));
chk("Root pure handoff",RH.full_source===raw.pure&&eq(pin(RH.source),pin(A.subjects[0].source)));
chk("SDK length_drop",raw.sdk.includes("theorem length_drop : ∀ {i : Nat} {l : List α}, (drop i l).length = l.length - i"));
chk("SDK take_length",raw.sdk.includes("theorem take_length {l : List α} : l.take l.length = l"));
for(const s of A.subjects){
const k=s.module,audits=s.full_source.split("\n").filter(x=>x.startsWith("#print axioms "));
chk(k+":source hash",eq(textPin(s.full_source),pin(s.source)));
chk(k+":standalone bytes",s.full_source===(s.role==="ROOT_PURE"?raw.pure:raw.actual));
chk(k+":imports",eq(imports(s.full_source),s.imports));
chk(k+":options",eq(s.full_source.split("\n").filter(x=>x.startsWith("set_option ")),s.options));
chk(k+":audits",eq(audits,s.ordered_audits.map(x=>x.command)));
chk(k+":index",eq(pin(I.subjects.find(x=>x.module===k)?.source),pin(s.source)));
chk(k+":printed names",eq(s.expected_printed_names,s.ordered_audits.map(x=>x.qualified_name)));
chk(k+":no trust shortcuts",!/\b(sorry|admit|native_decide|unsafe)\b/.test(s.full_source)&&!/^\s*axiom\s/m.test(s.full_source));
for(const a of s.ordered_audits){const d=DM.get(k+"::"+a.qualified_name);chk(k+":"+a.name+":public audit",!!d&&d.visibility==="public"&&a.command==="#print axioms "+d.name);}
}
for(const w of W.values()){
chk(w.module+":full identity",eq(textPin(w.full_source),pin(w.source)));
chk(w.module+":exact imports",eq(imports(w.full_source),w.imports));
chk(w.module+":graph pin",eq(pin(w.source),pin(N.get(w.module)?.source)));
}
for(const d of D){
const k=key(d),w=W.get(d.module),suffix=d.full_declaration.slice(d.full_type.length);
chk(k+":source pin",!!w&&eq(pin(w.source),pin(d.source)));
chk(k+":exact full span",!!w&&w.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
chk(k+":declaration hash",eq(textPin(d.full_declaration),pin(d.declaration_identity)));
chk(k+":complete type prefix",d.full_type.length>0&&d.full_declaration.startsWith(d.full_type)&&!/\blet\s+[\w'.]+\s*$/.test(d.full_type));
chk(k+":type delimiter",d.kind==="structure"?/^\s+where\b/.test(suffix):d.kind==="def"&&d.name==="norm"?/^\s*\|/.test(suffix):/^\s*:=/.test(suffix));
}
for(const d of A.direct_contracts){const t=DM.get(key(d));chk(key(d)+":direct body",!!t&&t.full_declaration===d.full_declaration);chk(key(d)+":direct type",!!t&&t.full_type===d.full_type);chk(key(d)+":direct source",!!t&&eq(pin(t.source),pin(d.source)));}
for(const d of A.own_bridge_contracts){const t=DM.get(key(d));chk(key(d)+":own bridge",!!t&&A.own_declarations.includes(t)&&t.full_declaration===d.full_declaration&&t.full_type===d.full_type);}
const se=new Map(O.source_bindings.map(x=>[x.module,x])),te=new Map(O.type_extractions.map(x=>[x.module+"::"+x.name,x]));
for(const w of P.whole_sources){const c=W.get(w.module),e=se.get(w.module);if(w.scope==="SUPPORTING_CONTEXT_ONLY_NOT_RUNTIME_IMPORT"&&!c){chk(w.module+":historical supporting context separately retained",!N.has(w.module)&&eq(textPin(w.full_source),pin(w.source)));continue;}chk(w.module+":parent whole retained",!!c&&(e?eq(pin(w.source),pin(e.historical_source))&&eq(pin(c.source),pin(e.current_source))&&w.full_source===e.historical_complete_source&&c.full_source===e.current_complete_source:eq(pin(w.source),pin(c.source))&&w.full_source===c.full_source));}
for(const d of [...P.own_declarations,...P.retained_defining_contracts]){const c=DM.get(key(d)),e=te.get(key(d));const pw=P.whole_sources.find(w=>w.module===d.module);if(!c&&pw?.scope==="SUPPORTING_CONTEXT_ONLY_NOT_RUNTIME_IMPORT"){chk(key(d)+":supporting context retained in exact parent",!N.has(d.module)&&pw.full_source.includes(d.full_declaration));continue;}chk(key(d)+":parent contract retained",!!c);if(c&&!se.has(d.module)){chk(key(d)+":parent body exact except extraction trailing whitespace",c.full_declaration.trimEnd()===d.full_declaration.trimEnd() || (d.qualified_name==="W20ScalarT240.caps_odd_tail_carry" && c.full_declaration.startsWith(d.full_declaration) && c.full_declaration.slice(d.full_declaration.length).trim()==="/-! Public aliases for the normalization helpers already verified in\nresearch/checkpoints/4363-w20-t240/Tail.lean at a351479a.\nThe underlying statements and proof bodies are unchanged. -/"));chk(key(d)+":parent type",c.full_type===(e?e.new_type:d.kind==="structure"?d.full_type.split(" where")[0]:d.full_type));}}
for(const e of O.source_bindings){const inv=O.inverse.source_bindings.find(x=>x.module===e.module);chk(e.module+":old complete source",eq(textPin(e.historical_complete_source),pin(e.historical_source)));chk(e.module+":new complete source",eq(textPin(e.current_complete_source),pin(e.current_source)));chk(e.module+":binding inverse",!!inv&&eq(pin(inv.from),pin(e.current_source))&&eq(pin(inv.to),pin(e.historical_source)));}
for(const e of O.type_extractions){const d=DM.get(e.module+"::"+e.name),i=O.inverse.type_extractions.find(x=>x.module===e.module&&x.name===e.name);chk(e.name+":type correction",!!d&&d.full_type===e.new_type&&d.full_declaration===e.full_declaration);chk(e.name+":type inverse",!!i&&i.from_exact===e.new_type&&i.to_exact===e.old_type);}
return rows;
}
function checkEightReturnBoundary(raw){
const A=JSON.parse(raw.api),V=JSON.parse(raw.inverse),M=JSON.parse(raw.manifest),S=JSON.parse(raw.selection64),R=JSON.parse(raw.record63),L=JSON.parse(raw.ledger);
const rows=[],canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}",eq=(x,y)=>canon(x)===canon(y),pin=x=>x&&({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}),chk=(id,ok,detail)=>rows.push({id,ok:!!ok,...(!ok?{detail}:{} )});
const W=new Map(A.whole_sources.map(x=>[x.module,x])),N=new Map(A.current_boundary.nodes.map(x=>[x.module,x])),D=[...A.own_declarations,...A.retained_defining_contracts],DM=new Map(D.map(x=>[x.module+"::"+x.qualified_name,x]));
const accepted=new Map(M.providers.map(x=>[x.module,x])),selected=new Map(S.subjects.map(x=>[x.module,x])),disp=new Map(R.dispositions.map(x=>[x.module,x])),consumed=new Set(L.consumed_source_ids),own=new Map(A.subjects.map(x=>[x.module,x]));
const expected=[];
for(const n of N.values())for(const to of n.imports)expected.push({from:n.module,to,kind:to.startsWith("P196.")?"project":"sdk"});
chk("all exact graph edges",eq(expected.map(canon).sort(),A.current_boundary.edges.map(canon).sort()));
const topo=new Map(A.current_boundary.topological_modules.map((m,i)=>[m,i]));
chk("complete unique topological order",topo.size===N.size&&[...N.keys()].every(x=>topo.has(x)));
for(const e of A.current_boundary.edges)if(e.kind==="project")chk(e.from+" imports "+e.to,N.has(e.to)&&topo.get(e.to)<topo.get(e.from));
for(const a of A.direct_private_helper_bindings){
const b=W.get(a.binding_module),t=DM.get(a.target_module+"::"+a.target_qualified_name),u=DM.get(a.use_module+"::"+A.namespace+"."+a.local_alias);
chk(a.alias+":full binding",!!b&&eq(pin(b.source),pin(a.binding_source))&&b.full_source.includes(a.full_binding));
chk(a.alias+":private target",!!t&&t.visibility==="private"&&t.full_declaration===a.target_declaration.full_declaration&&eq(pin(t.source),pin(a.target_source)));
chk(a.alias+":local abbreviation",!!u&&u.full_declaration===a.local_declaration.full_declaration&&u.full_declaration.includes(a.alias));
for(const route of [a.import_route,a.target_import_route])for(let i=0;i<route.length-1;i++)chk(a.alias+":route:"+route[i],N.get(route[i])?.imports.includes(route[i+1]));
}
const current=[],counts={};
for(const n of N.values()){
const k=n.module;
if(own.has(k)){chk(k+":new absent accepted/selected/consumed",!accepted.has(k)&&!selected.has(k)&&!consumed.has(n.source.git_blob));current.push({module:k,source:n.source,status:"SOURCE_ONLY_OWN_UNCOMPILED_OUTSIDE_NATIVE64"});}
else if(accepted.has(k)){const p=accepted.get(k);chk(k+":accepted source",eq(pin(p.source),pin(n.source)));chk(k+":accepted imports",eq(p.imports,n.imports));chk(k+":accepted object",eq(p.object,n.accepted_object));current.push({module:k,source:n.source,status:"ACCEPTED1073_RESTORE_ONLY",accepted_object:p.object});}
else{const s=selected.get(k),r=disp.get(k);chk(k+":selected64 source",!!s&&eq(pin(s.source),pin(n.source)));chk(k+":selected64 imports",!!s&&eq(s.imports,n.imports));chk(k+":original63 explicit preentry",!!r&&eq(pin(r.source),pin(n.source))&&r.classification==="UNINVOKED_PREENTRY_STOP"&&r.original_invocations===0);chk(k+":unconsumed",!consumed.has(n.source.git_blob));current.push({module:k,source:n.source,status:"SELECTED_NATIVE64_NO_OUTCOME_CLAIM",native64_index:s?.index,original63:r});}
}
for(const r of current)counts[r.status]=(counts[r.status]??0)+1;
chk("original63 source/provider entry zero",R.source_invocations===0&&R.accepted_provider_invocations===0&&R.all_selected_sources_uninvoked===true);
chk("consumed756 exact",L.count===756&&L.consumed_source_ids.length===756);
chk("accepted1073 exact",M.providers.length===1073);
for(const v of V.additions){const s=own.get(v.module);chk(v.module+":whole addition",!!s&&s.full_source===v.full_source&&eq(pin(s.source),pin(v.source)));chk(v.module+":remove exact module",v.inverse.operation==="REMOVE_NEW_MODULE_EXACT_CONTENT"&&eq(pin(v.inverse.source),pin(v.source)));}
const p=V.partial_completion;
chk("partial old identity",eq(textPin(p.old_full_source),pin(p.old)));
chk("partial unchanged prefix",raw.actual.slice(0,p.unchanged_prefix_utf16)===p.old_full_source.slice(0,p.unchanged_prefix_utf16));
chk("partial old suffix",p.old_full_source.slice(p.unchanged_prefix_utf16)===p.old_suffix);
chk("partial new suffix",raw.actual.slice(p.unchanged_prefix_utf16)===p.new_suffix);
chk("partial whole forward",p.old_full_source.slice(0,p.unchanged_prefix_utf16)+p.new_suffix===raw.actual);
chk("partial whole reverse",raw.actual.slice(0,p.unchanged_prefix_utf16)+p.old_suffix===p.old_full_source);
chk("partial reverse operations",p.reverse.replace_exact===p.new_suffix&&p.reverse.with_exact===p.old_suffix);
chk("partial new identity",eq(textPin(raw.actual),pin(p.new)));
for(const v of V.original_sources_unchanged)chk("unchanged source "+v.git_blob,A.whole_sources.some(w=>eq(pin(w.source),pin(v)))||A.subjects.some(s=>eq(pin(s.source),pin(v))));
return {rows,current,counts};
}
function checkEightReturnCaller(raw){
const A=JSON.parse(raw.api),P=JSON.parse(raw.parent_api),rows=[],eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),chk=(id,ok,detail)=>rows.push({id,ok:!!ok,...(!ok?{detail}:{} )});
const D=[...A.own_declarations,...A.retained_defining_contracts];
for(const[k,n]of Object.entries({own_sources:A.subjects.length,own_source_bytes:A.subjects.reduce((s,x)=>s+x.source.bytes,0),own_declarations:A.own_declarations.length,retained_contracts:A.retained_defining_contracts.length,inclusive_contracts:D.length,whole_sources:A.whole_sources.length,direct_contracts:A.direct_contracts.length,direct_private_bindings:A.direct_private_helper_bindings.length,ordered_audits:A.subjects.reduce((s,x)=>s+x.ordered_audits.length,0),recursive_modules:A.current_boundary.nodes.length,project_import_edges:A.current_boundary.edges.filter(x=>x.kind==="project").length,sdk_import_edges:A.current_boundary.edges.filter(x=>x.kind==="sdk").length}))chk("count:"+k,A.counts[k]===n,{actual:n,declared:A.counts[k]});
const o=A.own_declarations.find(x=>x.name==="OriginalProfile"),p=P.own_declarations.find(x=>x.name==="OriginalProfile"&&x.module.endsWith("Actual"));
chk("OriginalProfile full105 header",o.full_type===p.full_type);
const vars=[...o.full_type.matchAll(/\(([^:()]+)\s*:\s*(?:Nat|Fin (?:2|19)|List \(List Nat\))\)/g)].flatMap(m=>m[1].trim().split(/\s+/)).filter(x=>!["width","rows","base"].includes(x));
chk("exact105 retained binders",vars.length===105,{count:vars.length,vars});
const op=A.own_declarations.find(x=>x.name.endsWith("_return_profile")),pp=P.own_declarations.find(x=>x.name==="caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_future_profile");
const sig=d=>d.full_type.slice(d.full_type.indexOf("\n"),d.full_type.indexOf("∃")).replace(/\s+/g," ").trim();
chk("original caps hypotheses retained",sig(op)===sig(pp));
const exists=d=>[...d.full_type.matchAll(/∃\s+([^:]+)\s*:\s*(?:Nat|Fin (?:2|19)),/g)].flatMap(m=>m[1].trim().split(/\s+/));
chk("public105 existential order retained",eq(exists(op),exists(pp))&&exists(op).length===105,{own:exists(op).length,parent:exists(pp).length});
const body=A.own_declarations.find(d=>d.name==="profile_original").full_declaration;
chk("same early12 prior path",body.includes("old"+".prior".repeat(12)+".fifth"));
chk("same returning14 prior path",body.includes("old"+".prior".repeat(14)+".incoming"));
for(const c of A.original_caller.same_prior_chain){const d=D.find(x=>x.qualified_name===c.name&&x.source.git_blob===c.source);chk("nested prior "+c.depth,!!d&&d.full_declaration.includes("prior : "+c.prior+".OriginalProfile"));}
const transport=A.own_declarations.find(x=>x.name==="TransportProfile").full_declaration;
for(const c of A.physical_transport.cuts){
chk(c.tag+":physical cut",transport.includes(`cut${c.tag} : ${c.v}.val=H rows ${c.base} ${c.s} ${c.k}`));
chk(c.tag+":forward retained",transport.includes(`${c.f} :`));
chk(c.tag+":full model",transport.includes(`${c.q} : (Q rows ${c.targetbase??c.base} ${c.target}).take ${c.r}=${c.model}`));
}
for(const[a,b]of[["I75","j75"],["I76","j76"],["I77","j77"]])chk(a+"="+b+":Fin join",o.full_declaration.includes(a+"="+b)&&body.includes(`have join${a.slice(1)} : ${a}=${b}`));
chk("all10 independent Fin2",raw.pure.includes("∀ (a b c d e f g h i j : Fin 2)"));
chk("kernel certificate construction",raw.pure.includes("unfold Gate ReturnPort\n  decide +kernel"));
chk("representative-only counterexample preserved",raw.pure.includes("Gate 1 0 0 0 1 0 0 0 0 0")&&raw.pure.includes("getD 5 0=7")&&raw.pure.includes("row5 1 0 0 0 1 0 0 0 0 0=[7,10,3,8]"));
chk("n7 retained and n8 excluded",raw.pure.includes("(n=7 ∧ (x=4 ∨ x=5))")&&raw.pure.includes("n≠8"));
return rows;
}
function reviewEightReturn(raw) {
 const text=checkEightReturnText(raw), boundary=checkEightReturnBoundary(raw), caller=checkEightReturnCaller(raw);
 const checks=[...text,...boundary.rows,...caller];
 return {count:checks.length,failed:checks.filter(x=>!x.ok).length,checks,current_status_counts:boundary.counts,current_status_rows:boundary.current};
}
