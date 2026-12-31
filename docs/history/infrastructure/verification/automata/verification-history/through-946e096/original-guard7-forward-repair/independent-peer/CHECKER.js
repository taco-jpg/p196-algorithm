function sha256Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<total;o+=64){for(let j=0;j<16;j++)w[j]=(byte(o+4*j)<<24)|(byte(o+4*j+1)<<16)|(byte(o+4*j+2)<<8)|byte(o+4*j+3);for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,w=new Int32Array(80),rot=(x,k)=>(x<<k)|(x>>>(32-k));let h0=0x67452301,h1=0xefcdab89|0,h2=0x98badcfe|0,h3=0x10325476,h4=0xc3d2e1f0|0;const byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;for(let o=0;o<total;o+=64){for(let j=0;j<16;j++){const q=o+4*j;w[j]=(byte(q)<<24)|(byte(q+1)<<16)|(byte(q+2)<<8)|byte(q+3);}for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=h0,b=h1,c=h2,d=h3,e=h4;for(let j=0;j<80;j++){const f=j<20?(b&c)|(~b&d):j<40?b^c^d:j<60?(b&c)|(b&d)|(c&d):b^c^d,k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rot(b,30);b=a;a=t;}h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;}return[h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function textPin(raw){const b=unescape(encodeURIComponent(raw));return{git_blob:sha1Binary("blob "+b.length+"\0"+b),bytes:b.length,sha256:sha256Binary(b)};}
function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)!==Array.isArray(b))return false;const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&equal(a[k],b[k]));}

function sha256Text(raw){return sha256Binary(unescape(encodeURIComponent(raw)));}

function forwardGuard7Review(P,H){
 const rows=[],ck=(check,v)=>rows.push({check,pass:!!v}),eq=H.equal,J=w=>JSON.parse(w.raw),pin=r=>({git_blob:r.git_blob,bytes:r.bytes,sha256:r.sha256});
 for(const [n,w]of Object.entries(P))ck("complete immutable input "+n,eq(H.textPin(w.raw),pin(w.pin)));
 const I=J(P.inverse),B=J(P.batch),T=J(P.types),old=P.original.raw,cur=P.current.raw;
 ck("whole old source",I.complete_before===old);ck("whole new source",I.complete_after===cur);
 ck("old pin",eq(I.before,P.original.pin));ck("new pin",eq(I.after,P.current.pin));
 ck("fresh subject identity",I.before.git_blob!==I.after.git_blob);
 ck("four measured regions",I.operations.length===4);let s=old;
 for(let i=0;i<I.operations.length;i++){const x=I.operations[i];ck("forward site "+i,s.slice(x.offset_utf16,x.offset_utf16+x.before.length)===x.before);s=s.slice(0,x.offset_utf16)+x.after+s.slice(x.offset_utf16+x.before.length);}
 ck("whole forward inverse",s===cur);for(let i=I.operations.length-1;i>=0;i--){const x=I.operations[i];ck("reverse site "+i,s.slice(x.offset_utf16,x.offset_utf16+x.after.length)===x.after);s=s.slice(0,x.offset_utf16)+x.before+s.slice(x.offset_utf16+x.after.length);}ck("whole reverse inverse",s===old);
 const decls=raw=>{const m=[...raw.matchAll(/^(?:(?:private|protected|noncomputable)\s+)*(def|abbrev|theorem|lemma|structure|inductive|instance)\s+([^\s({:\n]+)/gm)];return m.map((x,i)=>({kind:x[1],name:x[2],at:x.index,block:raw.slice(x.index,m[i+1]?.index??raw.indexOf("#print axioms",x.index))}));};
 const od=decls(old),nd=decls(cur),nm=new Map(nd.map(x=>[x.name,x]));
 ck("24 declarations",od.length===24&&nd.length===24);ck("same declaration order",eq(od.map(x=>[x.kind,x.name]),nd.map(x=>[x.kind,x.name])));
 ck("prefix imports/options literal",old.slice(0,od[0].at)===cur.slice(0,nd[0].at));
 const changed=["bounded_lift","bounded_initial","bounded_transition"];ck("only three changed declarations",eq(od.filter(x=>x.block!==nm.get(x.name)?.block).map(x=>x.name),changed));
 for(const d of od)ck((changed.includes(d.name)?"unchanged theorem header ":"unchanged complete declaration ")+d.name,changed.includes(d.name)?d.block.split(":= by")[0]===nm.get(d.name).block.split(":= by")[0]:d.block===nm.get(d.name).block);
 const tr=T.new_modules.find(x=>x.module===I.module),dr=T.drivers.find(x=>x.module==="P196OriginalGuardAudit.ForwardRecognizer");
 ck("exact original type source",eq(tr.source,I.before));ck("24 original type rows",tr.rows.length===24);
 for(const r of tr.rows){const short=r.name.replace("P196.OriginalForwardImage.","");ck("full public header "+r.name,old.slice(r.source_start_utf16,r.source_start_utf16+r.full_type.length)===r.full_type&&cur.includes(r.full_type));ck("full original type driver example "+r.name,P.driver.raw.includes(r.example));ck("same declaration kind "+r.name,nm.get(short)?.kind===r.kind);}
 ck("unchanged driver pin",eq(dr.source,P.driver.pin));ck("24 imported examples",dr.public_type_count===24&&(P.driver.raw.match(/^example\b/gm)||[]).length===24);
 const audits=raw=>(raw.match(/^#print axioms .+$/gm)||[]);
 ck("10 ordered audit lines literal",audits(old).length===10&&eq(audits(old),audits(cur)));
 ck("driver ordered full labels",eq(audits(P.driver.raw).map(x=>x.replace("#print axioms ","")),dr.audits));
 ck("source/driver exact ordered labels",eq(audits(cur).map(x=>"P196.OriginalForwardImage."+x.replace("#print axioms ","")),dr.audits));
 ck("literal footer",old.slice(old.indexOf("#print axioms"))===cur.slice(cur.indexOf("#print axioms")));
 ck("no new trusted holes",!/\b(sorry|admit|native_decide|unsafe)\b|^axiom\b/m.test(cur));
 ck("original stdout full",I.original_stdout_text===P.stdout.raw&&eq(I.original_stdout,P.stdout.pin));
 ck("original BATCH full binding",eq(I.original_batch,P.batch.pin));
 const rec=B.results.find(x=>x.module===I.module);
 ck("exact rejected receipt",eq(I.original_receipt_from_batch,rec.original));ck("original source consumed once",rec.original.original_invocations===1&&rec.original.exit_code===1&&rec.status==="REJECTED"&&rec.usable_fresh_object===false&&eq(rec.source,I.before));
 ck("original stdout bytes/hash",rec.original.stdout.bytes===P.stdout.pin.bytes&&rec.original.stdout.sha256===P.stdout.pin.sha256);ck("original stderr empty",rec.original.stderr.bytes===0);
 ck("limits retained",eq(rec.original.limits,{address_space_bytes:6442450944,jobs:1,timeout_seconds:1200}));
 for(const x of ["65:20: error: omega","68:8: error: tactic 'rewrite'","77:17: error: expected type must not contain free variables","81:2: error: unsolved goals","87:64: error: application type mismatch"])ck("measured diagnostic "+x,P.stdout.raw.includes(x));
 ck("record projection change in original bounded predicate",cur.includes("change o ≤ 1 ∧ l ≤ 1 ∧ h ≤ 1 ∧\n    (d = -1 ∨ ∃ k : Fin 10, d = Int.ofNat k.val) at hs"));
 ck("initial zero premise explicit",cur.includes("refine ⟨hb, Nat.zero_le 1, hb, ?_⟩"));
 ck("literal Int equality explicit",cur.includes("simpa only [initial, hz, if_false] using (rfl : (1 : Int) = Int.ofNat 1)"));
 ck("nextState projection explicit",cur.includes("simpa only [nextState] using congrArg State.overflow he.2.2.2.2"));
 ck("public forward image endpoint literal",nm.get("exists_forward_image").block===od.find(x=>x.name==="exists_forward_image").block);
 return {schema:"P196_GUARD7_FORWARD_RECOGNIZER_INDEPENDENT_STATIC_CHECKS_V1",comparisons:rows.length,rows,failures:rows.filter(x=>!x.pass),scope:"Whole old/new and measured four-region proof repair; unchanged24 declarations,24 imported types,10 audits",source_execution:0,provider_execution:0,original_endpoint_requests:0};
}
function forwardGuard7BindingReview(P,H){
 const rows=[],ck=(check,v)=>rows.push({check,pass:!!v}),eq=H.equal,J=w=>JSON.parse(w.raw),core=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const A=J(P.api),I=J(P.author_index),B=J(P.batch),C=J(P.cache),M=J(P.author_map),AP=J(P.author_append),T=J(P.types),tr=T.new_modules.find(x=>x.module==="P196.OriginalForwardImage.Recognizer");
 for(const n of ["api","author_index","author_map","author_append","cache"])ck("new immutable input "+n,eq(H.textPin(P[n].raw),P[n].pin));
 for(const [k,n]of [["api","api"],["source","current"],["old_source","original"],["inverse","inverse"],["original_stdout","stdout"],["original_batch","batch"]])ck("author index exact "+k,eq(I[k],P[n].pin));
 ck("source-only index",I.status==="SOURCE_ONLY_MEASURED_REPAIR_COMPILATION_PENDING"&&I.source_execution===0&&I.provider_execution===0);
 ck("API whole current source",A.subject.source_text===P.current.raw&&eq(A.subject.source,P.current.pin));
 ck("API whole original source",A.complete_original_source===P.original.raw&&eq(A.old_source,P.original.pin));
 ck("API driver whole bytes",A.unchanged_type_driver.raw===P.driver.raw&&eq(A.unchanged_type_driver.pin,P.driver.pin));
 ck("API subject driver descriptor unchanged",eq(A.subject.type_audit_driver,A.unchanged_type_driver.descriptor));
 ck("exact API imports",eq(A.subject.imports,P.current.raw.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7))));
 ck("exact API options",eq(A.subject.options,P.current.raw.split("\n").filter(x=>x.startsWith("set_option "))));
 ck("24 API original/current declarations",A.own_declarations.length===24&&A.original_declarations.length===24);
 for(let i=0;i<24;i++){const n=A.own_declarations[i],o=A.original_declarations[i],t=tr.rows[i];
  ck("new declaration exact span "+n.qualified_name,P.current.raw.slice(n.source_start_utf16,n.source_end_utf16)===n.full_declaration);
  ck("old declaration exact span "+o.qualified_name,P.original.raw.slice(o.source_start_utf16,o.source_end_utf16)===o.full_declaration);
  ck("complete named header preserved "+n.qualified_name,n.full_header===o.full_header&&n.full_header===t.full_type&&n.qualified_name===o.qualified_name&&n.qualified_name===t.name&&n.kind===o.kind);
  ck("new declaration identity "+n.qualified_name,eq(H.textPin(n.full_declaration),n.declaration_identity));
  ck("new header identity "+n.qualified_name,eq(H.textPin(n.full_header),n.header_identity));
  ck("original declaration identity "+o.qualified_name,eq(H.textPin(o.full_declaration),o.declaration_identity));
 }
 ck("10 exact API audits",A.subject.audits.length===10&&eq(A.subject.audits.map(x=>x.expected_stdout_name),A.unchanged_type_driver.descriptor.audits));
 for(const a of A.subject.audits)ck("current audit source "+a.expected_stdout_name,eq(a.source,P.current.pin)&&P.current.raw.includes(a.command));
 ck("actual original batch/cache bindings",eq(A.original_batch,P.batch.pin)&&eq(A.original_cache,P.cache.pin)&&eq(A.original_stdout.pin,P.stdout.pin)&&A.original_stdout.raw===P.stdout.raw);
 ck("API original receipt exact",eq(A.original_receipt_from_batch,B.results.find(x=>x.module===A.subject.module).original));
 ck("11 exact suppliers/one new subject",A.whole_provider_sources.length===11&&A.graph.nodes.length===12);
 const providers=new Map(A.whole_provider_sources.map(x=>[x.module,x])),nodes=new Map(A.graph.nodes.map(x=>[x.module,x])),pos=new Map(A.graph.nodes.map((x,i)=>[x.module,i]));
 const edges=[];
 for(const p of [...A.whole_provider_sources,A.subject]){
  ck("whole source identity "+p.module,eq(H.textPin(p.source_text),p.source));
  const imports=p.source_text.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7));
  ck("complete import text "+p.module,eq(imports,p.imports));
  const gn=nodes.get(p.module);ck("graph source exact "+p.module,eq(gn.source,p.source));
  for(const d of imports){const project=d.startsWith("P196.");edges.push({from:p.module,to:d,kind:project?"project":"SDK"});ck("dependency closure/order "+p.module+" <- "+d,project?pos.has(d)&&pos.get(d)<pos.get(p.module):["Lean","Std"].includes(d.split(".")[0]));}
  if(p.module!==A.subject.module){const ev=B.restored_original_cache.find(x=>x.module===p.module)??B.quarantined_object_qualification;
   ck("exact original supplier evidence "+p.module,eq(p.exact_current_evidence,ev));ck("supplier object/source identical "+p.module,eq(core(ev.source),p.source)&&eq(core(ev.object),p.object)&&eq(p.object,gn.object));
  }else ck("new subject remains without object",gn.object===null&&gn.status==="FRESH_MEASURED_GUARD6_REPAIR_UNCOMPILED");
 }
 ck("complete dependency edge list",eq(edges,A.graph.edges));
 ck("same NFA current qualification in batch/cache",eq(B.quarantined_object_qualification,C.quarantined_object_qualification));
 const q=B.quarantined_object_qualification;ck("same NFA object actual type PASS",q.status==="PASS"&&q.ready===true&&q.original_proof_recompilations===0&&q.object.git_blob==="f61e716a7151fae22bf64666023254f5606672d4"&&q.corrected_imported_type_audit.status==="PASS"&&q.corrected_imported_type_audit.public_type_count===27);
 ck("old rejected NFA type qualification retained",q.historical_qualification_overwritten===false&&q.original_qualified_receipt.status==="IMPORT_TYPE_AUDIT_REJECTED");
 ck("five exact direct defining contracts",A.direct_defining_contracts.length===5);
 for(const d of A.direct_defining_contracts){const s=providers.get(d.module);ck("direct provider pin "+d.qualified_name,!!s&&eq(s.source,d.source));ck("complete direct declaration "+d.qualified_name,s.source_text.includes(d.full_declaration)&&d.full_declaration.startsWith(d.full_header));}
 const defs=providers.get("P196.Agent107FoldedTransducer.Agent107TransducerDefs").source_text;
 ck("initial record definitional low zero",defs.includes("⟨h, 0, h, if h = 0 then -1 else 1, false⟩"));
 ck("nextState overflow exactly inherited",defs.includes("⟨s.overflow, (q + s.low) / 10, b,"));
 ck("Transition exact equality projection",defs.includes("(q + t.high) / 10 = s.high ∧ t = nextState s q t.high"));
 ck("typed original NFA endpoint unchanged",A.direct_defining_contracts.find(x=>x.qualified_name==="P196.OriginalForwardImage.NFA.exists_dfa").full_header.includes("∃ (K : Nat) (B : DFA K)"));
 const all=[...M.entries,...AP.entries];ck("16 complete mapped entries",all.length===16&&new Set(all.map(x=>x.path)).size===16&&P.attachment_readbacks.length===16);ck("append exact base map",eq(AP.base_map,P.author_map.pin));
 for(const r of P.attachment_readbacks){ck("attachment exact map "+r.entry.path,all.some(e=>eq(e,r.entry)));ck("attachment complete text identity "+r.entry.path,eq(H.textPin(r.wrapper.raw),{git_blob:r.entry.sha,bytes:r.entry.bytes,sha256:r.entry.sha256}));}
 return {schema:"P196_GUARD7_FORWARD_RECOGNIZER_INDEPENDENT_API_BINDING_CHECKS_V1",comparisons:rows.length,rows,failures:rows.filter(x=>!x.pass),source_execution:0,provider_execution:0,original_endpoint_requests:0};
}
function review(P){const H={textPin,equal};const B=Object.fromEntries(['original','current','inverse','stdout','batch','types','driver'].map(k=>[k,P[k]]));return {source:forwardGuard7Review(B,H),bindings:forwardGuard7BindingReview(P,H)};}
