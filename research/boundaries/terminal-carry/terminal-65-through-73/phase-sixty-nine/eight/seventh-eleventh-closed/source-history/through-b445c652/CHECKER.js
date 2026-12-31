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





function auditEleventhClosurePacket(api,parent,addition){
 const checks=[],add=(id,ok,detail)=>{checks.push({id,ok:!!ok,...(!ok?{detail}: {})});};
 const eq=(id,x,y)=>add(id,JSON.stringify(x)===JSON.stringify(y),{actual:x,expected:y});
 const bytes=t=>unescape(encodeURIComponent(t)).length;
 const identity=(id,raw,pin)=>{eq(id+".git",gitBlobText(raw),pin.git_blob);eq(id+".bytes",bytes(raw),pin.bytes);eq(id+".sha256",sha256Text(raw),pin.sha256);};
 const imports=raw=>[...raw.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]);
 const audits=raw=>raw.split("\n").filter(l=>l.startsWith("#print axioms "));
 const normDecl=d=>{if(d.name==="norm"&&d.full_type.includes("\n  |"))d.full_type=d.full_type.split("\n  |")[0];return d;};
 const whole=new Map(api.whole_sources.map(s=>[s.module,s]));
 const node=new Map(api.current_boundary.nodes.map(n=>[n.module,n]));
 eq("own.count",api.subjects.length,2);eq("whole.count",whole.size,45);eq("graph.nodes",node.size,579);
 for(const s of api.whole_sources){identity("whole."+s.module,s.full_source,s.source);eq("whole.imports."+s.module,imports(s.full_source),s.imports);eq("whole.graphpin."+s.module,s.source,node.get(s.module)?.source);}
 for(const s of parent.whole_sources){eq("parent.body."+s.module,whole.get(s.module)?.full_source,s.full_source);eq("parent.pin."+s.module,whole.get(s.module)?.source,s.source);}
 for(const s of api.subjects){
  identity("own."+s.module,s.full_source,s.source);eq("own.whole."+s.module,s.full_source,whole.get(s.module)?.full_source);
  eq("own.imports."+s.module,imports(s.full_source),s.imports);eq("own.audits."+s.module,audits(s.full_source),s.audits);
  eq("own.path."+s.module,s.relative_source,s.module.replaceAll(".","/")+".lean");
  eq("own.options."+s.module,s.full_source.split("\n").filter(l=>l.startsWith("set_option ")),s.options);
  add("own.no_proof_escape."+s.module,!/\b(?:sorry|admit|native_decide|unsafe)\b/.test(s.full_source));add("own.no_axiom_decl."+s.module,!/^axiom\b/m.test(s.full_source));
  add("own.closed_namespace."+s.module,s.full_source.endsWith("end W20ScalarT240.Terminal69EightSeventhEleventhClosed\n"));
  add("own.status."+s.module,s.status==="SOURCE_ONLY_UNCOMPILED_OUTSIDE_NATIVE60");
 }
 const allParsed=api.whole_sources.flatMap(s=>parseLeanText(s.full_source,s.module,s.source).map(normDecl));
 const parsedMap=new Map(allParsed.map(d=>[d.module+"::"+d.name,d]));
 eq("own.declaration_count",api.own_declarations.length,25);eq("retained.declaration_count",api.retained_defining_contracts.length,673);
 for(const d of [...api.own_declarations,...api.retained_defining_contracts]){
  const q=parsedMap.get(d.module+"::"+d.name);add("decl.present."+d.qualified_name,!!q);
  if(q){eq("decl.body."+d.qualified_name,d.full_declaration,q.full_declaration);eq("decl.type."+d.qualified_name,d.full_type,q.full_type);eq("decl.visibility."+d.qualified_name,d.visibility,q.visibility);eq("decl.pin."+d.qualified_name,d.source,q.source);}
  identity("decl.identity."+d.qualified_name,d.full_declaration,d.declaration_identity);
 }
 for(const d of api.selected_defining_contracts){const q=parsedMap.get(d.module+"::"+d.name);add("contract.complete."+d.qualified_name,!!d.full_type&&!!d.full_declaration);eq("contract.exact."+d.qualified_name,d,q);}
 for(const s of api.subjects)for(const q of s.qualified_audits)add("audit.declared."+q,api.own_declarations.some(d=>d.qualified_name===q&&d.kind==="theorem"&&d.visibility==="public"));
 const registry=new Map(api.canonical_registry_projection.map(r=>[r.module,r]));
 const consumed=new Set(api.canonical_consumed_source_ids);
 eq("baseline.accepted_count",api.baseline.registry_count,1038);eq("baseline.consumed_count",consumed.size,710);
 eq("baseline.parent",api.baseline,parent.baseline);eq("registry.parent_projection",api.canonical_registry_projection,parent.canonical_registry_projection);
 eq("consumption.parent_projection",api.canonical_consumed_source_ids,parent.canonical_consumed_source_ids);
 const expectedEdges=[];const status={};
 for(const n of node.values()){
  status[n.status]=(status[n.status]||0)+1;
  add("node.pinshape."+n.module,/^[0-9a-f]{40}$/.test(n.source.git_blob)&&/^[0-9a-f]{64}$/.test(n.source.sha256)&&n.source.bytes>0);
  if(n.status==="ACCEPTED1038_RESTORE_ONLY"){const r=registry.get(n.module);add("accepted.record."+n.module,!!r);if(r){eq("accepted.source."+n.module,n.source,r.source);eq("accepted.imports."+n.module,n.imports,r.imports);add("accepted.object."+n.module,r.object?.bytes>0&&/^[0-9a-f]{64}$/.test(r.object?.sha256));}}
  else{add("pending.not_accepted."+n.module,!registry.has(n.module));add("pending.unconsumed."+n.module,!consumed.has(n.source.git_blob));}
  for(const i of n.imports){const kind=i.startsWith("P196.")?"project":"sdk";expectedEdges.push({from:n.module,to:i,kind});if(kind==="project")add("edge.target."+n.module+"=>"+i,node.has(i));}
 }
 const edgeKey=e=>e.from+"=>"+e.to+":"+e.kind;
 eq("edge.exact",api.current_boundary.edges.map(edgeKey).sort(),expectedEdges.map(edgeKey).sort());
 eq("edge.unique",new Set(api.current_boundary.edges.map(edgeKey)).size,api.current_boundary.edges.length);
 eq("edge.project_count",api.current_boundary.edges.filter(e=>e.kind==="project").length,1205);eq("edge.sdk_count",api.current_boundary.edges.filter(e=>e.kind==="sdk").length,31);
 eq("status.counts",status,api.current_boundary.counts.statuses);
 const reached=new Set(),stack=new Set(),cycles=[],missing=[];
 function visit(m){if(stack.has(m)){cycles.push(m);return;}if(reached.has(m))return;const n=node.get(m);if(!n){missing.push(m);return;}stack.add(m);for(const i of n.imports)if(i.startsWith("P196."))visit(i);stack.delete(m);reached.add(m);}
 api.subjects.forEach(s=>visit(s.module));eq("graph.reachable",reached.size,node.size);eq("graph.missing",missing,[]);eq("graph.cycles",cycles,[]);
 eq("graph.reported_reachable",[...reached].sort(),api.current_boundary.reachable_from_own);
 for(const r of api.fresh_repair_bindings){eq("repair.selected."+r.module,node.get(r.module)?.source,r.current_source);add("repair.old_consumed."+r.module,consumed.has(r.historical_source.git_blob));add("repair.new_unconsumed."+r.module,!consumed.has(r.current_source.git_blob));add("repair.peer."+r.module,/^[0-9a-f]{40}$/.test(r.closed_source_peer.git_blob));eq("repair.import_unchanged."+r.module,r.imports_unchanged,true);eq("repair.contract_unchanged."+r.module,r.public_contracts_unchanged,true);}
 const actual=api.subjects.find(s=>s.module.endsWith("Actual")),pure=api.subjects.find(s=>s.module.endsWith("Algebra"));
 const own=name=>api.own_declarations.find(d=>d.name===name);
 const retained=(suffix,name)=>api.retained_defining_contracts.find(d=>d.module.endsWith(suffix)&&d.name===name);
 const main=own("caps_phase57_five_seventeen_four69two_seventh69_eight_closed_profile");
 const parentMain=retained("SeventeenNinthActual","caps_phase57_five_seventeen_four69two_seventh69_eight_seventeen_ninth_profile");
 const assumptions=d=>d.full_type.slice(d.full_type.indexOf("(width"),d.full_type.indexOf("\n    ∃")).trim();
 eq("caller.exact",assumptions(main),assumptions(parentMain));eq("caller.metadata",assumptions(main),api.caller.unchanged_assumptions);
 const witnessList=d=>[...d.full_type.matchAll(/∃\s+([^:]+?)\s*:\s*(Fin\s+19|Fin\s+2|Nat)\s*,/g)].flatMap(m=>m[1].trim().split(/\s+/).map(name=>({name,type:m[2].replace(/\s+/g," ")})));
 const witnesses=witnessList(main);eq("witness.count",witnesses.length,105);eq("witness.exact",witnesses,api.witnesses.current);eq("witness.parent",witnesses,witnessList(parentMain));
 const oldProfile=retained("SeventeenNinthActual","OriginalProfile"),newProfile=own("OriginalProfile");
 const header=d=>d.full_declaration.split(" : Prop where")[0].replace(/^structure OriginalProfile/,"").trim();
 eq("profile.parameters",header(newProfile),header(oldProfile));
 const names=witnesses.map(w=>w.name),tuple=names.join(",");
 add("witness.obtain_order",main.full_declaration.includes("obtain ⟨"+tuple+",old⟩"));add("witness.return_order",main.full_declaration.includes("exact ⟨"+tuple+",profile⟩"));
 add("profile.prior_full",newProfile.full_declaration.includes("prior : Terminal69EightSeventhSeventeenNinth.OriginalProfile width rows base "+names.join(" ")));
 for(const a of api.direct_private_helper_bindings){
  const b=whole.get(a.binding_module),t=parsedMap.get(a.target_module+"::"+a.target_name);
  add("alias.binding."+a.alias,b?.full_source.includes(a.full_binding));eq("alias.target."+a.alias,a.target_declaration,t);
  eq("alias.use_source."+a.alias,a.use_source,actual.source);eq("alias.local."+a.alias,a.local_declaration,own(a.local_alias));
  add("alias.local_body."+a.alias,a.local_declaration.full_declaration.includes(a.alias));
  for(const [ridx,route] of [a.import_route,a.target_import_route].entries())for(let j=0;j+1<route.length;j++)add("alias.route."+a.alias+"."+ridx+"."+j,node.get(route[j])?.imports.includes(route[j+1]));
  eq("alias.entry."+a.alias,a.import_route[0],actual.module);eq("alias.binding_end."+a.alias,a.import_route.at(-1),a.binding_module);eq("alias.target_end."+a.alias,a.target_import_route.at(-1),a.target_module);
 }
 const spans=[
  [
    "prior.complete",
    "prior : Terminal69EightSeventhSeventeenNinth.FutureProfile"
  ],
  [
    "width11.from14",
    "(scalar67_fourteen_disjoint base hb) (fourteen.symm.trans tail)"
  ],
  [
    "width11.internal",
    "have hw10 : 10≤width := old.prior.prior.width_ten"
  ],
  [
    "earlier.inverse",
    "old.source_final.1.symm.trans old.prior.image66"
  ],
  [
    "image66.exact",
    "(image66_eleventh p66 t66 r66 u66 v66 G66.val"
  ],
  [
    "image67.lowone",
    "[11,8,10,9,15,8,10,3,10,14,z67next]"
  ],
  [
    "image68.lowzero",
    "[3,18,1,0,11,18,0,8,1,9,y68next]"
  ],
  [
    "old67.zero",
    "old.prior.F67cut.symm.trans old.source_final.2.1"
  ],
  [
    "old68.zero",
    "old.prior.F68cut.symm.trans old.source_final.2.2.2"
  ],
  [
    "old69.zero",
    "old.prior.F69cut.symm.trans old.selected.2.1"
  ],
  [
    "same66.link",
    "rw [←old.prior.F66cut,←G66cut] at link66"
  ],
  [
    "same67.link",
    "link67.symm.trans zero67"
  ],
  [
    "same68.link",
    "link68.symm.trans zero68"
  ],
  [
    "same69.link",
    "link69.symm.trans zero69"
  ],
  [
    "new66.bound",
    "eleventh67_lower t66 r66 u66 v66 G66.val uvalues ext66.2"
  ],
  [
    "forced.values",
    "forced : z67next=9 ∧ G67.val=0 ∧ y68next=9 ∧ G68.val=0"
  ],
  [
    "last.eighteen",
    "last_eighteen : x69next=18"
  ],
  [
    "image.retained",
    "have out := image68next\n    rw [forced.2.2.1,forced.2.2.2] at out"
  ],
  [
    "new.nats",
    "∃ v66 z67eleventh y68eleventh x69tenth : Nat,"
  ],
  [
    "new.bits",
    "∃ G66 G67 G68 G69 : Fin 2,"
  ],
  [
    "public.not8",
    "not_eight : (Q rows base 69).getD 6 0≠8"
  ],
  [
    "actual.impossible",
    "col.image66 col.link67 col.image67 col.link68 col.image68 col.link69"
  ]
];
 for(const[id,s]of spans)add("binding."+id,actual.full_source.includes(s));
 for(const c of api.derivation_body.actual_cuts)add("cut."+c.witness,actual.full_source.includes(c.witness+"cut : "+c.witness+".val=H rows base "+c.row+" "+c.cut));
 for(const c of api.derivation_body.forward_crops){const needle="width rows hc base hb "+c.row+" (by decide) (by decide) "+c.input+" (by decide) hw"+c.input+" "+c.output+" (by decide)";add("crop."+c.row+"."+c.input+"."+c.output,actual.full_source.includes(needle));}
 eq("addition.count",addition.operations.length,2);eq("addition.oldfiles",addition.existing_sources_changed,[]);
 for(const op of addition.operations){const s=api.subjects.find(s=>s.relative_source===op.path);add("addition.path."+op.path,!!s);eq("addition.before."+op.path,op.before,null);eq("addition.after."+op.path,op.after,s?.full_source);eq("addition.pin."+op.path,op.after_identity,s?.source);eq("addition.reverse."+op.path,op.reverse.only_if_identity,s?.source);eq("addition.audits."+op.path,op.audits,s?.audits);}

 eq("parent.immediate_review_pending",api.parents.independent_peer_status,"PENDING_FOR_IMMEDIATE_NINTH_PAIR");
 eq("parent.sources",api.parents.subjects,parent.subjects.map(s=>({module:s.module,source:s.source})));
 eq("parent.source_ancestor_review",api.parents.inherited_parent_authorities.independent_peer_index_body.status,"CLOSED_NO_AMENDMENT_SOURCE_ONLY");
 eq("parent.source_ancestor_findings",api.parents.inherited_parent_authorities.independent_peer_review_body.result.open_findings,0);
 for(const [key,v]of Object.entries(api.execution))eq("execution."+key,v,false);
 eq("witness.conditional_nat",api.witnesses.conditional_new_nat.length,4);
 eq("witness.conditional_bits",api.witnesses.conditional_new_bits.length,4);
 eq("witness.retained_nat",api.witnesses.conditional_retained_nat,parent.witnesses.conditional_new_nat);
 eq("witness.retained_bits",api.witnesses.conditional_retained_bits,parent.witnesses.conditional_new_bits.map(x=>x.witness));
 eq("witness.total_new",api.witnesses.total_conditional_new,8);
 eq("witness.total_local",api.witnesses.total_conditional_at_this_profile,36);
 eq("witness.parents_retained",api.witnesses.retained_parent_history,parent.witnesses);
 eq("counts.audits",api.counts.audits,14);eq("counts.contracts",api.selected_defining_contracts.length,47);
 eq("counts.aliases",api.direct_private_helper_bindings.length,3);
 const exclusion=own("caps_phase57_five_seventeen_four69two_seventh69_eight_excluded");
 add("exclusion.only_eight_added",exclusion.full_type.includes(api.caller.unchanged_assumptions.slice(0,-1).trimEnd()+"\n    (eight : (Q rows base 69).getD 6 0=8) : False"));
 const oldConditionalNames=[...api.witnesses.conditional_retained_nat,...api.witnesses.conditional_retained_bits];
 const newConditionalNames=[...api.witnesses.conditional_new_nat,...api.witnesses.conditional_new_bits.map(x=>x.witness)];
 const original=own("profile_original").full_declaration;
 add("conditional.original_obtain",original.includes("obtain ⟨"+oldConditionalNames.join(",")+",ninth⟩ := old.columns eight"));
 add("conditional.return_order",original.includes("exact ⟨"+[...oldConditionalNames,...newConditionalNames].join(",")+",col⟩"));
 return {schema:"P196_P69_EIGHT_ELEVENTH_AUTHOR_TEXT_CHECKS_V1",scope:"Only source text, content identity, declaration/import/interface/caller/witness bindings. No source/Lean/certificate/classifier execution.",count:checks.length,failed:checks.filter(c=>!c.ok),checks};
}
