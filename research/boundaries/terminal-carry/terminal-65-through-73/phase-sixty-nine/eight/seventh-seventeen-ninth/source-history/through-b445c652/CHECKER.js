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





function auditSeventeenNinthPacket(api,parent,addition){
 const checks=[],add=(id,ok,detail)=>{checks.push({id,ok:!!ok,...(!ok?{detail}: {})});};
 const eq=(id,x,y)=>add(id,JSON.stringify(x)===JSON.stringify(y),{actual:x,expected:y});
 const bytes=t=>unescape(encodeURIComponent(t)).length;
 const identity=(id,raw,pin)=>{eq(id+".git",gitBlobText(raw),pin.git_blob);eq(id+".bytes",bytes(raw),pin.bytes);eq(id+".sha256",sha256Text(raw),pin.sha256);};
 const imports=raw=>[...raw.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]);
 const audits=raw=>raw.split("\n").filter(l=>l.startsWith("#print axioms "));
 const normDecl=d=>{if(d.name==="norm"&&d.full_type.includes("\n  |"))d.full_type=d.full_type.split("\n  |")[0];return d;};
 const whole=new Map(api.whole_sources.map(s=>[s.module,s]));
 const node=new Map(api.current_boundary.nodes.map(n=>[n.module,n]));
 eq("own.count",api.subjects.length,2);eq("whole.count",whole.size,43);eq("graph.nodes",node.size,577);
 for(const s of api.whole_sources){identity("whole."+s.module,s.full_source,s.source);eq("whole.imports."+s.module,imports(s.full_source),s.imports);eq("whole.graphpin."+s.module,s.source,node.get(s.module)?.source);}
 for(const s of parent.whole_sources){eq("parent.body."+s.module,whole.get(s.module)?.full_source,s.full_source);eq("parent.pin."+s.module,whole.get(s.module)?.source,s.source);}
 for(const s of api.subjects){
  identity("own."+s.module,s.full_source,s.source);eq("own.whole."+s.module,s.full_source,whole.get(s.module)?.full_source);
  eq("own.imports."+s.module,imports(s.full_source),s.imports);eq("own.audits."+s.module,audits(s.full_source),s.audits);
  eq("own.path."+s.module,s.relative_source,s.module.replaceAll(".","/")+".lean");
  eq("own.options."+s.module,s.full_source.split("\n").filter(l=>l.startsWith("set_option ")),s.options);
  add("own.no_proof_escape."+s.module,!/\b(?:sorry|admit|native_decide|unsafe)\b/.test(s.full_source));add("own.no_axiom_decl."+s.module,!/^axiom\b/m.test(s.full_source));
  add("own.closed_namespace."+s.module,s.full_source.endsWith("end W20ScalarT240.Terminal69EightSeventhSeventeenNinth\n"));
  add("own.status."+s.module,s.status==="SOURCE_ONLY_UNCOMPILED_OUTSIDE_NATIVE60");
 }
 const allParsed=api.whole_sources.flatMap(s=>parseLeanText(s.full_source,s.module,s.source).map(normDecl));
 const parsedMap=new Map(allParsed.map(d=>[d.module+"::"+d.name,d]));
 eq("own.declaration_count",api.own_declarations.length,59);eq("retained.declaration_count",api.retained_defining_contracts.length,614);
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
 eq("edge.project_count",api.current_boundary.edges.filter(e=>e.kind==="project").length,1202);eq("edge.sdk_count",api.current_boundary.edges.filter(e=>e.kind==="sdk").length,31);
 eq("status.counts",status,api.current_boundary.counts.statuses);
 const reached=new Set(),stack=new Set(),cycles=[],missing=[];
 function visit(m){if(stack.has(m)){cycles.push(m);return;}if(reached.has(m))return;const n=node.get(m);if(!n){missing.push(m);return;}stack.add(m);for(const i of n.imports)if(i.startsWith("P196."))visit(i);stack.delete(m);reached.add(m);}
 api.subjects.forEach(s=>visit(s.module));eq("graph.reachable",reached.size,node.size);eq("graph.missing",missing,[]);eq("graph.cycles",cycles,[]);
 eq("graph.reported_reachable",[...reached].sort(),api.current_boundary.reachable_from_own);
 for(const r of api.fresh_repair_bindings){eq("repair.selected."+r.module,node.get(r.module)?.source,r.current_source);add("repair.old_consumed."+r.module,consumed.has(r.historical_source.git_blob));add("repair.new_unconsumed."+r.module,!consumed.has(r.current_source.git_blob));add("repair.peer."+r.module,/^[0-9a-f]{40}$/.test(r.closed_source_peer.git_blob));eq("repair.import_unchanged."+r.module,r.imports_unchanged,true);eq("repair.contract_unchanged."+r.module,r.public_contracts_unchanged,true);}
 const actual=api.subjects.find(s=>s.module.endsWith("Actual")),pure=api.subjects.find(s=>s.module.endsWith("Algebra"));
 const own=name=>api.own_declarations.find(d=>d.name===name);
 const retained=(suffix,name)=>api.retained_defining_contracts.find(d=>d.module.endsWith(suffix)&&d.name===name);
 const main=own("caps_phase57_five_seventeen_four69two_seventh69_eight_seventeen_ninth_profile");
 const parentMain=retained("SeventeenSourceActual","caps_phase57_five_seventeen_four69two_seventh69_eight_seventeen_source_profile");
 const assumptions=d=>d.full_type.slice(d.full_type.indexOf("(width"),d.full_type.indexOf("\n    ∃")).trim();
 eq("caller.exact",assumptions(main),assumptions(parentMain));eq("caller.metadata",assumptions(main),api.caller.unchanged_assumptions);
 const witnessList=d=>[...d.full_type.matchAll(/∃\s+([^:]+?)\s*:\s*(Fin\s+19|Fin\s+2|Nat)\s*,/g)].flatMap(m=>m[1].trim().split(/\s+/).map(name=>({name,type:m[2].replace(/\s+/g," ")})));
 const witnesses=witnessList(main);eq("witness.count",witnesses.length,105);eq("witness.exact",witnesses,api.witnesses.current);eq("witness.parent",witnesses,witnessList(parentMain));
 const oldProfile=retained("SeventeenSourceActual","OriginalProfile"),newProfile=own("OriginalProfile");
 const header=d=>d.full_declaration.split(" : Prop where")[0].replace(/^structure OriginalProfile/,"").trim();
 eq("profile.parameters",header(newProfile),header(oldProfile));
 const names=witnesses.map(w=>w.name),tuple=names.join(",");
 add("witness.obtain_order",main.full_declaration.includes("obtain ⟨"+tuple+",old⟩"));add("witness.return_order",main.full_declaration.includes("exact ⟨"+tuple+",profile⟩"));
 add("profile.prior_full",newProfile.full_declaration.includes("prior : Terminal69EightSeventhSeventeenSource.OriginalProfile width rows base "+names.join(" ")));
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
    "ninth.source3",
    "high_source67 : H rows base 67 8=1"
  ],
  [
    "ninth.selected",
    "selected : m67=10 ∧ B67.val=1 ∧ n68=1 ∧ (Q rows base 69).getD 7 0=9"
  ],
  [
    "ninth.earlier",
    "earlier66 : r66=8 ∨ r66=17"
  ],
  [
    "ninth.two_tails",
    "scalar66_67_disjoint base r66 hb earlier tail66"
  ],
  [
    "tenth.same66",
    "rw [←old.D66cut,←F66cut] at link66"
  ],
  [
    "tenth.same67",
    "link67.symm.trans old.selected.2.1"
  ],
  [
    "tenth.same68",
    "rw [←old.C68cut,←F68cut] at link68"
  ],
  [
    "tenth.same69",
    "link69.symm.trans old.high69eight"
  ],
  [
    "tenth.upper",
    "upper69 : x69≤11"
  ],
  [
    "future.old70",
    "link70.symm.trans forced.high70_eight"
  ],
  [
    "future.old71",
    "link71.symm.trans forced.high71_eight"
  ],
  [
    "future.old73",
    "link73.symm.trans forced.high73_seven"
  ],
  [
    "future.old75",
    "link75.symm.trans forced.high75_seven"
  ],
  [
    "future.forced",
    "forced : Terminal69EightSeventhSeventeenFuture.ForcedRows width rows base"
  ],
  [
    "future.incoming",
    "old.link67 old.image67 (selected.1.symm.trans old.image68)"
  ],
  [
    "trap.source66",
    "[11,15,4,5,9,18,p,t,8,9]"
  ],
  [
    "trap.same_edge65",
    "actual_edge width rows hc (base+65)"
  ],
  [
    "trap.same_edge66",
    "actual_edge width rows hc (base+66)"
  ],
  [
    "trap.accepted",
    "ShiftedColumnTrap.shifted_no_trap width (base+66)"
  ],
  [
    "trap.low",
    "10 (by decide) hw10 low66 high66"
  ],
  [
    "trap.previous",
    "rw [value66,high66]"
  ],
  [
    "original.source3",
    "hi.source.svalue.trans (old.source67_three eight)"
  ],
  [
    "original.source8",
    "hi.source.evalue.trans (old.source68_eight eight)"
  ],
  [
    "original.source66",
    "root.columns.q66 entry67 entry68 (old.source67_cut_one eight) old69.1 old69.2"
  ],
  [
    "original.same69",
    "hi.rvalue.trans ninth.selected.2.2.2"
  ],
  [
    "conditional.nats",
    "∃ t66 r66 m67 n68new u66 z67 p68next x69 y70new z71new w72new t73new u74new v75new : Nat,"
  ],
  [
    "conditional.bits",
    "∃ A66 D66 B67 C68 F66 F67 F68 F69 F70 F71 F72 F73 F74 F75 : Fin 2,"
  ],
  [
    "final.source",
    "source_final : z67=14 ∧ F67.val=0 ∧ p68=9 ∧ F68.val=0"
  ]
];
 for(const[id,s]of spans)add("binding."+id,actual.full_source.includes(s));
 for(const c of api.derivation_body.actual_cuts)add("cut."+c.witness,actual.full_source.includes(c.witness+"cut : "+c.witness+".val=H rows base "+c.row+" "+c.cut));
 for(const c of api.derivation_body.forward_crops){const needle="width rows hc base hb "+c.row+" (by decide) (by decide) "+c.input+" (by decide) hw"+c.input+" "+c.output+" (by decide)";add("crop."+c.row+"."+c.input+"."+c.output,actual.full_source.includes(needle));}
 eq("addition.count",addition.operations.length,2);eq("addition.oldfiles",addition.existing_sources_changed,[]);
 for(const op of addition.operations){const s=api.subjects.find(s=>s.relative_source===op.path);add("addition.path."+op.path,!!s);eq("addition.before."+op.path,op.before,null);eq("addition.after."+op.path,op.after,s?.full_source);eq("addition.pin."+op.path,op.after_identity,s?.source);eq("addition.reverse."+op.path,op.reverse.only_if_identity,s?.source);eq("addition.audits."+op.path,op.audits,s?.audits);}
 add("parent.peer.closed",api.parents.independent_peer_index_body.status==="CLOSED_NO_AMENDMENT_SOURCE_ONLY");eq("parent.peer.findings",api.parents.independent_peer_review_body.result.open_findings,0);
 eq("parent.peer.sources",api.parents.independent_peer_review_body.subjects.map(s=>s.source),api.parents.subjects.map(s=>s.source));
 for(const [key,v]of Object.entries(api.execution))eq("execution."+key,v,false);

 const projection=own("forced_rows_of_prior");
 const supplier=retained("SeventeenFutureActual","caps_phase57_five_seventeen_four69two_seventh69_eight_seventeen_forced_rows");
 const projectionBody=projection.full_declaration.split(":= by\n")[1].trim();
 add("forced_rows.exact_prior_projection",supplier.full_declaration.includes(projectionBody));
 eq("witness.conditional_nat",api.witnesses.conditional_new_nat.length,14);
 eq("witness.conditional_bits",api.witnesses.conditional_new_bits.length,14);
 eq("witness.total_new",api.witnesses.total_conditional_new,28);
 eq("witness.parents_retained",api.witnesses.retained_parent_history,parent.witnesses);
 eq("counts.audits",api.counts.audits,38);eq("counts.contracts",api.selected_defining_contracts.length,42);
 eq("counts.aliases",api.direct_private_helper_bindings.length,4);
 add("trap.accepted_authority",node.get("P196.W20ScalarT240.ShiftedColumnTrap")?.status==="ACCEPTED1038_RESTORE_ONLY");
 return {schema:"P196_SOURCE3_NINTH_AUTHOR_TEXT_CHECKS_V1",scope:"Only source text, content identity, declaration/import/interface/caller/witness bindings. No source/Lean/certificate/classifier execution.",count:checks.length,failed:checks.filter(c=>!c.ok),checks};
}
