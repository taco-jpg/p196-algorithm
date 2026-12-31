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






function checkSixEighthSevenPacket(api, inputs) {
  const rows = [];
  function ck(name, pass, detail) {
    rows.push({name, pass: !!pass, ...(detail === undefined ? {} : {detail})});
  }
  const B = s => unescape(encodeURIComponent(s)).length;
  const eq = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  function checkPin(label, raw, pin) {
    ck(label+".bytes", B(raw)===pin.bytes);
    ck(label+".sha256", sha256Text(raw)===pin.sha256);
    ck(label+".git_blob", gitBlobText(raw)===pin.git_blob);
  }
  const sourceMap = new Map(api.whole_sources.map(s=>[s.module,s]));
  const nodes = new Map(api.current_boundary.nodes.map(n=>[n.module,n]));
  const ownModules = new Set(api.subjects.map(s=>s.module));
  ck("unique.whole_modules",sourceMap.size===api.whole_sources.length);
  ck("unique.boundary_modules",nodes.size===api.current_boundary.nodes.length);
  ck("baseline.accepted_count",inputs.registry.length===1038);
  ck("baseline.consumed_count",inputs.ledger.count===710&&inputs.ledger.consumed_source_ids.length===710);
  ck("baseline.consume_unique",new Set(inputs.ledger.consumed_source_ids).size===710);
  const reg=new Map(inputs.registry.map(r=>[r.module,r]));
  const selected=new Map(inputs.selection.subjects.map(r=>[r.module,r]));
  const consumed=new Set(inputs.ledger.consumed_source_ids);
  for(const s of api.whole_sources) {
    checkPin("whole."+s.module,s.full_source,s.source);
    ck("whole.imports."+s.module,eq(s.imports,[...s.full_source.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1])));
    const n=nodes.get(s.module);
    if(n){ck("whole.selected_source."+s.module,eq(s.source,n.source));}
    else ck("whole.context_only."+s.module,s.role_in_current_packet==="SUPPORTING_HISTORICAL_WHOLE_SOURCE");
  }
  for(const s of api.subjects) {
    ck("subject.whole."+s.module,sourceMap.get(s.module)?.full_source===s.full_source);
    checkPin("subject."+s.module,s.full_source,s.source);
    ck("subject.path."+s.module,s.relative_source===s.module.replaceAll(".","/")+".lean");
    ck("subject.imports."+s.module,eq(s.imports,[...s.full_source.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1])));
    ck("subject.options."+s.module,eq(s.options,[...s.full_source.matchAll(/^set_option\s+.*$/gm)].map(m=>m[0])));
    ck("subject.audits."+s.module,eq(s.literal_ordered_audits,[...s.full_source.matchAll(/^#print axioms\s+.*$/gm)].map(m=>m[0])));
    ck("subject.audit_names."+s.module,eq(s.audits,[...s.full_source.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1])));
    ck("subject.no_admitted_holes."+s.module,!/\b(?:sorry|admit|native_decide|unsafe)\b/.test(s.full_source));
    ck("subject.outside_native60."+s.module,!selected.has(s.module));
    ck("subject.not_consumed."+s.module,!consumed.has(s.source.git_blob));
    ck("subject.not_accepted."+s.module,!reg.has(s.module));
  }
  for(const [label,records]of[["own",api.own_declarations],["retained",api.retained_defining_contracts]]){
    const keys=records.map(d=>d.module+"#"+d.name);
    ck(label+".unique_declarations",new Set(keys).size===keys.length);
    for(const d of records){
      const id=label+"."+d.module+"#"+d.name,src=sourceMap.get(d.module);
      ck(id+".source_present",!!src);
      ck(id+".source_pin",!!src&&eq(src.source,d.source));
      ck(id+".full_body_present",!!src&&src.full_source.includes(d.full_declaration.trimEnd()));
      ck(id+".header_nonempty",typeof d.full_type==="string"&&d.full_type.trim().length>0);
      ck(id+".literal_header",d.full_declaration.startsWith(d.full_type));
      checkPin(id+".body",d.full_declaration,d.declaration_identity);
      ck(id+".virtual_qualification",d.declaration_identity.kind==="VIRTUAL_CONTENT_ID_FULL_BODY_EMBEDDED");
    }
  }
  const decls=new Map(api.retained_defining_contracts.concat(api.own_declarations).map(d=>[d.module+"#"+d.name,d]));
  for(const d of api.direct_supplier_contracts){
    ck("direct."+d.qualified_name,eq(d,decls.get(d.module+"#"+d.name)));
  }
  for(const s of api.subjects) {
    const parsed=parseLeanText(s.full_source,s.module,s.source);
    ck("own_exact_extraction."+s.module,eq(parsed,api.own_declarations.filter(d=>d.module===s.module)));
    for(const name of s.audits)ck("audit_decl."+s.module+"#"+name,parsed.some(d=>d.name===name));
  }
  const statusCounts={};
  for(const n of nodes.values()){
    statusCounts[n.status]=(statusCounts[n.status]??0)+1;
    if(n.status==="ACCEPTED1038_RESTORE_ONLY"){
      const r=reg.get(n.module);
      ck("accepted.source."+n.module,!!r&&eq(n.source,r.source));
      ck("accepted.imports."+n.module,!!r&&eq(n.imports,r.imports));
      ck("accepted.object."+n.module,!!r&&eq(n.authority.object,r.object));
      ck("accepted.destination."+n.module,!!r&&n.authority.destination===r.destination);
    } else if(["SELECTED_NATIVE60_OUTCOME_NOT_YET_RECONCILED","ORIGINAL60_CONSUMED_REJECTED_HELD_REPAIR_PENDING"].includes(n.status)){
      const s=selected.get(n.module);
      ck("selected60.source."+n.module,!!s&&eq(n.source,s.source));
      ck("selected60.imports."+n.module,!!s&&eq(n.imports,s.imports));
      ck("selected60.index."+n.module,!!s&&n.authority.index===s.index);
      ck("selected60.last_adopted_baseline_unadopted."+n.module,!reg.has(n.module)&&!consumed.has(n.source.git_blob));
    } else {
      ck("uninvoked.not_accepted."+n.module,!reg.has(n.module));
      ck("uninvoked.not_selected."+n.module,!selected.has(n.module));
      ck("uninvoked.not_consumed."+n.module,!consumed.has(n.source.git_blob));
    }
  }
  ck("boundary.status_counts",eq(statusCounts,api.current_boundary.counts.statuses));
  const edgeKeys=api.current_boundary.edges.map(e=>e.from+"|"+e.to+"|"+e.kind);
  ck("boundary.edges_unique",new Set(edgeKeys).size===edgeKeys.length);
  const expected=[];
  for(const n of nodes.values())for(const i of n.imports)expected.push(n.module+"|"+i+"|"+(i.startsWith("P196.")?"project":"sdk"));
  ck("boundary.edges_complete",eq([...expected].sort(),[...edgeKeys].sort()));
  const order=new Map(api.current_boundary.topological_modules.map((m,i)=>[m,i]));
  ck("boundary.topological_covers",order.size===nodes.size);
  for(const e of api.current_boundary.edges){
    ck("edge.source."+e.from+"->"+e.to,nodes.has(e.from));
    if(e.kind==="project"){
      ck("edge.target."+e.from+"->"+e.to,nodes.has(e.to));
      ck("edge.topological."+e.from+"->"+e.to,order.get(e.to)<order.get(e.from));
    }else ck("edge.sdk."+e.from+"->"+e.to,api.current_boundary.sdk_modules.includes(e.to));
  }
  const reachable=new Set();
  function visit(m){if(reachable.has(m))return;reachable.add(m);for(const i of nodes.get(m)?.imports??[])if(i.startsWith("P196."))visit(i);}
  for(const s of api.subjects)visit(s.module);
  ck("boundary.reachable_exact",reachable.size===nodes.size&&[...nodes.keys()].every(m=>reachable.has(m)));
  ck("boundary.no_missing",api.current_boundary.missing.length===0);
  ck("boundary.no_cycles",api.current_boundary.cycles.length===0);
  for(const a of api.direct_private_helper_bindings){
    const bind=sourceMap.get(a.binding_module),target=sourceMap.get(a.target_module),use=sourceMap.get(a.use_module);
    ck("alias.binding."+a.alias,!!bind&&bind.full_source.includes(a.full_binding));
    ck("alias.binding_pin."+a.alias,!!bind&&eq(bind.source,a.binding_source));
    ck("alias.target_pin."+a.alias,!!target&&eq(target.source,a.target_source));
    ck("alias.target_body."+a.alias,!!target&&target.full_source.includes(a.target_declaration.full_declaration.trimEnd()));
    ck("alias.local."+a.alias,!!use&&use.full_source.includes(a.local_declaration.full_declaration.trimEnd()));
    ck("alias.local_pin."+a.alias,!!use&&eq(use.source,a.use_source));
    for(const [type,p]of[["binding",a.import_route],["target",a.target_import_route]]){
      ck("alias.route_start."+type+"."+a.alias,p[0]===a.use_module);
      ck("alias.route_end."+type+"."+a.alias,p.at(-1)===(type==="binding"?a.binding_module:a.target_module));
      for(let i=0;i+1<p.length;i++)ck("alias.route_edge."+type+"."+a.alias+"."+i,nodes.get(p[i])?.imports.includes(p[i+1]));
    }
  }
  const correction=api.specification_correction.complete_inverse_body;
  checkPin("retired_pure",correction.full_old_source,correction.old_pure);
  checkPin("corrected_pure",correction.full_current_source,correction.current_pure);
  let cur=correction.full_old_source;
  for(const [i,op]of correction.operations.entries()){
    ck("pure_delta.old."+i,cur.slice(op.offset_utf16,op.offset_utf16+op.old.length)===op.old);
    ck("pure_delta.bytes."+i,B(cur.slice(0,op.offset_utf16))===op.offset_bytes);
    cur=cur.slice(0,op.offset_utf16)+op.replacement+cur.slice(op.offset_utf16+op.old.length);
  }
  ck("pure_delta.forward",cur===correction.full_current_source);
  for(const [i,op]of correction.inverse_operations.entries()){
    ck("pure_inverse.old."+i,cur.slice(op.offset_utf16,op.offset_utf16+op.old.length)===op.old);
    ck("pure_inverse.bytes."+i,B(cur.slice(0,op.offset_utf16))===op.offset_bytes);
    cur=cur.slice(0,op.offset_utf16)+op.replacement+cur.slice(op.offset_utf16+op.old.length);
  }
  ck("pure_delta.reverse",cur===correction.full_old_source);
  const oldDecl=parseLeanText(correction.full_old_source),newDecl=parseLeanText(correction.full_current_source);
  ck("pure.headers_names",eq(oldDecl.map(d=>d.name),newDecl.map(d=>d.name)));
  for(let i=0;i<oldDecl.length;i++){
    const a=oldDecl[i],b=newDecl[i];
    if(a.name==="nine_middle"){
      ck("pure.nine_middle.only_missing_gate",b.full_type.replace(" (source_gate : (y+c)/10=1)\n    (gate"," (gate")===a.full_type);
      ck("pure.nine_middle.proof_identical",a.full_declaration.slice(a.full_declaration.indexOf(":= by"))===b.full_declaration.slice(b.full_declaration.indexOf(":= by")));
    } else {
      ck("pure.unchanged_type."+a.name,a.full_type===b.full_type);
      if(a.name!=="nine_impossible")ck("pure.unchanged_body."+a.name,a.full_declaration===b.full_declaration);
      else ck("pure.nine_impossible.only_existing_gate",b.full_declaration.replace("hc hd image71 gate71 gate72","hc hd image71 gate72")===a.full_declaration);
    }
  }
  ck("pure.audits_identical",eq([...correction.full_old_source.matchAll(/^#print axioms.*$/gm)].map(m=>m[0]),api.subjects[0].literal_ordered_audits));
  ck("pure.imports_identical",eq([...correction.full_old_source.matchAll(/^import.*$/gm)].map(m=>m[0]),api.subjects[0].imports.map(m=>"import "+m)));
  ck("pure.options_identical",eq([...correction.full_old_source.matchAll(/^set_option.*$/gm)].map(m=>m[0]),api.subjects[0].options));
  const completion=api.actual_completion.whole_inverse_body;
  checkPin("partial_actual",completion.full_old_source,completion.old_partial);
  checkPin("current_actual",completion.full_current_source,completion.current_actual);
  cur=completion.full_old_source;
  for(const [i,op]of completion.operations.entries()){
    ck("actual_delta.old."+i,cur.slice(op.offset_utf16,op.offset_utf16+op.old.length)===op.old);
    ck("actual_delta.bytes."+i,B(cur.slice(0,op.offset_utf16))===op.offset_bytes);
    cur=cur.slice(0,op.offset_utf16)+op.replacement+cur.slice(op.offset_utf16+op.old.length);
  }
  ck("actual_delta.forward",cur===completion.full_current_source);
  for(const [i,op]of completion.inverse_operations.entries()){
    ck("actual_inverse.old."+i,cur.slice(op.offset_utf16,op.offset_utf16+op.old.length)===op.old);
    ck("actual_inverse.bytes."+i,B(cur.slice(0,op.offset_utf16))===op.offset_bytes);
    cur=cur.slice(0,op.offset_utf16)+op.replacement+cur.slice(op.offset_utf16+op.old.length);
  }
  ck("actual_delta.reverse",cur===completion.full_old_source);
  for(const s of inputs.additions.subjects){
    checkPin("addition."+s.module,s.full_source,s.source);
    ck("addition.forward."+s.module,s.addition.old===""&&s.addition.replacement===s.full_source);
    ck("addition.reverse."+s.module,s.inverse.old===s.full_source&&s.inverse.replacement==="");
  }
  const actual=api.subjects[1].full_source,pure=api.subjects[0].full_source;
  const actualDecl=api.own_declarations.filter(d=>d.module===api.subjects[1].module),dm=new Map(actualDecl.map(d=>[d.name,d]));
  const argNames=api.witnesses.witness_order.map(x=>x.name),argString=argNames.join(" ");
  ck("witness.original_count",argNames.length===105);
  ck("witness.parent_ninth_exact",eq(api.witnesses.witness_order,inputs.ninth.witnesses.current));
  ck("witness.parent_future_exact",eq(api.witnesses.witness_order,inputs.future.witnesses.witness_order));
  ck("witness.original_profile_prior",dm.get("OriginalProfile").full_declaration.includes("prior : Terminal69SixSeventhNinthAncestry.OriginalProfile width rows base "+argString));
  ck("witness.original_profile_future",dm.get("OriginalProfile").full_declaration.includes("future : Terminal69SixSeventhFuturePorts.OriginalProfile width rows base "+argString));
  ck("witness.same_parent_future_construction",dm.get("profile_original").full_declaration.includes("width rows base "+argString+" old.prior"));
  ck("witness.public_tuple_retained",actual.includes("exact ⟨"+argNames.join(",")+",profile⟩"));
  ck("caller.assumptions_identical",api.caller.unchanged_assumptions===inputs.ninth.caller.unchanged_assumptions);
  for(const d of actualDecl.filter(d=>d.name.startsWith("caps_"))){
    const start=d.full_type.indexOf("(width"),end=d.full_type.indexOf(" :\n");
    ck("caller.exact_assumptions."+d.name,d.full_type.slice(start,end).trim()===api.caller.unchanged_assumptions);
  }
  ck("caller.no_extra_public_premises",api.caller.extra_public_premises===0);
  const cp=dm.get("ColumnProfile").full_declaration,pc=dm.get("profile_columns").full_declaration;
  for(const t of api.witnesses.fresh_rows){
    const s=t.s,x="x"+s,F="F"+s,k=t.k,r=t.r;
    ck("row.value."+s,cp.includes(x+"value : "+x+"=(Q rows base "+s+").getD "+t.n+" 0"));
    ck("row.cut."+s,cp.includes(F+"cut : "+F+".val=H rows base "+s+" "+k));
    ck("row.literal."+s,cp.includes("q"+s+" : (Q rows base "+s+").take "+k+"="+t.q));
    ck("row.forward_source."+s,cp.includes("(step "+s+" ((Q rows base "+s+").take "+k+") "+F+".val).take "+r));
    ck("row.forward_target."+s,cp.includes("forward"+s+" : (Q rows base "+(s+1)+").take "+r+"="));
    ck("row.extension."+s,pc.includes("actual_extend width rows hc base hb "+s+" "+t.n));
    ck("row.extension_source."+s,pc.includes(t.model+" "+t.entry));
    ck("row.actual_forward."+s,pc.includes("width rows hc base hb "+s+" (by decide) (by decide) "+k+" (by decide) hw"+k+" "+r+" (by decide)"));
    ck("row.actual_link."+s,pc.includes("actual_link width rows hc base hb "+s+" "+t.n));
    ck("row.link_cut."+s,pc.includes("H rows base "+s+" "+t.n+"=("+x+"+H rows base "+s+" "+k+")/10"));
    ck("row.link_rewrite."+s,pc.includes("←"+F+"cut"));
    ck("row.constructor_value."+s,pc.includes(x+"value := rfl"));
    ck("row.constructor_cut."+s,pc.includes(F+"cut := "+F+"cut"));
    ck("row.constructor_prefix."+s,pc.includes("q"+s+" := q"+s));
    ck("row.constructor_forward."+s,pc.includes("forward"+s+" := out"+s));
    ck("row.constructor_link."+s,pc.includes("link"+s+" := link"+s));
  }
  ck("width.original_physical_tail",dm.get("source_width_ten").full_declaration.includes("caps_scalar_tail width rows hc (base+68)")&&dm.get("source_width_ten").full_declaration.includes("scalar68_one_disjoint base hb"));
  ck("width.internal_construction",pc.includes("source_width_ten width rows hc base hb hw9 entry68"));
  ck("source_prefix.actual_ninth_one",dm.get("profile_original").full_declaration.includes("earlycol.nvalue.trans chosen.2.2.2"));
  ck("source_prefix.actual_eighth_two",dm.get("profile_original").full_declaration.includes("earlycol.source.svalue.trans chosen.1"));
  ck("late.same_actual_e70_e71",dm.get("profile_original").full_declaration.includes("late.prior.u70value,late.prior.v71value"));
  ck("high75.old_vs_fresh",pc.includes("old.high_shape (old.prior.link75.trans quotient)")&&pc.includes("fourteen_high_bit J75.val J76.val J77.val"));
  ck("branch.nine_gate71_passed",pure.includes("hc hd image71 gate71 gate72"));
  ck("branch.nine_actual_gate71",dm.get("columns_impossible").full_declaration.includes("(col.link71.symm.trans b1)"));
  ck("branch.nine_actual_gate72",dm.get("columns_impossible").full_declaration.includes("(col.link72.symm.trans c1)"));
  ck("branch.nine_actual_gate73",dm.get("columns_impossible").full_declaration.includes("(col.link73.symm.trans d0)"));
  ck("branch.nine_actual_gate75",dm.get("columns_impossible").full_declaration.includes("(col.link75.symm.trans (col.fourteen_high p14))"));
  ck("branch.ten_actual_gate69",dm.get("columns_impossible").full_declaration.includes("(col.link69.symm.trans a1)"));
  ck("branch.ten_actual_gate73",dm.get("columns_impossible").full_declaration.includes("(col.link73.symm.trans d1)"));
  ck("branch.upper_actual68",pc.includes("ninth69_upper x68 F68.val ext68.2"));
  ck("branch.both_cases",dm.get("columns_impossible").full_declaration.includes("rcases col.shape with nine | ten"));
  const diag=api.diagnostic.subject;
  checkPin("diagnostic",diag.full_source,diag.source);
  ck("diagnostic.std_only",eq(diag.imports,["Std"]));
  ck("diagnostic.no_pair_import",!diag.full_source.includes("import P196."));
  ck("diagnostic.exact_old_scalar",diag.full_source.includes("(x+v/10)%10+(x+c)%10"));
  ck("diagnostic.exact_old_universal_claim",diag.full_source.includes("z=original_ninth72 9 y c → (z+d)/10=1 →\n    z=9 ∧ c=1 ∧ d=1"));
  ck("diagnostic.concrete_witness_source",diag.full_source.includes("18=original_ninth72 9 9 0 ∧ (18+0)/10=1"));
  ck("diagnostic.negated_claim_source",diag.full_source.includes("theorem original_nine_middle_claim_false : ¬ OriginalNineMiddleClaim"));
  ck("diagnostic.missing_gate_source",diag.full_source.includes("((9 : Nat)+0)/10≠1"));
  ck("diagnostic.no_evaluation_claim",api.diagnostic.status==="SEPARATE_STD_ONLY_SOURCE_UNCOMPILED_UNINVOKED");

  const overlay=api.original60_known_failures_overlay_body;
  ck("original60.overlay_present",!!overlay);
  ck("original60.known_rejected_count",overlay.known_rejected_suppliers.length===3);
  ck("original60.unreconciled_count",overlay.unreconciled_remaining_selected_suppliers===39);
  ck("original60.no_adoption",overlay.canonical_adoption===false);
  for(const failure of overlay.known_rejected_suppliers){
    const n=nodes.get(failure.module);
    ck("original60.held_status."+failure.index,n?.status==="ORIGINAL60_CONSUMED_REJECTED_HELD_REPAIR_PENDING");
    ck("original60.selected_index."+failure.index,selected.get(failure.module)?.index===failure.index);
    ck("original60.source."+failure.index,eq(n?.source,failure.source));
    ck("original60.rejected."+failure.index,failure.raw_status==="REJECTED"&&failure.exit_code===1);
    ck("original60.join_reports."+failure.index,Object.values(failure.joins).every(x=>x===true));
    for(const [name,r]of Object.entries(failure.records))checkPin("original60."+failure.index+"."+name,r.raw,r.identity);
    const receipt=failure.records["RECEIPT.json"].parsed,marker=failure.records["SOURCE_CONSUMED.json"].parsed;
    ck("original60.receipt_source."+failure.index,["git_blob","bytes","sha256"].every(k=>receipt.source[k]===failure.source[k]));
    ck("original60.receipt_status."+failure.index,receipt.status==="REJECTED"&&receipt.original_invocations===1);
    ck("original60.marker_source."+failure.index,["git_blob","bytes","sha256"].every(k=>marker.target.source[k]===failure.source[k]));
    ck("original60.marker_before_entry."+failure.index,marker.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&marker.reentry_allowed===false);
    ck("original60.stdout."+failure.index,eq(receipt.stdout,{bytes:failure.records["STDOUT.txt"].identity.bytes,sha256:failure.records["STDOUT.txt"].identity.sha256}));
    ck("original60.stderr."+failure.index,eq(receipt.stderr,{bytes:failure.records["STDERR.txt"].identity.bytes,sha256:failure.records["STDERR.txt"].identity.sha256}));
  }

  ck("counts.own",api.counts.own_declarations===api.own_declarations.length);
  ck("counts.retained",api.counts.retained_declarations===api.retained_defining_contracts.length);
  ck("counts.whole",api.counts.whole_sources===api.whole_sources.length);
  ck("counts.audits",api.counts.mathematical_audits===api.subjects.reduce((a,s)=>a+s.audits.length,0));
  ck("counts.diagnostic",api.counts.diagnostic_audits===diag.audits.length);
  ck("no_native",Object.values(api.execution).every(x=>x===false));
  return {schema:"p196.six_eighth7.author_text_checks.v1",status:"TEXT_ONLY_NO_SOURCE_EVALUATION",checks:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),records:rows,qualification:"Only exact text, hashes, metadata, contract/tuple/cut/crop bindings and reversible source deltas are evaluated. No Lean source, finite classifier, model, numerical certificate, provider, compiler or native controller is executed."};
}
