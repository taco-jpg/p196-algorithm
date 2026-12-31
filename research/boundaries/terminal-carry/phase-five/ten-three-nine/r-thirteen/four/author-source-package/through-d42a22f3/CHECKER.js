
function leanMask(s){
 const a=s.split("");let block=0,line=false,str=false,esc=false;
 for(let i=0;i<s.length;i++){
  const c=s[i],n=s[i+1];
  if(line){if(c==="\n")line=false;else a[i]=" ";continue;}
  if(block){if(c==="/"&&n==="-"){a[i]=a[i+1]=" ";block++;i++;continue;}if(c==="-"&&n==="/"){a[i]=a[i+1]=" ";block--;i++;continue;}if(c!=="\n")a[i]=" ";continue;}
  if(str){if(c!=="\n")a[i]=" ";if(esc){esc=false;continue;}if(c==="\\"){esc=true;continue;}if(c==='"')str=false;continue;}
  if(c==="-"&&n==="-"){a[i]=a[i+1]=" ";line=true;i++;continue;}
  if(c==="/"&&n==="-"){a[i]=a[i+1]=" ";block=1;i++;continue;}
  if(c==='"'){a[i]=" ";str=true;}
 }
 return a.join("");
}
function leanHeader(full){
 const m=leanMask(full);let depth=0;
 for(let i=0;i<m.length;i++){
  const c=m[i];
  if("({[⟨⦃".includes(c))depth++;
  else if(")}]⟩⦄".includes(c))depth--;
  if(depth===0&&c===":"&&m[i+1]==="=")return full.slice(0,i).trimEnd();
  if(depth===0&&m.slice(i,i+5)==="where"&&!/[\w']/.test(m[i-1]||"")&&!/[\w']/.test(m[i+5]||""))return full.slice(0,i).trimEnd();
 }
 return full.trimEnd();
}
function extractOwn(module,raw,pin,H){
 const masked=leanMask(raw);
 const namespace=Array.from(masked.matchAll(/^namespace\s+(\S+)/gm)).map(m=>m[1]).join(".");
 const re=/^(?:(private|protected|noncomputable|unsafe)\s+)?(theorem|lemma|def|abbrev|structure|inductive|class)\s+([^\s(:=]+)/gm;
 const found=Array.from(masked.matchAll(re));
 const commands=Array.from(masked.matchAll(/^(?:(?:private|protected|noncomputable|unsafe)\s+)?(?:theorem|lemma|def|abbrev|structure|inductive|class|elab|syntax|macro|namespace|end|open|set_option|attribute|#print|instance)\b/gm)).map(m=>m.index);
 const records=found.map(m=>{
  let end=commands.find(x=>x>m.index)??raw.length;
  const tail=raw.slice(m.index,end);
  const trimComment=tail.search(/\n[ \t]*\n[ \t]*\/--/);
  if(trimComment>=0)end=m.index+trimComment+1;
  const body=raw.slice(m.index,end).trimEnd()+"\n";
  return {module,name:m[3],qualified_name:namespace+"."+m[3],kind:m[2],visibility:m[1]||"public",full_type:leanHeader(body),full_declaration:body,source:pin,declaration_identity:{...H.textPin(body),kind:"VIRTUAL_CONTENT_ID_FULL_BODY_EMBEDDED"},source_start_utf16:m.index};
 });
 return {namespace,records,imports:Array.from(masked.matchAll(/^import\s+(\S+)/gm)).map(m=>m[1]),options:Array.from(raw.matchAll(/^set_option\s+.*$/gm)).map(m=>m[0]),literal_ordered_audits:Array.from(raw.matchAll(/^#print axioms\s+(\S+)/gm)).map(m=>m[1])};
}

function checkR13Four(ctx,H){
 const checks=[];function ck(id,ok,detail=null){checks.push({id,pass:!!ok,detail});}
 const p=ctx.parent,s=ctx.subjects,whole=ctx.whole,retained=ctx.retained,own=s.flatMap(x=>x.declarations),contracts=retained.concat(own);
 const wm=new Map(whole.map(w=>[w.module,w])),nm=new Map(ctx.boundary.nodes.map(n=>[n.module,n]));
 const rm=new Map(ctx.registry.map(n=>[n.module,n])),sm=new Map(ctx.selection.map(n=>[n.module,n])),consumed=new Set(ctx.ledger.consumed_source_ids);
 ck("own.exact_pair",s.length===2&&s[0].source.git_blob==="f0871cb5b12ccc777f7ee194df151a9f0f178abc"&&s[1].source.git_blob==="f67d4bb8669da344f40d7cfeb2edf213ffad5518");
 ck("own.counts",s[0].audits.length===7&&s[1].audits.length===2&&own.length===17);
 for(const sub of s){
  ck("source.pin."+sub.module,H.equal(H.textPin(sub.full_source),sub.source));
  ck("source.options."+sub.module,H.equal(sub.options,["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 8000000","set_option maxRecDepth 100000"]));
  ck("source.no_placeholder."+sub.module,!/\b(?:sorry|admit)\b|^\s*axiom\b/m.test(leanMask(sub.full_source)));
  ck("source.fresh_outside62."+sub.module,!consumed.has(sub.source.git_blob)&&!rm.has(sub.module)&&!sm.has(sub.module));
  const commands=Array.from(sub.full_source.matchAll(/^#print axioms\s+(\S+)/gm)).map(m=>m[1]);
  ck("audits.literal."+sub.module,H.equal(commands,sub.literal_ordered_audits));
  commands.forEach((n,i)=>{const d=sub.declarations.find(d=>d.name===n);ck("audits.public_order."+sub.module+"."+i,!!d&&d.kind==="theorem"&&d.visibility==="public"&&sub.audits[i]===d.qualified_name);});
 }
 for(const w of whole){
  ck("whole.hash."+w.module,H.equal(H.textPin(w.full_source),w.source));
  ck("whole.imports."+w.module,H.equal(Array.from(leanMask(w.full_source).matchAll(/^import\s+(\S+)/gm)).map(m=>m[1]),w.imports));
  ck("whole.graph."+w.module,H.equal(nm.get(w.module)?.source,w.source));
 }
 for(const c of contracts){
  const w=wm.get(c.module),key=c.module+"."+c.name,hp=H.textPin(c.full_declaration);
  ck("contract.body."+key,!!w&&w.full_source.slice(c.source_start_utf16,c.source_start_utf16+c.full_declaration.length)===c.full_declaration&&H.equal(w.source,c.source));
  ck("contract.fulltype."+key,c.full_declaration.trim().length>0&&c.full_type.trim().length>0&&c.full_declaration.startsWith(c.full_type));
  ck("contract.identity."+key,hp.git_blob===c.declaration_identity.git_blob&&hp.bytes===c.declaration_identity.bytes&&hp.sha256===c.declaration_identity.sha256);
 }
 for(const c of ctx.direct)ck("direct.retained."+c.qualified_name,retained.some(d=>d.qualified_name===c.qualified_name&&H.equal(d,c)));
 for(const a of ctx.bindings){
  const b=wm.get(a.binding_module),t=wm.get(a.target_module);
  ck("alias.elaborator."+a.local_alias,!!b&&b.full_source.includes(a.full_binding)&&H.equal(b.source,a.binding_source));
  ck("alias.target."+a.local_alias,!!t&&t.full_source.includes(a.target_declaration.full_declaration)&&H.equal(t.source,a.target_source)&&a.target_declaration.visibility==="private"&&a.full_binding.includes("Lean.mkPrivateNameCore"));
  ck("alias.local."+a.local_alias,a.local_declaration.module===s[1].module&&s[1].full_source.includes(a.local_declaration.full_declaration)&&a.local_declaration.full_declaration.includes(a.alias));
 }
 for(const x of ctx.inheritedAliasChecks)ck("inherited_alias."+x.path,x.binding_exact&&x.target_count===1&&H.equal(x.stored_binding_source,x.current_binding_source)&&H.equal(x.stored_target_source,x.current_target_source));
 const pos=new Map(ctx.boundary.topological_modules.map((n,i)=>[n,i]));
 for(const n of ctx.boundary.nodes){
  const r=rm.get(n.module),selected=sm.get(n.module);
  if(r){
   ck("accepted.source_imports."+n.module,H.equal(r.source,n.source)&&H.equal(r.imports,n.imports));
   ck("accepted.object_status."+n.module,H.equal(r.object,n.accepted_object)&&n.status==="ACCEPTED1073_RESTORE_ONLY");
  }else{
   ck("pending.fresh_complete."+n.module,!consumed.has(n.source.git_blob)&&wm.has(n.module));
   if(selected)ck("selected.current_unknown."+n.module,H.equal(selected.source,n.source)&&H.equal(selected.imports,n.imports)&&n.status==="FROZEN_NATIVE62_SOURCE_OUTCOME_UNASSESSED");
  }
  for(const t of n.imports)ck("graph.edge."+n.module+"->"+t,nm.has(t)?pos.get(t)<pos.get(n.module):/^(Lean|Std|Init)(\.|$)/.test(t));
 }
 ck("graph.counts",ctx.boundary.nodes.length===610&&ctx.boundary.edges.filter(e=>e.kind==="project").length===1272&&ctx.boundary.edges.filter(e=>e.kind==="sdk").length===31);
 ck("graph.complete",ctx.boundary.missing.length===0&&ctx.boundary.cycles.length===0&&whole.length===103&&retained.length===1417);
 ck("graph.status_counts",H.equal(ctx.boundary.status_counts,{ACCEPTED1073_RESTORE_ONLY:550,FROZEN_NATIVE62_SOURCE_OUTCOME_UNASSESSED:54,PARENT_SOURCE_ONLY_UNCOMPILED_OUTSIDE_NATIVE62:4,SOURCE_ONLY_OWN_UNCOMPILED_OUTSIDE_NATIVE62:2}));
 ck("parent.whole_literal",p.whole_sources.every(w=>H.equal(wm.get(w.module),w)));
 ck("parent.contracts_literal",p.retained_defining_contracts.every((c,i)=>H.equal(retained[i],c))&&p.own_declarations.every((c,i)=>H.equal(retained[p.retained_defining_contracts.length+i],c)));

 const actual=s[1].full_source,gen=own.find(d=>d.name==="profile_r13_four_excluded"),endpoint=own.find(d=>d.name==="caps_phase57_five_seventeen_four69two_seventh69_five_thirteen_return_eight");
 ck("caller.original_binders",endpoint.full_type.includes(p.original_caller.full_binders));
 ck("caller.physical_guards",endpoint.full_type.includes("(five : (Q rows base 69).getD 6 0=5)")&&endpoint.full_type.includes("(thirteen : (Q rows base 69).getD 7 0=13)"));
 ck("caller.actual_endpoint",endpoint.full_type.endsWith("(Q rows (nextBase base) 3).getD 4 0=8"));
 ck("caller.full105",ctx.witnesses.old_names.length===105&&H.equal(ctx.witnesses.actual_tuples[0].slice(0,-1),ctx.witnesses.old_names));
 ck("caller.full36",ctx.witnesses.conditional_names.length===36&&H.equal(ctx.witnesses.actual_tuples[1].slice(0,-1),ctx.witnesses.conditional_names));
 ck("caller.same_columns",actual.includes("⟩ := full.columns five")&&actual.includes("col.prior.prior.prior.forward.xvalue"));
 ck("caller.existing_history_no_width_premise",gen.full_type.includes("old : Terminal5TenThreeNineFifth.ReturnFifthHistory")&&!/\(hw\w*\s*:/.test(gen.full_type)&&actual.includes("seed.width_nine"));
 const required=[
 ["seed","have seed := old.prior.prior.seed"],["forward","have fwd := old.prior.prior.forward"],
 ["row0","[17,3,6,1,10,9,s0]"],["row1","[11,9,7,2,0,s1]"],["row2","[3,9,15,4,0,s2]"],["row3","[9,13,5,10,4,s3]"],
 ["selected_four","rcases old.incoming with first | second | third"],
 ["old0","seed.K0cut.trans rec0"],["old1","seed.L1cut.trans rec1"],
 ["old3","fwd.I3cut.trans rec3"],["old4","fwd.I4cut.trans rec4"],
 ["last_gate","(link3.symm.trans cuts.1) (link4.symm.trans cuts.2)"],
 ["middle_bit","(Nat.le_of_lt_succ J2.isLt) image0 image1 image2 image3"]
 ];
 required.forEach(([k,v])=>ck("actual.binding."+k,actual.includes(v)));
 for(let i=0;i<5;i++)ck("actual.cut."+i,actual.includes("change J"+i+".val=H rows (nextBase base) "+i+" "+(i===0?7:6)+" at J"+i+"cut"));
 ck("actual.five_forwards",(actual.match(/:= ActualPrefixForward\.caps_forward_prefix/g)||[]).length===5);
 ck("actual.four_links",(actual.match(/:= actual_link width rows hc/g)||[]).length===4);
 ck("actual.four_extensions",(actual.match(/:= actual_extend width rows hc/g)||[]).length===4);
 for(const h of ctx.inverse.historical_revisions){
  ck("inverse.hashes."+h.module,H.equal(H.textPin(h.before_text),h.before)&&H.equal(H.textPin(h.after_text),h.after));
  let f=h.before_text;for(const o of h.operations){ck("inverse.forward_span."+h.module,f.slice(o.offset_utf16,o.offset_utf16+o.old.length)===o.old);f=f.slice(0,o.offset_utf16)+o.new+f.slice(o.offset_utf16+o.old.length);}
  ck("inverse.forward_whole."+h.module,f===h.after_text);
  let r=h.after_text;for(const o of [...h.operations].reverse()){ck("inverse.reverse_span."+h.module,r.slice(o.offset_utf16,o.offset_utf16+o.new.length)===o.new);r=r.slice(0,o.offset_utf16)+o.old+r.slice(o.offset_utf16+o.new.length);}
  ck("inverse.reverse_whole."+h.module,r===h.before_text);
 }
 ck("parent.incoming_peer_closed",ctx.parentPeer.status==="CLOSED_SOURCE_REVIEW_UNCOMPILED_OUTSIDE62"&&ctx.parentPeer.findings===0);
 ck("parent.fifth_peer_closed",ctx.fifthPeer.status==="CLOSED_SOURCE_REVIEW_UNCOMPILED_OUTSIDE62"&&ctx.fifthPeer.findings===0);
 return {schema:"P196_R13_FOUR_AUTHOR_STATIC_CHECKS_V1",status:checks.every(c=>c.pass)?"PASS":"FINDINGS",scope:"Text, full-source hashes, complete declaration bytes and types, caller tuples, dependency identities, exact private targets, and reversible source-custody deltas. No Lean/source/provider evaluation.",count:checks.length,failed:checks.filter(c=>!c.pass),checks};
}
