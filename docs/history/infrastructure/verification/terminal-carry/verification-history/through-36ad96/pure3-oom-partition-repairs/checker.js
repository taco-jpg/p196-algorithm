function(A,Inv,P,E,R,H){
 const checks=[];const ck=(name,pass,detail)=>checks.push({name,pass:!!pass,...(!pass?{detail}: {})});
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const norm=s=>s.replace(/\s+/g,"");
 const lines=(s,p)=>s.split("\n").filter(x=>p.test(x));
 const decl=(raw,name,kind="theorem",priv=false)=>{const prefix=(priv?"private ":"")+kind+" "+name;const begin=raw.indexOf(prefix+" ");if(begin<0)throw Error("missing "+prefix);const next=[...raw.slice(begin+prefix.length).matchAll(/^(?:private )?(?:def|theorem|instance)\s|^#print axioms /gm)][0];const end=next?begin+prefix.length+next.index:raw.length;const full=raw.slice(begin,end).trimEnd();const sep=full.indexOf(":= by");return {full,header:full.slice(0,sep).trimEnd(),type:full.slice(full.indexOf(" :")+2,sep).trim(),body:full.slice(sep+5).trim()};};
 const finCases=ns=>ns.reduceRight((rest,n)=>`Fin.cases ${n} (${rest})`,"fun i => Fin.elim0 i");
 ck("two_subjects",A.length===2);
 ck("ledger803_count",E.consumed_ledger.count===803&&E.consumed_ledger.consumed_source_ids.length===803);
 ck("ledger_no_reentry",E.consumed_ledger.automatic_reentry_allowed===false);
 ck("registry1104_count",R.length===1104);
 ck("original.stderr_exact",E.stderr.raw==="INTERNAL PANIC: out of memory\n"&&H.textPin(E.stderr.raw).git_blob===E.stderr.pin.git_blob);
 ck("original.stdout_empty",E.stdout.raw===""&&E.stdout.pin.bytes===0);
 for(const a of A){
  const s=Inv.subjects.find(s=>s.label===a.label),old=s.before.full_source,fresh=s.after.full_source,op=s.operations[0],pre=a.label+".";
  ck(pre+"old_pin",eq(H.textPin(old),s.before.source));ck(pre+"fresh_pin",eq(H.textPin(fresh),s.after.source));ck(pre+"fresh_api_pin",eq(s.after.source,a.source));
  ck(pre+"whole_forward",old.slice(0,op.start)+op.new_text+old.slice(op.start+op.old_text.length)===fresh);
  ck(pre+"whole_reverse",fresh.slice(0,op.start)+op.old_text+fresh.slice(op.start+op.new_text.length)===old);
  ck(pre+"prefix_exact",old.slice(0,op.start)===fresh.slice(0,op.start));ck(pre+"suffix_exact",old.slice(op.start+op.old_text.length)===fresh.slice(op.start+op.new_text.length));
  ck(pre+"consumed_original",E.consumed_ledger.consumed_source_ids.includes(a.original_source.git_blob));ck(pre+"fresh_not_consumed",!E.consumed_ledger.consumed_source_ids.includes(a.source.git_blob));
  const rec=E.receipts.find(x=>x.label===a.label);
  ck(pre+"receipt_whole",eq(H.textPin(rec.raw),rec.pin));ck(pre+"receipt_source",eq(rec.record.source,a.original_source));ck(pre+"receipt_module",rec.record.module===a.module);
  ck(pre+"receipt_rejected",rec.record.status==="REJECTED"&&rec.record.exit_code===1&&!rec.record.adoptable_object);
  ck(pre+"receipt_invocations",rec.record.original_invocations===1&&rec.record.accepted_provider_invocations===0);
  ck(pre+"receipt_limits",eq(rec.record.limits,{address_space_bytes:6442450944,jobs:1,timeout_seconds:1200}));
  ck(pre+"receipt_streams",rec.record.stderr.bytes===30&&rec.record.stderr.sha256===E.stderr.pin.sha256&&rec.record.stdout.bytes===0&&rec.record.stdout.sha256===E.stdout.pin.sha256);
  for(const [key,re]of [["imports",/^import /],["options",/^set_option /],["audits",/^#print axioms /]])ck(pre+key+"_literal",eq(lines(old,re),lines(fresh,re)));
  ck(pre+"audit_metadata",eq(lines(fresh,/^#print axioms /),a.literal_ordered_audits));
  for(const d of a.public_types){ck(pre+d.name+".type_exact",d.unchanged_full_type);if(!d.proof_body_changed)ck(pre+d.name+".body_literal",eq(d.old_declaration_digest,d.new_declaration_digest));}
  for(const t of a.retained_tables){const prefix="def "+t.name+" :",lo=old.indexOf(prefix),hi=old.indexOf("\n]",lo)+2,txt=old.slice(lo,hi);ck(pre+t.name+".table_digest",eq(H.textPin(txt),t.whole_text_digest));ck(pre+t.name+".literal",fresh.includes(txt));ck(pre+t.name+".rows",txt.split("\n").slice(1,-1).filter(x=>x.trim()).length===t.row_count);}
  const kCount=a.label==="seventh"?4:9,coefficient=a.label==="seventh"?"y":"z";
  const header=decl(old,"phase5_certificate").type;
  const quant=a.label==="seventh"?"∀ (k : Fin 4) (y z : Fin 19)":"∀ (k : Fin 9) (z r : Fin 19)";
  ck(pre+"phase5.exact_quantifier",header.startsWith(quant));
  ck(pre+"phase5.cell_count",a.partition.phase5.length===kCount*19);
  for(let k=0;k<kCount;k++){
   for(let y=0;y<19;y++){
    const x=a.partition.phase5.find(x=>x.k===k&&x.coefficient===y);ck(pre+`phase5.${k}.${y}.unique`,a.partition.phase5.filter(x=>x.k===k&&x.coefficient===y).length===1);
    const d=decl(fresh,x.name,"theorem",true);
    let expected=header.replace(quant,a.label==="seventh"?"∀ (z : Fin 19)":"∀ (r : Fin 19)").replace(/\bk\b/g,`(${k} : Fin ${kCount})`).replace(new RegExp("\\b"+coefficient+"\\b","g"),`(${y} : Fin 19)`);
    ck(pre+x.name+".literal_specialization",norm(d.type)===norm(expected));
    ck(pre+x.name+".closed_kernel_leaf",d.body==="decide +kernel"&&x.max_assignments===304);
   }
   const g=decl(fresh,`partition_phase5_group_${k}`,"theorem",true),expected=header.replace(`(k : Fin ${kCount}) `,"").replace(/\bk\b/g,`(${k} : Fin ${kCount})`);
   ck(pre+`phase5.group${k}.type`,norm(g.type)===norm(expected));
   ck(pre+`phase5.group${k}.complete_fin19`,g.body==="exact "+finCases(Array.from({length:19},(_,y)=>`partition_phase5_${k}_${y}`)));
  }
  ck(pre+"phase5.public_composition",decl(fresh,"phase5_certificate").body==="exact "+finCases(Array.from({length:kCount},(_,k)=>`partition_phase5_group_${k}`)));
  for(const z of a.partition.seams){
   const pub=decl(old,`phase${z.phase}_certificate`),v=z.phase===9?"s":"q",t=norm(pub.type),prefix=`(${z.seam}.allfun${v}=>`,suffix=")=true";
   ck(pre+`phase${z.phase}.original_shape`,t.startsWith(prefix)&&t.endsWith(suffix));
   const expected=t.slice(prefix.length,-suffix.length),ds=fresh.indexOf("private def "+z.cell+" "),de=fresh.indexOf("\n\nprivate theorem",ds),cell=fresh.slice(ds,de),actual=cell.slice(cell.indexOf(":=")+2);
   ck(pre+`phase${z.phase}.predicate_exact`,norm(actual)===expected);
   let cursor=0;
   for(const l of z.leaves){
    ck(pre+l.name+".consecutive",l.start===cursor&&l.end===l.start+l.count&&l.count>0&&l.count<=16);cursor=l.end;
    const d=decl(fresh,l.name,"theorem",true);
    ck(pre+l.name+".whole_type",norm(d.type)===norm(`((${z.seam}.drop ${l.start}).take ${l.count}).all ${z.cell} = true`));
    ck(pre+l.name+".kernel_leaf",d.body==="decide +kernel"&&l.max_four_bit_assignments===l.count*16);
    const tail=decl(fresh,`partition_phase${z.phase}_tail_${l.start}`,"theorem",true);
    ck(pre+l.name+".join",norm(tail.body)===norm(`exact certificate_all_chunk_join ${z.seam} ${z.cell} ${l.start} ${l.count} ${l.name} partition_phase${z.phase}_tail_${l.end}`));
   }
   ck(pre+`phase${z.phase}.full_coverage`,cursor===z.rows&&z.rows===a.retained_tables.find(t=>t.name===z.seam).row_count);
   ck(pre+`phase${z.phase}.empty_tail`,decl(fresh,`partition_phase${z.phase}_tail_${z.rows}`,"theorem",true).body==="rfl");
   ck(pre+`phase${z.phase}.public_composition`,decl(fresh,`phase${z.phase}_certificate`).body===`exact partition_phase${z.phase}_tail_0`);
  }
  const join=decl(fresh,"certificate_all_chunk_join","theorem",true);
  ck(pre+"chunk_join.contract",join.full.includes("(head : ((xs.drop start).take count).all f = true)")&&join.full.includes("(tail : (xs.drop (start + count)).all f = true)")&&join.full.includes("(xs.drop start).all f = true"));
  ck(pre+"chunk_join.exact_sdk_use",join.body.includes("(List.take_append_drop count (xs.drop start))")&&join.body.includes("rw [List.all_append] at hpartition")&&join.body.includes("rw [List.drop_drop, head, tail] at hpartition")&&join.body.endsWith("exact hpartition.symm"));
  ck(pre+"no_bypass",!/\bsorry\b|\badmit\b|\bnative_decide\b|#eval|^\s*axiom\s/m.test(fresh));
 }
 ck("accepted.provider_count",P.providers.length===6);
 for(const p of P.providers){
  const r=R.find(r=>r.module===p.module);ck(p.module+".canonical_row",eq(r,p.current_registry_row));ck(p.module+".same_source",eq(r?.source,p.source));ck(p.module+".same_object",eq(r?.object,p.object));ck(p.module+".whole_source_pin",eq(H.textPin(p.full_source),p.source));
  ck(p.module+".imports",eq([...p.full_source.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),p.imports));
  for(const m of p.imports)ck(p.module+".closure."+m,m==="Std"||P.providers.some(p=>p.module===m));
 }
 ck("supplier_no_invocation",P.provider_invocations===0);
 ck("allocation_unknown",E.allocation_site==="UNKNOWN");
 return {schema:"P196_PURE3_OOM_PARTITION_STATIC_CHECKS_V1",comparisons:checks.length,findings:checks.filter(c=>!c.pass),checks};
}
