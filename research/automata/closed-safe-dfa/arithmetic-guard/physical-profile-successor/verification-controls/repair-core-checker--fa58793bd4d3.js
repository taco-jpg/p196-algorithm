function reviewOriginalProfileSuccessorRepair(I,H){
 const rows=[],eq=(name,a,b)=>rows.push({name,pass:H.equal(a,b)}),ok=(name,p)=>rows.push({name,pass:!!p}),pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 for(const[k,w]of Object.entries(I))eq("Input identity "+k,H.textPin(w.raw),pin(w.pin));
 const V=JSON.parse(I.inverse.raw),S=I.source.raw,O=V.before_utf8,D=I.driver.raw,R=JSON.parse(I.receipt.raw),B=JSON.parse(I.bundle.raw),T=JSON.parse(I.types.raw);
 eq("Complete before body identity",H.textPin(O),V.before);eq("Complete after body identity",H.textPin(V.after_utf8),V.after);
 eq("Complete current text",S,V.after_utf8);eq("Current source identity",pin(I.source.pin),V.after);
 eq("Original receipt source",R.source,V.before);eq("Original status",R.status,"REJECTED");eq("Original exit",R.exit_code,1);
 eq("Original one source invocation",R.new_guard_source_compiler_invocations,1);eq("Original nonadoptable",R.adoptable_object,false);
 eq("Original stdout exact saved pin",V.original_stdout,pin(I.stdout.pin));
 eq("Original receipt exact saved pin",V.original_receipt,pin(I.receipt.pin));
 eq("Original receipt stdout size",R.stdout.bytes,I.stdout.pin.bytes);eq("Original receipt stdout SHA",R.stdout.sha256,I.stdout.pin.sha256);
 eq("Unchanged full driver identity",V.unchanged_driver,pin(I.driver.pin));
 eq("Measured edit count",V.operations.length,3);
 let s=O;
 for(const[i,r]of V.operations.entries()){eq("Exact forward region "+i,s.slice(r.offset_utf16,r.offset_utf16+r.before.length),r.before);eq("UTF8 position "+i,H.utf8(s.slice(0,r.offset_utf16)).length,r.offset_utf8);s=s.slice(0,r.offset_utf16)+r.after+s.slice(r.offset_utf16+r.before.length);}
 eq("Complete forward text",s,S);
 let r=S;
 for(let i=V.operations.length-1;i>=0;i--){const o=V.operations[i];eq("Exact reverse region "+i,r.slice(o.offset_utf16,o.offset_utf16+o.after.length),o.after);r=r.slice(0,o.offset_utf16)+o.before+r.slice(o.offset_utf16+o.after.length);}
 eq("Complete reverse text",r,O);
 const decls=s=>{const ms=[...s.matchAll(/^(private )?(def|theorem) ([A-Za-z0-9_]+)\b/gm)];return ms.map((m,i)=>{const next=ms[i+1]?.index??s.indexOf("#print axioms",m.index);const full=s.slice(m.index,next<0?s.length:next);const cut=full.indexOf(":=");return{name:m[3],private:!!m[1],kind:m[2],start:m.index,header:full.slice(0,cut),body:full.slice(cut),full};});};
 const old=decls(O),cur=decls(S),changed=new Set(["marked_get","marked_fits","original_successor_rank"]);
 eq("Exact declaration count",cur.length,15);eq("Declaration names unchanged",cur.map(d=>d.name),old.map(d=>d.name));
 eq("Entire import/open/option preamble unchanged",S.slice(0,cur[0].start),O.slice(0,old[0].start));
 for(let i=0;i<old.length;i++){eq("Complete header unchanged "+cur[i].name,cur[i].header,old[i].header);eq("Visibility/kind unchanged "+cur[i].name,[cur[i].private,cur[i].kind],[old[i].private,old[i].kind]);if(!changed.has(cur[i].name))eq("Other full declaration unchanged "+cur[i].name,cur[i].full,old[i].full);}
 eq("Only measured declarations changed",cur.filter((d,i)=>d.full!==old[i].full).map(d=>d.name),["marked_get","marked_fits","original_successor_rank"]);
 const oldRow=B.rows.find(x=>x.module==="P196.CarrySwitchOriginalProfileSuccessor");
 eq("Closed Guard28 source bytes",oldRow.full_source,O);eq("Closed Guard28 source pin",oldRow.source,V.before);
 eq("Closed Guard28 driver bytes",oldRow.full_driver,D);eq("Closed Guard28 driver pin",oldRow.driver.source,pin(I.driver.pin));
 const types=T.rows.filter(x=>x.module==="P196.CarrySwitchOriginalProfileSuccessor");
 eq("Nine existing public types",types.length,9);eq("Nine current public declarations",cur.filter(x=>!x.private).length,9);
 for(const t of types){
  const d=cur.find(x=>x.name===t.source_declaration_name);
  ok("Public declaration located "+t.qualified_name,!!d&&!d.private);
  if(d)eq("Complete published header remains literal "+t.qualified_name,d.header.trim(),t.complete_source_header.trim());
  eq("Complete imported example remains literal "+t.qualified_name,D.slice(t.driver_example_start_utf16,t.driver_example_end_utf16),t.complete_imported_example);
  eq("Whole imported example identity "+t.qualified_name,H.textPin(t.complete_imported_example),t.imported_example_identity);
 }
 const audits=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 eq("Four source audit labels unchanged",audits(S),audits(O));eq("Four source audit labels",audits(S).length,4);
 eq("Four full driver audit names",audits(D),audits(S).map(n=>"N152CarrySeparation.CarrySwitchOriginalProfileSuccessor."+n));
 eq("Nine imported examples",([...D.matchAll(/^example\b/gm)]).length,9);
 const after=Object.fromEntries(cur.map(d=>[d.name,d.full]));
 ok("marked_get exact reflexive definitional target",after.marked_get.includes("change (pattern[i],p ⟨i,hi⟩)=(pattern[i],p ⟨i,hi⟩)\n  rfl"));
 ok("marked_fits explicit beta-normal form",after.marked_fits.includes("change (rs.map Prod.fst).getD i 0=pattern.getD i 0 at h"));
 ok("marked_fits keeps original map access proof",after.marked_fits.includes("getD_at (rs.map Prod.fst) i 0 hiMap,getD_at pattern i 0 hiP,\n      List.getElem_map] at h"));
 ok("Rank exposes exact dependent lambda",after.original_successor_rank.includes("infiniteRank ((targetMarked pattern center p).map Prod.fst).length\n        (fun i => ((targetMarked pattern center p).getD i.val (0,none)).2)"));
 ok("Rank reuses exact public rank_getD equality",after.original_successor_rank.includes("simpa only [List.length_map] using\n      rank_eq_getD (targetMarked pattern center p)"));
 eq("Three measured diagnostics",([...I.stdout.raw.matchAll(/: error:/g)]).length,3);
 ok("Original finite-index mismatch preserved",I.stdout.raw.includes("pattern[⟨i, ⋯⟩]"));
 ok("Original beta rewrite mismatch preserved",I.stdout.raw.includes("(fun xs => xs.getD i 0) (List.map Prod.fst rs)"));
 ok("Original dependent length mismatch preserved",I.stdout.raw.includes("infiniteRank (List.map Prod.fst (targetMarked pattern center p)).length"));
 ok("Fresh source has no proof escape",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(S));
 return{schema:"P196_FRONTIER_ORIGINAL_PROFILE_SUCCESSOR_REPAIR_CORE_CHECKS_V1",comparisons:rows.length,findings:rows.filter(x=>!x.pass),checks:rows,counts:{declarations:15,unchanged_other_declarations:12,public_types:9,ordered_audits:4,edit_regions:3},execution:{source_or_type_or_provider:0,native_or_controller:0,original_endpoint:0,ref:0}};
}
