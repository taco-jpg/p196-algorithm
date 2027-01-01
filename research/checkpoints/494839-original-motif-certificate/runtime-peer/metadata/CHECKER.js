function reviewMotifFinalMetadata(input,H){
 const checks=[],t=(n,p)=>checks.push({name:n,pass:!!p}),eq=(a,b)=>H.equal(a,b);
 for(const x of input.rows){
  const v=x.inverse.data,b=x.before.raw,a=x.after.raw;
  t(x.name+".inverse-pin",eq(H.textPin(x.inverse.raw),x.inverse.pin));
  t(x.name+".exact-owners",eq(v.before,x.before.pin)&&eq(v.after,x.after.pin));
  t(x.name+".before-region",b.slice(v.offset_utf16,v.offset_utf16+v.before_region.length)===v.before_region);
  t(x.name+".after-region",a.slice(v.offset_utf16,v.offset_utf16+v.after_region.length)===v.after_region);
  t(x.name+".whole-forward",b.slice(0,v.offset_utf16)+v.after_region+b.slice(v.offset_utf16+v.before_region.length)===a);
  t(x.name+".whole-reverse",a.slice(0,v.offset_utf16)+v.before_region+a.slice(v.offset_utf16+v.after_region.length)===b);
 }
 const main=input.rows.find(r=>r.name==="motif_API").after.data,ins=input.rows.find(r=>r.name==="insertion_API").after.data,don=input.rows.find(r=>r.name==="donor_reuse");
 const omit=(o,ks)=>Object.fromEntries(Object.entries(o).filter(([k])=>!ks.includes(k)));
 t("main-only-current-donor-binding",eq(omit(main,["donor_reuse","prepublication_metadata_API","metadata_qualification"]),omit(input.priorMain.data,["donor_reuse"]))&&eq(main.donor_reuse,don.after.pin)&&eq(main.prepublication_metadata_API,input.priorMain.pin));
 t("insertion-only-parent-binding",eq(omit(ins,["parent_API","prepublication_metadata_API"]),omit(input.priorInsertion.data,["parent_API"]))&&eq(ins.parent_API,input.rows.find(r=>r.name==="motif_API").after.pin)&&eq(ins.prepublication_metadata_API,input.priorInsertion.pin));
 t("donor-all-four-bodies-literal",eq(don.before.data.reused,don.after.data.reused)&&don.after.data.reused.length===4&&eq(don.before.data.donor_whole_sources,don.after.data.donor_whole_sources));
 t("donor-current-owner",eq(don.after.data.source,input.source.pin)&&eq(don.after.data.source_successor_inverse,input.sourceInverse.pin)&&eq(don.after.data.historical_reuse,don.before.pin));
 t("donor-two-new-private-adapters",eq(don.after.data.new_local_adapters,[...don.before.data.new_local_adapters,"pairPath_length","old_one_sided_cycle_no_gain"]));
 t("ten-complete-inverses",input.rows.length===10&&input.index.data.documents.length===10);
 return{schema:"P196_MOTIF_FINAL_METADATA_PEER_CHECKS_V1",comparisons:checks.length,findings:checks.filter(r=>!r.pass),checks,source_or_native_execution:0};
}
