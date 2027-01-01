async function runGuard35Added34Cases(template,selectedIds){
 const definitions=[
  {id:"complete_four_copy_index_mapping",want:"PASS",mutate:fx=>{},finding:null},
  {id:"missing_added_object_rejected",want:"REJECT",mutate:fx=>{fx.files.delete(fx.P.adopted_guard34.providers[2].retained_path);},finding:"Exists saved_guard34/"},
  {id:"new_copy_cannot_use_old38_omission",want:"REJECT",mutate:fx=>{const p=fx.P.adopted_guard34.providers[2];fx.priorWitnesses.set(p.retained_path,p.object);},finding:"objects never use omission witnesses"},
  {id:"original_index_not_admission_position",want:"REJECT",mutate:fx=>{fx.P.adopted_guard34.providers[2].original_index=2;},finding:"unchanged qualification and no new credit"},
  {id:"whole_admission_digest_required",want:"REJECT",mutate:fx=>{fx.P.adopted_guard34.providers[3].qualification.whole_row_digest=textPin("SYNTHETIC wrong admission digest\n");},finding:"complete qualification digest"},
  {id:"terminal_full_emission_required",want:"REJECT",mutate:fx=>{fx.cloudInventory.adopted_guard34_saved_objects.objects[1].fully_emitted=false;},finding:"fully retained and emitted"}
 ];
 const records=[];
 for(const def of definitions.filter(x=>selectedIds.includes(x.id))){
  const fx=makeGuard35Added34Synthetic(template);def.mutate(fx);
  const r=await runGuard35Added34Synthetic(fx);
  const passed=def.want==="PASS"?r.findings.length===0&&r.ready_count===58&&r.restored_count===58:r.findings.length>0&&r.findings.some(x=>x.name.includes(def.finding));
  records.push({case:def.id,expected:def.want,pass:passed,comparisons:r.comparisons,findings:r.findings,ready_count:r.ready_count,restored_count:r.restored_count,scope:r.scope});
 }
 return {schema:"P196_GUARD35_FOCUSED_ADDED34_SYNTHETIC_RESULTS_V1",selected:selectedIds,cases:records.length,passed:records.filter(x=>x.pass).length,records,actual_original_evidence_reads:0,native_or_source_provider_type_executions:0,endpoint_requests:0};
}
