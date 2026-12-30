function reviewMassRelaxationData(api,input,result,exported,projection,execution,pins) {
 const checks=[];const ck=(name,ok)=>checks.push({name,pass:!!ok});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const own=Object.fromEntries(api.own.map(x=>[x.name,x]));
 const parseLiteral=r=>{const body=r.body.trim();if(!/^\[[0-9,\s]*\]$/.test(body))throw Error("literal-only list "+r.name);return JSON.parse(body);};
 const residues=parseLiteral(own.residues),carries=parseLiteral(own.carryTable);
 const even=parseLiteral(api.called.find(r=>r.name==="evenWidthCharges")),odd=parseLiteral(api.called.find(r=>r.name==="oddWidthCharges"));
 ck("source_literal_lengths",residues.length===240&&carries.length===240&&even.length===240&&odd.length===240);
 ck("saved_export_identity",input.source_export.git_blob===pins.export.git_blob&&input.source_export.sha256===pins.export.sha256);
 ck("saved_charge_identity",input.source_charge.git_blob===pins.phasecharge.git_blob&&input.source_charge.sha256===pins.phasecharge.sha256);
 ck("saved_constant_identity",input.source_constants.git_blob===pins.projection.git_blob);
 ck("debit_export_exact",eq(input.debit,exported[0]));
 ck("credit_export_exact",eq(input.credit,exported[1]));
 ck("root0_track_exact",eq(input.retained_root0_track,exported[2])&&input.retained_root0_track.length===241);
 ck("root0_closure",input.retained_root0_track[0]===0&&input.retained_root0_track[240]===0);
 ck("source_residue_projection",eq(residues,input.retained_root0_track.slice(0,240)));
 ck("source_carry_projection",eq(carries,result.carry_table));
 ck("even_charge_literal",eq(even,input.even_charges));
 ck("odd_charge_literal",eq(odd,input.odd_charges));
 ck("charge_residue_bounds",even.concat(odd).every(x=>x>=0&&x<11));
 ck("fixed_scalar_inputs",input.width_base===23&&input.mass_base===207&&input.low_carry_mass===11);
 ck("result240",result.rows.length===240&&result.row_mass_table.length===240&&result.carry_table.length===240);
 ck("original_status",result.status==="EXACT_SCALAR_RELAXATION_FEASIBLE_NOT_CAPS"&&result.failures===0&&result.physical_evaluations===0);
 ck("execution_exact_bindings",execution.input.git_blob===pins.input.git_blob&&execution.result.git_blob===pins.result.git_blob&&execution.result.sha256===pins.result.sha256);
 ck("sole_original_call",execution.invocation_count===1&&execution.physical_evaluations===0&&execution.native_invocations===0);
 const combos=[[0,0,0],[0,0,1],[0,1,0],[0,1,1],[1,0,0],[1,0,1],[1,1,0],[1,1,1]];
 for(let t=0;t<240;t++){
  const r=result.rows[t];
  ck("phase:"+t,r.phase===t);
  ck("source_mass_carry:"+t,r.residue===residues[t]&&r.mass===207+residues[t]&&r.carry===carries[t]&&r.mass===result.row_mass_table[t]&&r.carry===result.carry_table[t]);
  ck("fixed_ports_and_next:"+t,r.debit===input.debit[t]&&r.credit===input.credit[t]&&r.next_mass===207+residues[(t+1)%240]);
  ck("saved_scalar_equality:"+t,r.next_mass+r.debit+9*r.carry===2*r.mass+r.credit);
  ck("scalar_ranges_and_split:"+t,207<=r.mass&&r.mass<=215&&22<=r.carry&&r.carry<=25&&r.low_carry===11&&r.high_carry===r.carry-11);
  ck("all_eight_saved_port_triples:"+t,eq(r.normalization_sum_relaxations.map(x=>[x.l,x.c,x.h]),combos));
  ck("both_saved_parities:"+t,eq(r.charges.map(x=>x.parity),["even","odd"])&&r.charges[0].residue===even[t]&&r.charges[1].residue===odd[t]);
  ck("saved_component_budgets:"+t,r.charges.every(x=>x.even_mass+x.odd_mass===r.mass&&x.even_mass<=118&&x.odd_mass<=107&&[18,19].includes(x.quotient)&&x.even_mass+198===x.odd_mass+11*x.quotient+x.residue));
 }
 ck("mass_total_record",result.rows.reduce((a,r)=>a+r.mass,0)===result.totals.mass);
 ck("carry_total_record",result.rows.reduce((a,r)=>a+r.carry,0)===result.totals.carry);
 ck("saved_total_cycle",9*result.totals.carry===result.totals.mass+27);
 ck("cycle_constants_same",input.multiplier===projection.cycle_factor_over9&&input.offset===projection.signed_carry_offset);
 ck("saved_weighted_total",BigInt(result.totals.weighted_carry)===BigInt(input.multiplier)*207n+BigInt(input.offset));
 ck("explicit_not_caps",result.limitation.includes("No actual row")&&result.limitation.includes("no edgeB/capsB witness"));
 return {schema:"p196-cycle-mass-relaxation-independent-saved-literal-comparison-v1",status:checks.every(x=>x.pass)?"CLOSED_SAVED_SCALAR_RECORDS":"BLOCKED",input:pins.input,result:pins.result,counts:{total:checks.length,pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length},checks,method:"Literal-source/input/export joins and algebraic consistency of the already saved scalar records. No original constructor, physical predicate, carry normalization, guard, temporal query, Lean or native execution."};
}
