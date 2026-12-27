function reviewCycleMassConstants(exported, projection, api, sourceNote, H, exportPin, projectionPin) {
 const checks=[];const ck=(name,ok,evidence)=>checks.push({name,pass:!!ok,...(evidence===undefined?{}:{evidence})});
 ck("saved_export_identity",exportPin.git_blob==="ebe1da26c062cdbc387ee97a4239f6d86cf6e941"&&projection.input.git_blob===exportPin.git_blob&&projection.input.sha256===exportPin.sha256);
 ck("export_order_documented",sourceNote.includes("debit values for240 phases, credit values for240 phases")&&sourceNote.includes(exportPin.sha256));
 ck("eleven_export_arrays",Array.isArray(exported)&&exported.length===11);
 ck("both_fixed_240_arrays",exported[0].length===240&&exported[1].length===240);
 ck("retained_entries_natural",exported[0].concat(exported[1]).every(x=>Number.isSafeInteger(x)&&x>=0));
 const totals=[0n,0n],weights=[0n,0n];
 for(let j=0;j<240;j++)for(let k=0;k<2;k++){
  const v=BigInt(exported[k][j]);totals[k]+=v;weights[k]+=v*(1n<<BigInt(239-j));
 }
 const fields={sum_debit:totals[0],sum_credit:totals[1],weighted_debit:weights[0],weighted_credit:weights[1],cycle_factor:(1n<<240n)-1n,cycle_factor_over9:((1n<<240n)-1n)/9n,signed_credit_minus_debit:weights[1]-weights[0],signed_carry_offset:(weights[1]-weights[0])/9n};
 for(const [name,value]of Object.entries(fields))ck("saved_integer_projection:"+name,value.toString()===projection[name],{observed:value.toString(),saved:projection[name]});
 ck("exact_nine_divisibility",fields.cycle_factor%9n===0n&&(weights[1]-weights[0])%9n===0n);
 const own=Object.fromEntries(api.own.map(x=>[x.name,x]));
 ck("source_multiplier_literal",own.multiplier.body.trim()===fields.cycle_factor_over9.toString());
 ck("source_offset_literal",own.offset.body.trim()===fields.signed_carry_offset.toString());
 ck("source_total_literals",own.fixed_boundary_totals.type.includes("total massDebit 240 = "+totals[0])&&own.fixed_boundary_totals.type.includes("total massCredit 240 = "+totals[1]));
 ck("fixed_multiplier_equation",9n*fields.cycle_factor_over9+1n===(1n<<240n));
 ck("fixed_weighted_boundary_equation",weights[0]+9n*fields.signed_carry_offset===weights[1]);
 ck("offset_positive_and_reduced",0n<fields.signed_carry_offset&&fields.signed_carry_offset<fields.cycle_factor_over9);
 ck("total_boundary27",totals[1]-totals[0]===27n);
 ck("no_zero_boundary_simplification",weights[1]!==weights[0]&&totals[1]!==totals[0]);
 ck("retained_projection_not_native",api.constant_evidence.new_kernel_checks.includes("NOT_INVOKED"));
 return {schema:"p196-cycle-mass-independent-retained-integer-comparison-v1",status:checks.every(x=>x.pass)?"CLOSED_RETAINED_DATA_ONLY":"BLOCKED",input:exportPin,original_projection:projectionPin,checks,counts:{total:checks.length,pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length},method:"Independent direct power-weighted sum of retained integer arrays. No exporter, physical schedule, normalization, guard, transition, query, Lean or native execution.",integer_data_checks_only:true};
}
