function projectSavedMassExport(input) {
 if(!Array.isArray(input)||input.length!==11||input[0].length!==240||input[1].length!==240)throw Error("EXACT_EXPORT_SHAPE");
 const debit=input[0],credit=input[1];
 if(!debit.concat(credit).every(x=>Number.isSafeInteger(x)&&x>=0))throw Error("NAT_EXPORT");
 const weighted=xs=>xs.reduce((s,x)=>2n*s+BigInt(x),0n),sum=xs=>xs.reduce((s,x)=>s+BigInt(x),0n);
 const factor=2n**240n-1n,D=weighted(debit),C=weighted(credit),delta=C-D;
 if(factor%9n!==0n||delta%9n!==0n)throw Error("NONINTEGRAL_FIXED_OFFSET");
 return {schema:"p196-cycle-mass-saved-constant-projection-v1",source:"exact retained PhaseMass export; no normalization or physical predicate evaluated",phases:240,sum_debit:sum(debit).toString(),sum_credit:sum(credit).toString(),weighted_debit:D.toString(),weighted_credit:C.toString(),cycle_factor:factor.toString(),cycle_factor_over9:(factor/9n).toString(),signed_credit_minus_debit:delta.toString(),signed_carry_offset:(delta/9n).toString(),integer_operations_only:true};
}

