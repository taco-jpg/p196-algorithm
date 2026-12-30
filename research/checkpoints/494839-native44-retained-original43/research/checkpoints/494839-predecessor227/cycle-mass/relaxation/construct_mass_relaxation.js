function constructMassRelaxation(input) {
  const lists = [input.debit,input.credit,input.even_charges,input.odd_charges];
  if (lists.some(a=>!Array.isArray(a)||a.length!==240||a.some(x=>!Number.isSafeInteger(x)||x<0))) throw Error("LIST_SHAPE");
  const r=input.retained_root0_track;
  if(!Array.isArray(r)||r.length!==241||r[0]!==0||r[240]!==0||r.some(x=>!Number.isSafeInteger(x)||x<0||x>8))throw Error("TRACK_SHAPE");
  if(input.width_base!==23||input.mass_base!==207||input.low_carry_mass!==11)throw Error("FROZEN_SCALARS");
  const rows=[],checks=[];
  const ck=(id,condition)=>{checks.push({id,pass:!!condition});if(!condition)throw Error("CHECK:"+id);};
  for(let t=0;t<240;t++){
    const mass=207+r[t],next=207+r[t+1];
    const numerator=2*mass+input.credit[t]-input.debit[t]-next;
    ck("integral-carry-"+t,numerator>=0&&numerator%9===0);
    const carry=numerator/9,low=11,high=carry-low;
    ck("local-ledger-"+t,next+input.debit[t]+9*carry===2*mass+input.credit[t]);
    ck("row-and-carry-bounds-"+t,mass<=18*23&&low>=1&&low<=22&&high>=1&&high<=22&&carry===low+high);
    const normal=[];
    for(let l=0;l<=1;l++)for(let c=0;c<=1;c++)for(let h=0;h<=1;h++){
      const u=mass+l-c-9*low,v=mass+c-h-9*high;
      ck("binary-port-ledger-"+t+"-"+l+c+h,u>=0&&u<=9*23&&v>=0&&v<=9*23&&u+c+9*low===mass+l&&v+h+9*high===mass+c&&c<=low&&low<=22+c&&h<=high&&high<=22+h);
      normal.push({l,c,h,low_digit_sum:u,high_digit_sum:v});
    }
    const charges=[];
    for(const parity of ["even","odd"]){
      const q=input[parity+"_charges"][t],bit=(mass+q)%2,delta=q+11*bit;
      const even=(mass+delta)/2,odd=mass-even,k=18+bit;
      ck("charge-ledger-"+parity+"-"+t,Number.isInteger(even)&&odd>=0&&even<=216&&odd<=198&&even+odd===mass&&even+198===odd+11*k+q&&k<38&&q<11);
      charges.push({parity,residue:q,even_mass:even,odd_mass:odd,quotient:k});
    }
    rows.push({phase:t,residue:r[t],mass,next_mass:next,debit:input.debit[t],credit:input.credit[t],carry,low_carry:low,high_carry:high,normalization_sum_relaxations:normal,charges});
  }
  const totalMass=rows.reduce((a,x)=>a+x.mass,0),totalCarry=rows.reduce((a,x)=>a+x.carry,0);
  const weightedCarry=rows.reduce((a,x)=>2n*a+BigInt(x.carry),0n);
  const multiplier=BigInt(input.multiplier),offset=BigInt(input.offset);
  ck("total-cycle",9*totalCarry===totalMass+27);
  ck("weighted-cycle",weightedCarry===multiplier*207n+offset);
  ck("weighted-residue",weightedCarry%multiplier===offset);
  return {schema:"p196-cycle-mass-relaxation-integer-result-v1",status:"EXACT_SCALAR_RELAXATION_FEASIBLE_NOT_CAPS",rows,
    totals:{mass:totalMass,carry:totalCarry,weighted_carry:weightedCarry.toString()},
    ranges:{mass:[Math.min(...rows.map(x=>x.mass)),Math.max(...rows.map(x=>x.mass))],
      carry:[Math.min(...rows.map(x=>x.carry)),Math.max(...rows.map(x=>x.carry))],
      high_carry:[Math.min(...rows.map(x=>x.high_carry)),Math.max(...rows.map(x=>x.high_carry))]},
    row_mass_table:rows.map(x=>x.mass),carry_table:rows.map(x=>x.carry),checks:checks.length,failures:0,
    guarantee:"One width23 scalar witness; all stated upper bounds relax monotonically for every width>=23, choosing the charge table of that width parity.",
    limitation:"No actual row or shared normalization word is supplied; no edgeB/capsB witness follows.",physical_evaluations:0};
}
