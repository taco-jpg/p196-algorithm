"use strict";
// One fixed complete word. No word/graph enumeration or external dependency.
const rows = [
  [
    9,
    9,
    10,
    9,
    9,
    9,
    4,
    8,
    7,
    5,
    9,
    13,
    2,
    2,
    13,
    9,
    5,
    7,
    8,
    4,
    9,
    9,
    9,
    10,
    9,
    9
  ],
  [
    10,
    9,
    0,
    0,
    9,
    9,
    14,
    12,
    15,
    12,
    15,
    3,
    6,
    4,
    6,
    3,
    15,
    12,
    15,
    12,
    14,
    9,
    9,
    0,
    0,
    9,
    10
  ],
  [
    1,
    0,
    10,
    0,
    10,
    9,
    4,
    8,
    9,
    9,
    9,
    9,
    9,
    10,
    10,
    9,
    9,
    9,
    9,
    9,
    8,
    4,
    9,
    10,
    0,
    10,
    0,
    1
  ],
  [
    2,
    1,
    0,
    2,
    0,
    9,
    9,
    17,
    9,
    9,
    9,
    9,
    9,
    1,
    1,
    9,
    9,
    9,
    9,
    9,
    17,
    9,
    9,
    0,
    2,
    0,
    1,
    2
  ],
  [
    4,
    2,
    0,
    4,
    1,
    9,
    9,
    14,
    9,
    9,
    9,
    9,
    9,
    3,
    3,
    9,
    9,
    9,
    9,
    9,
    14,
    9,
    9,
    1,
    4,
    0,
    2,
    4
  ],
  [
    8,
    4,
    0,
    8,
    3,
    9,
    9,
    8,
    9,
    9,
    9,
    9,
    9,
    7,
    7,
    9,
    9,
    9,
    9,
    9,
    8,
    9,
    9,
    3,
    8,
    0,
    4,
    8
  ]
];
function carries(row) {
  const result = [0];
  for (const x of row) result.push(Math.floor((x + result[result.length-1]) / 10));
  return result;
}
function advance(row) {
  const c = carries(row);
  const digits = row.map((x,i) => (x+c[i]) % 10);
  if (c[row.length] !== 0) digits.push(c[row.length]);
  return {carry:c, terminal:c[row.length], digits,
    next:digits.map((x,i) => x+digits[digits.length-1-i])};
}
function value(row) {
  return row.reduceRight((n,x) => n*10n+BigInt(x), 0n);
}
const transitions = rows.slice(0,5).map((row,k) => {
  const step = advance(row);
  if (JSON.stringify(step.next) !== JSON.stringify(rows[k+1])) {
    throw new Error("Whole-row transition mismatch at " + k);
  }
  return {stage:k,input_width:row.length,successor_width:step.next.length,
    terminal_carry:step.terminal,full_carry_vector:step.carry,
    unfolded_output_digits:step.digits,computed_next:step.next};
});
const mass = value(rows[0]);
const allCarries = rows.map(carries);
const ports = Array.from({length:6},(_,d) => {
  const i = 8+d;
  const low = [allCarries[2][i],allCarries[3][i],allCarries[4][i]];
  const high = [allCarries[2][28-i],allCarries[3][28-i],allCarries[4][28-i]];
  if (JSON.stringify(low) !== "[0,1,1]" || JSON.stringify(high) !== "[1,0,0]") {
    throw new Error("Actual closed-port mismatch at " + i);
  }
  return {index:i,low,high};
});
const admissible = rows[0].length===26 && rows[0][0]>0 &&
  rows[0].every((x,i) => x<=18 && x===rows[0][25-i]);
const firstExit = rows[2].findIndex((x,i) => i>=8 && x!==9);
if (!admissible || firstExit!==13 || !rows[5].every(x=>x<=9) ||
    mass.toString()!=="100099948760323395785000099" ||
    mass%9n!==8n || mass%3n!==2n || mass%11n!==0n) {
  throw new Error("Complete control property mismatch");
}
console.log(JSON.stringify({status:"FIXED_COMPLETE_CONTROL_CHECK_PASS",
  j:6,v:13,L:26,rows,widths:rows.map(row=>row.length),
  transitions,ports,source_value:mass.toString(),
  source_mod9:Number(mass%9n),source_mod3:Number(mass%3n),source_mod11:Number(mass%11n),
  first_e_non_nine_from8:firstExit,final_globally_small:true,
  actual196_reachability_claimed:false,lean_status:"UNCOMPILED"},null,2));
