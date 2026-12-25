// SOURCE_ONLY bounded per-column checks for the new EarliestRows consumer.
// No full-path or whole-word search is performed.
export const scalarSpecs = [
  {
    "name": "finite_earliest_outer_five",
    "lo": 0,
    "hi": 0,
    "out": 5,
    "result": "a.val = 2 ∧ u.val = 1",
    "check": "a === 2 && u === 1"
  },
  {
    "name": "finite_earliest_one_one_four",
    "lo": 1,
    "hi": 1,
    "out": 4,
    "result": "a.val = 11 ∧ u.val = 1",
    "check": "a === 11 && u === 1"
  },
  {
    "name": "finite_earliest_one_zero_four",
    "lo": 1,
    "hi": 0,
    "out": 4,
    "result": "a.val = 1 ∧ u.val = 1",
    "check": "a === 1 && u === 1"
  },
  {
    "name": "finite_earliest_zero_one_fifteen",
    "lo": 0,
    "hi": 1,
    "out": 15,
    "result": "a.val = 17 ∧ u.val = 1",
    "check": "a === 17 && u === 1"
  },
  {
    "name": "finite_earliest_one_one_three",
    "lo": 1,
    "hi": 1,
    "out": 3,
    "result": "a.val = 11 ∧ u.val = 0",
    "check": "a === 11 && u === 0"
  },
  {
    "name": "finite_earliest_one_zero_three",
    "lo": 1,
    "hi": 0,
    "out": 3,
    "result": "a.val = 1 ∧ u.val = 0",
    "check": "a === 1 && u === 0"
  },
  {
    "name": "finite_earliest_one_zero_nine",
    "lo": 1,
    "hi": 0,
    "out": 9,
    "result": "(a.val = 4 ∨ a.val = 9) ∧ u.val = 0",
    "check": "(a === 4 || a === 9) && u === 0"
  },
  {
    "name": "finite_earliest_one_zero_fourteen",
    "lo": 1,
    "hi": 0,
    "out": 14,
    "result": "a.val = 6 ∧ u.val = 1",
    "check": "a === 6 && u === 1"
  }
];
export function checkEarliestCertificates(specs) {
 return specs.map(s=>{
  const rows=[];for(let a=0;a<19;a++)for(let u=0;u<2;u++){
   const quotient=Math.floor((a+u)/10),output=(a+s.lo)%10+(a+u)%10;
   const premise=quotient===s.hi&&output===s.out;
   const conclusion=Function("a","u","return "+s.check)(a,u);
   rows.push({a,u,quotient,output,premise,conclusion,counterexample:premise&&!conclusion});
  }
  return{name:s.name,assignments:rows.length,compatible:rows.filter(r=>r.premise).length,
   counterexamples:rows.filter(r=>r.counterexample),rows};
 });
}

export const expectedFiveRows = [
  {
    "R": [
      2,
      9,
      12,
      1,
      17,
      11
    ],
    "low6": 1,
    "high6": 0,
    "S6": 9,
    "R6": 4,
    "Rhigh7": 0
  },
  {
    "R": [
      2,
      9,
      12,
      1,
      17,
      11
    ],
    "low6": 1,
    "high6": 0,
    "S6": 9,
    "R6": 9,
    "Rhigh7": 0
  },
  {
    "R": [
      2,
      9,
      12,
      1,
      17,
      11
    ],
    "low6": 1,
    "high6": 0,
    "S6": 14,
    "R6": 6,
    "Rhigh7": 1
  },
  {
    "R": [
      2,
      14,
      11,
      11,
      17,
      1
    ],
    "low6": 0,
    "high6": 0,
    "S6": 9,
    "R6": 4,
    "Rhigh7": 1
  },
  {
    "R": [
      2,
      14,
      11,
      11,
      17,
      1
    ],
    "low6": 0,
    "high6": 0,
    "S6": 14,
    "R6": 7,
    "Rhigh7": 0
  }
];

export function checkSavedFiveRows(savedRows) {
 const canonical=rows=>rows.map(r=>JSON.stringify(r)).sort();
 return JSON.stringify(canonical(savedRows))===JSON.stringify(canonical(expectedFiveRows));
}
