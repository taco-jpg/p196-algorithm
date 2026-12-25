"use strict";
const fs = require("node:fs");
const assert = require("node:assert/strict");
const crypto = require("node:crypto");
const inputs = process.argv.slice(2);
if (inputs.length !== 3) throw Error("usage: node verify_new_central_one.js accepted842.lean finite_df7ffe.lean physical997e82.lean");
const sha = s => crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob " + Buffer.byteLength(s) + "\0"), Buffer.from(s)])).digest("hex");
const texts = inputs.map(path => fs.readFileSync(path, "utf8"));
assert.deepEqual(texts.map(sha), ["842e06c07f5cc7ab421318c9d1d9e0e19f90a07f", "df7ffe192c3129244b42ffdd016ef44756d15e4c", "997e82e0d0e3bf7d688d9fe3435cabb6e1c95b8d"]);
function lists(src) {
  const result = {};
  for (const m of src.matchAll(/private def ([A-Za-z0-9_]+) : List StackState := \[([\s\S]*?)\]/g)) {
    result[m[1]] = [...m[2].matchAll(/⟨([^⟩]+)⟩/g)].map(t => t[1].split(",").map(v => Number(v.trim())));
  }
  return result;
}
function cell(s,x,bits,out){
 const [qn,an,bn,pn]=[bits&1,(bits>>1)&1,(bits>>2)&1,(bits>>3)&1];
 const quotient=n=>(n-n%10)/10;
 const A=(x+s[1])%10+(s[0]+s[2])%10;
 const B=(A+s[3])%10+(A+an)%10;
 const P=(B+s[5])%10+(B+bn)%10;
 if(s[2]!==quotient(x+qn)||s[4]!==quotient(A+an)||s[6]!==quotient(B+bn)||s[8]!==quotient(P+pn)||(P+s[7])%10+(P+pn)%10!==out)return null;
 return[x,quotient(x+s[1]),qn,quotient(A+s[3]),an,quotient(B+s[5]),bn,quotient(P+s[7]),pn];
}
function advance(states,out){const result=new Map();let candidates=0,valid=0;for(const s of states)for(let x=0;x<19;x++)for(let bits=0;bits<16;bits++){candidates++;const n=cell(s,x,bits,out);if(n){valid++;result.set(n.join(","),n);}}return{states:[...result.values()],candidates,valid};}
const [accepted, finite, physical] = texts.map(lists);
assert.deepEqual(finite.afterFour, accepted.cut18);
assert.deepEqual(finite.afterFourEight, accepted.cut19);
const sortedKeys = rows => rows.map(s => s.join(",")).sort();
const transitions = [["afterFour", "afterFourSeventeen", 17]];
for (const [c, start, first] of [["011", "afterFourEight", 16], ["101", "afterFourSeventeen", 7], ["111", "afterFourSeventeen", 16]]) {
  for (let k=2; k<=5; k++) {
    transitions.push([k===2 ? start : "case"+c+"_cut"+k, "case"+c+"_cut"+(k+1), [first,5,9,13][k-2]]);
  }
}
const results = transitions.map(([source,target,out]) => {
  const got = advance(finite[source], out);
  assert.deepEqual(sortedKeys(got.states), sortedKeys(finite[target]));
  return {source,target,out,...got};
});
const central = ["011","101","111"].map(c => {
  const got = advance(finite["case"+c+"_cut6"],11);
  const meeting = got.states.filter(s => s[7]===s[8]);
  assert.equal(meeting.length,0);
  if (c!=="011") assert.deepEqual(sortedKeys(got.states),sortedKeys(physical["case"+c+"_cut7"]));
  return {case:c,...got,meeting};
});
console.log(JSON.stringify({
 status:"NEW_FINITE_CANDIDATES_CHECKED_NOT_NATIVE_LEAN",
 accepted_ordered_start_tables_exact:true,
 accepted_prefix_transitions_reexecuted:0,
 new_transition_candidates:results.reduce((n,x)=>n+x.candidates,0),
 central_candidates:central.reduce((n,x)=>n+x.candidates,0),
 results,central
}, null, 2));
