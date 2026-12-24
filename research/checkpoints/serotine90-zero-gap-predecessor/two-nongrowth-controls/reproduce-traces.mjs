"use strict";
// Reproduction of two fixed numeric histories; no inverse search.
// Run with a JavaScript runtime supporting BigInt.
const seeds = [
  { marker: 4, n: 14999995966996665002200106722801n,
    target: [9,9,10,9,9,9,4,5,2,7,7,7,7,7,7,7,7,7,7,7,7,7,7,2,5,4,9,9,9,10,9,9] },
  { marker: 7, n: 14999610000000000000000000305801n,
    target: [9,9,10,9,9,9,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,9,9,9,10,9,9] }
];
const reverse = n => BigInt([...n.toString()].reverse().join(""));
const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
function state(n,t) {
  const digits = [...n.toString()].reverse().map(Number);
  const q = digits.map((d,i) => d + digits[digits.length-1-i]);
  let c = 0;
  for (const a of q) c = Math.floor((a+c)/10);
  return {t,n:n.toString(),width:digits.length,digits,q,
    terminalCarry:c,palindrome:n===reverse(n)};
}
const histories = seeds.map(({marker,n,target}) => {
  const seed=n, orbit=[];
  for(let t=0;t<=8;t++) {
    orbit.push(state(n,t));
    if(t<8) n += reverse(n);
  }
  if(seed<=0n || seed%11n!==0n || seed%10n===0n) throw Error("seed");
  if(!same(orbit[2].q,target)) throw Error("fixedControl");
  if(!same(orbit.map(r=>r.width),[32,32,32,33,34,34,34,34,34]))
    throw Error("widths");
  if(!same(orbit.slice(0,7).map(r=>r.terminalCarry),[0,0,1,1,0,0,0]))
    throw Error("clock");
  if(!orbit[7].q.every(a=>a<=9)) throw Error("low row seven");
  if(orbit.slice(0,8).some(r=>r.palindrome) || !orbit[8].palindrome)
    throw Error("first palindrome");
  return {marker,seed:seed.toString(),seedMod11:(seed%11n).toString(),orbit};
});
console.log(JSON.stringify(histories,null,2));
