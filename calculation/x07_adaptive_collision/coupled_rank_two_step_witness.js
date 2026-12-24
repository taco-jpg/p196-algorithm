// Exact single-candidate preflight for CoupledRankTwoStepWitness.
// This arithmetic is not a Lean verification receipt.
function stepColumns(q) {
  const carry = [0];
  for (const x of q) carry.push(Math.floor((x + carry[carry.length - 1]) / 10));
  const digits = q.map((x, i) => (x + carry[i]) % 10);
  if (carry[carry.length - 1] !== 0) digits.push(carry[carry.length - 1]);
  const columns = digits.map((x, i) => x + digits[digits.length - 1 - i]);
  return {carry, digits, columns};
}
function reflected(half) { return [...half, ...half.slice().reverse()]; }
const half = [6,0,18,0,0,0,13,0,0,0,0,0,0,13,0,0, ...Array(14).fill(0)];
const criticalHalf = [12,1,16,1,0,1,6,1,0,0,0,0,1,6,1,0, ...Array(14).fill(0)];
const before = reflected(half);
const first = stepColumns(before);
const expected = reflected(criticalHalf);
if (JSON.stringify(first.columns) !== JSON.stringify(expected)) throw new Error("Full first-step mismatch");
const second = stepColumns(first.columns);
const ports = [60,58,4,44].map(i => second.carry[i]);
const left = [8,7,6,5].map(i => second.columns[i]);
const right = [12,13,14,15].map(i => second.columns[i]);
if (JSON.stringify(ports) !== "[1,1,0,0]") throw new Error("Critical carry mismatch");
if (JSON.stringify(left) !== "[1,7,7,1]" || JSON.stringify(right) !== "[1,7,7,1]") throw new Error("Front mismatch");
console.log(JSON.stringify({before,first,second,ports,left,right}, null, 2));
