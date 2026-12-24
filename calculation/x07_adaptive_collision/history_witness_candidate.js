// One literal coupled-history candidate. No graph or inverse census.
const reflected = h => h.concat([...h].reverse());
function pairedSuccessor(q) {
  let carry=0;
  const digits=[];
  for (const a of q) {
    const sum=a+carry;
    digits.push(sum%10);
    carry=Math.floor(sum/10);
  }
  if (carry) digits.push(carry);
  return digits.map((a,i)=>a+digits[digits.length-1-i]);
}
const previousHalf=[6,0,18,0,0,0,13,0,0,0,0,0,0,13,0,0].concat(Array(14).fill(0));
const criticalHalf=[12,1,16,1,0,1,6,1,0,0,0,0,1,6,1,0].concat(Array(14).fill(0));
const previous=reflected(previousHalf);
const critical=pairedSuccessor(previous);
if (JSON.stringify(critical)!==JSON.stringify(reflected(criticalHalf))) throw Error("literal predecessor mismatch");
const successor=pairedSuccessor(critical);
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
if (!equal([7,6,5,4].map(i=>critical[i]),[1,6,1,0]) ||
    !equal([12,13,14,15].map(i=>critical[i]),[1,6,1,0]) ||
    !equal([8,7,6,5].map(i=>successor[i]),[1,7,7,1]) ||
    !equal([12,13,14,15].map(i=>successor[i]),[1,7,7,1]) ||
    !equal(successor.slice(0,2),[3,4]) ||
    critical.length!==60 || successor.length!==61) throw Error("physical window mismatch");
({previous,critical,successor});
